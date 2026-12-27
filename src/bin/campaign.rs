//! Pure-Rust campaign orchestrator, throughput benchmarker, telemetry logger,
//! and independent scalar auditor for the `sortnet` research campaign.
//!
//! Subcommands:
//!   campaign bench
//!   campaign audit [--dir results|baselines]
//!   campaign probe-lns --target <ID> [--win-timeout-ms MS] [--portfolio-threads T]
//!   campaign stage2 [--targets ID1,ID2,...] [--rounds R] [--walk-secs S]
//!                   [--win-timeout-ms MS] [--portfolio-timeout-ms MS]
//!                   [--portfolio-threads T] [--max-len L] [--csv PATH]
//!   campaign stage3 [--targets ID1,ID2,...] [--walk-secs S]
//!                   [--win-timeout-ms MS] [--cegar-timeout-ms MS]
//!                   [--certify-dir DIR] [--csv PATH]

use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

use nodus::PinMode;
use sortnet::baselines::{BaselineEntry, load_known_best_json, load_network_file};
use sortnet::cegar_sat::{CegarConfig, CegarStatus, PrefixKind, synthesize_cegar};
use sortnet::evolver::{EvolverConfig, early_layer_ruin_recreate, sorter_hunter_walk};
use sortnet::lns_sat::{
    LnsBatchConfig, LnsConfig, LnsMode, LnsResult, LnsStatus, LnsWorkItem, WindowEncoding,
    WindowGeometry, estimate_window_difficulty, generate_comparator_windows,
    generate_layer_windows, generate_wire_subset_windows, optimize_window,
    optimize_window_with_extra_layers, optimize_window_with_options, run_lns_batch,
};
use sortnet::network::{Comparator, Network, compute_depth};
use sortnet::topology::{CpuTopology, SchedMode, ScopedAffinity};
use sortnet::telemetry::{
    A2Control, A2Runtime, A2_EXIT_STOPPED, ConfigRow, DEFAULT_PUBLISH_CADENCE_SECS, EventRow,
    EvolverSample, MeasurementPayload, MeasurementStatus, ProgressPoint, SatWindowSample,
    ScoreboardRow, SessionMeta, VisualisConfig, VisualisPublisher, make_experiment_id,
    now_utc_rfc3339, write_checkpoint_atomic,
};
use sortnet::verifier::{
    verify_exhaustive_scalar, verify_exhaustive_swar, verify_exhaustive_swar_parallel,
};

const BASELINES_PATH: &str = "baselines/known_best.json";
const RESULTS_DIR: &str = "results";

fn parse_flag_value(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn load_catalog() -> Vec<BaselineEntry> {
    load_known_best_json(Path::new(BASELINES_PATH)).unwrap_or_else(|e| {
        eprintln!("error loading {BASELINES_PATH}: {e}");
        process::exit(1);
    })
}

fn find_baseline<'a>(entries: &'a [BaselineEntry], id: &str) -> &'a BaselineEntry {
    entries
        .iter()
        .find(|e| e.id == id)
        .unwrap_or_else(|| {
            eprintln!("unknown baseline id: {id}");
            process::exit(1);
        })
}

fn append_csv(path: &Path, header: &str, row: &str) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let write_header = !path.exists()
        || fs::metadata(path).map(|m| m.len() == 0).unwrap_or(true);
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .unwrap_or_else(|e| panic!("failed to open {}: {e}", path.display()));
    if write_header {
        writeln!(f, "{header}").ok();
    }
    writeln!(f, "{row}").ok();
}

const LNS_CSV_HEADER: &str = "target,round,phase,geom_kind,geom_desc,k,active_wires,op_size,fail_ps,status,cegar_rounds,tests,vars,clauses,escalated,solve_ms,old_size,new_size,old_depth,new_depth";

fn geom_kind_and_desc(geom: &WindowGeometry) -> (&'static str, String) {
    match geom {
        WindowGeometry::ComparatorSlice { start, len } => {
            ("comp", format!("{start}..{}", start + len))
        }
        WindowGeometry::LayerSlice {
            start_layer,
            num_layers,
        } => (
            "layer",
            format!("L{start_layer}..{}", start_layer + num_layers),
        ),
        WindowGeometry::WireSubset {
            start_layer,
            end_layer,
            wires,
        } => {
            let lo = wires.first().copied().unwrap_or(0);
            let hi = wires.last().copied().unwrap_or(0);
            ("wire", format!("L{start_layer}..{end_layer}_w{lo}..={hi}"))
        }
    }
}

fn lns_status_str(st: LnsStatus) -> &'static str {
    match st {
        LnsStatus::Improved => "IMPROVED",
        LnsStatus::Neutral => "NEUTRAL",
        LnsStatus::Unsat => "UNSAT",
        LnsStatus::Timeout => "TIMEOUT",
        LnsStatus::Skipped => "SKIPPED",
    }
}

fn log_lns_row(
    csv: &Path,
    target: &str,
    round: usize,
    phase: &str,
    geom: &WindowGeometry,
    res: &LnsResult,
) {
    let (gk, gd) = geom_kind_and_desc(geom);
    let t = &res.telemetry;
    let row = format!(
        "{target},{round},{phase},{gk},{gd},{},{},{},{},{},{},{},{},{},{},{:.2},{},{},{},{}",
        res.window_k,
        res.active_wires,
        res.op_size,
        res.failing_ps_count,
        lns_status_str(res.status),
        t.cegar_rounds,
        res.final_test_count,
        t.vars,
        t.clauses,
        t.escalated_to_portfolio,
        t.total_solve_ms,
        res.old_size,
        res.new_size,
        res.old_depth,
        res.new_depth,
    );
    append_csv(csv, LNS_CSV_HEADER, &row);
}

/// Strict double-oracle verification (SWAR + standalone scalar + structure + zero redundancy).
fn strict_verify_and_save(
    target_id: &str,
    net: &Network,
    origin: &str,
    max_depth_allowed: Option<usize>,
) -> Result<Network, String> {
    net.validate_structure()?;
    let (pruned, removed) = net.prune_redundant();
    if removed > 0 {
        eprintln!("[audit] {target_id}: prune_redundant stripped {removed} extra CE(s)!");
    }
    pruned.validate_structure()?;
    for (idx, c) in pruned.comparators.iter().enumerate() {
        if (c.i as usize) >= (c.j as usize) || (c.j as usize) >= pruned.n {
            return Err(format!("comp #{idx} ({},{}) not in standard form", c.i, c.j));
        }
    }
    let exact_depth = compute_depth(pruned.n, &pruned.comparators);
    if exact_depth != pruned.depth() {
        return Err(format!("depth mismatch: {exact_depth} vs {}", pruned.depth()));
    }
    if let Some(md) = max_depth_allowed
        && exact_depth > md
    {
        return Err(format!("depth {exact_depth} exceeds max_depth {md}"));
    }

    let swar = verify_exhaustive_swar(&pruned);
    if !swar.valid {
        return Err(format!(
            "SWAR verification FAILED: unsorted={}/{} ce={:?}",
            swar.unsorted_count, swar.total_inputs, swar.first_counterexample
        ));
    }
    let pairs = pruned.as_pairs();
    verify_exhaustive_scalar(pruned.n, &pairs)
        .map_err(|ce| format!("SCALAR verification FAILED at ce={ce}"))?;

    fs::create_dir_all(RESULTS_DIR).ok();
    let tag = format!("{target_id}_L{}D{}", pruned.size(), exact_depth);
    let json_path = Path::new(RESULTS_DIR).join(format!("{tag}.json"));
    let txt_path = Path::new(RESULTS_DIR).join(format!("{tag}.txt"));
    let mut tagged = pruned.clone();
    tagged.name = Some(tag.clone());
    tagged.source = Some(origin.to_string());
    fs::write(&json_path, tagged.to_json())
        .map_err(|e| format!("write {} failed: {e}", json_path.display()))?;
    fs::write(&txt_path, tagged.to_text())
        .map_err(|e| format!("write {} failed: {e}", txt_path.display()))?;
    println!(
        "*** VERIFIED SAVE: {} (n={} size={} depth={} swar=PASS scalar=PASS origin={}) -> {} ***",
        tag,
        tagged.n,
        tagged.size(),
        exact_depth,
        origin,
        json_path.display()
    );
    Ok(tagged)
}

fn load_best_known_for_target(base: &BaselineEntry, max_depth: Option<usize>) -> Network {
    let mut best = base.network.clone();
    if let Ok(rd) = fs::read_dir(RESULTS_DIR) {
        let prefix = format!("{}_L", base.id);
        for ent in rd.flatten() {
            let p = ent.path();
            if p.extension().and_then(|s| s.to_str()) != Some("json") {
                continue;
            }
            let fname = match p.file_name().and_then(|s| s.to_str()) {
                Some(s) => s,
                None => continue,
            };
            if !fname.starts_with(&prefix) {
                continue;
            }
            if let Ok(cand) = load_network_file(&p)
                && cand.n == base.n
                && max_depth.map_or(true, |md| cand.depth() <= md)
                && verify_exhaustive_swar(&cand).valid
                && (cand.size() < best.size()
                    || (cand.size() == best.size() && cand.depth() < best.depth()))
            {
                best = cand;
            }
        }
    }
    best
}

fn cmd_bench() {
    let catalog = load_catalog();
    let ids = [
        "N14L51D10",
        "N16L60D10",
        "N17L71D12",
        "N18L77D12",
        "N19L85D12",
        "N20L91D12",
    ];
    println!(
        "{:<12} {:>3} {:>4} {:>4} {:>10} {:>11} {:>12} {:>11} {:>10}",
        "ID", "N", "Size", "Dep", "Inputs", "SWAR-1T(ms)", "Mvec/s(1T)", "SWAR-16T", "Scalar(ms)"
    );
    for id in ids {
        let entry = find_baseline(&catalog, id);
        let net = &entry.network;
        let total_inputs = 1u64 << net.n;
        let reps = if net.n <= 14 {
            1000
        } else if net.n <= 16 {
            200
        } else if net.n <= 18 {
            50
        } else {
            20
        };

        // Warmup
        assert!(verify_exhaustive_swar(net).valid);
        let t0 = Instant::now();
        for _ in 0..reps {
            let r = verify_exhaustive_swar(net);
            assert!(r.valid);
        }
        let swar_1t_ms = t0.elapsed().as_secs_f64() * 1000.0 / reps as f64;
        let mvec_s = (total_inputs as f64 / 1e6) / (swar_1t_ms / 1000.0);

        let par_reps = (reps / 4).max(5);
        let t1 = Instant::now();
        for _ in 0..par_reps {
            let r = verify_exhaustive_swar_parallel(net, 16);
            assert!(r.valid);
        }
        let swar_16t_ms = t1.elapsed().as_secs_f64() * 1000.0 / par_reps as f64;

        let pairs = net.as_pairs();
        let t2 = Instant::now();
        assert!(verify_exhaustive_scalar(net.n, &pairs).is_ok());
        let scalar_ms = t2.elapsed().as_secs_f64() * 1000.0;

        println!(
            "{:<12} {:>3} {:>4} {:>4} {:>10} {:>11.4} {:>12.1} {:>11.4} {:>10.2}",
            entry.id,
            net.n,
            net.size(),
            net.depth(),
            total_inputs,
            swar_1t_ms,
            mvec_s,
            swar_16t_ms,
            scalar_ms
        );
    }
}

fn cmd_audit(args: &[String]) {
    let dir = parse_flag_value(args, "--dir").unwrap_or_else(|| RESULTS_DIR.to_string());
    let p = Path::new(&dir);
    if !p.exists() {
        println!("directory {} does not exist (0 files to audit)", dir);
        return;
    }

    let mut files: Vec<PathBuf> = Vec::new();
    if let Ok(rd) = fs::read_dir(p) {
        for ent in rd.flatten() {
            let fp = ent.path();
            if fp.extension().and_then(|s| s.to_str()) == Some("json") {
                files.push(fp);
            }
        }
    }
    files.sort();

    if files.is_empty() {
        println!("no .json networks found in {dir}");
        return;
    }

    let mut passed = 0usize;
    let mut failed = 0usize;
    for fp in &files {
        let net = match load_network_file(fp) {
            Ok(n) => n,
            Err(e) => {
                println!("FAIL {}: load error: {e}", fp.display());
                failed += 1;
                continue;
            }
        };
        let struct_ok = net.validate_structure().is_ok();
        let std_ok = net
            .comparators
            .iter()
            .all(|c| (c.i as usize) < (c.j as usize) && (c.j as usize) < net.n);
        let depth = compute_depth(net.n, &net.comparators);
        let (_, removed) = net.prune_redundant();
        let swar = verify_exhaustive_swar(&net);
        let scalar = verify_exhaustive_scalar(net.n, &net.as_pairs());
        let ok = struct_ok && std_ok && removed == 0 && swar.valid && scalar.is_ok();
        if ok {
            passed += 1;
        } else {
            failed += 1;
        }
        println!(
            "{:<36} n={:2} size={:2} depth={:2} std={} redundant={} swar={} scalar={}",
            fp.file_name().unwrap().to_string_lossy(),
            net.n,
            net.size(),
            depth,
            if std_ok { "OK" } else { "BAD" },
            removed,
            if swar.valid { "PASS" } else { "FAIL" },
            if scalar.is_ok() { "PASS" } else { "FAIL" }
        );
    }
    println!(
        "AUDIT SUMMARY ({dir}): total={} passed={} failed={}",
        files.len(),
        passed,
        failed
    );
    if failed > 0 {
        process::exit(1);
    }
}

fn cmd_probe_lns(args: &[String]) {
    let target_id = parse_flag_value(args, "--target").unwrap_or_else(|| "N17L71D12".to_string());
    let win_timeout_ms = parse_flag_value(args, "--win-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(10_000);
    let portfolio_threads = parse_flag_value(args, "--portfolio-threads")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(16);
    let catalog = load_catalog();
    let entry = find_baseline(&catalog, &target_id);
    let net = &entry.network;

    let mut geoms: Vec<WindowGeometry> = Vec::new();
    // Sample comparator slices of len 6, 8, 10 across early/mid/late
    let total = net.size();
    for len in [6usize, 8, 10] {
        for frac in [25usize, 50, 70] {
            let start = (total * frac / 100).min(total.saturating_sub(len));
            geoms.push(WindowGeometry::ComparatorSlice { start, len });
        }
    }
    // Sample 2-, 3-, and 4-layer slices (Size reduction)
    let depth = net.depth();
    for nl in [2usize, 3, 4] {
        for frac in [25usize, 45, 65] {
            if depth >= nl {
                let sl = (depth * frac / 100).min(depth - nl);
                geoms.push(WindowGeometry::LayerSlice {
                    start_layer: sl,
                    num_layers: nl,
                });
            }
        }
    }
    // Sample wider wire-subset windows (band 10..12 across 4..5 layers)
    for (bw, span) in [(10usize, 4usize), (12, 4), (10, 6)] {
        if net.n >= bw && depth >= span {
            let sl = (depth / 3).min(depth - span);
            geoms.push(WindowGeometry::WireSubset {
                start_layer: sl,
                end_layer: sl + span,
                wires: (2..(2 + bw).min(net.n)).map(|i| i as u8).collect(),
            });
        }
    }
    geoms.dedup();

    println!(
        "{:<6} {:<16} {:>3} {:>3} {:>6} {:>6} {:<8} {:>3} {:>5} {:>7} {:>9} {:>4} {:>9}",
        "KIND", "DESC", "k", "act", "O(P)", "failPS", "STATUS", "rnd", "tests", "vars", "clauses", "esc", "ms"
    );
    for (idx, geom) in geoms.iter().enumerate() {
        let cfg = LnsConfig {
            mode: LnsMode::ReduceSize { target_drop: 1 },
            encoding: WindowEncoding::Layer,
            initial_seeds: 32,
            batch_size: 16,
            max_cegar_rounds: 30,
            round_timeout_ms: (win_timeout_ms / 4).max(1_000),
            portfolio_threads,
            portfolio_pin: PinMode::Off,
            portfolio_timeout_ms: win_timeout_ms,
            window_timeout_ms: win_timeout_ms,
            use_sym_break: true,
            seed: 0x1000 + idx as u64 * 97,
            ..Default::default()
        };
        let res = optimize_window(net, geom, &cfg);
        let (gk, gd) = geom_kind_and_desc(geom);
        let t = &res.telemetry;
        println!(
            "{:<6} {:<16} {:>3} {:>3} {:>6} {:>6} {:<8} {:>3} {:>5} {:>7} {:>9} {:>4} {:>9.1}",
            gk,
            gd,
            res.window_k,
            res.active_wires,
            res.op_size,
            res.failing_ps_count,
            lns_status_str(res.status),
            t.cegar_rounds,
            res.final_test_count,
            t.vars,
            t.clauses,
            if t.escalated_to_portfolio { "Y" } else { "N" },
            t.total_solve_ms,
        );
    }
}

fn target_depth_constraint(id: &str) -> Option<usize> {
    if id.ends_with("D11") {
        Some(11)
    } else if id.ends_with("D10") && id.starts_with("N17") {
        Some(10)
    } else if id.ends_with("D9") {
        Some(9)
    } else {
        None
    }
}

fn build_lns_windows(
    net: &Network,
    round: usize,
    max_comp_len: usize,
    use_wire: bool,
    include_early: bool,
    allow_depth_grow: bool,
) -> Vec<(WindowGeometry, usize)> {
    let mut wins: Vec<(WindowGeometry, usize)> = Vec::new();
    let min_layer = if include_early { 0 } else { 3 };
    let depth = net.depth();

    match round % 5 {
        0 => {
            // 3-layer parallel slices (massive sweet spot: k~14..22, fast Layer encoding!)
            for g in generate_layer_windows(net, 3) {
                if let WindowGeometry::LayerSlice { start_layer, .. } = g
                    && start_layer >= min_layer
                {
                    wins.push((g, 0));
                }
            }
            wins.reverse(); // mid-to-late first (smaller O(P), faster!)
        }
        1 => {
            // 4-layer parallel slices (late/mid windows) + 5-layer tail windows!
            for g in generate_layer_windows(net, 5) {
                if let WindowGeometry::LayerSlice { start_layer, .. } = g
                    && start_layer >= (depth / 2).max(min_layer + 2)
                {
                    wins.push((g, 0));
                }
            }
            for g in generate_layer_windows(net, 4) {
                if let WindowGeometry::LayerSlice { start_layer, .. } = g
                    && start_layer >= min_layer + 1
                {
                    wins.push((g, 0));
                }
            }
            wins.reverse();
        }
        2 => {
            // Trade +1 local layer for -1 comparator! (Hits (S-1, D+1) on min-size targets,
            // and still respects max_depth_limit on depth-constrained targets!)
            for g in generate_layer_windows(net, 2) {
                if let WindowGeometry::LayerSlice { start_layer, .. } = g
                    && start_layer >= min_layer
                {
                    wins.push((g, 1));
                }
            }
            if allow_depth_grow {
                for g in generate_layer_windows(net, 3) {
                    if let WindowGeometry::LayerSlice { start_layer, .. } = g
                        && start_layer >= (depth / 2).max(min_layer + 1)
                    {
                        wins.push((g, 1));
                    }
                }
            }
            wins.reverse();
        }
        3 => {
            if use_wire {
                for g in generate_wire_subset_windows(net, 10, 5) {
                    if let WindowGeometry::WireSubset { start_layer, .. } = g
                        && start_layer >= min_layer
                    {
                        wins.push((g, 0));
                    }
                }
                for g in generate_wire_subset_windows(net, 12, 4) {
                    if let WindowGeometry::WireSubset { start_layer, .. } = g
                        && start_layer >= min_layer + 1
                    {
                        wins.push((g, 0));
                    }
                }
            } else {
                let len = 12.min(max_comp_len);
                let min_comp = if include_early { 0 } else { net.size() / 3 };
                for g in generate_comparator_windows(net, len, 4) {
                    if let WindowGeometry::ComparatorSlice { start, .. } = g
                        && start >= min_comp
                    {
                        wins.push((g, 0));
                    }
                }
            }
        }
        _ => {
            // Sliding comparator slices (k=12..14) in mid/late network using fast Layer encoding!
            let len = 14.min(max_comp_len.max(14));
            let min_comp = if include_early { 0 } else { (net.size() * 2) / 5 };
            for g in generate_comparator_windows(net, len, 4) {
                if let WindowGeometry::ComparatorSlice { start, .. } = g
                    && start >= min_comp
                {
                    wins.push((g, 0));
                }
            }
            wins.reverse();
        }
    }
    if !wins.is_empty() && round % 5 >= 3 {
        let rot = (round * 3) % wins.len();
        wins.rotate_left(rot);
    }
    wins
}

fn run_target_campaign(
    entry: &BaselineEntry,
    rounds: usize,
    walk_secs: f64,
    win_timeout_ms: u64,
    portfolio_timeout_ms: u64,
    portfolio_threads: usize,
    max_comp_len: usize,
    max_windows_per_round: usize,
    allow_neutral_jumps: bool,
    use_wire: bool,
    include_early: bool,
    csv_path: &Path,
) -> (Network, bool, usize, usize, usize, usize) {
    let max_depth = target_depth_constraint(&entry.id);
    let mut best = load_best_known_for_target(entry, max_depth);
    let initial_size = best.size();
    let initial_depth = best.depth();
    let mut improved_any = false;

    let mut total_attempted = 0usize;
    let mut total_sat = 0usize;
    let mut total_unsat = 0usize;
    let mut total_timeout = 0usize;

    println!(
        "\n=== CAMPAIGN {}: n={} start=({} CEs, d{}) max_depth={:?} rounds={} walk={:.1}s win_to={}ms ===",
        entry.id,
        best.n,
        best.size(),
        best.depth(),
        max_depth,
        rounds,
        walk_secs,
        win_timeout_ms
    );

    let mut pool: Vec<Network> = vec![best.clone()];

    for round in 0..rounds {
        // Step 1: Diversify via SorterHunter valid-network walk (with slack=1 for uphill escape!)
        if walk_secs > 0.0 {
            let ecfg = EvolverConfig {
                n: best.n,
                target_size: best.size(),
                max_depth,
                threads: 16,
                time_limit_secs: walk_secs,
                seed: 0x2026_1226u64
                    .wrapping_add(entry.n as u64 * 1009)
                    .wrapping_add(round as u64 * 7919),
                cache_blocks: 16,
                diversity_pool_max: 24,
                prune_valid: true,
                stop_on_first_valid: false,
                ..Default::default()
            };
            let slack = if round % 2 == 0 { 1 } else { 2 };
            let wres = sorter_hunter_walk(&pool, &ecfg, slack);
            let st = &wres.stats;
            println!(
                "[{} r{}] walk: steps={} ({:.0}/s) pool={} best=({}, d{}) elapsed={:.2}s",
                entry.id,
                round,
                st.total_steps,
                st.total_steps as f64 / st.elapsed_secs.max(1e-6),
                wres.pool.len(),
                st.best_size,
                st.best_depth,
                st.elapsed_secs
            );
            if let Some(ref wbest) = wres.best
                && (wbest.size() < best.size()
                    || (wbest.size() == best.size() && wbest.depth() < best.depth()))
                && max_depth.map_or(true, |md| wbest.depth() <= md)
            {
                match strict_verify_and_save(&entry.id, wbest, "sorter_hunter_walk", max_depth) {
                    Ok(saved) => {
                        best = saved;
                        improved_any = true;
                        pool.insert(0, best.clone());
                    }
                    Err(e) => eprintln!("[ERROR] walk candidate failed audit: {e}"),
                }
            }
            if !wres.pool.is_empty() {
                // Keep best + diverse networks at best.size() (up to 16)
                pool.clear();
                pool.push(best.clone());
                let best_fp = best.dual_canonical_fingerprint();
                for cand in wres.pool {
                    if cand.size() <= best.size()
                        && max_depth.map_or(true, |md| cand.depth() <= md)
                        && cand.dual_canonical_fingerprint() != best_fp
                        && pool.len() < 16
                    {
                        pool.push(cand);
                    }
                }
            }
        }

        // Step 2: Pick active network from diverse pool (round 0 uses best, later rotate!)
        let mut active = if round == 0 || pool.len() == 1 {
            best.clone()
        } else {
            pool[round % pool.len()].clone()
        };

        // Optional chained neutral-jump diversification via fast 3-layer LayerSlice SAT-LNS
        if allow_neutral_jumps && round > 0 {
            let depth = active.depth();
            let nl = 3.min(depth);
            let min_nj = 4.min(depth.saturating_sub(nl));
            let nj_span = (depth.saturating_sub(nl) + 1).saturating_sub(min_nj).max(1);
            for jstep in 0..2 {
                let sl = min_nj + ((round * 2 + jstep * 3) % nj_span);
                if sl + nl > depth {
                    continue;
                }
                let ngeom = WindowGeometry::LayerSlice {
                    start_layer: sl,
                    num_layers: nl,
                };
                let ncfg = LnsConfig {
                    mode: LnsMode::NeutralJump,
                    encoding: WindowEncoding::Layer,
                    max_depth_limit: max_depth,
                    initial_seeds: 32,
                    batch_size: 16,
                    max_cegar_rounds: 24,
                    round_timeout_ms: 2_000,
                    portfolio_threads,
                    portfolio_pin: PinMode::Off,
                    portfolio_timeout_ms: win_timeout_ms.min(6_000),
                    window_timeout_ms: win_timeout_ms.min(6_000),
                    use_sym_break: true,
                    seed: 0xBEEF_0000 + round as u64 * 131 + jstep as u64 * 41 + entry.n as u64 * 17,
                    ..Default::default()
                };
                let nres = optimize_window(&active, &ngeom, &ncfg);
                log_lns_row(csv_path, &entry.id, round, "neutral", &ngeom, &nres);
                if nres.status == LnsStatus::Neutral
                    && let Some(new_net) = nres.network
                {
                    active = new_net;
                    println!(
                        "[{} r{}] neutral jump OK on L{}..{} (k={}, {:.1}ms)",
                        entry.id,
                        round,
                        sl,
                        sl + nl,
                        nres.window_k,
                        nres.telemetry.total_solve_ms
                    );
                }
            }
        }

        // Optional direct ReduceDepth sweep (4->3 layers mid/late, plus 3->2 on round 0) to hit D-1 records!
        if max_depth.is_none() && round % 3 == 0 && active.depth() >= 5 {
            let depth = active.depth();
            let configs: Vec<(usize, usize)> = if round == 0 {
                vec![(4, 3), (3, 2)]
            } else {
                vec![(4, 3)]
            };
            'rd_outer: for (orig_nl, max_nl) in configs {
                let start_lo = if orig_nl == 4 { 4 } else { 1 };
                if depth <= start_lo + orig_nl {
                    continue;
                }
                for sl in (start_lo..(depth - orig_nl + 1)).rev() {
                    let dgeom = WindowGeometry::LayerSlice {
                        start_layer: sl,
                        num_layers: orig_nl,
                    };
                    let dcfg = LnsConfig {
                        mode: LnsMode::ReduceDepth { max_layers: max_nl },
                        encoding: WindowEncoding::Layer,
                        max_depth_limit: Some(depth - 1),
                        allow_extra_wires: 0,
                        initial_seeds: 32,
                        batch_size: 16,
                        max_cegar_rounds: 24,
                        round_timeout_ms: 2_000,
                        portfolio_threads,
                        portfolio_pin: PinMode::Off,
                        portfolio_timeout_ms: win_timeout_ms.min(6_000),
                        window_timeout_ms: win_timeout_ms.min(6_000),
                        use_sym_break: true,
                        seed: 0xDEAD_0000 + round as u64 * 53 + sl as u64 * 11 + orig_nl as u64,
                        ..Default::default()
                    };
                    let dres = optimize_window(&active, &dgeom, &dcfg);
                    log_lns_row(csv_path, &entry.id, round, "rdepth", &dgeom, &dres);
                    if dres.status == LnsStatus::Improved
                        && let Some(ref cand) = dres.network
                        && cand.size() <= active.size()
                        && cand.depth() < active.depth()
                    {
                        match strict_verify_and_save(
                            &entry.id,
                            cand,
                            &format!("lns_rdepth_r{round}_L{}..{}", sl, sl + orig_nl),
                            Some(depth - 1),
                        ) {
                            Ok(saved) => {
                                active = saved.clone();
                                if saved.size() < best.size()
                                    || (saved.size() == best.size() && saved.depth() < best.depth())
                                {
                                    best = saved.clone();
                                    improved_any = true;
                                }
                                pool.insert(0, saved);
                                break 'rd_outer;
                            }
                            Err(e) => eprintln!("[ERROR] rdepth candidate failed audit: {e}"),
                        }
                    }
                }
            }
        }

        // Step 3: Window SAT-LNS ReduceSize sweep!
        let mut windows = build_lns_windows(
            &active,
            round,
            max_comp_len,
            use_wire,
            include_early,
            max_depth.is_none(),
        );
        if max_windows_per_round > 0 && windows.len() > max_windows_per_round {
            windows.truncate(max_windows_per_round);
        }

        let mut r_sat = 0usize;
        let mut r_unsat = 0usize;
        let mut r_to = 0usize;
        let mut r_skip = 0usize;
        let mut r_rounds_sum = 0usize;
        let mut r_counted = 0usize;

        for (widx, (geom, extra_layers)) in windows.iter().enumerate() {
            let lcfg = LnsConfig {
                mode: LnsMode::ReduceSize { target_drop: 1 },
                encoding: WindowEncoding::Layer,
                max_depth_limit: max_depth,
                allow_extra_wires: 0,
                initial_seeds: 40,
                batch_size: 20,
                max_cegar_rounds: 32,
                round_timeout_ms: (win_timeout_ms / 4).max(1_500),
                portfolio_threads,
                portfolio_pin: PinMode::Off,
                portfolio_timeout_ms,
                window_timeout_ms: win_timeout_ms,
                use_sym_break: true,
                seed: 0x5A70_0000u64
                    .wrapping_add(entry.n as u64 * 997)
                    .wrapping_add(round as u64 * 313)
                    .wrapping_add(widx as u64 * 17),
                ..Default::default()
            };
            let res = if *extra_layers > 0 {
                optimize_window_with_extra_layers(&active, geom, &lcfg, *extra_layers)
            } else {
                optimize_window(&active, geom, &lcfg)
            };
            let phase = if *extra_layers > 0 { "red+1L" } else { "reduce" };
            log_lns_row(csv_path, &entry.id, round, phase, geom, &res);

            if res.status != LnsStatus::Skipped {
                total_attempted += 1;
                r_rounds_sum += res.telemetry.cegar_rounds;
                r_counted += 1;
            }
            match res.status {
                LnsStatus::Improved => {
                    r_sat += 1;
                    total_sat += 1;
                    if let Some(ref cand) = res.network {
                        match strict_verify_and_save(
                            &entry.id,
                            cand,
                            &format!("lns_r{round}_{}", geom_kind_and_desc(geom).1),
                            max_depth,
                        ) {
                            Ok(saved) => {
                                active = saved.clone();
                                if saved.size() < best.size()
                                    || (saved.size() == best.size()
                                        && saved.depth() < best.depth())
                                {
                                    best = saved.clone();
                                    improved_any = true;
                                }
                                pool.insert(0, saved);
                                // Restart sweep on new improved network next round!
                                break;
                            }
                            Err(e) => eprintln!("[ERROR] LNS candidate failed audit: {e}"),
                        }
                    }
                }
                LnsStatus::Unsat => {
                    r_unsat += 1;
                    total_unsat += 1;
                }
                LnsStatus::Timeout => {
                    r_to += 1;
                    total_timeout += 1;
                }
                LnsStatus::Skipped => {
                    r_skip += 1;
                }
                LnsStatus::Neutral => {}
            }
        }
        let avg_cegar = if r_counted > 0 {
            r_rounds_sum as f64 / r_counted as f64
        } else {
            0.0
        };
        println!(
            "[{} r{}] LNS: win={} SAT={} UNSAT={} TO={} SKIP={} avg_cegar={:.1} best=({}, d{})",
            entry.id,
            round,
            windows.len(),
            r_sat,
            r_unsat,
            r_to,
            r_skip,
            avg_cegar,
            best.size(),
            best.depth()
        );
    }

    println!(
        "=== DONE {}: ({}, d{}) -> ({}, d{}) improved={} attempted={} SAT={} UNSAT={} TO={} ===",
        entry.id,
        initial_size,
        initial_depth,
        best.size(),
        best.depth(),
        improved_any,
        total_attempted,
        total_sat,
        total_unsat,
        total_timeout
    );
    (
        best,
        improved_any,
        total_attempted,
        total_sat,
        total_unsat,
        total_timeout,
    )
}

fn cmd_stage2(args: &[String]) {
    let default_targets =
        "N17L71D12,N17L72D11,N18L77D12,N18L78D11,N19L85D12,N19L86D11,N20L91D12,N20L93D11";
    let targets_str =
        parse_flag_value(args, "--targets").unwrap_or_else(|| default_targets.to_string());
    let rounds = parse_flag_value(args, "--rounds")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(6);
    let walk_secs = parse_flag_value(args, "--walk-secs")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(6.0);
    let win_timeout_ms = parse_flag_value(args, "--win-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(15_000);
    let portfolio_timeout_ms = parse_flag_value(args, "--portfolio-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(win_timeout_ms);
    let portfolio_threads = parse_flag_value(args, "--portfolio-threads")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(16);
    let max_comp_len = parse_flag_value(args, "--max-len")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(10);
    let max_windows = parse_flag_value(args, "--max-windows")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(14);
    let allow_neutral = !has_flag(args, "--no-neutral");
    let use_wire = !has_flag(args, "--no-wire");
    let include_early = has_flag(args, "--include-early");
    let csv_path = parse_flag_value(args, "--csv")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("results/telemetry_stage2.csv"));

    let catalog = load_catalog();
    let t_all = Instant::now();
    let mut summary = Vec::new();

    for raw in targets_str.split(',') {
        let id = raw.trim();
        if id.is_empty() {
            continue;
        }
        let entry = find_baseline(&catalog, id);
        let (best, imp, att, sat, unsat, to) = run_target_campaign(
            entry,
            rounds,
            walk_secs,
            win_timeout_ms,
            portfolio_timeout_ms,
            portfolio_threads,
            max_comp_len,
            max_windows,
            allow_neutral,
            use_wire,
            include_early,
            &csv_path,
        );
        summary.push((id.to_string(), entry.claimed_size, entry.claimed_depth, best.size(), best.depth(), imp, att, sat, unsat, to));
    }

    println!("\n================ STAGE 2 SUMMARY ({:.1}s) ================", t_all.elapsed().as_secs_f64());
    for (id, cs, cd, bs, bd, imp, att, sat, unsat, to) in summary {
        println!(
            "{:<12} base=({:2},d{:2}) best=({:2},d{:2}) improved={} att={:3} SAT={} UNSAT={:3} TO={:3}",
            id, cs, cd, bs, bd, imp, att, sat, unsat, to
        );
    }
}

fn cmd_stage3(args: &[String]) {
    let default_targets = "N14L51D10,N14L52D9,N15L56D10,N13L46D9,N16L61D9";
    let targets_str =
        parse_flag_value(args, "--targets").unwrap_or_else(|| default_targets.to_string());
    let rounds = parse_flag_value(args, "--rounds")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(6);
    let walk_secs = parse_flag_value(args, "--walk-secs")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(8.0);
    let win_timeout_ms = parse_flag_value(args, "--win-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(20_000);
    let cegar_timeout_ms = parse_flag_value(args, "--cegar-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(45_000);
    let certify_dir = parse_flag_value(args, "--certify-dir").map(PathBuf::from);
    let run_cegar_probes = !has_flag(args, "--no-cegar");
    let run_n18_d10 = has_flag(args, "--probe-n18-d10");
    let csv_path = parse_flag_value(args, "--csv")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("results/telemetry_stage3.csv"));

    let catalog = load_catalog();
    let t_all = Instant::now();

    for raw in targets_str.split(',') {
        let id = raw.trim();
        if id.is_empty() {
            continue;
        }
        let entry = find_baseline(&catalog, id);
        let _ = run_target_campaign(
            entry,
            rounds,
            walk_secs,
            win_timeout_ms,
            win_timeout_ms,
            16,
            12,
            16,
            true,
            true,
            false,
            &csv_path,
        );
    }

    if run_cegar_probes {
        println!("\n=== STAGE 3 PREFIX-GUIDED CEGAR PROBES (timeout={}ms) ===", cegar_timeout_ms);
        let probes: Vec<(&str, usize, usize, Option<usize>, PrefixKind, bool)> = vec![
            ("N13_d9_L45_green2", 13, 9, Some(45), PrefixKind::GreenTwoLayer, false),
            ("N14_d10_L50_green2_dual", 14, 10, Some(50), PrefixKind::GreenTwoLayer, true),
            ("N14_d9_L51_green2_dual", 14, 9, Some(51), PrefixKind::GreenTwoLayer, true),
            ("N16_d9_L60_green2_dual", 16, 9, Some(60), PrefixKind::GreenTwoLayer, true),
        ];
        for (tag, n, depth, max_size, prefix, dual_sym) in probes {
            let mut cfg = CegarConfig::new(n, depth);
            cfg.max_size = max_size;
            cfg.prefix = prefix;
            cfg.dual_symmetric = dual_sym;
            cfg.endgame_adjacent_only = true;
            cfg.initial_seeds = 48;
            cfg.batch_size = 24;
            cfg.round_timeout_ms = (cegar_timeout_ms / 4).max(3_000);
            cfg.portfolio_threads = 16;
            cfg.portfolio_timeout_ms = cegar_timeout_ms;
            cfg.total_timeout_ms = cegar_timeout_ms;
            cfg.certify_unsat_dir = certify_dir.clone();
            cfg.certify_tag = tag.to_string();

            let res = synthesize_cegar(&cfg);
            let t = &res.telemetry;
            println!(
                "[cegar {tag}] status={:?} lrat={} rounds={} tests={} vars={} clauses={} esc={} ms={:.1}",
                res.status,
                res.lrat_verified,
                t.cegar_rounds,
                res.final_test_count,
                t.vars,
                t.clauses,
                t.escalated_to_portfolio,
                t.total_solve_ms
            );
            if res.status == CegarStatus::Sat
                && let Some(ref net) = res.network
            {
                let _ = strict_verify_and_save(tag, net, "cegar_sat", Some(depth));
            }
            if res.status == CegarStatus::Unsat {
                println!(
                    "[cegar {tag}] UNSAT on restricted prefix! lrat_verified={} cnf={:?} lrat={:?}",
                    res.lrat_verified, res.cnf_path, res.lrat_path
                );
            }
        }
    }

    if run_n18_d10 {
        println!("\n=== TIER C EXPLORATORY PROBES: N=18 depth 10 (scout #30 recipes) ===");
        // Recipe (a): project dual middle pair (9=0, 10=1) from N20L93D11's first 3 layers
        let n20_d11 = find_baseline(&catalog, "N20L93D11");
        let l3_n20: Vec<Comparator> = n20_d11
            .network
            .layers()
            .into_iter()
            .take(3)
            .flatten()
            .collect();
        let proj_prefix = Network::new(20, l3_n20)
            .project_wire(10, true)
            .project_wire(9, false);
        // Recipe (b): Green-16 3-layer prefix on {0..7,10..17} + (8,9) cross-links
        let green18_l3: Vec<Comparator> = vec![
            // Layer 0: maximal 9 pairs
            (0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),
            // Layer 1: 4-blocks on outer 8+8 + keep (8,9) independent
            (0,2),(1,3),(4,6),(5,7),(10,12),(11,13),(14,16),(15,17),
            // Layer 2: 8-blocks + center bridge (7,8),(9,10)
            (0,4),(1,5),(2,6),(3,7),(10,14),(11,15),(12,16),(13,17),(8,9),
        ]
        .into_iter()
        .map(|(a, b)| Comparator::new(a, b))
        .collect();

        let tier_c_probes: Vec<(&str, PrefixKind, bool)> = vec![
            ("N18_d10_projN20L3_dual", PrefixKind::Custom(proj_prefix.comparators), true),
            ("N18_d10_green18L3_dual", PrefixKind::Custom(green18_l3), true),
            ("N18_d10_green2_dual", PrefixKind::GreenTwoLayer, true),
        ];
        for (tag, prefix, dual_sym) in tier_c_probes {
            let mut cfg = CegarConfig::new(18, 10);
            cfg.max_size = None;
            cfg.prefix = prefix;
            cfg.dual_symmetric = dual_sym;
            cfg.endgame_adjacent_only = true;
            cfg.initial_seeds = 48;
            cfg.batch_size = 24;
            cfg.round_timeout_ms = (cegar_timeout_ms / 4).max(5_000);
            cfg.portfolio_threads = 16;
            cfg.portfolio_timeout_ms = cegar_timeout_ms;
            cfg.total_timeout_ms = cegar_timeout_ms;
            cfg.certify_tag = tag.to_string();
            let res = synthesize_cegar(&cfg);
            let t = &res.telemetry;
            println!(
                "[cegar {tag}] status={:?} lrat={} rounds={} tests={} vars={} clauses={} esc={} ms={:.1}",
                res.status,
                res.lrat_verified,
                t.cegar_rounds,
                res.final_test_count,
                t.vars,
                t.clauses,
                t.escalated_to_portfolio,
                t.total_solve_ms
            );
            if res.status == CegarStatus::Sat
                && let Some(ref net) = res.network
            {
                let _ = strict_verify_and_save(tag, net, "cegar_sat", Some(10));
            }
        }
    }

    println!("\nSTAGE 3 COMPLETE ({:.1}s)", t_all.elapsed().as_secs_f64());
}

fn collect_projections(
    catalog: &[BaselineEntry],
    target_n: usize,
    max_depth: Option<usize>,
) -> Vec<Network> {
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();

    // Single-wire projections from N+1 baselines
    for src in catalog.iter().filter(|e| e.n == target_n + 1) {
        for w in 0..src.n {
            for &fixed_one in &[false, true] {
                let p = src.network.project_wire(w, fixed_one);
                let (pruned, _) = p.prune_redundant();
                if max_depth.map_or(true, |md| pruned.depth() <= md)
                    && verify_exhaustive_swar(&pruned).valid
                    && seen.insert(pruned.dual_canonical_fingerprint())
                {
                    out.push(pruned);
                }
            }
        }
    }
    // Dual-pair projections from N+2 self-dual baselines (preserves self-duality!)
    for src in catalog.iter().filter(|e| e.n == target_n + 2 && e.network.is_self_dual()) {
        for w in 0..(src.n / 2) {
            let hi = src.n - 1 - w;
            // Remove hi first so low index w stays unchanged
            let p = src.network.project_wire(hi, true).project_wire(w, false);
            let (pruned, _) = p.prune_redundant();
            if max_depth.map_or(true, |md| pruned.depth() <= md)
                && verify_exhaustive_swar(&pruned).valid
                && seen.insert(pruned.dual_canonical_fingerprint())
            {
                out.push(pruned);
            }
        }
    }
    out.sort_by_key(|net| (net.size(), net.depth()));
    out
}

fn cmd_smoke_w3() {
    let catalog = load_catalog();
    println!("=== 1. SELF-DUAL & !u SINZ SMOKE CHECK (Wave 2 timeout windows) ===");
    let n20_d11 = find_baseline(&catalog, "N20L93D11");
    let tests: Vec<(&str, &Network, WindowGeometry, usize, bool)> = vec![
        (
            "N20L93D11 L6..8+1L (asym)",
            &n20_d11.network,
            WindowGeometry::LayerSlice { start_layer: 6, num_layers: 2 },
            1,
            false,
        ),
        (
            "N20L93D11 L6..8+1L (SELF-DUAL)",
            &n20_d11.network,
            WindowGeometry::LayerSlice { start_layer: 6, num_layers: 2 },
            1,
            true,
        ),
        (
            "N20L93D11 L4..7 (SELF-DUAL)",
            &n20_d11.network,
            WindowGeometry::LayerSlice { start_layer: 4, num_layers: 3 },
            0,
            true,
        ),
        (
            "N20L93D11 L5..9 (SELF-DUAL)",
            &n20_d11.network,
            WindowGeometry::LayerSlice { start_layer: 5, num_layers: 4 },
            0,
            true,
        ),
        (
            "N20L93D11 L3..7 (SELF-DUAL)",
            &n20_d11.network,
            WindowGeometry::LayerSlice { start_layer: 3, num_layers: 4 },
            0,
            true,
        ),
        (
            "N16L61D9 L2..6 (SELF-DUAL)",
            &find_baseline(&catalog, "N16L61D9").network,
            WindowGeometry::LayerSlice { start_layer: 2, num_layers: 4 },
            0,
            true,
        ),
    ];
    for (label, net, geom, extra, sd) in tests {
        let cfg = LnsConfig {
            mode: LnsMode::ReduceSize { target_drop: 1 },
            encoding: WindowEncoding::Layer,
            initial_seeds: 40,
            batch_size: 20,
            max_cegar_rounds: 32,
            round_timeout_ms: 3_000,
            portfolio_threads: 16,
            portfolio_pin: PinMode::Off,
            portfolio_timeout_ms: 15_000,
            window_timeout_ms: 15_000,
            use_sym_break: true,
            seed: 0x3333_1234,
            ..Default::default()
        };
        let res = optimize_window_with_options(net, &geom, &cfg, extra, sd);
        let t = &res.telemetry;
        println!(
            "{:<32} k={:2} {:<8} rnd={:2} tests={:3} vars={:6} cls={:7} esc={} ms={:8.1}",
            label,
            res.window_k,
            lns_status_str(res.status),
            t.cegar_rounds,
            res.final_test_count,
            t.vars,
            t.clauses,
            if t.escalated_to_portfolio { "Y" } else { "N" },
            t.total_solve_ms
        );
    }

    println!("\n=== 2. KNUTH/VAN-VOORHIS PROJECTION SCAN (N=20 -> 13) ===");
    for n in [19usize, 18, 17, 16, 15, 14, 13] {
        let projs = collect_projections(&catalog, n, None);
        let base_min = catalog
            .iter()
            .filter(|e| e.n == n)
            .map(|e| (e.claimed_size, e.claimed_depth))
            .min()
            .unwrap_or((999, 999));
        let top5: Vec<String> = projs
            .iter()
            .take(5)
            .map(|p| format!("({},{}{})", p.size(), p.depth(), if p.is_self_dual() { "SD" } else { "" }))
            .collect();
        println!(
            "N={n:2} record={:?} distinct_projs={:3} top5=[{}]",
            base_min,
            projs.len(),
            top5.join(", ")
        );
        if let Some(best) = projs.first()
            && best.size() < base_min.0
        {
            println!("  !!! PROJECTION RECORD ON N={n}: {} < {} !!!", best.size(), base_min.0);
            let _ = strict_verify_and_save(&format!("N{n}_proj"), best, "project_wire", None);
        }
    }
}

fn cmd_wave3(args: &[String]) {
    let default_targets =
        "N20L93D11,N20L91D12,N19L86D11,N19L85D12,N18L78D11,N18L77D12,N17L72D11,N17L71D12";
    let targets_str =
        parse_flag_value(args, "--targets").unwrap_or_else(|| default_targets.to_string());
    let win_timeout_ms = parse_flag_value(args, "--win-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(15_000);
    let walk_secs = parse_flag_value(args, "--walk-secs")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(8.0);
    let rr_secs = parse_flag_value(args, "--rr-secs")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(8.0);
    let rr_seeds_max = parse_flag_value(args, "--rr-seeds")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(6);
    let allow_asym_fallback = !has_flag(args, "--sd-only");
    let spool_override = parse_flag_value(args, "--visualis-spool").map(PathBuf::from);
    let session_dir = parse_flag_value(args, "--session-dir").map(PathBuf::from);
    let exp_id = parse_flag_value(args, "--experiment-id")
        .unwrap_or_else(|| make_experiment_id("sortnet-wave3"));
    let cadence_secs = parse_flag_value(args, "--cadence-secs")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(DEFAULT_PUBLISH_CADENCE_SECS);
    let csv_path = parse_flag_value(args, "--csv")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("results/telemetry_wave3.csv"));

    let a2 = A2Runtime::from_env(session_dir, spool_override.clone());
    let session_meta = a2.session.as_ref().map(|sid| SessionMeta {
        id: sid.clone(),
        title: "sortnet Wave 3 Research Campaign".to_string(),
        group_id: "sortnet-wave3".to_string(),
        group_title: "Sorting Network Research (Tier A)".to_string(),
        planned_trials: None,
    });
    let mut publisher = VisualisPublisher::new(
        VisualisConfig {
            spool_root: spool_override,
            experiment_id: exp_id.clone(),
            title: format!("sortnet Wave 3 ({targets_str})"),
            description: "Pure-Rust self-dual SAT-LNS + Knuth projections + ruin-and-recreate campaign powered by nodus".to_string(),
            session: session_meta.clone(),
            cadence_secs,
        },
        Some(&a2),
    )
    .unwrap_or_else(|e| {
        eprintln!("[telemetry] disabled due to config error: {e}");
        VisualisPublisher::disabled(&exp_id)
    });
    if publisher.is_enabled() {
        let title = format!("sortnet Wave 3 ({targets_str})");
        let desc = "Pure-Rust self-dual SAT-LNS + Knuth projections + ruin-and-recreate campaign powered by nodus";
        if let Err(e) = publisher.init(&title, desc, session_meta.as_ref(), Some(&a2)) {
            eprintln!("[telemetry] init failed (continuing without Visualis): {e}");
        } else {
            println!("[telemetry] Visualis live: exp_id={exp_id}");
        }
    }

    let catalog = load_catalog();
    let t_all = Instant::now();
    let mut summary = Vec::new();
    let mut scoreboard: Vec<ScoreboardRow> = targets_str
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|id| {
            let e = find_baseline(&catalog, id);
            ScoreboardRow {
                target: id.to_string(),
                published_size: e.claimed_size as i64,
                published_depth: e.claimed_depth as i64,
                best_size: e.claimed_size as i64,
                best_depth: e.claimed_depth as i64,
                delta_size: 0,
                delta_depth: 0,
                verify_status: "BASELINE_OK".to_string(),
                windows_attempted: 0,
                unsat_count: 0,
                sat_improved: 0,
                neutral_jumps: 0,
                timeouts: 0,
                evolver_moves: 0,
            }
        })
        .collect();
    let mut pending_sat: Vec<SatWindowSample> = Vec::new();
    let mut pending_ev: Vec<EvolverSample> = Vec::new();
    let mut pending_events: Vec<EventRow> = Vec::new();
    let mut total_att = 0i64;
    let mut total_unsat = 0i64;
    let mut total_sat = 0i64;
    let mut total_neutral = 0i64;
    let mut total_to = 0i64;
    let mut stopped_early = false;

    let flush_telemetry = |pub_: &mut VisualisPublisher,
                           status: MeasurementStatus,
                           sb: &[ScoreboardRow],
                           ps: &mut Vec<SatWindowSample>,
                           pe: &mut Vec<EvolverSample>,
                           pev: &mut Vec<EventRow>,
                           ta: i64,
                           tu: i64,
                           ts: i64,
                           tn: i64,
                           tt: i64,
                           best_cur: Option<(i64, i64, i64)>,
                           cfg_rows: Option<Vec<ConfigRow>>,
                           force: bool| {
        if !pub_.is_enabled() {
            ps.clear();
            pe.clear();
            pev.clear();
            return;
        }
        if !force && !pub_.should_publish() {
            return;
        }
        let payload = MeasurementPayload {
            status: Some(status),
            scoreboard: Some(sb.to_vec()),
            progress: vec![ProgressPoint {
                time: now_utc_rfc3339(),
                elapsed_s: pub_.elapsed_s(),
                best_size: best_cur.map(|x| x.0),
                best_depth: best_cur.map(|x| x.1),
                delta_size: best_cur.map(|x| x.2),
                windows_attempted: ta,
                unsat_count: tu,
                sat_improved: ts,
                neutral_jumps: tn,
                timeouts: tt,
            }],
            sat_windows: std::mem::take(ps),
            evolver: std::mem::take(pe),
            config: cfg_rows,
            events: std::mem::take(pev),
            ..Default::default()
        };
        if let Err(e) = pub_.publish_if_due(&payload, force) {
            eprintln!("[telemetry] publish warning: {e}");
        }
    };

    // Initial config snapshot
    let init_cfg = vec![
        ConfigRow { key: "targets".into(), value: targets_str.clone() },
        ConfigRow { key: "win_timeout_ms".into(), value: win_timeout_ms.to_string() },
        ConfigRow { key: "walk_secs".into(), value: format!("{walk_secs:.1}") },
        ConfigRow { key: "rr_secs".into(), value: format!("{rr_secs:.1}") },
        ConfigRow { key: "rr_seeds".into(), value: rr_seeds_max.to_string() },
        ConfigRow { key: "portfolio_threads".into(), value: "16".into() },
        ConfigRow { key: "asym_fallback".into(), value: allow_asym_fallback.to_string() },
        ConfigRow { key: "exp_id".into(), value: exp_id.clone() },
    ];
    pending_events.push(EventRow {
        time: now_utc_rfc3339(),
        event: "wave3_start".into(),
        detail: format!("targets={targets_str} win_to={win_timeout_ms}ms"),
    });
    flush_telemetry(
        &mut publisher,
        MeasurementStatus::Running,
        &scoreboard,
        &mut pending_sat,
        &mut pending_ev,
        &mut pending_events,
        0, 0, 0, 0, 0, None, Some(init_cfg), true,
    );

    'targets_loop: for raw in targets_str.split(',') {
        let id = raw.trim();
        if id.is_empty() {
            continue;
        }
        if a2.check_control() == A2Control::Stop {
            stopped_early = true;
            break 'targets_loop;
        }
        let sb_idx = scoreboard.iter().position(|r| r.target == id).unwrap_or(0);
        let entry = find_baseline(&catalog, id);
        let max_depth = target_depth_constraint(&entry.id);
        let mut best = load_best_known_for_target(entry, max_depth);
        let start_size = best.size();
        let start_depth = best.depth();
        let is_even_sd = entry.n.is_multiple_of(2) && best.is_self_dual();
        let mut improved_any = false;
        let mut att = 0usize;
        let mut sat = 0usize;
        let mut unsat = 0usize;
        let mut to = 0usize;

        println!(
            "\n=== WAVE 3 {}: n={} start=({} CEs, d{}) self_dual={} max_depth={:?} ===",
            entry.id, best.n, best.size(), best.depth(), is_even_sd, max_depth
        );

        // Gather diverse initial seeds: best + top Knuth/Van-Voorhis projections!
        let mut seeds: Vec<Network> = vec![best.clone()];
        let projs = collect_projections(&catalog, entry.n, max_depth);
        for p in projs.into_iter().take(4) {
            if p.size() <= best.size() + 2 {
                if p.size() < best.size()
                    || (p.size() == best.size() && p.depth() < best.depth())
                {
                    if let Ok(saved) = strict_verify_and_save(&entry.id, &p, "project_wire", max_depth) {
                        best = saved.clone();
                        improved_any = true;
                        seeds.insert(0, saved);
                        scoreboard[sb_idx].best_size = best.size() as i64;
                        scoreboard[sb_idx].best_depth = best.depth() as i64;
                        scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                        scoreboard[sb_idx].delta_depth = best.depth() as i64 - entry.claimed_depth as i64;
                        scoreboard[sb_idx].verify_status = "RECORD_SWAR+SCALAR".into();
                        pending_events.push(EventRow {
                            time: now_utc_rfc3339(),
                            event: "record_improved".into(),
                            detail: format!("{} -> ({},d{}) via project_wire", entry.id, best.size(), best.depth()),
                        });
                    }
                } else {
                    seeds.push(p);
                }
            }
        }
        println!("[{}] initial seed pool: {} (incl. projections)", entry.id, seeds.len());

        // Phase A: Self-dual (for even-N) or standard wide LayerSlice LNS on `best` (3L, 4L, 5L, 6L, +1L)
        let mut sweep_modes: Vec<bool> = Vec::new();
        if is_even_sd {
            sweep_modes.push(true);
        }
        if allow_asym_fallback || !is_even_sd {
            sweep_modes.push(false);
        }

        for &sd_mode in &sweep_modes {
            let mut windows: Vec<(WindowGeometry, usize)> = Vec::new();
            let min_l = if sd_mode { 2 } else { 3 };
            for nl in [3usize, 4, 5, 6] {
                if nl > 4 && !sd_mode {
                    continue;
                }
                for g in generate_layer_windows(&best, nl) {
                    if let WindowGeometry::LayerSlice { start_layer, .. } = g
                        && start_layer >= min_l
                    {
                        windows.push((g, 0));
                    }
                }
            }
            // Extra-layer trade-off (2L->3L, 3L->4L late)
            for g in generate_layer_windows(&best, 2) {
                if let WindowGeometry::LayerSlice { start_layer, .. } = g
                    && start_layer >= min_l
                {
                    windows.push((g, 1));
                }
            }
            windows.reverse();
            let tag = if sd_mode { "w3_sd" } else { "w3_asym" };
            for (widx, (geom, extra)) in windows.iter().enumerate() {
                if a2.check_control() == A2Control::Stop {
                    stopped_early = true;
                    break 'targets_loop;
                }
                if sd_mode && !best.is_self_dual() {
                    break;
                }
                let lcfg = LnsConfig {
                    mode: LnsMode::ReduceSize { target_drop: 1 },
                    encoding: WindowEncoding::Layer,
                    max_depth_limit: max_depth,
                    allow_extra_wires: 0,
                    initial_seeds: 40,
                    batch_size: 20,
                    max_cegar_rounds: 32,
                    round_timeout_ms: (win_timeout_ms / 4).max(2_000),
                    portfolio_threads: 16,
                    portfolio_pin: PinMode::Off,
                    portfolio_timeout_ms: win_timeout_ms,
                    window_timeout_ms: win_timeout_ms,
                    use_sym_break: true,
                    seed: 0x7700_0000u64 + entry.n as u64 * 1009 + widx as u64 * 31,
                    ..Default::default()
                };
                let res = optimize_window_with_options(&best, geom, &lcfg, *extra, sd_mode);
                let phase = if *extra > 0 { format!("{tag}+1L") } else { tag.to_string() };
                log_lns_row(&csv_path, &entry.id, 0, &phase, geom, &res);
                let mut force_pub = false;
                if res.status != LnsStatus::Skipped {
                    att += 1;
                    total_att += 1;
                    scoreboard[sb_idx].windows_attempted += 1;
                    pending_sat.push(SatWindowSample {
                        time: now_utc_rfc3339(),
                        target: entry.id.clone(),
                        window_k: res.window_k as i64,
                        solve_ms: res.telemetry.total_solve_ms,
                        clauses: res.telemetry.clauses as i64,
                        cegar_rounds: res.telemetry.cegar_rounds as i64,
                        status: lns_status_str(res.status).to_string(),
                    });
                }
                match res.status {
                    LnsStatus::Improved => {
                        sat += 1;
                        total_sat += 1;
                        scoreboard[sb_idx].sat_improved += 1;
                        if let Some(ref cand) = res.network
                            && let Ok(saved) = strict_verify_and_save(
                                &entry.id,
                                cand,
                                &format!("{phase}_{}", geom_kind_and_desc(geom).1),
                                max_depth,
                            )
                        {
                            best = saved;
                            improved_any = true;
                            force_pub = true;
                            scoreboard[sb_idx].best_size = best.size() as i64;
                            scoreboard[sb_idx].best_depth = best.depth() as i64;
                            scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                            scoreboard[sb_idx].delta_depth = best.depth() as i64 - entry.claimed_depth as i64;
                            scoreboard[sb_idx].verify_status = "RECORD_SWAR+SCALAR".into();
                            pending_events.push(EventRow {
                                time: now_utc_rfc3339(),
                                event: "record_improved".into(),
                                detail: format!("{} -> ({},d{}) via {phase}", entry.id, best.size(), best.depth()),
                            });
                        }
                    }
                    LnsStatus::Unsat => {
                        unsat += 1;
                        total_unsat += 1;
                        scoreboard[sb_idx].unsat_count += 1;
                    }
                    LnsStatus::Timeout => {
                        to += 1;
                        total_to += 1;
                        scoreboard[sb_idx].timeouts += 1;
                    }
                    LnsStatus::Neutral => {
                        total_neutral += 1;
                        scoreboard[sb_idx].neutral_jumps += 1;
                    }
                    _ => {}
                }
                flush_telemetry(
                    &mut publisher,
                    MeasurementStatus::Running,
                    &scoreboard,
                    &mut pending_sat,
                    &mut pending_ev,
                    &mut pending_events,
                    total_att, total_unsat, total_sat, total_neutral, total_to,
                    Some((best.size() as i64, best.depth() as i64, best.size() as i64 - entry.claimed_size as i64)),
                    None,
                    force_pub,
                );
            }
            println!(
                "[{} {tag}] done: win={} cum_att={} SAT={} UNSAT={} TO={} best=({}, d{})",
                entry.id, windows.len(), att, sat, unsat, to, best.size(), best.depth()
            );
        }

        // Phase B: Self-dual / standard SorterHunter walk diversification
        if walk_secs > 0.0 {
            if a2.check_control() == A2Control::Stop {
                stopped_early = true;
                break 'targets_loop;
            }
            let ecfg = EvolverConfig {
                n: best.n,
                target_size: best.size(),
                max_depth,
                threads: 16,
                time_limit_secs: walk_secs,
                seed: 0x3333_0000u64 + entry.n as u64 * 7919,
                cache_blocks: 16,
                diversity_pool_max: 24,
                self_dual_only: is_even_sd,
                prune_valid: true,
                stop_on_first_valid: false,
                ..Default::default()
            };
            let wres = sorter_hunter_walk(&[best.clone()], &ecfg, 2);
            let st = &wres.stats;
            let mps = st.total_steps as f64 / st.elapsed_secs.max(1e-6);
            scoreboard[sb_idx].evolver_moves += st.total_steps as i64;
            pending_ev.push(EvolverSample {
                time: now_utc_rfc3339(),
                moves_per_s: mps,
                total_moves: st.total_steps as i64,
                neutral_jumps: total_neutral,
                pool_size: wres.pool.len() as i64,
            });
            println!(
                "[{} walk(sd={})] steps={} ({:.0}/s) pool={} best=({}, d{})",
                entry.id, is_even_sd, st.total_steps, mps, wres.pool.len(), st.best_size, st.best_depth
            );
            let mut force_pub = false;
            if let Some(ref wbest) = wres.best
                && (wbest.size() < best.size()
                    || (wbest.size() == best.size() && wbest.depth() < best.depth()))
                && let Ok(saved) = strict_verify_and_save(&entry.id, wbest, "w3_walk", max_depth)
            {
                best = saved;
                improved_any = true;
                force_pub = true;
                scoreboard[sb_idx].best_size = best.size() as i64;
                scoreboard[sb_idx].best_depth = best.depth() as i64;
                scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                scoreboard[sb_idx].delta_depth = best.depth() as i64 - entry.claimed_depth as i64;
                scoreboard[sb_idx].verify_status = "RECORD_SWAR+SCALAR".into();
                pending_events.push(EventRow {
                    time: now_utc_rfc3339(),
                    event: "record_improved".into(),
                    detail: format!("{} -> ({},d{}) via walk", entry.id, best.size(), best.depth()),
                });
            }
            for cand in wres.pool.into_iter().take(4) {
                if cand.size() <= best.size() + 2 {
                    seeds.push(cand);
                }
            }
            flush_telemetry(
                &mut publisher,
                MeasurementStatus::Running,
                &scoreboard,
                &mut pending_sat,
                &mut pending_ev,
                &mut pending_events,
                total_att, total_unsat, total_sat, total_neutral, total_to,
                Some((best.size() as i64, best.depth() as i64, best.size() as i64 - entry.claimed_size as i64)),
                None,
                force_pub,
            );
        }

        // Phase C: Early-layer ruin-and-recreate (fresh O(P) at L3!) -> multi-CE collapse (-1..-3)!
        if rr_secs > 0.0 && rr_seeds_max > 0 {
            let rcfg = EvolverConfig {
                n: best.n,
                target_size: best.size(),
                max_depth: max_depth.map(|d| d + 1),
                threads: 16,
                time_limit_secs: rr_secs,
                seed: 0x9999_0000u64 + entry.n as u64 * 4999,
                cache_blocks: 16,
                diversity_pool_max: rr_seeds_max * 2,
                self_dual_only: is_even_sd,
                prune_valid: true,
                stop_on_first_valid: false,
                ..Default::default()
            };
            let rr = early_layer_ruin_recreate(&best, 3, 2, &rcfg);
            println!(
                "[{} ruin-recreate] steps={} pool={} (fresh O(P) seeds) elapsed={:.2}s",
                entry.id, rr.stats.total_steps, rr.pool.len(), rr.stats.elapsed_secs
            );
            for (sidx, cand) in rr.pool.iter().take(rr_seeds_max).enumerate() {
                let gap = cand.size().saturating_sub(best.size());
                let drop = gap + 1; // target strictly beating `best.size()`!
                if cand.size() < best.size() {
                    if let Ok(saved) = strict_verify_and_save(&entry.id, cand, "ruin_recreate", max_depth) {
                        best = saved;
                        improved_any = true;
                    }
                    continue;
                }
                if drop > 3 {
                    continue;
                }
                let sd_cand = entry.n.is_multiple_of(2) && cand.is_self_dual();
                let depth = cand.depth();
                // Attack 3-layer & 4-layer mid-to-late windows with target_drop = drop
                let mut wins = Vec::new();
                for nl in [3usize, 4] {
                    for g in generate_layer_windows(cand, nl) {
                        if let WindowGeometry::LayerSlice { start_layer, .. } = g
                            && start_layer >= 3
                            && start_layer + nl <= depth
                        {
                            wins.push(g);
                        }
                    }
                }
                wins.reverse();
                wins.truncate(6);
                for (widx, geom) in wins.iter().enumerate() {
                    let lcfg = LnsConfig {
                        mode: LnsMode::ReduceSize { target_drop: drop },
                        encoding: WindowEncoding::Layer,
                        max_depth_limit: max_depth,
                        allow_extra_wires: 0,
                        initial_seeds: 40,
                        batch_size: 20,
                        max_cegar_rounds: 32,
                        round_timeout_ms: (win_timeout_ms / 4).max(2_000),
                        portfolio_threads: 16,
                        portfolio_pin: PinMode::Off,
                        portfolio_timeout_ms: win_timeout_ms,
                        window_timeout_ms: win_timeout_ms,
                        use_sym_break: true,
                        seed: 0xAA00_0000u64 + sidx as u64 * 997 + widx as u64 * 37,
                        ..Default::default()
                    };
                    let res = optimize_window_with_options(cand, geom, &lcfg, 0, sd_cand);
                    let phase = format!("rr_drop{drop}");
                    log_lns_row(&csv_path, &entry.id, sidx + 1, &phase, geom, &res);
                    if res.status != LnsStatus::Skipped {
                        att += 1;
                        total_att += 1;
                        scoreboard[sb_idx].windows_attempted += 1;
                        pending_sat.push(SatWindowSample {
                            time: now_utc_rfc3339(),
                            target: entry.id.clone(),
                            window_k: res.window_k as i64,
                            solve_ms: res.telemetry.total_solve_ms.max(0.1),
                            clauses: res.telemetry.clauses as i64,
                            cegar_rounds: res.telemetry.cegar_rounds as i64,
                            status: lns_status_str(res.status).to_string(),
                        });
                    }
                    let mut force_pub = false;
                    match res.status {
                        LnsStatus::Improved => {
                            sat += 1;
                            total_sat += 1;
                            scoreboard[sb_idx].sat_improved += 1;
                            if let Some(ref imp_net) = res.network
                                && imp_net.size() < best.size()
                                && let Ok(saved) = strict_verify_and_save(
                                    &entry.id,
                                    imp_net,
                                    &format!("rr{sidx}_drop{drop}_{}", geom_kind_and_desc(geom).1),
                                    max_depth,
                                )
                            {
                                best = saved;
                                improved_any = true;
                                force_pub = true;
                                scoreboard[sb_idx].best_size = best.size() as i64;
                                scoreboard[sb_idx].best_depth = best.depth() as i64;
                                scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                                scoreboard[sb_idx].delta_depth = best.depth() as i64 - entry.claimed_depth as i64;
                                scoreboard[sb_idx].verify_status = "RECORD_SWAR+SCALAR".into();
                            }
                        }
                        LnsStatus::Unsat => { unsat += 1; total_unsat += 1; scoreboard[sb_idx].unsat_count += 1; }
                        LnsStatus::Timeout => { to += 1; total_to += 1; scoreboard[sb_idx].timeouts += 1; }
                        _ => {}
                    }
                    flush_telemetry(
                        &mut publisher,
                        MeasurementStatus::Running,
                        &scoreboard,
                        &mut pending_sat,
                        &mut pending_ev,
                        &mut pending_events,
                        total_att, total_unsat, total_sat, total_neutral, total_to,
                        Some((best.size() as i64, best.depth() as i64, best.size() as i64 - entry.claimed_size as i64)),
                        None,
                        force_pub,
                    );
                }
            }
        }

        // Phase D: Collapse any `project_wire` seeds that are within +1..+2 of `best`
        for (pidx, pseed) in seeds.iter().skip(1).take(3).enumerate() {
            let gap = pseed.size().saturating_sub(best.size());
            if gap > 2 {
                continue;
            }
            let drop = gap + 1;
            let sd_p = entry.n.is_multiple_of(2) && pseed.is_self_dual();
            let mut wins = generate_layer_windows(pseed, 3);
            wins.retain(|g| matches!(g, WindowGeometry::LayerSlice { start_layer, .. } if *start_layer >= 3));
            wins.reverse();
            wins.truncate(5);
            for (widx, geom) in wins.iter().enumerate() {
                let lcfg = LnsConfig {
                    mode: LnsMode::ReduceSize { target_drop: drop },
                    encoding: WindowEncoding::Layer,
                    max_depth_limit: max_depth,
                    initial_seeds: 40,
                    batch_size: 20,
                    max_cegar_rounds: 28,
                    round_timeout_ms: (win_timeout_ms / 4).max(1_500),
                    portfolio_threads: 16,
                    portfolio_pin: PinMode::Off,
                    portfolio_timeout_ms: win_timeout_ms,
                    window_timeout_ms: win_timeout_ms,
                    use_sym_break: true,
                    seed: 0xCC00_0000u64 + pidx as u64 * 101 + widx as u64 * 19,
                    ..Default::default()
                };
                let res = optimize_window_with_options(pseed, geom, &lcfg, 0, sd_p);
                let phase = format!("proj_drop{drop}");
                log_lns_row(&csv_path, &entry.id, pidx + 1, &phase, geom, &res);
                if res.status != LnsStatus::Skipped {
                    att += 1;
                    total_att += 1;
                    scoreboard[sb_idx].windows_attempted += 1;
                    pending_sat.push(SatWindowSample {
                        time: now_utc_rfc3339(),
                        target: entry.id.clone(),
                        window_k: res.window_k as i64,
                        solve_ms: res.telemetry.total_solve_ms.max(0.1),
                        clauses: res.telemetry.clauses as i64,
                        cegar_rounds: res.telemetry.cegar_rounds as i64,
                        status: lns_status_str(res.status).to_string(),
                    });
                }
                let mut force_pub = false;
                match res.status {
                    LnsStatus::Improved => {
                        sat += 1;
                        total_sat += 1;
                        scoreboard[sb_idx].sat_improved += 1;
                        if let Some(ref imp_net) = res.network
                            && imp_net.size() < best.size()
                            && let Ok(saved) = strict_verify_and_save(
                                &entry.id,
                                imp_net,
                                &format!("proj{pidx}_drop{drop}"),
                                max_depth,
                            )
                        {
                            best = saved;
                            improved_any = true;
                            force_pub = true;
                            scoreboard[sb_idx].best_size = best.size() as i64;
                            scoreboard[sb_idx].best_depth = best.depth() as i64;
                            scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                            scoreboard[sb_idx].delta_depth = best.depth() as i64 - entry.claimed_depth as i64;
                            scoreboard[sb_idx].verify_status = "RECORD_SWAR+SCALAR".into();
                        }
                    }
                    LnsStatus::Unsat => { unsat += 1; total_unsat += 1; scoreboard[sb_idx].unsat_count += 1; }
                    LnsStatus::Timeout => { to += 1; total_to += 1; scoreboard[sb_idx].timeouts += 1; }
                    _ => {}
                }
                flush_telemetry(
                    &mut publisher,
                    MeasurementStatus::Running,
                    &scoreboard,
                    &mut pending_sat,
                    &mut pending_ev,
                    &mut pending_events,
                    total_att, total_unsat, total_sat, total_neutral, total_to,
                    Some((best.size() as i64, best.depth() as i64, best.size() as i64 - entry.claimed_size as i64)),
                    None,
                    force_pub,
                );
            }
        }

        println!(
            "=== WAVE 3 DONE {}: ({}, d{}) -> ({}, d{}) improved={} att={} SAT={} UNSAT={} TO={} ===",
            entry.id, start_size, start_depth, best.size(), best.depth(), improved_any, att, sat, unsat, to
        );
        summary.push((
            entry.id.clone(),
            start_size,
            start_depth,
            best.size(),
            best.depth(),
            improved_any,
            att,
            sat,
            unsat,
            to,
        ));
        let ckpt = format!(
            "{{\"exp_id\":\"{}\",\"last_target\":\"{}\",\"elapsed_s\":{:.2},\"total_att\":{},\"total_unsat\":{},\"total_sat\":{},\"total_to\":{}}}\n",
            exp_id,
            entry.id,
            t_all.elapsed().as_secs_f64(),
            total_att,
            total_unsat,
            total_sat,
            total_to
        );
        let _ = write_checkpoint_atomic(Path::new("results/wave3_checkpoint.json"), &ckpt);
        flush_telemetry(
            &mut publisher,
            MeasurementStatus::Running,
            &scoreboard,
            &mut pending_sat,
            &mut pending_ev,
            &mut pending_events,
            total_att, total_unsat, total_sat, total_neutral, total_to,
            Some((best.size() as i64, best.depth() as i64, best.size() as i64 - entry.claimed_size as i64)),
            None,
            true,
        );
    }

    let term_status = if stopped_early {
        MeasurementStatus::Interrupted
    } else {
        MeasurementStatus::Completed
    };
    pending_events.push(EventRow {
        time: now_utc_rfc3339(),
        event: if stopped_early { "a2_stop".into() } else { "wave3_done".into() },
        detail: format!("elapsed={:.1}s att={total_att} unsat={total_unsat} sat={total_sat} to={total_to}", t_all.elapsed().as_secs_f64()),
    });
    flush_telemetry(
        &mut publisher,
        term_status,
        &scoreboard,
        &mut pending_sat,
        &mut pending_ev,
        &mut pending_events,
        total_att, total_unsat, total_sat, total_neutral, total_to,
        None,
        None,
        true,
    );

    println!("\n================ WAVE 3 SUMMARY ({:.1}s) ================", t_all.elapsed().as_secs_f64());
    for (id, cs, cd, bs, bd, imp, att, sat, unsat, to) in summary {
        println!(
            "{:<12} base=({:2},d{:2}) best=({:2},d{:2}) improved={} att={:3} SAT={} UNSAT={:3} TO={:3}",
            id, cs, cd, bs, bd, imp, att, sat, unsat, to
        );
    }
    if stopped_early {
        process::exit(A2_EXIT_STOPPED);
    }
}

fn cmd_stage3_full(args: &[String]) {
    let win_timeout_ms = parse_flag_value(args, "--win-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(10_000);
    let cegar_timeout_ms = parse_flag_value(args, "--cegar-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(30_000);
    let lrat_dir = parse_flag_value(args, "--lrat-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("results/lrat_proofs"));
    let spool_override = parse_flag_value(args, "--visualis-spool").map(PathBuf::from);
    let exp_id = parse_flag_value(args, "--experiment-id")
        .unwrap_or_else(|| make_experiment_id("sortnet-stage3-tier-bc"));
    let csv_path = PathBuf::from("results/telemetry_stage3_full.csv");
    let t_all = Instant::now();

    let a2 = A2Runtime::from_env(None, spool_override.clone());
    let session_meta = a2.session.as_ref().map(|sid| SessionMeta {
        id: sid.clone(),
        title: "sortnet Stage 3 (Tier B + LRAT + Tier C)".to_string(),
        group_id: "sortnet-stage3".to_string(),
        group_title: "Sorting Network Research (Tier B/C)".to_string(),
        planned_trials: None,
    });
    let mut publisher = VisualisPublisher::new(
        VisualisConfig {
            spool_root: spool_override,
            experiment_id: exp_id.clone(),
            title: "sortnet Stage 3: Tier B Projections, LRAT Theorems & Tier C N=18 d10".into(),
            description: "Fresh project_wire record-tie basins, self-dual SAT-LNS, LRAT-certified UNSAT prefix theorems, and N=18 d10 probes".into(),
            session: session_meta.clone(),
            cadence_secs: 20.0,
        },
        Some(&a2),
    )
    .unwrap_or_else(|_| VisualisPublisher::disabled(&exp_id));
    if publisher.is_enabled() {
        let _ = publisher.init(
            "sortnet Stage 3: Tier B Projections, LRAT Theorems & Tier C N=18 d10",
            "Fresh project_wire record-tie basins, self-dual SAT-LNS, LRAT-certified UNSAT prefix theorems, and N=18 d10 probes",
            session_meta.as_ref(),
            Some(&a2),
        );
        println!("[telemetry] Visualis live: exp_id={exp_id}");
    }

    let catalog = load_catalog();
    let tier_b_ids = ["N15L56D10", "N14L51D10", "N14L52D9", "N16L61D9", "N13L46D9"];
    let mut scoreboard: Vec<ScoreboardRow> = tier_b_ids
        .iter()
        .map(|id| {
            let e = find_baseline(&catalog, id);
            ScoreboardRow {
                target: (*id).to_string(),
                published_size: e.claimed_size as i64,
                published_depth: e.claimed_depth as i64,
                best_size: e.claimed_size as i64,
                best_depth: e.claimed_depth as i64,
                delta_size: 0,
                delta_depth: 0,
                verify_status: "BASELINE_OK".into(),
                windows_attempted: 0,
                unsat_count: 0,
                sat_improved: 0,
                neutral_jumps: 0,
                timeouts: 0,
                evolver_moves: 0,
            }
        })
        .collect();
    let mut pending_sat: Vec<SatWindowSample> = Vec::new();
    let mut pending_ev: Vec<EvolverSample> = Vec::new();
    let mut pending_events: Vec<EventRow> = Vec::new();
    let (mut tot_att, mut tot_unsat, mut tot_sat, mut tot_to) = (0i64, 0i64, 0i64, 0i64);

    let emit = |p: &mut VisualisPublisher,
                st: MeasurementStatus,
                sb: &[ScoreboardRow],
                ps: &mut Vec<SatWindowSample>,
                pe: &mut Vec<EvolverSample>,
                pev: &mut Vec<EventRow>,
                ta: i64,
                tu: i64,
                ts: i64,
                tt: i64,
                force: bool| {
        if !p.is_enabled() {
            ps.clear();
            pe.clear();
            pev.clear();
            return;
        }
        if !force && !p.should_publish() {
            return;
        }
        let payload = MeasurementPayload {
            status: Some(st),
            scoreboard: Some(sb.to_vec()),
            progress: vec![ProgressPoint {
                time: now_utc_rfc3339(),
                elapsed_s: p.elapsed_s(),
                best_size: None,
                best_depth: None,
                delta_size: Some(0),
                windows_attempted: ta,
                unsat_count: tu,
                sat_improved: ts,
                neutral_jumps: 0,
                timeouts: tt,
            }],
            sat_windows: std::mem::take(ps),
            evolver: std::mem::take(pe),
            config: None,
            events: std::mem::take(pev),
            ..Default::default()
        };
        let _ = p.publish_if_due(&payload, force);
    };

    // 1. Hammer ALL distinct record-tie projections for N=15 (56->55) & N=14 (51->50), plus Tier B baselines
    println!("\n=== STAGE 3.1: TIER B BASINS + FRESH PROJECT_WIRE RECORD-TIE TOPOLOGIES ===");
    for (sb_idx, id) in tier_b_ids.iter().enumerate() {
        if a2.check_control() == A2Control::Stop {
            emit(&mut publisher, MeasurementStatus::Interrupted, &scoreboard, &mut pending_sat, &mut pending_ev, &mut pending_events, tot_att, tot_unsat, tot_sat, tot_to, true);
            process::exit(A2_EXIT_STOPPED);
        }
        let entry = find_baseline(&catalog, id);
        let max_depth = target_depth_constraint(id);
        let mut best = load_best_known_for_target(entry, max_depth);

        let mut seeds: Vec<(String, Network)> = vec![("baseline".into(), best.clone())];
        if *id == "N15L56D10" || *id == "N14L51D10" {
            let projs = collect_projections(&catalog, entry.n, max_depth);
            let mut ties = 0usize;
            for p in projs {
                if p.size() < best.size() {
                    if let Ok(saved) = strict_verify_and_save(id, &p, "project_wire_record", max_depth) {
                        best = saved.clone();
                        scoreboard[sb_idx].best_size = best.size() as i64;
                        scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                        scoreboard[sb_idx].verify_status = "RECORD_SWAR+SCALAR".into();
                        pending_events.push(EventRow {
                            time: now_utc_rfc3339(),
                            event: "record_improved".into(),
                            detail: format!("{id} -> ({},d{}) via project_wire", best.size(), best.depth()),
                        });
                        seeds.insert(0, ("proj_record".into(), saved));
                    }
                } else if p.size() == best.size() && ties < 6 {
                    ties += 1;
                    seeds.push((format!("proj_tie{ties}"), p));
                }
            }
            println!("[{id}] loaded {} distinct record-tie project_wire seeds!", ties);
        } else if *id == "N13L46D9" {
            let projs = collect_projections(&catalog, 13, Some(9));
            for (k, p) in projs.into_iter().take(2).enumerate() {
                if p.size() <= best.size() + 2 {
                    seeds.push((format!("proj_{k}"), p));
                }
            }
        }

        // Sweep LNS on each seed!
        let (mut att, mut sat, mut unsat, mut to) = (0usize, 0usize, 0usize, 0usize);
        for (slabel, snet) in &seeds {
            let gap = snet.size().saturating_sub(best.size());
            if gap > 2 {
                continue;
            }
            let drop = gap + 1;
            let sd_ok = snet.n.is_multiple_of(2) && snet.is_self_dual();
            let modes: Vec<bool> = if sd_ok && slabel == "baseline" {
                vec![true, false]
            } else if sd_ok {
                vec![true]
            } else {
                vec![false]
            };
            for sd_mode in modes {
                let mut wins: Vec<(WindowGeometry, usize)> = Vec::new();
                let layer_lens: &[usize] = if sd_mode { &[3, 4, 5, 6] } else { &[3, 4] };
                let min_l = if sd_mode { 1 } else { 2 };
                for &nl in layer_lens {
                    for g in generate_layer_windows(snet, nl) {
                        if let WindowGeometry::LayerSlice { start_layer, .. } = g
                            && start_layer >= min_l
                        {
                            wins.push((g, 0));
                        }
                    }
                }
                if slabel == "baseline" {
                    for g in generate_layer_windows(snet, 2) {
                        if let WindowGeometry::LayerSlice { start_layer, .. } = g
                            && start_layer >= min_l
                        {
                            wins.push((g, 1));
                        }
                    }
                }
                wins.reverse();
                if slabel != "baseline" {
                    wins.truncate(8);
                }
                for (widx, (geom, extra)) in wins.iter().enumerate() {
                    let lcfg = LnsConfig {
                        mode: LnsMode::ReduceSize { target_drop: drop },
                        encoding: WindowEncoding::Layer,
                        max_depth_limit: max_depth,
                        initial_seeds: 40,
                        batch_size: 20,
                        max_cegar_rounds: 36,
                        round_timeout_ms: (win_timeout_ms / 4).max(2_000),
                        portfolio_threads: 16,
                        portfolio_pin: PinMode::Off,
                        portfolio_timeout_ms: win_timeout_ms,
                        window_timeout_ms: win_timeout_ms,
                        use_sym_break: true,
                        seed: 0x3B00_0000 + entry.n as u64 * 997 + widx as u64 * 29,
                        ..Default::default()
                    };
                    let res = optimize_window_with_options(snet, geom, &lcfg, *extra, sd_mode);
                    let ph = format!("{slabel}_{}{}", if sd_mode { "sd" } else { "as" }, if *extra > 0 { "+1L" } else { "" });
                    log_lns_row(&csv_path, id, 0, &ph, geom, &res);
                    if res.status != LnsStatus::Skipped {
                        att += 1;
                        tot_att += 1;
                        scoreboard[sb_idx].windows_attempted += 1;
                        pending_sat.push(SatWindowSample {
                            time: now_utc_rfc3339(),
                            target: (*id).to_string(),
                            window_k: res.window_k as i64,
                            solve_ms: res.telemetry.total_solve_ms,
                            clauses: res.telemetry.clauses as i64,
                            cegar_rounds: res.telemetry.cegar_rounds as i64,
                            status: lns_status_str(res.status).to_string(),
                        });
                    }
                    match res.status {
                        LnsStatus::Improved => {
                            sat += 1;
                            tot_sat += 1;
                            scoreboard[sb_idx].sat_improved += 1;
                            if let Some(ref cand) = res.network
                                && cand.size() < best.size()
                                && let Ok(saved) = strict_verify_and_save(id, cand, &ph, max_depth)
                            {
                                best = saved;
                                scoreboard[sb_idx].best_size = best.size() as i64;
                                scoreboard[sb_idx].best_depth = best.depth() as i64;
                                scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                                scoreboard[sb_idx].verify_status = "RECORD_SWAR+SCALAR".into();
                                pending_events.push(EventRow {
                                    time: now_utc_rfc3339(),
                                    event: "record_improved".into(),
                                    detail: format!("{id} -> ({},d{}) via {ph}", best.size(), best.depth()),
                                });
                                emit(&mut publisher, MeasurementStatus::Running, &scoreboard, &mut pending_sat, &mut pending_ev, &mut pending_events, tot_att, tot_unsat, tot_sat, tot_to, true);
                            }
                        }
                        LnsStatus::Unsat => { unsat += 1; tot_unsat += 1; scoreboard[sb_idx].unsat_count += 1; }
                        LnsStatus::Timeout => { to += 1; tot_to += 1; scoreboard[sb_idx].timeouts += 1; }
                        _ => {}
                    }
                    emit(&mut publisher, MeasurementStatus::Running, &scoreboard, &mut pending_sat, &mut pending_ev, &mut pending_events, tot_att, tot_unsat, tot_sat, tot_to, false);
                }
            }
        }

        // Quick asymmetric ruin-and-recreate on baseline -> collapse -2/-3
        let rcfg = EvolverConfig {
            n: best.n,
            target_size: best.size(),
            max_depth: max_depth.map(|d| d + 1),
            threads: 16,
            time_limit_secs: 6.0,
            seed: 0x3C3C_0000 + entry.n as u64 * 123,
            cache_blocks: 16,
            diversity_pool_max: 12,
            self_dual_only: false,
            prune_valid: true,
            stop_on_first_valid: false,
            ..Default::default()
        };
        let rr = early_layer_ruin_recreate(&best, 3, 2, &rcfg);
        scoreboard[sb_idx].evolver_moves += rr.stats.total_steps as i64;
        pending_ev.push(EvolverSample {
            time: now_utc_rfc3339(),
            moves_per_s: rr.stats.total_steps as f64 / rr.stats.elapsed_secs.max(1e-6),
            total_moves: rr.stats.total_steps as i64,
            neutral_jumps: 0,
            pool_size: rr.pool.len() as i64,
        });
        println!("[{id}] ruin-recreate(sd=false): steps={} pool={}", rr.stats.total_steps, rr.pool.len());
        for (ridx, cand) in rr.pool.iter().take(4).enumerate() {
            if cand.size() < best.size() {
                if let Ok(saved) = strict_verify_and_save(id, cand, "s3_rr", max_depth) {
                    best = saved;
                    scoreboard[sb_idx].best_size = best.size() as i64;
                    scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                }
                continue;
            }
            let drop = cand.size() - best.size() + 1;
            if drop > 3 {
                continue;
            }
            let mut wins = generate_layer_windows(cand, 3);
            wins.retain(|g| matches!(g, WindowGeometry::LayerSlice { start_layer, .. } if *start_layer >= 2));
            wins.reverse();
            wins.truncate(4);
            for geom in wins {
                let lcfg = LnsConfig {
                    mode: LnsMode::ReduceSize { target_drop: drop },
                    encoding: WindowEncoding::Layer,
                    max_depth_limit: max_depth,
                    initial_seeds: 40,
                    batch_size: 20,
                    max_cegar_rounds: 32,
                    round_timeout_ms: (win_timeout_ms / 4).max(1_500),
                    portfolio_threads: 16,
                    portfolio_pin: PinMode::Off,
                    portfolio_timeout_ms: win_timeout_ms,
                    window_timeout_ms: win_timeout_ms,
                    use_sym_break: true,
                    seed: 0x3D00_0000 + ridx as u64 * 71,
                    ..Default::default()
                };
                let res = optimize_window_with_options(cand, &geom, &lcfg, 0, false);
                log_lns_row(&csv_path, id, ridx + 1, &format!("s3_rr_drop{drop}"), &geom, &res);
                if res.status != LnsStatus::Skipped { att += 1; tot_att += 1; scoreboard[sb_idx].windows_attempted += 1; }
                match res.status {
                    LnsStatus::Improved => {
                        sat += 1; tot_sat += 1; scoreboard[sb_idx].sat_improved += 1;
                        if let Some(ref imp) = res.network && imp.size() < best.size()
                            && let Ok(saved) = strict_verify_and_save(id, imp, "s3_rr_lns", max_depth)
                        {
                            best = saved;
                            scoreboard[sb_idx].best_size = best.size() as i64;
                            scoreboard[sb_idx].delta_size = best.size() as i64 - entry.claimed_size as i64;
                        }
                    }
                    LnsStatus::Unsat => { unsat += 1; tot_unsat += 1; scoreboard[sb_idx].unsat_count += 1; }
                    LnsStatus::Timeout => { to += 1; tot_to += 1; scoreboard[sb_idx].timeouts += 1; }
                    _ => {}
                }
            }
        }
        println!("[{id} DONE] best=({},d{}) seeds={} att={} SAT={} UNSAT={} TO={}", best.size(), best.depth(), seeds.len(), att, sat, unsat, to);
        emit(&mut publisher, MeasurementStatus::Running, &scoreboard, &mut pending_sat, &mut pending_ev, &mut pending_events, tot_att, tot_unsat, tot_sat, tot_to, true);
    }

    // 2. Bonus shot on N20L93D11 with fixed asymmetric early_layer_ruin_recreate!
    println!("\n=== STAGE 3.2: BONUS N20L93D11 ASYMMETRIC RUIN-AND-RECREATE SHOT ===");
    {
        let e20 = find_baseline(&catalog, "N20L93D11");
        let rcfg = EvolverConfig {
            n: 20,
            target_size: 93,
            max_depth: Some(12),
            threads: 16,
            time_limit_secs: 12.0,
            seed: 0x2093_2026,
            cache_blocks: 16,
            diversity_pool_max: 12,
            self_dual_only: false,
            prune_valid: true,
            stop_on_first_valid: false,
            ..Default::default()
        };
        let rr = early_layer_ruin_recreate(&e20.network, 3, 2, &rcfg);
        println!("[N20L93D11 bonus rr(sd=false)] steps={} pool={}", rr.stats.total_steps, rr.pool.len());
        for (ridx, cand) in rr.pool.iter().take(6).enumerate() {
            if cand.size() < 93 {
                let _ = strict_verify_and_save("N20L93D11", cand, "bonus_rr", Some(11));
                continue;
            }
            let drop = cand.size() - 93 + 1;
            if drop > 3 { continue; }
            let mut wins = generate_layer_windows(cand, 3);
            wins.retain(|g| matches!(g, WindowGeometry::LayerSlice { start_layer, .. } if *start_layer >= 4));
            wins.reverse();
            wins.truncate(4);
            for geom in wins {
                let lcfg = LnsConfig {
                    mode: LnsMode::ReduceSize { target_drop: drop },
                    encoding: WindowEncoding::Layer,
                    max_depth_limit: Some(11),
                    initial_seeds: 40,
                    batch_size: 20,
                    max_cegar_rounds: 32,
                    round_timeout_ms: 2_500,
                    portfolio_threads: 16,
                    portfolio_pin: PinMode::Off,
                    portfolio_timeout_ms: win_timeout_ms,
                    window_timeout_ms: win_timeout_ms,
                    use_sym_break: true,
                    seed: 0x9300_0000 + ridx as u64 * 43,
                    ..Default::default()
                };
                let res = optimize_window_with_options(cand, &geom, &lcfg, 0, false);
                log_lns_row(&csv_path, "N20L93D11", ridx + 1, &format!("bonus_rr_drop{drop}"), &geom, &res);
                if res.status == LnsStatus::Improved && let Some(ref imp) = res.network && imp.size() < 93 {
                    let _ = strict_verify_and_save("N20L93D11", imp, "bonus_rr_lns", Some(11));
                }
            }
        }
    }

    // 3. LRAT-certified UNSAT subproblem theorems on Tier B published prefixes!
    println!("\n=== STAGE 3.3: LRAT-CERTIFIED UNSAT SUBPROBLEM THEOREMS ===");
    fs::create_dir_all(&lrat_dir).ok();
    let lrat_specs: Vec<(&str, &str, usize, usize, usize, bool)> = vec![
        ("N13L46D9", "N13_d9_L45_fix6L", 9, 45, 6, false),
        ("N13L46D9", "N13_d9_L45_fix5L", 9, 45, 5, false),
        ("N13L46D9", "N13_d9_L45_fix4L", 9, 45, 4, false),
        ("N14L52D9", "N14_d9_L51_fix6L_sd", 9, 51, 6, true),
        ("N14L52D9", "N14_d9_L51_fix5L_sd", 9, 51, 5, true),
        ("N14L51D10", "N14_d10_L50_fix7L_sd", 10, 50, 7, true),
        ("N14L51D10", "N14_d10_L50_fix6L_sd", 10, 50, 6, true),
        ("N15L56D10", "N15_d10_L55_fix7L", 10, 55, 7, false),
        ("N16L61D9", "N16_d9_L60_fix6L_sd", 9, 60, 6, true),
        ("N16L61D9", "N16_d9_L60_fix5L_sd", 9, 60, 5, true),
    ];
    for (base_id, tag, depth, max_size, fix_layers, dual_sym) in lrat_specs {
        let entry = find_baseline(&catalog, base_id);
        let pref: Vec<Comparator> = entry
            .network
            .layers()
            .into_iter()
            .take(fix_layers)
            .flatten()
            .collect();
        let mut cfg = CegarConfig::new(entry.n, depth);
        cfg.max_size = Some(max_size);
        cfg.prefix = PrefixKind::Custom(pref);
        cfg.dual_symmetric = dual_sym;
        cfg.endgame_adjacent_only = true;
        cfg.initial_seeds = 48;
        cfg.batch_size = 24;
        cfg.round_timeout_ms = (cegar_timeout_ms / 4).max(3_000);
        cfg.portfolio_threads = 16;
        cfg.portfolio_timeout_ms = cegar_timeout_ms;
        cfg.total_timeout_ms = cegar_timeout_ms;
        cfg.certify_unsat_dir = Some(lrat_dir.clone());
        cfg.certify_tag = tag.to_string();

        let res = synthesize_cegar(&cfg);
        let t = &res.telemetry;
        println!(
            "[lrat {tag}] status={:?} lrat_verified={} rnd={} tests={} vars={} cls={} esc={} ms={:.1}",
            res.status, res.lrat_verified, t.cegar_rounds, res.final_test_count, t.vars, t.clauses, t.escalated_to_portfolio, t.total_solve_ms
        );
        if res.status == CegarStatus::Sat && let Some(ref net) = res.network {
            let _ = strict_verify_and_save(tag, net, "cegar_sat", Some(depth));
        }
        if res.status == CegarStatus::Unsat && res.lrat_verified {
            pending_events.push(EventRow {
                time: now_utc_rfc3339(),
                event: "lrat_unsat_verified".into(),
                detail: format!("{tag}: UNSAT LRAT VERIFIED ({:.1}ms, {} tests)", t.total_solve_ms, res.final_test_count),
            });
            emit(&mut publisher, MeasurementStatus::Running, &scoreboard, &mut pending_sat, &mut pending_ev, &mut pending_events, tot_att, tot_unsat, tot_sat, tot_to, true);
        }
    }

    // 4. Tier C exploratory probes: N=18 depth 10 (scout #30 recipes!)
    println!("\n=== STAGE 3.4: TIER C EXPLORATORY PROBES: N=18 DEPTH 10 ===");
    let n20_d11 = find_baseline(&catalog, "N20L93D11");
    let l3_n20: Vec<Comparator> = n20_d11.network.layers().into_iter().take(3).flatten().collect();
    let proj_prefix = Network::new(20, l3_n20).project_wire(10, true).project_wire(9, false);
    let green18_l3: Vec<Comparator> = vec![
        (0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),
        (0,2),(1,3),(4,6),(5,7),(10,12),(11,13),(14,16),(15,17),
        (0,4),(1,5),(2,6),(3,7),(10,14),(11,15),(12,16),(13,17),(8,9),
    ]
    .into_iter()
    .map(|(a, b)| Comparator::new(a, b))
    .collect();
    let n18_l3: Vec<Comparator> = find_baseline(&catalog, "N18L78D11")
        .network.layers().into_iter().take(3).flatten().collect();

    let tier_c: Vec<(&str, PrefixKind, bool)> = vec![
        ("N18_d10_projN20L3_dual", PrefixKind::Custom(proj_prefix.comparators), true),
        ("N18_d10_green18L3_dual", PrefixKind::Custom(green18_l3), true),
        ("N18_d10_fromN18L78_L3_dual", PrefixKind::Custom(n18_l3), true),
        ("N18_d10_green2_dual", PrefixKind::GreenTwoLayer, true),
    ];
    for (tag, prefix, dual_sym) in tier_c {
        let mut cfg = CegarConfig::new(18, 10);
        cfg.max_size = None;
        cfg.prefix = prefix;
        cfg.dual_symmetric = dual_sym;
        cfg.endgame_adjacent_only = true;
        cfg.initial_seeds = 48;
        cfg.batch_size = 24;
        cfg.round_timeout_ms = (cegar_timeout_ms / 4).max(5_000);
        cfg.portfolio_threads = 16;
        cfg.portfolio_timeout_ms = cegar_timeout_ms;
        cfg.total_timeout_ms = cegar_timeout_ms;
        cfg.certify_tag = tag.to_string();
        let res = synthesize_cegar(&cfg);
        let t = &res.telemetry;
        println!(
            "[tierC {tag}] status={:?} rnd={} tests={} vars={} cls={} esc={} ms={:.1}",
            res.status, t.cegar_rounds, res.final_test_count, t.vars, t.clauses, t.escalated_to_portfolio, t.total_solve_ms
        );
        if res.status == CegarStatus::Sat && let Some(ref net) = res.network {
            let _ = strict_verify_and_save(tag, net, "tierC_cegar_sat", Some(10));
            pending_events.push(EventRow {
                time: now_utc_rfc3339(),
                event: "tierC_record".into(),
                detail: format!("FOUND N=18 d10 size={} via {tag}!", net.size()),
            });
        }
    }

    pending_events.push(EventRow {
        time: now_utc_rfc3339(),
        event: "stage3_done".into(),
        detail: format!("elapsed={:.1}s att={tot_att} unsat={tot_unsat} sat={tot_sat} to={tot_to}", t_all.elapsed().as_secs_f64()),
    });
    emit(&mut publisher, MeasurementStatus::Completed, &scoreboard, &mut pending_sat, &mut pending_ev, &mut pending_events, tot_att, tot_unsat, tot_sat, tot_to, true);
    println!("\n=== STAGE 3 FULL COMPLETE ({:.1}s): att={tot_att} SAT={tot_sat} UNSAT={tot_unsat} TO={tot_to} ===", t_all.elapsed().as_secs_f64());
}

fn cmd_lrat_rerun(args: &[String]) {
    let cegar_timeout_ms = parse_flag_value(args, "--cegar-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(30_000);
    let lrat_dir = parse_flag_value(args, "--lrat-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("results/lrat_proofs"));
    fs::create_dir_all(&lrat_dir).ok();
    let catalog = load_catalog();
    let specs: Vec<(&str, &str, usize, usize, usize, bool)> = vec![
        ("N13L46D9", "N13_d9_L45_fix6L", 9, 45, 6, false),
        ("N13L46D9", "N13_d9_L45_fix5L", 9, 45, 5, false),
        ("N13L46D9", "N13_d9_L45_fix4L", 9, 45, 4, false),
        ("N14L52D9", "N14_d9_L51_fix6L_sd", 9, 51, 6, true),
        ("N14L52D9", "N14_d9_L51_fix5L_sd", 9, 51, 5, true),
        ("N14L52D9", "N14_d9_L51_fix4L_sd", 9, 51, 4, true),
        ("N14L51D10", "N14_d10_L50_fix7L_sd", 10, 50, 7, true),
        ("N14L51D10", "N14_d10_L50_fix6L_sd", 10, 50, 6, true),
        ("N14L51D10", "N14_d10_L50_fix5L_sd", 10, 50, 5, true),
        ("N15L56D10", "N15_d10_L55_fix7L", 10, 55, 7, false),
        ("N15L56D10", "N15_d10_L55_fix6L", 10, 55, 6, false),
        ("N16L61D9", "N16_d9_L60_fix6L_sd", 9, 60, 6, true),
        ("N16L61D9", "N16_d9_L60_fix5L_sd", 9, 60, 5, true),
        ("N16L61D9", "N16_d9_L60_fix4L_sd", 9, 60, 4, true),
    ];
    let mut verified = 0usize;
    let mut failed = 0usize;
    for (base_id, tag, depth, max_size, fix_layers, dual_sym) in specs {
        let entry = find_baseline(&catalog, base_id);
        let pref: Vec<Comparator> = entry
            .network
            .layers()
            .into_iter()
            .take(fix_layers)
            .flatten()
            .collect();
        let mut cfg = CegarConfig::new(entry.n, depth);
        cfg.max_size = Some(max_size);
        cfg.prefix = PrefixKind::Custom(pref);
        cfg.dual_symmetric = dual_sym;
        cfg.endgame_adjacent_only = true;
        cfg.initial_seeds = 48;
        cfg.batch_size = 24;
        cfg.round_timeout_ms = (cegar_timeout_ms / 4).max(3_000);
        cfg.portfolio_threads = 16;
        cfg.portfolio_timeout_ms = cegar_timeout_ms;
        cfg.total_timeout_ms = cegar_timeout_ms;
        cfg.certify_unsat_dir = Some(lrat_dir.clone());
        cfg.certify_tag = tag.to_string();

        let res = synthesize_cegar(&cfg);
        let t = &res.telemetry;
        println!(
            "[lrat {tag}] status={:?} lrat_verified={} rnd={} tests={} vars={} cls={} esc={} ms={:.1}",
            res.status, res.lrat_verified, t.cegar_rounds, res.final_test_count, t.vars, t.clauses, t.escalated_to_portfolio, t.total_solve_ms
        );
        if res.status == CegarStatus::Unsat && res.lrat_verified {
            verified += 1;
        } else if res.status == CegarStatus::Unsat {
            failed += 1;
        }
    }
    println!("LRAT RERUN SUMMARY: verified={verified} unverified_unsat={failed}");
}

fn cmd_topo() {
    let topo = CpuTopology::detect();
    println!("{}", topo.summary());
    println!("ccd0_physical={:?}", topo.ccd0_physical());
    println!("ccd1_physical={:?}", topo.ccd1_physical());
    println!("all_physical={:?}", topo.all_physical());
}

fn cmd_batch_lns(args: &[String]) {
    let target_id = parse_flag_value(args, "--target").unwrap_or_else(|| "N17L71D12".to_string());
    let sched_str = parse_flag_value(args, "--sched").unwrap_or_else(|| "flat16".to_string());
    let sched = SchedMode::parse(&sched_str).unwrap_or_else(|| {
        eprintln!("unknown --sched '{sched_str}'");
        process::exit(2);
    });
    let stage1_ms = parse_flag_value(args, "--stage1-ms").and_then(|s| s.parse::<u64>().ok());
    let stage2_ms = parse_flag_value(args, "--stage2-ms").and_then(|s| s.parse::<u64>().ok());
    let win_ms = parse_flag_value(args, "--win-timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(5_000);
    let lpt_sort = !has_flag(args, "--no-lpt");
    let stage2_escalate = !has_flag(args, "--no-escalate");

    let catalog = load_catalog();
    let entry = find_baseline(&catalog, &target_id);
    let net = &entry.network;
    let max_depth = target_depth_constraint(&entry.id);
    let wins = build_lns_windows(net, 0, 14, true, true, max_depth.is_none());
    let items: Vec<LnsWorkItem> = wins
        .iter()
        .enumerate()
        .map(|(idx, (geom, extra))| LnsWorkItem {
            orig_index: idx,
            geom: geom.clone(),
            extra_layers: *extra,
            self_dual: false,
            seed: 0xB47C_0000u64.wrapping_add(idx as u64 * 97),
            priority_hint: estimate_window_difficulty(net, geom, *extra),
        })
        .collect();

    let bcfg = LnsBatchConfig {
        sched,
        sat_workers: 0,
        stage1_timeout_ms: stage1_ms,
        stage2_escalate,
        stage2_threads: 0,
        stage2_timeout_ms: stage2_ms,
        lpt_sort,
        stop_on_first_hit: false,
        base_cfg: LnsConfig {
            mode: LnsMode::ReduceSize { target_drop: 1 },
            encoding: WindowEncoding::Layer,
            max_depth_limit: max_depth,
            initial_seeds: 32,
            batch_size: 16,
            max_cegar_rounds: 30,
            round_timeout_ms: 1_500,
            portfolio_threads: 16,
            portfolio_pin: sched.portfolio_pin(),
            portfolio_timeout_ms: win_ms,
            window_timeout_ms: win_ms,
            use_sym_break: true,
            seed: 0xB47C_0000,
            ..Default::default()
        },
    };
    let br = run_lns_batch(net, &items, &bcfg, None);
    let unsat = br.results.iter().filter(|r| r.status == LnsStatus::Unsat).count();
    let timeout = br.results.iter().filter(|r| r.status == LnsStatus::Timeout).count();
    let improved = br.results.iter().filter(|r| r.status == LnsStatus::Improved).count();
    println!(
        "batch-lns target={target_id} sched={} cpus={:?} windows={} wall={:.1}ms (s1={:.1}ms s2={:.1}ms bar_idle={:.1}ms) unsat={unsat} to={timeout} imp={improved} s1_to={} s2_att={}",
        sched.as_str(),
        br.sat_cpus_used,
        items.len(),
        br.wall_ms,
        br.stage1_wall_ms,
        br.stage2_wall_ms,
        br.barrier_idle_ms,
        br.stage1_timeouts,
        br.stage2_attempted,
    );
    if sched == SchedMode::SplitCcd {
        let topo = CpuTopology::detect();
        let ev_cpus = sched.evolver_cpus(&topo);
        let _aff = ScopedAffinity::new(&ev_cpus);
        let ecfg = EvolverConfig {
            n: net.n,
            target_size: net.size(),
            max_depth,
            threads: ev_cpus.len().max(1),
            time_limit_secs: 1.0,
            seed: 0x5917_CC01,
            diversity_pool_max: 8,
            prune_valid: true,
            stop_on_first_valid: false,
            ..Default::default()
        };
        let eres = sorter_hunter_walk(std::slice::from_ref(net), &ecfg, 2);
        println!(
            "split-ccd evolver smoke: steps={} pool={}",
            eres.stats.total_steps,
            eres.pool.len()
        );
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: campaign <bench|audit|probe-lns|smoke-w3|stage2|wave3|stage3|stage3-full|lrat-rerun|topo|batch-lns> [options]");
        process::exit(2);
    }
    match args[0].as_str() {
        "bench" => cmd_bench(),
        "audit" => cmd_audit(&args[1..]),
        "probe-lns" => cmd_probe_lns(&args[1..]),
        "smoke-w3" => cmd_smoke_w3(),
        "stage2" => cmd_stage2(&args[1..]),
        "wave3" => cmd_wave3(&args[1..]),
        "stage3" => cmd_stage3(&args[1..]),
        "stage3-full" => cmd_stage3_full(&args[1..]),
        "lrat-rerun" => cmd_lrat_rerun(&args[1..]),
        "topo" => cmd_topo(),
        "batch-lns" => cmd_batch_lns(&args[1..]),
        other => {
            eprintln!("unknown subcommand: {other}");
            process::exit(2);
        }
    }
}
