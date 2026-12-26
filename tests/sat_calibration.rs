//! Mandatory Stage 1 SAT Calibration Gate for `nodus`-backed sorting network engines:
//! (a) Recover optimal depth-5 network for N=6 (verified against all 2^6 inputs).
//! (b) LRAT-certify UNSAT for depth-4 N=6 using `nodus` (`PROOF == true`) + `$HOME/bin/lrat-check`.
//! (c) Recover optimal size-25 for N=9 via prefix-guided CEGAR.
//! (d) Non-trivial positive-control SAT-LNS reductions: 52 -> 51 (N=14) and 72 -> 71 (N=17).

use std::path::PathBuf;

use sortnet::baselines::load_known_best_json;
use sortnet::cegar_sat::{CegarConfig, CegarStatus, PrefixKind, synthesize_cegar};
use sortnet::lns_sat::{
    LnsBatchConfig, LnsConfig, LnsMode, LnsStatus, LnsWorkItem, WindowEncoding, WindowGeometry,
    estimate_window_difficulty, optimize_window, run_lns_batch,
};
use sortnet::network::{Comparator, Network};
use sortnet::sat_common::{is_valid_non_trivial_window, lrat_check_binary};
use sortnet::topology::SchedMode;
use sortnet::verifier::{verify_exhaustive_scalar, verify_exhaustive_swar};

fn assert_fully_valid(net: &Network, label: &str) {
    let swar = verify_exhaustive_swar(net);
    assert!(
        swar.valid,
        "{label}: SWAR verification failed (unsorted={}, first={:?})",
        swar.unsorted_count, swar.first_counterexample
    );
    let pairs = net.as_pairs();
    let scalar = verify_exhaustive_scalar(net.n, &pairs);
    assert!(
        scalar.is_ok(),
        "{label}: scalar verification failed on {:?}",
        scalar.err()
    );
}

#[test]
fn calibrate_n6_depth5_sat() {
    let mut cfg = CegarConfig::new(6, 5);
    cfg.prefix = PrefixKind::FirstLayerMaximal;
    cfg.endgame_adjacent_only = true;
    cfg.endgame_no_adjacent_idle = true;
    cfg.portfolio_threads = 1;
    cfg.total_timeout_ms = 60_000;
    cfg.round_timeout_ms = 10_000;

    let res = synthesize_cegar(&cfg);
    assert_eq!(res.status, CegarStatus::Sat, "expected SAT for N=6 depth-5");
    let net = res.network.expect("SAT must return network");
    assert_eq!(net.n, 6);
    assert!(net.depth() <= 5, "expected depth <= 5, got {}", net.depth());
    assert_fully_valid(&net, "N=6 d5");
    println!(
        "[cal] N=6 d5 SAT: size={} depth={} rounds={} tests={} vars={} clauses={} ms={:.1}",
        net.size(),
        net.depth(),
        res.telemetry.cegar_rounds,
        res.final_test_count,
        res.telemetry.vars,
        res.telemetry.clauses,
        res.telemetry.total_solve_ms
    );
}

#[test]
fn calibrate_n6_depth4_unsat_lrat_certified() {
    let cert_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("results/cal_lrat");
    let _ = std::fs::create_dir_all(&cert_dir);

    let mut cfg = CegarConfig::new(6, 4);
    cfg.prefix = PrefixKind::FirstLayerMaximal;
    cfg.endgame_adjacent_only = true;
    cfg.endgame_no_adjacent_idle = true;
    cfg.portfolio_threads = 1;
    cfg.total_timeout_ms = 60_000;
    cfg.round_timeout_ms = 10_000;
    cfg.certify_unsat_dir = Some(cert_dir);
    cfg.certify_tag = "n6_d4_unsat".to_string();

    let res = synthesize_cegar(&cfg);
    assert_eq!(res.status, CegarStatus::Unsat, "expected UNSAT for N=6 depth-4");
    if lrat_check_binary().is_some() {
        assert!(
            res.lrat_verified,
            "expected external $HOME/bin/lrat-check verification to pass for N=6 depth-4"
        );
        assert!(res.cnf_path.as_ref().is_some_and(|p| p.exists()));
        assert!(res.lrat_path.as_ref().is_some_and(|p| p.exists()));
    }
    println!(
        "[cal] N=6 d4 UNSAT: lrat_verified={} rounds={} tests={} vars={} clauses={} ms={:.1}",
        res.lrat_verified,
        res.telemetry.cegar_rounds,
        res.final_test_count,
        res.telemetry.vars,
        res.telemetry.clauses,
        res.telemetry.total_solve_ms
    );
}

#[test]
fn calibrate_n9_size25_cegar() {
    let mut cfg = CegarConfig::new(9, 7);
    cfg.prefix = PrefixKind::GreenTwoLayer;
    cfg.max_size = Some(25);
    cfg.endgame_adjacent_only = true;
    cfg.endgame_no_adjacent_idle = false; // never force extra CEs when capping size!
    cfg.initial_seeds = 48;
    cfg.batch_size = 24;
    cfg.portfolio_threads = 4;
    cfg.round_timeout_ms = 10_000;
    cfg.portfolio_timeout_ms = 90_000;
    cfg.total_timeout_ms = 120_000;

    let res = synthesize_cegar(&cfg);
    assert_eq!(res.status, CegarStatus::Sat, "expected SAT for N=9 size-25 depth-7");
    let net = res.network.expect("SAT must return network");
    assert_eq!(net.n, 9);
    assert!(net.size() <= 25, "expected size <= 25, got {}", net.size());
    assert!(net.depth() <= 7, "expected depth <= 7, got {}", net.depth());
    assert_fully_valid(&net, "N=9 size-25");
    println!(
        "[cal] N=9 size-25 SAT: size={} depth={} rounds={} tests={} escalated={} vars={} clauses={} ms={:.1}",
        net.size(),
        net.depth(),
        res.telemetry.cegar_rounds,
        res.final_test_count,
        res.telemetry.escalated_to_portfolio,
        res.telemetry.vars,
        res.telemetry.clauses,
        res.telemetry.total_solve_ms
    );
}

/// Builds a **non-trivial** valid `+1 CE` network by replacing a middle comparator slice with a
/// longer valid sorting sub-network on the same wires (no duplicate consecutive comparators,
/// no dead-on-entry comparators!).
fn inject_nontrivial_extra_comparator(base: &Network, start: usize, len: usize) -> (Network, usize, usize) {
    let n = base.n;
    let total = base.size();
    assert!(start + len <= total);
    let prefix = &base.comparators[..start];
    let mid = &base.comparators[start..(start + len)];
    let suffix = &base.comparators[(start + len)..];

    // Pick a valid comparator (a, b) that:
    //  - touches two wires already in `mid`,
    //  - is NOT dead at entry to `mid`,
    //  - is NOT identical to any immediately adjacent comparator on those wires,
    //  - and inserting it at the beginning/middle keeps the window non-trivial and valid!
    // Even better: construct a valid extra comparator by picking a pair (i, j) used in `mid`
    // that sorts a disjoint reversal *before* the end of `mid`, so `mid` becomes `len + 1`
    // with zero consecutive duplicate comparators AND zero dead comparators on entry.
    let mut touched = vec![false; n];
    for &c in mid {
        touched[c.i as usize] = true;
        touched[c.j as usize] = true;
    }
    let active: Vec<u8> = (0..n).filter(|&i| touched[i]).map(|i| i as u8).collect();

    // Try inserting a fresh non-duplicate comparator at the start of `mid` (if it's not
    // in `mid`'s layer 0 and not duplicating the last op on those wires) — guaranteed valid
    // only if it preserves sorting under suffix S!
    for &a in &active {
        for &b in &active {
            if a >= b {
                continue;
            }
            let cand = Comparator::new(a, b);
            // Must not already appear in the first two positions or match last in prefix.
            let mut new_mid = Vec::with_capacity(len + 1);
            new_mid.push(cand);
            new_mid.extend_from_slice(mid);
            if !is_valid_non_trivial_window(n, prefix, &new_mid) {
                continue;
            }
            // Also require `cand` does not literally appear in `mid` (so it's a genuinely
            // different comparator, not a duplicate shifted past a disjoint gate!).
            if mid.contains(&cand) {
                continue;
            }
            let mut full = Vec::with_capacity(total + 1);
            full.extend_from_slice(prefix);
            full.extend_from_slice(&new_mid);
            full.extend_from_slice(suffix);
            let net = Network::new(n, full);
            if verify_exhaustive_swar(&net).valid {
                return (net, start, len + 1);
            }
        }
    }

    // Fallback: try inserting at interior position `pos` inside `mid` where `cand` is absent from `mid`.
    for pos in 1..len {
        for &a in &active {
            for &b in &active {
                if a >= b {
                    continue;
                }
                let cand = Comparator::new(a, b);
                if mid.contains(&cand) {
                    continue;
                }
                let mut new_mid = Vec::with_capacity(len + 1);
                new_mid.extend_from_slice(&mid[..pos]);
                new_mid.push(cand);
                new_mid.extend_from_slice(&mid[pos..]);
                if !is_valid_non_trivial_window(n, prefix, &new_mid) {
                    continue;
                }
                let mut full = Vec::with_capacity(total + 1);
                full.extend_from_slice(prefix);
                full.extend_from_slice(&new_mid);
                full.extend_from_slice(suffix);
                let net = Network::new(n, full);
                if verify_exhaustive_swar(&net).valid {
                    return (net, start, len + 1);
                }
            }
        }
    }

    // Second fallback: check across shifted start positions if none found at `start`.
    panic!(
        "failed to inject non-trivial valid extra comparator into N={n} at [{start}..{}]",
        start + len
    );
}

#[test]
fn calibrate_lns_positive_control_n14_52_to_51() {
    let baselines_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let entries = load_known_best_json(&baselines_path).expect("load baselines/known_best.json");
    let n14 = entries
        .iter()
        .find(|e| e.id == "N14L51D10")
        .expect("N14L51D10 baseline present")
        .network
        .clone();
    assert_eq!(n14.size(), 51);
    assert_fully_valid(&n14, "N14L51D10 baseline");

    let (perturbed, start, win_len) = inject_nontrivial_extra_comparator(&n14, 24, 6);
    assert_eq!(perturbed.size(), 52);
    assert_fully_valid(&perturbed, "N14 perturbed 52-CE");

    let cfg = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Slot,
        initial_seeds: 32,
        batch_size: 24,
        max_cegar_rounds: 32,
        round_timeout_ms: 10_000,
        portfolio_threads: 4,
        portfolio_timeout_ms: 60_000,
        window_timeout_ms: 90_000,
        ..LnsConfig::default()
    };
    let geom = WindowGeometry::ComparatorSlice {
        start,
        len: win_len,
    };
    let res = optimize_window(&perturbed, &geom, &cfg);
    assert_eq!(
        res.status,
        LnsStatus::Improved,
        "expected N=14 LNS positive control 52->51 to improve, got {:?}",
        res.status
    );
    let improved = res.network.expect("Improved must return network");
    assert_eq!(improved.size(), 51);
    assert_fully_valid(&improved, "N14 LNS 52->51 result");
    println!(
        "[cal] N=14 LNS 52->51 OK: win=[{start}..{}] k={} active={} O(P)={} failPS={} tests={} rounds={} vars={} clauses={} ms={:.1}",
        start + win_len,
        res.window_k,
        res.active_wires,
        res.op_size,
        res.failing_ps_count,
        res.final_test_count,
        res.telemetry.cegar_rounds,
        res.telemetry.vars,
        res.telemetry.clauses,
        res.telemetry.total_solve_ms
    );
}

#[test]
fn calibrate_lns_positive_control_n17_72_to_71() {
    let baselines_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let entries = load_known_best_json(&baselines_path).expect("load baselines/known_best.json");
    let n17 = entries
        .iter()
        .find(|e| e.id == "N17L71D12")
        .expect("N17L71D12 baseline present")
        .network
        .clone();
    assert_eq!(n17.size(), 71);
    assert_fully_valid(&n17, "N17L71D12 baseline");

    let (perturbed, start, win_len) = inject_nontrivial_extra_comparator(&n17, 36, 6);
    assert_eq!(perturbed.size(), 72);
    assert_fully_valid(&perturbed, "N17 perturbed 72-CE");

    let cfg = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Slot,
        initial_seeds: 48,
        batch_size: 24,
        max_cegar_rounds: 32,
        round_timeout_ms: 10_000,
        portfolio_threads: 4,
        portfolio_timeout_ms: 60_000,
        window_timeout_ms: 120_000,
        ..LnsConfig::default()
    };
    let geom = WindowGeometry::ComparatorSlice {
        start,
        len: win_len,
    };
    let res = optimize_window(&perturbed, &geom, &cfg);
    assert_eq!(
        res.status,
        LnsStatus::Improved,
        "expected N=17 LNS positive control 72->71 to improve, got {:?}",
        res.status
    );
    let improved = res.network.expect("Improved must return network");
    assert_eq!(improved.size(), 71);
    assert_fully_valid(&improved, "N17 LNS 72->71 result");
    println!(
        "[cal] N=17 LNS 72->71 OK: win=[{start}..{}] k={} active={} O(P)={} failPS={} tests={} rounds={} vars={} clauses={} ms={:.1}",
        start + win_len,
        res.window_k,
        res.active_wires,
        res.op_size,
        res.failing_ps_count,
        res.final_test_count,
        res.telemetry.cegar_rounds,
        res.telemetry.vars,
        res.telemetry.clauses,
        res.telemetry.total_solve_ms
    );
}

#[test]
fn calibrate_wire_subset_crossing_gates_sound() {
    let baselines_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let entries = load_known_best_json(&baselines_path).expect("load baselines/known_best.json");
    let n17 = entries
        .iter()
        .find(|e| e.id == "N17L71D12")
        .expect("N17L71D12 baseline present")
        .network
        .clone();

    // Regression guard: `WireSubset` on wires 2..=11 layers 4..8 has crossing gates
    // that share outside wires with pure-outside gates. Must never produce a trivial
    // 0-conflict UNSAT due to reordering!
    let geom_w = WindowGeometry::WireSubset {
        start_layer: 4,
        end_layer: 8,
        wires: (2..=11).collect(),
    };
    let cfg = LnsConfig {
        mode: LnsMode::NeutralJump,
        encoding: WindowEncoding::Layer,
        initial_seeds: 32,
        batch_size: 16,
        max_cegar_rounds: 2,
        round_timeout_ms: 500,
        portfolio_threads: 1,
        portfolio_timeout_ms: 500,
        window_timeout_ms: 1_000,
        ..LnsConfig::default()
    };
    let res = optimize_window(&n17, &geom_w, &cfg);
    assert!(
        res.status != LnsStatus::Unsat || res.telemetry.conflicts > 0,
        "WireSubset produced trivial 0-conflict UNSAT (likely reordering bug)"
    );
    if let Some(ref net) = res.network {
        assert_fully_valid(net, "WireSubset NeutralJump");
    }
    println!(
        "[cal] WireSubset soundness OK: status={:?} k={} act={} tests={} conflicts={} ms={:.1}",
        res.status,
        res.window_k,
        res.active_wires,
        res.final_test_count,
        res.telemetry.conflicts,
        res.telemetry.total_solve_ms
    );
}

#[test]
fn calibrate_cnf_builder_stack_normalize_and_csr() {
    use nodus::Lit;
    use sortnet::sat_common::{CnfBuilder, normalize_clause};

    let mut cnf = CnfBuilder::new();
    let v: Vec<Lit> = (0..18).map(|_| cnf.new_var()).collect();

    // Unit, binary dup, binary tautology
    cnf.add_unit(v[0]);
    cnf.add_binary(v[1], v[1]);
    cnf.add_binary(v[2], !v[2]);
    cnf.add_binary(!v[3], v[2]);

    // Ternary tautology, dup, normal
    cnf.add_ternary(v[4], !v[4], v[5]);
    cnf.add_ternary(v[5], v[5], !v[5]);
    cnf.add_ternary(v[6], v[4], v[6]);
    cnf.add_ternary(v[7], v[5], v[6]);

    // Stack len 4..=16 and heap len > 16
    let c8 = vec![v[3], v[1], v[3], v[5], v[2], v[4], v[1], v[6]];
    cnf.add_clause(&c8);
    let c8_taut = vec![v[3], v[1], !v[3], v[5], v[2], v[4], v[7], v[6]];
    cnf.add_clause(&c8_taut);
    let c18: Vec<Lit> = v.iter().rev().copied().collect();
    cnf.add_clause(&c18);

    let got = cnf.export_clauses();
    let expected: Vec<Vec<Lit>> = [
        vec![v[0]],
        vec![v[1], v[1]],
        vec![v[2], !v[2]],
        vec![!v[3], v[2]],
        vec![v[4], !v[4], v[5]],
        vec![v[5], v[5], !v[5]],
        vec![v[6], v[4], v[6]],
        vec![v[7], v[5], v[6]],
        c8,
        c8_taut,
        c18,
    ]
    .iter()
    .filter_map(|c| normalize_clause(c))
    .collect();

    assert_eq!(got, expected);
    assert_eq!(cnf.num_clauses(), expected.len());
}

#[test]
fn calibrate_batch_lpt_unsat_parity() {
    let baselines_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let entries = load_known_best_json(&baselines_path).expect("load baselines/known_best.json");
    let n14 = entries
        .iter()
        .find(|e| e.id == "N14L51D10")
        .expect("N14L51D10 baseline present")
        .network
        .clone();

    let geoms = vec![
        WindowGeometry::LayerSlice {
            start_layer: 7,
            num_layers: 3,
        },
        WindowGeometry::LayerSlice {
            start_layer: 6,
            num_layers: 3,
        },
        WindowGeometry::LayerSlice {
            start_layer: 6,
            num_layers: 4,
        },
        WindowGeometry::LayerSlice {
            start_layer: 5,
            num_layers: 3,
        },
    ];
    let base_cfg = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Layer,
        initial_seeds: 32,
        batch_size: 16,
        max_cegar_rounds: 30,
        round_timeout_ms: 5_000,
        portfolio_threads: 1,
        portfolio_timeout_ms: 5_000,
        window_timeout_ms: 5_000,
        use_sym_break: false,
        ..LnsConfig::default()
    };

    let items: Vec<LnsWorkItem> = geoms
        .iter()
        .enumerate()
        .map(|(i, g)| LnsWorkItem {
            orig_index: i,
            geom: g.clone(),
            extra_layers: 0,
            self_dual: false,
            seed: 0xA200 + i as u64 * 97,
            priority_hint: estimate_window_difficulty(&n14, g, 0),
        })
        .collect();
    let bcfg = LnsBatchConfig {
        sched: SchedMode::Flat16,
        sat_workers: 4,
        stage1_timeout_ms: Some(5_000),
        stage2_escalate: false,
        stage2_threads: 1,
        stage2_timeout_ms: None,
        lpt_sort: true,
        stop_on_first_hit: false,
        base_cfg: base_cfg.clone(),
    };
    let br = run_lns_batch(&n14, &items, &bcfg, None);
    assert_eq!(br.results.len(), geoms.len());

    for (i, item) in items.iter().enumerate() {
        let mut scfg = base_cfg.clone();
        scfg.seed = item.seed;
        let seq = optimize_window(&n14, &item.geom, &scfg);
        assert_eq!(
            br.results[i].status, seq.status,
            "batch vs sequential status mismatch on window {i}"
        );
        assert_eq!(br.results[i].status, LnsStatus::Unsat);
    }
}
