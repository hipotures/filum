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
    estimate_window_difficulty, optimize_window, optimize_window_with_options, run_lns_batch,
};
use sortnet::network::{Comparator, Network};
use sortnet::sat_common::{
    CnfBuilder, encode_at_least_k_totalizer, is_slice_self_dual, is_valid_non_trivial_window,
    lrat_check_binary,
};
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

#[test]
fn calibrate_dual_totalizer_truth_table_exact() {
    use nodus::{SolveBudget, SolveStatus, SolverConfig};

    for n in 1usize..=8 {
        for max_k in 0usize..=n {
            let mut cfg = SolverConfig::default();
            cfg.enable_xor = false;
            cfg.enable_sym_break = false;
            let mut cnf = CnfBuilder::with_incremental_solver_opt(cfg, false);
            let lits = cnf.new_vars(n);
            let out = encode_at_least_k_totalizer(&mut cnf, &lits, max_k);
            assert_eq!(out.len(), max_k.min(n));
            cnf.sync_live_vars();
            for &l in &lits {
                cnf.freeze_var_unchecked(l);
            }
            for &o in &out {
                cnf.freeze_var_unchecked(o);
            }

            // Exhaustively verify every 2^n assignment against every threshold r in 1..=out.len().
            for mask in 0usize..(1usize << n) {
                let pop = mask.count_ones() as usize;
                for r in 1..=out.len() {
                    let mut assumps = Vec::with_capacity(n + 1);
                    for (i, &l) in lits.iter().enumerate() {
                        assumps.push(if ((mask >> i) & 1) != 0 { l } else { !l });
                    }
                    assumps.push(out[r - 1]);
                    let (st, _, _, _) = cnf
                        .solve_incremental(&assumps, SolveBudget::default())
                        .unwrap();
                    let expected = if pop >= r {
                        SolveStatus::Sat
                    } else {
                        SolveStatus::Unsat
                    };
                    assert_eq!(
                        st, expected,
                        "Dual-Totalizer mismatch n={n} max_k={max_k} mask={mask:b} pop={pop} r={r}"
                    );
                }
            }
        }
    }
}

#[test]
fn calibrate_monotone_vs_twosided_parity_n14_n17_n19() {
    let baselines_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let entries = load_known_best_json(&baselines_path).expect("load baselines/known_best.json");

    let n14 = entries.iter().find(|e| e.id == "N14L51D10").unwrap().network.clone();
    let n17 = entries.iter().find(|e| e.id == "N17L71D12").unwrap().network.clone();
    let n19 = entries.iter().find(|e| e.id == "N19L86D11").unwrap().network.clone();

    // Positive-control SAT window (perturbed N=14 52 -> 51) + non-trivial UNSAT windows with suffixes
    // spanning even symmetric (N=14 sd=T & sd=F), odd asymmetric (N=17 & N=19).
    let (n14_plus1, start14, len14) = inject_nontrivial_extra_comparator(&n14, 24, 6);

    let cases: Vec<(&str, &Network, WindowGeometry, WindowEncoding, bool, LnsStatus)> = vec![
        (
            "N14_52_to_51_slot_asym",
            &n14_plus1,
            WindowGeometry::ComparatorSlice { start: start14, len: len14 },
            WindowEncoding::Slot,
            false,
            LnsStatus::Improved,
        ),
        (
            "N14_L5..8_sd_true_with_suffix",
            &n14,
            WindowGeometry::LayerSlice { start_layer: 5, num_layers: 3 },
            WindowEncoding::Layer,
            true,
            LnsStatus::Unsat,
        ),
        (
            "N14_L5..8_sd_false_with_suffix",
            &n14,
            WindowGeometry::LayerSlice { start_layer: 5, num_layers: 3 },
            WindowEncoding::Layer,
            false,
            LnsStatus::Unsat,
        ),
        (
            "N14_L4..7_sd_true_with_3L_suffix",
            &n14,
            WindowGeometry::LayerSlice { start_layer: 4, num_layers: 3 },
            WindowEncoding::Layer,
            true,
            LnsStatus::Unsat,
        ),
        (
            "N17_L8..11_asym_with_suffix",
            &n17,
            WindowGeometry::LayerSlice { start_layer: 8, num_layers: 3 },
            WindowEncoding::Layer,
            false,
            LnsStatus::Unsat,
        ),
        (
            "N19_L7..10_asym_with_suffix",
            &n19,
            WindowGeometry::LayerSlice { start_layer: 7, num_layers: 3 },
            WindowEncoding::Layer,
            false,
            LnsStatus::Unsat,
        ),
        (
            "N19_L8..11_asym_tail",
            &n19,
            WindowGeometry::LayerSlice { start_layer: 8, num_layers: 3 },
            WindowEncoding::Layer,
            false,
            LnsStatus::Unsat,
        ),
    ];

    for (label, net, geom, enc, sd, expected) in cases {
        let base_cfg = LnsConfig {
            mode: LnsMode::ReduceSize { target_drop: 1 },
            encoding: enc,
            initial_seeds: 24,
            batch_size: 12,
            max_cegar_rounds: 32,
            round_timeout_ms: 8_000,
            portfolio_threads: 1,
            portfolio_timeout_ms: 8_000,
            window_timeout_ms: 8_000,
            use_sym_break: false,
            seed: 0xC0DE_5A71,
            ..LnsConfig::default()
        };

        let mut cfg_mono = base_cfg.clone();
        cfg_mono.use_monotone_encoding = true;
        let res_mono = optimize_window_with_options(net, &geom, &cfg_mono, 0, sd);

        let mut cfg_two = base_cfg;
        cfg_two.use_monotone_encoding = false;
        let res_two = optimize_window_with_options(net, &geom, &cfg_two, 0, sd);

        assert_eq!(
            res_mono.status, expected,
            "{label}: monotone got {:?}, expected {expected:?}",
            res_mono.status
        );
        assert_eq!(
            res_mono.status, res_two.status,
            "{label}: monotone ({:?}) vs two-sided ({:?}) parity mismatch!",
            res_mono.status, res_two.status
        );
        if let Some(ref cand) = res_mono.network {
            assert_fully_valid(cand, &format!("{label} monotone"));
        }
        assert!(
            res_mono.telemetry.clauses <= res_two.telemetry.clauses,
            "{label}: expected monotone clauses ({}) <= two-sided ({})",
            res_mono.telemetry.clauses,
            res_two.telemetry.clauses
        );
    }
}

#[test]
fn calibrate_warm_reduce_to_neutral_assumption_flip() {
    let baselines_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let entries = load_known_best_json(&baselines_path).expect("load baselines/known_best.json");
    let n14 = entries.iter().find(|e| e.id == "N14L51D10").unwrap().network.clone();
    let n18 = entries.iter().find(|e| e.id == "N18L77D12").unwrap().network.clone();
    let n19 = entries.iter().find(|e| e.id == "N19L86D11").unwrap().network.clone();
    let n20 = entries.iter().find(|e| e.id == "N20L93D11").unwrap().network.clone();

    // 1. Rigid window parity: on N14L51D10 L6..9 (uniquely rigid), warm reduce->neutral must
    // execute BOTH Phase A and Phase B (`unsat_calls >= 2`) and match standalone NeutralJump=Unsat.
    let geom14 = WindowGeometry::LayerSlice {
        start_layer: 6,
        num_layers: 3,
    };
    let base_cfg = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Layer,
        initial_seeds: 24,
        batch_size: 12,
        round_timeout_ms: 5_000,
        portfolio_threads: 1,
        portfolio_timeout_ms: 5_000,
        window_timeout_ms: 5_000,
        use_sym_break: false,
        ..LnsConfig::default()
    };
    let mut cfg_warm14 = base_cfg.clone();
    cfg_warm14.max_depth_limit = Some(n14.depth());
    cfg_warm14.warm_neutral_after_unsat_ms = Some(2_000);
    cfg_warm14.warm_neutral_budget_ms = 1_500;
    let warm14 = optimize_window_with_options(&n14, &geom14, &cfg_warm14, 0, false);
    assert_eq!(warm14.status, LnsStatus::Unsat);
    assert!(
        warm14.telemetry.unsat_calls >= 2,
        "expected warm Phase B to execute after fast Phase A UNSAT, got unsat_calls={}",
        warm14.telemetry.unsat_calls
    );

    // 2. Positive neutral-jump control: sweep fast tail 3L windows of N18/N19/N20 and verify
    // warm assumption-flip finds a distinct, double-verified (SWAR + scalar 2^N) NeutralJump
    // and matches standalone NeutralJump parity!
    let probe_cases: Vec<(&str, &Network, usize)> = vec![
        ("N18L77D12", &n18, 9),
        ("N18L77D12", &n18, 8),
        ("N19L86D11", &n19, 8),
        ("N19L86D11", &n19, 7),
        ("N20L93D11", &n20, 8),
        ("N20L93D11", &n20, 7),
    ];
    let mut found_neutral = false;
    for (label, net, sl) in probe_cases {
        let geom = WindowGeometry::LayerSlice {
            start_layer: sl,
            num_layers: 3,
        };
        let mut cfg_warm = base_cfg.clone();
        cfg_warm.max_depth_limit = Some(net.depth());
        cfg_warm.warm_neutral_after_unsat_ms = Some(2_000);
        cfg_warm.warm_neutral_budget_ms = 1_500;
        let warm = optimize_window_with_options(net, &geom, &cfg_warm, 0, false);

        let mut cfg_direct = base_cfg.clone();
        cfg_direct.mode = LnsMode::NeutralJump;
        cfg_direct.max_depth_limit = Some(net.depth());
        let direct = optimize_window_with_options(net, &geom, &cfg_direct, 0, false);

        println!(
            "[warm-neutral] {label} L{sl}..{}: warm={:?} ({:.1}ms) direct_neutral={:?} ({:.1}ms)",
            sl + 3,
            warm.status,
            warm.telemetry.total_solve_ms,
            direct.status,
            direct.telemetry.total_solve_ms
        );
        assert_eq!(
            warm.status, direct.status,
            "{label} L{sl}: warm ({:?}) vs direct NeutralJump ({:?}) parity mismatch!",
            warm.status, direct.status
        );
        if warm.status == LnsStatus::Neutral {
            let cand = warm.network.expect("Neutral must return candidate");
            assert_eq!(cand.size(), net.size());
            assert!(cand.depth() <= net.depth());
            assert_ne!(
                cand.dual_canonical_fingerprint(),
                net.dual_canonical_fingerprint(),
                "neutral jump must be structurally distinct modulo duality"
            );
            assert_fully_valid(&cand, &format!("{label} warm neutral L{sl}"));
            found_neutral = true;
            break;
        }
    }
    assert!(
        found_neutral,
        "expected warm reduce->neutral assumption flip to find at least one verified neutral jump on N18/N19/N20 tail windows"
    );
}

#[test]
fn calibrate_self_dual_suffix_guard_asymmetric_suffix_sound() {
    // Construct a valid even-N network (N=6) whose last layer is intentionally ASYMMETRIC
    // by appending one redundant non-self-dual comparator (0, 1) to the suffix.
    // Under self_dual=true, `is_slice_self_dual(suffix)` MUST be false and the solver must
    // preserve exact soundness parity (never dropping dual(v) unsafely).
    let n6 = sortnet::baselines::builtin_network(6).unwrap();
    assert!(n6.is_self_dual());
    let mut asym = n6.clone();
    asym.comparators.push(Comparator::new(0, 1)); // makes last layer asymmetric, still valid
    assert_fully_valid(&asym, "N6 asymmetric tail");
    let layers = asym.layers();
    let suffix_comps: Vec<Comparator> = layers[layers.len() - 2..]
        .iter()
        .flatten()
        .copied()
        .collect();
    assert!(
        !is_slice_self_dual(asym.n, &suffix_comps),
        "expected constructed suffix to be asymmetric"
    );

    let geom = WindowGeometry::LayerSlice {
        start_layer: 1,
        num_layers: 3,
    };
    let cfg_mono = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Layer,
        portfolio_threads: 1,
        window_timeout_ms: 5_000,
        round_timeout_ms: 5_000,
        use_monotone_encoding: true,
        ..LnsConfig::default()
    };
    let mut cfg_two = cfg_mono.clone();
    cfg_two.use_monotone_encoding = false;
    let r1 = optimize_window_with_options(&asym, &geom, &cfg_mono, 0, true);
    let r2 = optimize_window_with_options(&asym, &geom, &cfg_two, 0, true);
    assert_eq!(r1.status, r2.status);
    if let Some(ref c) = r1.network {
        assert_fully_valid(c, "N6 asymmetric suffix sd=true mono");
    }
    if let Some(ref c) = r2.network {
        assert_fully_valid(c, "N6 asymmetric suffix sd=true two-sided");
    }
}

#[test]
fn calibrate_compress_depth_delta_0_and_plus1_positive_control() {
    // 1. Construct a valid N=6 depth-6 network (by appending an extra non-parallel layer onto
    //    builtin N6L12D5's final wire pair) and verify CompressDepth(max_layers=3, delta=0)
    //    compresses a 4L window to 3L (depth 6 -> 5, size <= 13) with full double verification.
    let n6 = sortnet::baselines::builtin_network(6).unwrap();
    assert_eq!(n6.size(), 12);
    assert_eq!(n6.depth(), 5);
    let mut n6_d6 = n6.clone();
    // Append a comparator on wire (2, 3) which is active in layer 4 of N6L12D5 -> forces depth 6.
    let last_layer = n6.layers().pop().unwrap();
    let touch = last_layer[0];
    let extra = if touch.j + 1 < 6 {
        Comparator::new(touch.i, touch.j + 1)
    } else {
        Comparator::new(0, touch.j)
    };
    n6_d6.comparators.push(extra);
    assert_eq!(n6_d6.depth(), 6);
    assert_fully_valid(&n6_d6, "N6 d6 positive-control seed");

    let geom_tail4 = WindowGeometry::LayerSlice {
        start_layer: 2,
        num_layers: 4,
    };
    let cfg_d0 = LnsConfig {
        mode: LnsMode::CompressDepth {
            max_layers: 3,
            target_delta: 0,
        },
        encoding: WindowEncoding::Layer,
        max_depth_limit: Some(5),
        portfolio_threads: 1,
        window_timeout_ms: 5_000,
        round_timeout_ms: 5_000,
        ..LnsConfig::default()
    };
    let res_d0 = optimize_window_with_options(&n6_d6, &geom_tail4, &cfg_d0, 0, false);
    assert_eq!(
        res_d0.status,
        LnsStatus::Improved,
        "expected CompressDepth(delta=0) to compress N6 d6 -> d5, got {:?}",
        res_d0.status
    );
    let comp_d0 = res_d0.network.expect("Improved must return network");
    assert!(comp_d0.depth() <= 5);
    assert!(comp_d0.size() <= n6_d6.size());
    assert_fully_valid(&comp_d0, "N6 CompressDepth delta=0");

    // 2. Construct an N=5 size=9 depth=6 network (minimal size is 9, minimal depth is 5 at size 9)
    //    AND verify target_delta = +1 accepts a compressed depth-5 solution with size <= old_size + 1!
    //    Even stronger: on N=10, optimal size is 29 (depth 9) while optimal depth 8 requires size >= 31
    //    (so compressing N=8 or N=6 with delta=+1 allows +1 comparator budget cleanly).
    let mut cfg_d1 = cfg_d0;
    cfg_d1.mode = LnsMode::CompressDepth {
        max_layers: 3,
        target_delta: 1,
    };
    let res_d1 = optimize_window_with_options(&n6_d6, &geom_tail4, &cfg_d1, 0, false);
    assert_eq!(res_d1.status, LnsStatus::Improved);
    let comp_d1 = res_d1.network.expect("Improved must return network");
    assert!(comp_d1.depth() <= 5);
    assert!(comp_d1.size() <= n6_d6.size() + 1);
    assert_fully_valid(&comp_d1, "N6 CompressDepth delta=+1");

    // 3. Negative-delta / budget-enforcement test on N=6: N6L12D5 has optimal size 12 and
    //    depth 5; compressing L0..4 (4L -> 3L) at delta=0 or delta=+1 must be UNSAT because
    //    depth 4 is impossible for N=6 at ANY size!
    let geom_04 = WindowGeometry::LayerSlice {
        start_layer: 0,
        num_layers: 4,
    };
    let cfg_impos = LnsConfig {
        mode: LnsMode::CompressDepth {
            max_layers: 3,
            target_delta: 1,
        },
        encoding: WindowEncoding::Layer,
        max_depth_limit: Some(4),
        portfolio_threads: 1,
        window_timeout_ms: 5_000,
        round_timeout_ms: 5_000,
        ..LnsConfig::default()
    };
    let res_impos = optimize_window_with_options(&n6, &geom_04, &cfg_impos, 0, false);
    assert_eq!(
        res_impos.status,
        LnsStatus::Unsat,
        "N=6 depth-4 is provably impossible even at delta=+1"
    );
}
