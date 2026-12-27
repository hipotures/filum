//! Wave 2 strict, deterministic soundness integration tests (`P4a`, `P4b`, `P4c`).
//!
//! Stage 2 covers:
//! - `P4a`: External Knuth TAOCP 5.3.4 Ex. 16 suffix permutation orbit `{S_π}`:
//!   algebraic equivalence on all `2^n` inputs, verified `n=4` strict `-1` reachability
//!   counterexample (`6 -> 5, d4 -> d3`), real-tail orbit counts on `N18`/`N20`,
//!   and `self_dual=true` safety when `S_π` is asymmetric.
//! - `P4b`: 4D MAP-Elites descriptor determinism, dual-invariance, speed budget,
//!   neutral-jump ingestion & single-flight `basins_consumed` accounting, and
//!   `N20 -> N19` single-wire projection watcher soundness (strictly in temp dirs).
//! - `P4c`: End-to-end positive-control test of live `split-ccd` marathon
//!   `CompressDepth` (`δ = 0` and `δ = +1`).

use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::Instant;

use filum::baselines::{builtin_network, load_known_best_json};
use filum::cegar_select::CegarSelector;
use filum::lns_sat::{
    LateConeConfig, LnsConfig, LnsMode, LnsStatus, WindowEncoding, WindowGeometry,
    count_wire_subset_crossings, generate_late_wire_cones, optimize_window_with_options,
    optimize_window_with_selector, optimize_window_with_suffix_override,
};
use filum::marathon::{
    MapElitesArchive, MarathonConfig, MarathonMode, MarathonP5Options, MarathonTarget,
    SelfDualPolicy, build_marathon_windows_for_mode, build_marathon_windows_full,
    check_single_wire_projections, compute_map_elites_descriptor, is_marathon_improvement,
    map_elites_capacity_for_n, run_split_ccd_marathon, should_run_n20_projection_watch,
    verify_record_double,
};
use filum::network::{
    Comparator, Network, apply_comparators_u32, apply_perm_u32, canonicalize_suffix_slice,
    compute_depth, compute_layers, enumerate_suffix_orbit, is_identity_perm,
    push_perm_through_suffix,
};
use filum::sat_common::is_slice_self_dual;
use filum::telemetry::{A2Runtime, VisualisPublisher};
use filum::verifier::{verify_exhaustive_scalar, verify_exhaustive_swar};

fn assert_double_valid(net: &Network, label: &str) {
    let swar = verify_exhaustive_swar(net);
    assert!(
        swar.valid,
        "{label}: SWAR 2^N failed (unsorted={}, first={:?})",
        swar.unsorted_count, swar.first_counterexample
    );
    let scalar = verify_exhaustive_scalar(net.n, &net.as_pairs());
    assert!(
        scalar.is_ok(),
        "{label}: scalar 2^N failed on {:?}",
        scalar.err()
    );
    let rep = verify_record_double(net);
    assert!(rep.valid, "{label}: verify_record_double failed: {:?}", rep.error);
}

fn load_baseline(id: &str) -> Network {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let entries = load_known_best_json(&path).expect("load baselines/known_best.json");
    entries
        .into_iter()
        .find(|e| e.id == id)
        .unwrap_or_else(|| panic!("baseline {id} missing from baselines/known_best.json"))
        .network
}

fn unique_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "filum_wave2_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

/// Builds a valid suboptimal-depth `N=6` network (`size=13, depth=6`) from builtin `N6L12D5`
/// by appending one comparator touching a wire active in the final parallel layer.
fn build_n6_depth6_network() -> Network {
    let n6 = builtin_network(6).expect("builtin N=6");
    assert_eq!(n6.size(), 12);
    assert_eq!(n6.depth(), 5);
    let mut n6_d6 = n6.clone();
    let last_layer = n6.layers().pop().expect("non-empty last layer");
    let touch = last_layer[0];
    let extra = if touch.j + 1 < 6 {
        Comparator::new(touch.i, touch.j + 1)
    } else {
        Comparator::new(0, touch.j)
    };
    n6_d6.comparators.push(extra);
    assert_eq!(n6_d6.size(), 13);
    assert_eq!(n6_d6.depth(), 6);
    assert_double_valid(&n6_d6, "N6 d6 seed");
    n6_d6
}

// ============================================================================
// P4a: Knuth TAOCP 5.3.4 Ex. 16 Suffix Permutation Orbit `{S_π}`
// ============================================================================

#[test]
fn p4a_knuth_push_algebraic_equivalence_exhaustive() {
    // Verify `suffix(entry_perm(x)) == exit_perm(s_pi(x))` on ALL 2^n inputs for:
    // (a) every enumerated `π' == id` variant on small n=4, 5, 6 suffixes, and
    // (b) arbitrary single- and double-transposition permutations (including `exit_perm != id`).
    let suffixes: Vec<(usize, Vec<Comparator>)> = vec![
        (
            4,
            vec![
                Comparator::new(0, 2),
                Comparator::new(1, 3),
                Comparator::new(1, 2),
            ],
        ),
        (
            5,
            builtin_network(5)
                .unwrap()
                .comparators
                .iter()
                .skip(3)
                .copied()
                .collect(),
        ),
        (
            6,
            builtin_network(6)
                .unwrap()
                .comparators
                .iter()
                .skip(5)
                .copied()
                .collect(),
        ),
    ];

    for (n, suffix) in suffixes {
        let orig_depth = compute_depth(n, &suffix);
        let (_, _, orig_fp) = canonicalize_suffix_slice(n, &suffix);

        // (a) Enumerated `π' == id` orbit.
        let orbit = enumerate_suffix_orbit(n, &suffix, 64);
        let mut seen_fps = HashSet::new();
        seen_fps.insert(orig_fp);

        for v in &orbit {
            assert!(
                is_identity_perm(&v.exit_perm),
                "n={n}: enumerated variant must have exit_perm == id, got {:?}",
                v.exit_perm
            );
            assert_eq!(
                v.suffix.len(),
                suffix.len(),
                "n={n}: Knuth untangling must preserve comparator count"
            );
            assert!(
                v.depth <= orig_depth,
                "n={n}: Knuth untangling increased depth ({} > {orig_depth})",
                v.depth
            );
            assert_eq!(
                v.depth, orig_depth,
                "n={n}: Knuth untangling should preserve exact parallel depth"
            );
            assert!(
                seen_fps.insert(v.canonical_fp),
                "n={n}: duplicate canonical suffix or original S returned"
            );
            // Exhaustive Boolean equivalence across all 2^n inputs.
            for x in 0u32..(1u32 << n) {
                let lhs = apply_comparators_u32(&suffix, apply_perm_u32(&v.entry_perm, x));
                let rhs = apply_perm_u32(&v.exit_perm, apply_comparators_u32(&v.suffix, x));
                assert_eq!(
                    lhs, rhs,
                    "n={n}: algebraic mismatch on x={x:0b}, entry_perm={:?}",
                    v.entry_perm
                );
            }
        }

        // (b) Arbitrary permutations including `exit_perm != id`.
        let mut perm: Vec<u8> = (0..n as u8).collect();
        for a in 0..n {
            for b in (a + 1)..n {
                perm.swap(a, b);
                let (s_pi, exit_perm) = push_perm_through_suffix(n, &perm, &suffix);
                assert_eq!(s_pi.len(), suffix.len());
                assert_eq!(compute_depth(n, &s_pi), orig_depth);
                for &c in &s_pi {
                    assert!(c.is_valid(n), "standard form violated: {c:?}");
                }
                for x in 0u32..(1u32 << n) {
                    let lhs = apply_comparators_u32(&suffix, apply_perm_u32(&perm, x));
                    let rhs = apply_perm_u32(&exit_perm, apply_comparators_u32(&s_pi, x));
                    assert_eq!(lhs, rhs, "n={n}: general push mismatch on x={x:0b}");
                }
                perm.swap(a, b);
            }
        }
    }
}

#[test]
fn p4a_knuth_n4_strict_minus1_counterexample() {
    // Verified counterexample from math_algo.md Theorem 1:
    //   P = [(0,3)], M = [(0,1),(2,3)], S = [(0,2),(1,3),(1,2)]  (size 6, depth 4)
    // Fixed S is UNSAT for all |M'| <= 1.
    // Pushing π = (1 2) yields S_π = [(0,1),(2,3),(1,2)] (exit_perm = id, size 3, depth 2),
    // allowing M' = [(1,2)] -> size 5, depth 3!
    let p = vec![Comparator::new(0, 3)];
    let m = vec![Comparator::new(0, 1), Comparator::new(2, 3)];
    let s = vec![
        Comparator::new(0, 2),
        Comparator::new(1, 3),
        Comparator::new(1, 2),
    ];

    let mut orig_comps = Vec::new();
    orig_comps.extend_from_slice(&p);
    orig_comps.extend_from_slice(&m);
    orig_comps.extend_from_slice(&s);
    let orig = Network::new(4, orig_comps);
    assert_eq!(orig.size(), 6);
    assert_eq!(orig.depth(), 4);
    assert_double_valid(&orig, "n=4 Knuth counterexample original");

    // Exhaustive ground-truth check: NO standard |M''| <= 1 sorts all 2^4 inputs with fixed S.
    {
        let mut cand = p.clone();
        cand.extend_from_slice(&s);
        assert!(
            !verify_exhaustive_swar(&Network::new(4, cand)).valid,
            "empty M'' must not sort with fixed S"
        );
        for a in 0u8..4 {
            for b in (a + 1)..4 {
                let mut c = p.clone();
                c.push(Comparator::new(a, b));
                c.extend_from_slice(&s);
                assert!(
                    !verify_exhaustive_swar(&Network::new(4, c)).valid,
                    "fixed S unexpectedly sorted with single gate ({a},{b})"
                );
            }
        }
    }

    // Confirm SAT-LNS with fixed S returns UNSAT for |M'| <= 1.
    let geom = WindowGeometry::ComparatorSlice { start: 1, len: 2 };
    let base_cfg = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Slot,
        portfolio_threads: 1,
        window_timeout_ms: 5_000,
        round_timeout_ms: 5_000,
        knuth_orbit_budget: 0,
        ..LnsConfig::default()
    };
    let fixed_res = optimize_window_with_options(&orig, &geom, &base_cfg, 0, false);
    assert_eq!(
        fixed_res.status,
        LnsStatus::Unsat,
        "standard fixed-S window must be UNSAT for |M'|<=1"
    );

    // Confirm enumerate_suffix_orbit produces π = (1 2) -> S_π = [(0,1),(2,3),(1,2)] (exit = id).
    let expected_s_pi = vec![
        Comparator::new(0, 1),
        Comparator::new(2, 3),
        Comparator::new(1, 2),
    ];
    let (_, expected_depth, expected_fp) = canonicalize_suffix_slice(4, &expected_s_pi);
    let orbit = enumerate_suffix_orbit(4, &s, 16);
    let hit_variant = orbit
        .iter()
        .find(|v| v.canonical_fp == expected_fp)
        .expect("orbit must contain S_pi for pi=(1 2)");
    assert_eq!(hit_variant.entry_perm, vec![0, 2, 1, 3]);
    assert!(is_identity_perm(&hit_variant.exit_perm));
    assert_eq!(hit_variant.depth, expected_depth);
    assert_eq!(hit_variant.depth, 2);

    // Direct suffix-override solve must find valid size-5, depth-3 network!
    let mut selector = CegarSelector::new();
    let ov_res = optimize_window_with_suffix_override(
        &orig,
        &geom,
        &base_cfg,
        0,
        false,
        &hit_variant.suffix,
        &mut selector,
    );
    assert_eq!(ov_res.status, LnsStatus::Improved);
    assert!(ov_res.knuth_orbit_hit);
    let ov_net = ov_res.network.expect("Improved must return network");
    assert_eq!(ov_net.size(), 5);
    assert_eq!(ov_net.depth(), 3);
    assert_double_valid(&ov_net, "n=4 Knuth override 6->5 d4->d3");

    // Integrated outer-loop knuth_orbit_budget must also recover 6->5, d4->d3 automatically!
    let mut orb_cfg = base_cfg;
    orb_cfg.knuth_orbit_budget = 8;
    let orb_res =
        optimize_window_with_selector(&orig, &geom, &orb_cfg, 0, false, &mut selector);
    assert_eq!(
        orb_res.status,
        LnsStatus::Improved,
        "outer Knuth orbit should escape fixed-S UNSAT"
    );
    assert!(orb_res.knuth_orbit_hit);
    assert!(orb_res.knuth_orbit_attempted >= 1);
    let orb_net = orb_res.network.expect("Improved must return network");
    assert_eq!(orb_net.size(), 5);
    assert_eq!(orb_net.depth(), 3);
    assert_double_valid(&orb_net, "n=4 Knuth outer orbit 6->5 d4->d3");
}

#[test]
fn p4a_knuth_real_tail_orbit_counts_n18_n20() {
    // math_algo.md measured 1-transposition π'=id 4L tail counts:
    // N18L77D12: 19, N20L93D11: 30, N20L91D12: 32.
    let cases = [
        ("N18L77D12", 12usize),
        ("N18L78D11", 10usize),
        ("N20L93D11", 18usize),
        ("N20L91D12", 18usize),
    ];
    for (id, min_expected) in cases {
        let net = load_baseline(id);
        let layers = compute_layers(net.n, &net.comparators);
        let tail_start = layers.len() - 4;
        let suffix: Vec<Comparator> = layers[tail_start..].iter().flatten().copied().collect();
        let (_, orig_depth, orig_fp) = canonicalize_suffix_slice(net.n, &suffix);

        let orbit = enumerate_suffix_orbit(net.n, &suffix, 64);
        assert!(
            orbit.len() >= min_expected,
            "{id}: expected >= {min_expected} distinct 4L S_pi variants, got {}",
            orbit.len()
        );
        let mut seen = HashSet::new();
        seen.insert(orig_fp);
        for v in &orbit {
            assert!(is_identity_perm(&v.exit_perm), "{id}: exit_perm != id");
            assert_eq!(v.suffix.len(), suffix.len(), "{id}: length changed");
            assert!(v.depth <= orig_depth, "{id}: depth increased");
            assert_eq!(v.depth, orig_depth, "{id}: depth changed");
            assert!(
                seen.insert(v.canonical_fp),
                "{id}: duplicate canonical suffix or original S included"
            );
            // Verify standard form on every emitted gate.
            for &c in &v.suffix {
                assert!(c.is_valid(net.n), "{id}: invalid comparator {c:?}");
            }
        }
        // Spot-check algebraic equivalence on deterministic inputs for the first 3 variants.
        for v in orbit.iter().take(3) {
            for step in 0u32..64u32 {
                let x = step
                    .wrapping_mul(0x9E37_79B9)
                    .wrapping_add(0x0013_579B)
                    & ((1u32 << net.n) - 1);
                let lhs = apply_comparators_u32(&suffix, apply_perm_u32(&v.entry_perm, x));
                let rhs = apply_perm_u32(&v.exit_perm, apply_comparators_u32(&v.suffix, x));
                assert_eq!(lhs, rhs, "{id}: tail S_pi equivalence failed on x={x:#x}");
            }
        }
        println!(
            "[p4a] {id} 4L tail: orig_k={} orig_d={orig_depth} distinct_variants={}",
            suffix.len(),
            orbit.len()
        );
    }
}

#[test]
fn p4a_knuth_asymmetric_suffix_override_with_self_dual_true_sound() {
    // Regression guard: if self_dual=true and a Knuth S_π override breaks suffix self-duality,
    // `optimize_window_with_suffix_override` MUST NOT skip dual(v) unsafely.
    let n6 = builtin_network(6).expect("builtin N=6");
    assert!(n6.is_self_dual());
    let layers = compute_layers(n6.n, &n6.comparators);
    let suffix: Vec<Comparator> = layers[3..].iter().flatten().copied().collect();
    let orbit = enumerate_suffix_orbit(n6.n, &suffix, 16);
    let asym_var = orbit
        .iter()
        .find(|v| !is_slice_self_dual(n6.n, &v.suffix));
    let geom = WindowGeometry::LayerSlice {
        start_layer: 1,
        num_layers: 2,
    };
    let cfg = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Layer,
        portfolio_threads: 1,
        window_timeout_ms: 5_000,
        round_timeout_ms: 5_000,
        ..LnsConfig::default()
    };
    let mut selector = CegarSelector::new();
    if let Some(v) = asym_var {
        let r_sd = optimize_window_with_suffix_override(
            &n6,
            &geom,
            &cfg,
            0,
            true,
            &v.suffix,
            &mut selector,
        );
        let r_asym = optimize_window_with_suffix_override(
            &n6,
            &geom,
            &cfg,
            0,
            false,
            &v.suffix,
            &mut selector,
        );
        if let Some(ref c) = r_sd.network {
            assert_double_valid(c, "n=6 asym S_pi sd=true");
        }
        if let Some(ref c) = r_asym.network {
            assert_double_valid(c, "n=6 asym S_pi sd=false");
        }
        assert_eq!(r_sd.status, LnsStatus::Unsat, "N=6 size-11 is impossible");
        assert_eq!(r_asym.status, LnsStatus::Unsat, "N=6 size-11 is impossible");
    } else {
        // Fallback: explicitly pass an asymmetric valid suffix and verify exact UNSAT soundness.
        let mut asym_s = suffix;
        asym_s.push(Comparator::new(0, 1));
        assert!(!is_slice_self_dual(n6.n, &asym_s));
        let r_sd = optimize_window_with_suffix_override(
            &n6,
            &geom,
            &cfg,
            0,
            true,
            &asym_s,
            &mut selector,
        );
        if let Some(ref c) = r_sd.network {
            assert_double_valid(c, "n=6 forced asym S_pi sd=true");
        }
        assert_eq!(r_sd.status, LnsStatus::Unsat);
    }
}

// ============================================================================
// P4b: 4D MAP-Elites Archive & N20 -> N19 Projection Watcher
// ============================================================================

#[test]
fn p4b_map_elites_descriptor_determinism_invariance_and_speed() {
    let n20_d11 = load_baseline("N20L93D11");
    let n20_d12 = load_baseline("N20L91D12");
    let n19_d11 = load_baseline("N19L86D11");
    let n19_d12 = load_baseline("N19L85D12");
    let n18_d12 = load_baseline("N18L77D12");
    let n18_d11 = load_baseline("N18L78D11");

    assert_eq!(map_elites_capacity_for_n(20), 96);
    assert_eq!(map_elites_capacity_for_n(19), 144);
    assert_eq!(map_elites_capacity_for_n(18), 96);

    // Determinism & dual invariance (including odd-N asymmetric networks).
    for net in [&n20_d11, &n20_d12, &n19_d11, &n19_d12, &n18_d12, &n18_d11] {
        let d1 = compute_map_elites_descriptor(net);
        let d2 = compute_map_elites_descriptor(net);
        let dd = compute_map_elites_descriptor(&net.dual());
        assert_eq!(d1, d2, "descriptor must be deterministic");
        assert_eq!(
            d1.cell_index, dd.cell_index,
            "cell index must be dual-invariant for n={}",
            net.n
        );
        assert_eq!(d1.flat_u, dd.flat_u, "flat_u must be dual-invariant");
        assert!(
            (d1.log2_op3 - dd.log2_op3).abs() < 1e-9,
            "log2_op3 must be dual-invariant"
        );
        assert!(d1.cell_index < d1.capacity);

        // Intra-layer swap preserves descriptor.
        let mut swapped = net.clone();
        swapped.comparators.swap(0, 1);
        let ds = compute_map_elites_descriptor(&swapped);
        assert_eq!(d1.cell_index, ds.cell_index, "intra-layer swap altered cell");
    }

    // Structurally distinct baseline networks occupy distinct cells.
    let d20_11 = compute_map_elites_descriptor(&n20_d11);
    let d20_12 = compute_map_elites_descriptor(&n20_d12);
    assert_ne!(
        d20_11.cell_index, d20_12.cell_index,
        "N20L93D11 and N20L91D12 should map to distinct MAP-Elites cells (got {})",
        d20_11.cell_index
    );
    let d19_11 = compute_map_elites_descriptor(&n19_d11);
    let d19_12 = compute_map_elites_descriptor(&n19_d12);
    assert_ne!(
        d19_11.cell_index, d19_12.cell_index,
        "N19L86D11 and N19L85D12 should map to distinct MAP-Elites cells"
    );
    let d18_11 = compute_map_elites_descriptor(&n18_d11);
    let d18_12 = compute_map_elites_descriptor(&n18_d12);
    assert_ne!(
        d18_11.cell_index, d18_12.cell_index,
        "N18L78D11 and N18L77D12 should map to distinct MAP-Elites cells"
    );

    // Speed check: < 0.5 ms mean per candidate in release mode.
    let iters = 200usize;
    let t0 = Instant::now();
    let mut sink = 0usize;
    for _ in 0..iters {
        sink ^= compute_map_elites_descriptor(&n20_d11).cell_index;
    }
    let mean_ms = (t0.elapsed().as_secs_f64() * 1000.0) / (iters as f64);
    println!("[p4b] descriptor mean time on N20L93D11: {mean_ms:.4} ms (sink={sink})");
    #[cfg(not(debug_assertions))]
    assert!(
        mean_ms < 0.5,
        "MAP-Elites descriptor exceeded 0.5 ms release budget: {mean_ms:.4} ms"
    );
    #[cfg(debug_assertions)]
    assert!(
        mean_ms < 10.0,
        "MAP-Elites descriptor unexpectedly slow in debug mode: {mean_ms:.4} ms"
    );
}

#[test]
fn p4b_map_elites_neutral_ingestion_and_single_flight_accounting() {
    let n20_11 = load_baseline("N20L93D11");
    let n20_12 = load_baseline("N20L91D12");
    let arch = MapElitesArchive::new(20);
    assert_eq!(arch.capacity(), 96);
    assert_eq!(arch.occupied_cells(), 0);

    arch.reset_with_seed(&n20_11);
    assert_eq!(arch.occupied_cells(), 1);
    assert_eq!(arch.dirty_len(), 1);
    assert_eq!(arch.unique_fed(), 1);
    assert_eq!(arch.basins_consumed(), 0);

    // Duplicate and dual duplicate rejected.
    assert!(!arch.push_distinct(n20_11.clone()));
    assert!(!arch.push_distinct(n20_11.dual()));
    assert_eq!(arch.unique_fed(), 1);

    // First pop sweeps the initial cell and increments consumed by exactly 1.
    let c11 = compute_map_elites_descriptor(&n20_11).cell_index;
    let first = arch.pop_next_basin().expect("seed must be popped");
    assert_eq!(first.dual_canonical_fingerprint(), n20_11.dual_canonical_fingerprint());
    assert_eq!(arch.basins_consumed(), 1);
    assert_eq!(arch.dirty_len(), 0);
    assert_eq!(arch.cell_stats(c11), Some((1, 1, false)));

    // Produce a real, double-verified equal-size neutral jump on N20L93D11 tail windows and feed
    // it via `push_neutral`: must enter the archive (even if mapping to the same cell as the
    // already-swept elite!), mark the cell dirty, and boost fertility.
    let mut neut_opt = None;
    for sl in [8usize, 7, 6] {
        let geom = WindowGeometry::LayerSlice {
            start_layer: sl,
            num_layers: 3,
        };
        let ncfg = LnsConfig {
            mode: LnsMode::NeutralJump,
            encoding: WindowEncoding::Layer,
            max_depth_limit: Some(n20_11.depth()),
            initial_seeds: 24,
            batch_size: 12,
            round_timeout_ms: 4_000,
            portfolio_threads: 1,
            portfolio_timeout_ms: 4_000,
            window_timeout_ms: 4_000,
            use_sym_break: false,
            ..LnsConfig::default()
        };
        let res = optimize_window_with_options(&n20_11, &geom, &ncfg, 0, false);
        if res.status == LnsStatus::Neutral {
            if let Some(cand) = res.network {
                assert_double_valid(&cand, "N20L93D11 neutral jump");
                assert_eq!(cand.size(), n20_11.size());
                neut_opt = Some(cand);
                break;
            }
        }
    }
    let neut = neut_opt.expect("expected a verified neutral jump on N20L93D11 tail windows");
    assert!(arch.push_neutral(neut.clone()));
    assert_eq!(arch.unique_fed(), 2);
    let c_neut = compute_map_elites_descriptor(&neut).cell_index;
    let (_, fert, dirty) = arch.cell_stats(c_neut).expect("neutral cell occupied");
    assert!(dirty, "neutral jump must mark cell dirty");
    assert!(fert >= 2, "neutral jump must boost cell fertility (got {fert})");

    // Push distinct second cell (N20L91D12) and verify coverage grows.
    let c12 = compute_map_elites_descriptor(&n20_12).cell_index;
    assert_ne!(c11, c12);
    assert!(arch.push_distinct(n20_12));
    assert!(arch.occupied_cells() >= 2);
    assert!(arch.cell_descriptor(c12).is_some());

    // Multi-threaded pop accounting must be exact (no lost or double-counted increments).
    let arch_arc = Arc::new(arch);
    let threads = 8usize;
    let pops_each = 10usize;
    let before = arch_arc.basins_consumed();
    let barrier = Arc::new(Barrier::new(threads));
    let mut handles = Vec::new();
    for _ in 0..threads {
        let a = Arc::clone(&arch_arc);
        let b = Arc::clone(&barrier);
        handles.push(thread::spawn(move || {
            b.wait();
            let mut got = 0u64;
            for _ in 0..pops_each {
                if a.pop_next_basin().is_some() {
                    got += 1;
                }
            }
            got
        }));
    }
    let total_got: u64 = handles.into_iter().map(|h| h.join().unwrap()).sum();
    assert_eq!(total_got, (threads * pops_each) as u64);
    assert_eq!(arch_arc.basins_consumed(), before + total_got);
}

#[test]
fn p4b_n20_to_n19_projection_watcher_soundness() {
    let n20_d11 = load_baseline("N20L93D11");
    let n20_d12 = load_baseline("N20L91D12");
    let n19_d11 = load_baseline("N19L86D11");

    // Trigger predicate checks.
    assert!(!should_run_n20_projection_watch(&n19_d11, true));
    assert!(should_run_n20_projection_watch(&n20_d12, false));
    assert!(!should_run_n20_projection_watch(&n20_d11, false));
    assert!(should_run_n20_projection_watch(&n20_d11, true));

    let temp_dir = unique_temp_dir("proj_watch");

    // 1. Strict standing thresholds [(85, 12), (86, 11)] must produce ZERO false hits.
    let strict_hits_11 =
        check_single_wire_projections(&n20_d11, &[(85, 12), (86, 11)], Some(&temp_dir), "T11", 0.0);
    let strict_hits_12 =
        check_single_wire_projections(&n20_d12, &[(85, 12), (86, 11)], Some(&temp_dir), "T12", 0.0);
    assert!(strict_hits_11.is_empty(), "unexpected N20L93D11 hit under strict N19 threshold");
    assert!(strict_hits_12.is_empty(), "unexpected N20L91D12 hit under strict N19 threshold");

    // 2. Relaxed threshold [(89, 11)] on N20L93D11 (known projections: 88@d11 on all 20 wires)
    //    must yield double-verified N=19 hits and atomically write JSON + TXT + proof.txt.
    let hits = check_single_wire_projections(&n20_d11, &[(89, 11)], Some(&temp_dir), "TEST20", 1.25);
    assert!(!hits.is_empty(), "expected at least one 88@d11 projection hit vs (89,11)");
    for h in &hits {
        assert_eq!(h.network.n, 19);
        assert_eq!(h.network.depth(), 11);
        assert!(h.network.size() < 89);
        assert!(h.report.valid, "projection hit report must be valid");
        assert_double_valid(&h.network, &format!("N20->N19 w{} c{}", h.wire, u8::from(h.fixed_one)));
        let (jp, tp, pp) = h
            .checkpoint_paths
            .as_ref()
            .expect("projection hit must write checkpoint files");
        assert!(jp.exists() && tp.exists() && pp.exists());
        let proof = std::fs::read_to_string(pp).expect("read proof file");
        assert!(proof.contains("double_verify: PASS"));
    }

    // Also confirm N20L91D12 hits against relaxed (87, 12) (known 86@d12 projections).
    let hits_d12 = check_single_wire_projections(&n20_d12, &[(87, 12)], None, "TEST20D12", 0.5);
    assert!(!hits_d12.is_empty(), "expected at least one 86@d12 projection hit vs (87,12)");
    for h in &hits_d12 {
        assert_eq!(h.network.n, 19);
        assert!(h.network.size() < 87 && h.network.depth() == 12);
        assert_double_valid(&h.network, "N20L91D12->N19");
        assert!(h.checkpoint_paths.is_none());
    }

    let _ = std::fs::remove_dir_all(&temp_dir);
}

// ============================================================================
// P4c: Live Marathon `CompressDepth` (`4L -> 3L`, `δ = 0` & `δ = +1`)
// ============================================================================

#[test]
fn p4c_marathon_compress_depth_helpers_and_end_to_end() {
    let n6_d6 = build_n6_depth6_network();
    let n6_d5 = builtin_network(6).expect("builtin N=6");

    // Helper checks: window generation and mode-aware record comparison.
    let wins = build_marathon_windows_for_mode(
        &n6_d6,
        &[4],
        SelfDualPolicy::Auto,
        0x1234,
        0,
        MarathonMode::CompressDepth { target_delta: 0 },
    );
    assert!(!wins.is_empty(), "expected 4L CompressDepth windows for N6 d6");
    assert!(is_marathon_improvement(
        &n6_d5,
        &n6_d6,
        MarathonMode::CompressDepth { target_delta: 0 },
        n6_d6.size()
    ));
    let mut n6_d5_plus1 = n6_d5.clone();
    // Wires (0, 5) are idle in layer 4 of N6L12D5 -> preserves depth == 5 (size 13).
    n6_d5_plus1.comparators.push(Comparator::new(0, 5));
    assert_eq!(n6_d5_plus1.size(), 13);
    assert_eq!(n6_d5_plus1.depth(), 5);
    assert!(is_marathon_improvement(
        &n6_d5_plus1,
        &n6_d6,
        MarathonMode::CompressDepth { target_delta: 0 },
        n6_d6.size()
    ));
    let mut n6_d5_plus2 = n6_d5_plus1.clone();
    // Wires (0, 5) are also idle in layer 1 of N6L12D5 -> preserves depth == 5 (size 14 == base + 1).
    n6_d5_plus2.comparators.insert(3, Comparator::new(0, 5));
    assert_eq!(n6_d5_plus2.size(), 14);
    assert_eq!(n6_d5_plus2.depth(), 5);
    assert!(
        !is_marathon_improvement(
            &n6_d5_plus2,
            &n6_d6,
            MarathonMode::CompressDepth { target_delta: 0 },
            n6_d6.size()
        ),
        "delta=0 must reject base_size + 1"
    );
    assert!(
        is_marathon_improvement(
            &n6_d5_plus2,
            &n6_d6,
            MarathonMode::CompressDepth { target_delta: 1 },
            n6_d6.size()
        ),
        "delta=+1 must accept depth drop at base_size + 1"
    );

    // End-to-end split-ccd marathon positive control for both δ=0 and δ=+1.
    for delta in [0isize, 1isize] {
        let out_dir = unique_temp_dir(&format!("mar_depth_d{delta}"));
        let rec_dir = out_dir.join("records");
        let cfg = MarathonConfig {
            targets: vec![MarathonTarget {
                id: "N6L13D6".to_string(),
                published_size: 13,
                published_depth: 6,
                initial_network: n6_d6.clone(),
            }],
            mode: MarathonMode::CompressDepth {
                target_delta: delta,
            },
            secs: 2,
            rotate_secs: 60,
            out_dir: out_dir.clone(),
            records_dir: rec_dir.clone(),
            baselines_dir: PathBuf::from("baselines"),
            win_timeout_ms: 2_000,
            escape_slack: 1,
            self_dual: SelfDualPolicy::Off,
            max_queue: 16,
            telemetry_secs: 5.0,
            checkpoint_secs: 60,
            seed: 0x434F_4D50_4436 + delta as u64,
            layer_spans: vec![4],
            max_window_k: 0,
            knuth_orbit: 2,
            evolver_burst_secs: 1.0,
            ccd0_workers: 1,
            ccd1_workers: 1,
            ccd0_cpus: Vec::new(),
            ccd1_cpus: Vec::new(),
        };
        let a2 = A2Runtime::from_env(Some(out_dir.clone()), None);
        let mut pub_v = VisualisPublisher::disabled(format!("test-wave2-depth-d{delta}"));
        let summary = run_split_ccd_marathon(&cfg, &a2, &mut pub_v);
        assert!(
            summary.records_found >= 1,
            "delta={delta}: expected CompressDepth marathon to find verified depth-5 record, summary={summary:?}"
        );

        let best_json = rec_dir.join("best_N6L13D6.json");
        let best_proof = rec_dir.join("best_N6L13D6.proof.txt");
        assert!(best_json.exists(), "delta={delta}: missing best record JSON");
        assert!(best_proof.exists(), "delta={delta}: missing best record proof");
        let proof = std::fs::read_to_string(&best_proof).expect("read proof");
        assert!(proof.contains("double_verify: PASS"));
        let found_net =
            Network::from_json(&std::fs::read_to_string(&best_json).expect("read JSON"))
                .expect("parse record JSON");
        assert_eq!(found_net.n, 6);
        assert!(found_net.depth() <= 5, "delta={delta}: expected depth <= 5, got {}", found_net.depth());
        assert!(
            found_net.size() <= (13isize + delta) as usize,
            "delta={delta}: size exceeded budget: {}",
            found_net.size()
        );
        assert_double_valid(&found_net, &format!("marathon CompressDepth delta={delta}"));

        let _ = std::fs::remove_dir_all(&out_dir);
    }
}

// ============================================================================
// P5b: Late `WireSubset` Cones (`L5..end`, crossings <= 5)
// ============================================================================

#[test]
fn p5b_late_cones_invariants_start_layer_and_crossings() {
    // Hard floor test: depth=5 network must yield ZERO cones even if min_start_layer=0.
    let n6 = builtin_network(6).expect("builtin N=6");
    assert_eq!(n6.depth(), 5);
    let empty = generate_late_wire_cones(
        &n6,
        &LateConeConfig {
            min_start_layer: 0,
            ..LateConeConfig::default()
        },
    );
    assert!(empty.is_empty(), "depth-5 network must produce zero L5+ cones");

    // Attempt to pass min_start_layer=0 on real N18/N19/N20 records: hard floor MUST enforce >= 5.
    let cfg = LateConeConfig {
        min_start_layer: 0,
        min_span: 5,
        max_span: 7,
        min_wires: 8,
        max_wires: 12,
        max_crossings: 5,
        min_inside: 10,
        max_cones: 8,
    };
    for id in ["N20L93D11", "N19L86D11", "N18L77D12", "N18L78D11"] {
        let net = load_baseline(id);
        let cones = generate_late_wire_cones(&net, &cfg);
        assert!(
            !cones.is_empty(),
            "{id}: expected at least one late L5+ low-cut cone (cross <= 5)"
        );
        let mut seen = HashSet::new();
        for geom in &cones {
            match geom {
                WindowGeometry::WireSubset {
                    start_layer,
                    end_layer,
                    wires,
                } => {
                    assert!(
                        *start_layer >= 5,
                        "{id}: VIOLATED L5+ hard floor (start_layer={start_layer})"
                    );
                    assert!(
                        *end_layer <= net.depth(),
                        "{id}: end_layer={end_layer} > depth={}",
                        net.depth()
                    );
                    let span = end_layer - start_layer;
                    assert!(
                        (cfg.min_span..=cfg.max_span).contains(&span),
                        "{id}: span={span} outside [{}..={}]",
                        cfg.min_span,
                        cfg.max_span
                    );
                    assert!(
                        (cfg.min_wires..=cfg.max_wires).contains(&wires.len()),
                        "{id}: |W|={} outside [{}..={}]",
                        wires.len(),
                        cfg.min_wires,
                        cfg.max_wires
                    );
                    let (inside, cross) =
                        count_wire_subset_crossings(&net, *start_layer, *end_layer, wires);
                    assert!(
                        cross <= cfg.max_crossings,
                        "{id}: crossing count {cross} > max_crossings {}",
                        cfg.max_crossings
                    );
                    assert!(
                        inside >= cfg.min_inside,
                        "{id}: inside count {inside} < min_inside {}",
                        cfg.min_inside
                    );
                    let mut sorted = wires.clone();
                    sorted.sort_unstable();
                    assert!(
                        seen.insert((*start_layer, *end_layer, sorted)),
                        "{id}: duplicate cone emitted"
                    );
                }
                other => panic!("{id}: expected WireSubset cone, got {other:?}"),
            }
        }
        println!("[p5b] {id}: generated {} valid L5+ cones (cross <= 5)", cones.len());
    }

    // Marathon scheduling invariant: late cones append strictly below 3L window priority,
    // with SymmetryMode::None and self_dual == false.
    let n19 = load_baseline("N19L86D11");
    let mut p5_cones = MarathonP5Options::default();
    p5_cones.late_cones = true;
    p5_cones.late_cones_max = 2;
    let sched = build_marathon_windows_full(
        &n19,
        &[3],
        SelfDualPolicy::Off,
        0xBEEF,
        25,
        MarathonMode::ReduceSize,
        p5_cones,
    );
    let first_cone_idx = sched
        .iter()
        .position(|w| matches!(w.geom, WindowGeometry::WireSubset { .. }))
        .expect("expected scheduled late cone when late_cones=true");
    assert!(first_cone_idx > 0, "3L windows must precede late cones");
    for w in &sched[first_cone_idx..] {
        if let WindowGeometry::WireSubset { start_layer, .. } = w.geom {
            assert!(start_layer >= 5);
            assert!(!w.self_dual);
        }
    }
    let min_3l_prio = sched
        .iter()
        .filter(|w| matches!(w.geom, WindowGeometry::LayerSlice { .. }))
        .map(|w| w.priority)
        .min()
        .unwrap();
    let max_cone_prio = sched
        .iter()
        .filter(|w| matches!(w.geom, WindowGeometry::WireSubset { .. }))
        .map(|w| w.priority)
        .max()
        .unwrap();
    assert!(
        max_cone_prio < min_3l_prio,
        "late cones must have strictly lower priority than 3L windows ({max_cone_prio} >= {min_3l_prio})"
    );
}

#[test]
fn p5b_late_cones_soundness_and_fixed_crossings_preserved() {
    let mut selector = CegarSelector::new();
    for id in ["N19L86D11", "N20L93D11"] {
        let net = load_baseline(id);
        let cones = generate_late_wire_cones(
            &net,
            &LateConeConfig {
                max_cones: 1,
                ..LateConeConfig::default()
            },
        );
        let geom = cones.first().expect("expected at least one late cone").clone();
        let (sl, el, wires) = match &geom {
            WindowGeometry::WireSubset {
                start_layer,
                end_layer,
                wires,
            } => (*start_layer, *end_layer, wires.clone()),
            _ => unreachable!(),
        };
        assert!(sl >= 5);

        let orig_layers = compute_layers(net.n, &net.comparators);
        let mut wmask = vec![false; net.n];
        for &w in &wires {
            wmask[w as usize] = true;
        }
        let mut orig_fixed_gates: Vec<Comparator> = Vec::new();
        for layer in &orig_layers[sl..el] {
            for &c in layer {
                if !(wmask[c.i as usize] && wmask[c.j as usize]) {
                    orig_fixed_gates.push(c);
                }
            }
        }
        orig_fixed_gates.sort();

        // Check both NeutralJump (forces candidate verification + fixed-crossing preservation)
        // and ReduceSize under SymmetryMode::StrictSelfDual (must safely downgrade to None).
        let cfg_neut = LnsConfig {
            mode: LnsMode::NeutralJump,
            encoding: WindowEncoding::Layer,
            max_depth_limit: Some(net.depth()),
            initial_seeds: 24,
            batch_size: 12,
            round_timeout_ms: 3_000,
            portfolio_threads: 1,
            portfolio_timeout_ms: 3_000,
            window_timeout_ms: 3_000,
            ..LnsConfig::default()
        };
        let res_neut = optimize_window_with_selector(
            &net,
            &geom,
            &cfg_neut,
            0,
            false,
            &mut selector,
        );
        assert!(
            res_neut.status != LnsStatus::Unsat || res_neut.telemetry.conflicts > 0,
            "{id}: late cone NeutralJump produced trivial 0-conflict UNSAT"
        );
        if let Some(ref cand) = res_neut.network {
            assert_double_valid(cand, &format!("{id} late cone NeutralJump"));
            // Confirm every original fixed crossing/outside comparator survives in the candidate
            // (exact count when prune_redundant did not delete a redundant gate).
            if cand.size() == net.size() {
                for &fg in &orig_fixed_gates {
                    let orig_cnt = orig_fixed_gates.iter().filter(|&&x| x == fg).count();
                    let cand_cnt = cand.comparators.iter().filter(|&&x| x == fg).count();
                    assert!(
                        cand_cnt >= orig_cnt,
                        "{id}: fixed crossing/outside gate {fg:?} dropped/altered (orig={orig_cnt}, cand={cand_cnt})"
                    );
                }
            }
        }

        // Verify StrictSelfDual passed to a WireSubset cone is safely downgraded to None.
        let mut cfg_red = cfg_neut;
        cfg_red.mode = LnsMode::ReduceSize { target_drop: 1 };
        cfg_red.window_timeout_ms = 2_000;
        cfg_red.round_timeout_ms = 2_000;
        let res_sd = optimize_window_with_selector(
            &net,
            &geom,
            &cfg_red,
            0,
            true,
            &mut selector,
        );
        assert!(
            res_sd.status != LnsStatus::Unsat || res_sd.telemetry.conflicts > 0,
            "{id}: late cone StrictSelfDual produced trivial 0-conflict UNSAT"
        );
        if let Some(ref cand) = res_sd.network {
            assert_double_valid(cand, &format!("{id} late cone StrictSelfDual"));
        }
        println!(
            "[p5b] {id} cone L{sl}..{el} |W|={}: neut={:?} (c={}) red_sd={:?} (c={})",
            wires.len(),
            res_neut.status,
            res_neut.telemetry.conflicts,
            res_sd.status,
            res_sd.telemetry.conflicts
        );
    }
}
#[test]
fn cegar_defaults_follow_extended_span_and_preserve_explicit_settings() {
    let geom = WindowGeometry::LayerSlice { start_layer: 4, num_layers: 3 };
    let mut cfg = LnsConfig::default();
    assert_eq!(cfg.cegar_sizes(&geom, 0), (16, 24));
    assert_eq!(cfg.cegar_sizes(&geom, 1), (32, 16));
    cfg.initial_seeds = 12;
    assert_eq!(cfg.cegar_sizes(&geom, 1), (12, 16));
    cfg.batch_size = 8;
    assert_eq!(cfg.cegar_sizes(&geom, 0), (12, 8));
}
