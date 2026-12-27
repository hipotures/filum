//! Deterministic SAT witnesses for both marathon objectives.
//! Run with cargo run --release --example early_abort_controls -- 14
use filum::adaptive::{Mode, RetryQueue};
use filum::baselines::load_known_best_json;
use filum::cegar_select::CegarSelector;
use filum::lns_sat::{
    LnsConfig, LnsMode, LnsStatus, WindowEncoding, WindowGeometry, optimize_window_controlled,
};
use filum::marathon::verify_record_double;
use filum::network::Network;
use filum::sat_common::is_slice_self_dual;
use filum::topology::pin_current_thread_to_cpu;
use std::path::Path;
use std::time::Instant;

struct Case {
    name: String,
    network: Network,
    self_dual: bool,
    geom: WindowGeometry,
    cfg: LnsConfig,
}

fn cases(interior_depth: bool) -> Vec<Case> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("baselines/known_best.json");
    let mut cases = Vec::new();
    for entry in load_known_best_json(&path)
        .unwrap()
        .into_iter()
        .filter(|e| (14..=20).contains(&e.n))
    {
        let layers = entry.network.layers();
        assert!(verify_record_double(&entry.network).valid);
        if interior_depth {
            // Duplicate a whole matching. Every comparator in a later ASAP
            // layer depends on its predecessor, so the entire suffix shifts
            // by exactly one. Deleting the copy witnesses 4L -> 3L.
            for suffix in 1..=6 {
                let start = layers.len() - suffix - 3;
                let original = layers[start..start + 3].concat();
                let mut padded = layers.clone();
                padded.insert(start + 1, layers[start].clone());
                let network = Network::new(entry.n, padded.concat());
                assert_eq!(network.layers(), padded);
                for self_dual in [false, true] {
                    if self_dual && !is_slice_self_dual(entry.n, &original) {
                        continue;
                    }
                    cases.push(Case {
                        name: format!("{}-interior-L{start}-sd{self_dual}", entry.id),
                        network: network.clone(),
                        self_dual,
                        geom: WindowGeometry::LayerSlice {
                            start_layer: start,
                            num_layers: 4,
                        },
                        cfg: LnsConfig {
                            mode: LnsMode::CompressDepth {
                                max_layers: 3,
                                target_delta: 0,
                            },
                            encoding: WindowEncoding::Layer,
                            seed: 123456789 + cases.len() as u64,
                            portfolio_threads: 1,
                            round_timeout_ms: 5000,
                            window_timeout_ms: 5000,
                            max_depth_limit: Some(entry.network.depth()),
                            adaptive_cutoff: true,
                            ..Default::default()
                        },
                    });
                }
            }
            continue;
        }
        // Repeating a comparator in the following layer is idempotent.
        // For tail cases the original network also witnesses depth compression.
        for offset in [0, 2, 4, 6] {
            let at = layers.len() - 1 - offset;
            for count in 1..=2.min(layers[at].len()) {
                let mut gates = layers[..=at].concat();
                gates.extend_from_slice(&layers[at][..count]);
                gates.extend(layers[at + 1..].concat());
                let network = Network::new(entry.n, gates);
                let actual = network.layers();
                assert!(
                    layers[at][..count]
                        .iter()
                        .all(|c| actual[at + 1].contains(c))
                );
                for span in [3, 4] {
                    let start = at + 2 - span;
                    for depth in [false, true] {
                        if depth && offset != 0 {
                            continue;
                        }
                        if depth {
                            assert_eq!(network.depth(), entry.network.depth() + 1);
                        }
                        let objective = if depth { "depth" } else { "reduce" };
                        let mode = if depth {
                            LnsMode::CompressDepth {
                                max_layers: span - 1,
                                target_delta: 0,
                            }
                        } else {
                            LnsMode::ReduceSize { target_drop: 1 }
                        };
                        let seed = 123456789 + cases.len() as u64;
                        for batch in if span == 3 { &[24, 16][..] } else { &[16][..] } {
                            let cfg = LnsConfig {
                                mode,
                                encoding: WindowEncoding::Layer,
                                seed,
                                batch_size: *batch,
                                portfolio_threads: 1,
                                round_timeout_ms: 5000,
                                window_timeout_ms: 5000,
                                max_depth_limit: Some(network.depth() - usize::from(depth)),
                                adaptive_cutoff: true,
                                ..Default::default()
                            };
                            cases.push(Case {
                                name: format!(
                                    "{}-{objective}-L{start}-{span}L-plus{count}-b{batch}",
                                    entry.id
                                ),
                                network: network.clone(),
                                self_dual: false,
                                geom: WindowGeometry::LayerSlice {
                                    start_layer: start,
                                    num_layers: span,
                                },
                                cfg,
                            });
                        }
                    }
                }
            }
        }
    }
    cases
}

fn run(case: &Case, cpu: usize) {
    let mut selector = CegarSelector::new();
    let mut solve = |c: &Case, mode, threshold| {
        let (r, d) = optimize_window_controlled(
            &c.network,
            &c.geom,
            &c.cfg,
            0,
            c.self_dual,
            &mut selector,
            mode,
            threshold,
        );
        if let Some(res) = &r
            && res.status == LnsStatus::Improved
        {
            let net = res.network.as_ref().unwrap();
            assert!(verify_record_double(net).valid);
            match c.cfg.mode {
                LnsMode::CompressDepth { .. } => {
                    assert!(net.depth() < c.network.depth() && net.size() <= c.network.size())
                }
                _ => assert!(net.size() < c.network.size()),
            }
        }
        (r, d)
    };
    let start = Instant::now();
    let (observed, d) = solve(case, Mode::Observe, 1.);
    let r = observed.unwrap();
    let ms = start.elapsed().as_secs_f64() * 1000.;
    let mut replay = "none";
    let mut retry = "none";
    if r.status == LnsStatus::Improved && d.crossed_cap {
        // Test an actual interruption on the same window. Below 0.9
        // force the score gate open for a separate queue stress test.
        let threshold = if d.would_defer(1.) {
            1.
        } else if d.would_defer(0.9) {
            0.9
        } else {
            -1e9
        };
        let (active, a) = solve(case, Mode::Active, threshold);
        replay = if threshold == 1. {
            "1.0"
        } else if threshold == 0.9 {
            "0.9"
        } else {
            "forced"
        };
        if a.deferred {
            assert!(active.is_none());
            let mut queue = RetryQueue::default();
            queue.defer(case);
            let work = queue.take_due(true).unwrap();
            let (full, decision) = solve(work, Mode::Off, threshold);
            assert!(decision.score.is_none() && queue.is_empty());
            retry = if full.unwrap().status == LnsStatus::Improved {
                "recovered"
            } else {
                "missed"
            };
        } else {
            retry = if active.unwrap().status == LnsStatus::Improved {
                "direct"
            } else {
                "unresolved"
            };
        }
    }
    let score = d.score.map_or_else(String::new, |v| v.to_string());
    println!(
        "{},{cpu},{:?},{},{ms:.3},{score},{},{},{},{replay},{retry}",
        case.name,
        r.status,
        r.telemetry.cegar_rounds,
        d.crossed_cap,
        d.would_defer(0.9),
        d.would_defer(1.)
    );
}

#[test]
fn both_suites_have_verified_witnesses() {
    assert_eq!(cases(false).len(), 444);
    assert!(cases(true).len() >= 90);
}

fn main() {
    let workers = std::env::args()
        .nth(1)
        .map_or(1, |s| s.parse::<usize>().unwrap());
    assert!((1..=64).contains(&workers));
    let cases = cases(std::env::args().any(|arg| arg == "--interior-depth"));
    eprintln!("cases={} workers={workers}", cases.len());
    println!("case,cpu,status,rounds,wall_ms,score,crossed_cap,cut09,cut10,replay,retry");
    std::thread::scope(|scope| {
        for cpu in 0..workers {
            let cases = &cases;
            scope.spawn(move || {
                assert!(pin_current_thread_to_cpu(cpu));
                for case in cases.iter().skip(cpu).step_by(workers) {
                    if Path::new(".a2/stop").exists() {
                        std::process::exit(75)
                    }
                    run(case, cpu);
                }
            });
        }
    });
}
