//! Seeded, resumable CLI for the `filum` sorting network research engine.
//!
//! Subcommands:
//! - `verify <file> [--scalar] [--threads T]`
//! - `audit-baselines [--dir baselines] [--scalar] [--threads T]`
//! - `evolve --n <N> --size <S> [--max-depth D] [--seed-file PATH] [--mode sa|hunter] ...`
//! - `lns --in <file> [--geom slice|layers|wires] [--len K] [--stride S] [--mode reduce|neutral|depth] ...`
//! - `cegar --n <N> --depth <D> [--max-size S] [--prefix none|first|green] [--certify-dir DIR] ...`
//! - `calibrate [--certify-dir DIR]`
//! - `visualis-smoke --spool <DIR>`

use filum::baselines::{find_baseline, load_baselines_dir, load_network_file};
use filum::cegar_sat::{CegarConfig, CegarStatus, PrefixKind, synthesize_cegar};
use filum::evolver::{
    EvolverConfig, NetworkSink, run_evolver, sorter_hunter_walk, sorter_hunter_walk_with_control,
};
use filum::lns_sat::{
    LnsBatchConfig, LnsConfig, LnsMode, LnsStatus, LnsWorkItem, WindowEncoding, WindowGeometry,
    estimate_window_difficulty, generate_comparator_windows, generate_layer_windows,
    generate_wire_subset_windows, run_lns_batch, sweep_windows,
};
use filum::marathon::{
    MarathonConfig, MarathonMode, MarathonP5Options, MarathonTarget, SelfDualPolicy,
    run_split_ccd_marathon_controlled,
};
use filum::network::Network;
use filum::topology::{CpuTopology, SchedMode, ScopedAffinity, parse_cpu_list};
use std::collections::{HashSet, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use filum::telemetry::{
    A2_EXIT_STOPPED, A2Control, A2Runtime, ConfigRow, EventRow, EvolverSample,
    MeasurementPayload, MeasurementStatus, ProgressPoint, SatWindowSample, ScoreboardRow,
    SessionMeta, VisualisConfig, VisualisPublisher, make_experiment_id, now_utc_rfc3339,
    write_checkpoint_atomic,
};
use filum::verifier::{
    verify_exhaustive_scalar, verify_exhaustive_swar, verify_exhaustive_swar_parallel,
};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

fn usage_text() -> &'static str {
    "Usage:
  filum verify <network-file> [--scalar] [--threads T]
  filum audit-baselines [--dir baselines] [--scalar] [--threads T]
  filum evolve --n <N> --size <S> [--max-depth D] [--seed-file PATH] [--mode sa|hunter]
                 [--threads T] [--secs SEC] [--rng-seed U64] [--pool-max K]
                 [--perturb K] [--keep-prefix K] [--escape-slack K] [--stop-first] [--out PATH]
  filum lns (--in <network-file> | --target <ID> | --targets <CSV>)
              [--geom slice|layers|wires] [--len K] [--stride S]
              [--band-wires M] [--layer-span L] [--start-layer L]
              [--mode reduce|neutral|depth] [--drop K] [--delta I]
              [--allow-extra-wires K] [--max-depth D] [--encoding auto|slot|layer] [--threads T] [--round-ms MS]
              [--portfolio-ms MS] [--window-ms MS] [--seeds K] [--batch K] [--rng-seed U64]
              [--sched flat16|ccd0-8t|ccd1-8t|dual16|split-ccd] [--stage1-ms MS] [--stage2-ms MS]
              [--secs S] [--out-dir DIR] [--win-timeout-ms MS] [--escape-slack K]
              [--early-abort off|observe|active] (split-ccd marathon only)
              [--self-dual auto|on|off] [--late-cones] [--late-cones-max K]
              [--telemetry-secs F] [--checkpoint-secs S]
              [--max-queue K] [--rotate-secs S] [--baselines-dir DIR] [--layer-spans 3]
              [--max-window-k K] [--knuth-orbit K] [--records-dir DIR]
              [--ccd0-cpus LIST] [--ccd1-cpus LIST]
              [--ccd0-workers K] [--ccd1-workers K] [--title STR]
              [--visualis-spool DIR] [--experiment-id ID] [--session-dir DIR]
              [--no-lpt] [--no-escalate] [--out PATH]
  filum cegar --n <N> --depth <D> [--max-size S] [--prefix none|first|green]
                [--dual-sym] [--no-endgame] [--threads T] [--round-ms MS]
                [--portfolio-ms MS] [--total-ms MS] [--seeds K] [--batch K]
                [--certify-dir DIR] [--rng-seed U64] [--out PATH]
  filum calibrate [--certify-dir DIR]
  filum topo
  filum visualis-smoke --spool <DIR> [--experiment-id ID]"
}

fn usage() -> ! {
    eprintln!("{}", usage_text());
    process::exit(2);
}

fn init_marathon_telemetry(
    args: &[String],
    prefix: &str,
    title: &str,
    description: &str,
    cadence_secs: f64,
    budget_secs: f64,
    early_abort: filum::adaptive::Mode,
) -> (A2Runtime, VisualisPublisher) {
    let spool_override = parse_flag_value(args, "--visualis-spool").map(PathBuf::from);
    let session_dir = parse_flag_value(args, "--session-dir").map(PathBuf::from);
    let a2 = A2Runtime::from_env(session_dir, spool_override);
    let exp_id =
        parse_flag_value(args, "--experiment-id").unwrap_or_else(|| make_experiment_id(prefix));
    let session = a2.session.as_ref().map(|sid| SessionMeta {
        id: sid.clone(),
        title: "filum split-ccd marathon".to_string(),
        group_id: prefix.to_string(),
        group_title: title.to_string(),
        planned_trials: None,
    });
    use filum::telemetry::DefinitionKind;
    let kind = if early_abort == filum::adaptive::Mode::Off {
        DefinitionKind::Marathon
    } else {
        DefinitionKind::AdaptiveMarathon
    };
    let mut publisher = VisualisPublisher::new_with_kind(
        VisualisConfig {
            spool_root: a2.visualis_spool.clone(),
            experiment_id: exp_id,
            title: title.to_string(),
            description: description.to_string(),
            session: session.clone(),
            cadence_secs,
        },
        Some(&a2),
        kind,
    )
    .unwrap_or_else(|e| {
        eprintln!("visualis init error: {e}");
        process::exit(1);
    });
    publisher.set_run_budget(budget_secs);
    if let Err(e) = publisher.init(title, description, session.as_ref(), Some(&a2)) {
        eprintln!("visualis definition error: {e}");
        process::exit(1);
    }
    (a2, publisher)
}

fn init_telemetry(
    args: &[String],
    prefix: &str,
    title: &str,
    description: &str,
) -> (A2Runtime, VisualisPublisher) {
    let spool_override = parse_flag_value(args, "--visualis-spool").map(PathBuf::from);
    let session_dir = parse_flag_value(args, "--session-dir").map(PathBuf::from);
    let a2 = A2Runtime::from_env(session_dir, spool_override);
    let exp_id = parse_flag_value(args, "--experiment-id")
        .unwrap_or_else(|| make_experiment_id(prefix));
    let session = a2.session.as_ref().map(|sid| SessionMeta {
        id: sid.clone(),
        title: "filum research campaign".to_string(),
        group_id: prefix.to_string(),
        group_title: title.to_string(),
        planned_trials: None,
    });
    let mut publisher = VisualisPublisher::new(
        VisualisConfig {
            spool_root: a2.visualis_spool.clone(),
            experiment_id: exp_id,
            title: title.to_string(),
            description: description.to_string(),
            session: session.clone(),
            cadence_secs: 30.0,
        },
        Some(&a2),
    )
    .unwrap_or_else(|e| {
        eprintln!("visualis init error: {e}");
        process::exit(1);
    });
    if let Err(e) = publisher.init(title, description, session.as_ref(), Some(&a2)) {
        eprintln!("visualis definition error: {e}");
        process::exit(1);
    }
    (a2, publisher)
}

fn check_a2_or_exit(a2: &A2Runtime, publisher: &mut VisualisPublisher, target: &str) {
    if a2.check_control() == A2Control::Stop {
        let now = now_utc_rfc3339();
        let _ = publisher.publish(&MeasurementPayload {
            status: Some(MeasurementStatus::Interrupted),
            events: vec![EventRow {
                time: now,
                event: "A2_STOP".to_string(),
                detail: format!("Honored .a2/stop during {target}"),
            }],
            ..Default::default()
        });
        process::exit(A2_EXIT_STOPPED);
    }
}

fn cmd_visualis_smoke(args: &[String]) {
    let spool = parse_flag_value(args, "--spool")
        .or_else(|| parse_flag_value(args, "--visualis-spool"))
        .map(PathBuf::from)
        .unwrap_or_else(|| usage());
    let exp_id = parse_flag_value(args, "--experiment-id")
        .unwrap_or_else(|| make_experiment_id("smoke"));
    let a2 = A2Runtime::from_env(None, Some(spool.clone()));
    let session = a2.session.as_ref().map(|sid| SessionMeta {
        id: sid.clone(),
        title: "filum visualis smoke".to_string(),
        group_id: "smoke".to_string(),
        group_title: "Preflight validation".to_string(),
        planned_trials: Some(1),
    });
    let mut pub_v = VisualisPublisher::new(
        VisualisConfig {
            spool_root: Some(spool),
            experiment_id: exp_id,
            title: "filum Visualis smoke check".to_string(),
            description: "Synthetic preflight telemetry fixture for protocol validation.".to_string(),
            session: session.clone(),
            cadence_secs: 30.0,
        },
        Some(&a2),
    )
    .unwrap_or_else(|e| {
        eprintln!("error: {e}");
        process::exit(1);
    });
    pub_v
        .init(
            "filum Visualis smoke check",
            "Synthetic preflight telemetry fixture for protocol validation.",
            session.as_ref(),
            Some(&a2),
        )
        .unwrap_or_else(|e| {
            eprintln!("error: {e}");
            process::exit(1);
        });

    let t0 = now_utc_rfc3339();
    let p1 = pub_v
        .publish(&MeasurementPayload {
            status: Some(MeasurementStatus::Running),
            scoreboard: Some(vec![ScoreboardRow {
                target: "N17L71D12".to_string(),
                published_size: 71,
                published_depth: 12,
                best_size: 71,
                best_depth: 12,
                delta_size: 0,
                delta_depth: 0,
                verify_status: "PASS".to_string(),
                windows_attempted: 0,
                unsat_count: 0,
                sat_improved: 0,
                neutral_jumps: 0,
                timeouts: 0,
                evolver_moves: 0,
            }]),
            progress: vec![ProgressPoint {
                time: t0.clone(),
                elapsed_s: 0.1,
                best_size: Some(71),
                best_depth: Some(12),
                delta_size: Some(0),
                windows_attempted: 0,
                unsat_count: 0,
                sat_improved: 0,
                neutral_jumps: 0,
                timeouts: 0,
            }],
            config: Some(vec![
                ConfigRow {
                    key: "target".to_string(),
                    value: "N17L71D12".to_string(),
                },
                ConfigRow {
                    key: "threads".to_string(),
                    value: "16".to_string(),
                },
                ConfigRow {
                    key: "mode".to_string(),
                    value: "smoke".to_string(),
                },
            ]),
            events: vec![EventRow {
                time: t0,
                event: "START".to_string(),
                detail: "Isolated smoke fixture started".to_string(),
            }],
            ..Default::default()
        })
        .unwrap_or_else(|e| {
            eprintln!("error: {e}");
            process::exit(1);
        });

    let t1 = now_utc_rfc3339();
    let p2 = pub_v
        .publish(&MeasurementPayload {
            status: Some(MeasurementStatus::Running),
            progress: vec![ProgressPoint {
                time: t1.clone(),
                elapsed_s: 30.2,
                best_size: None,
                best_depth: None,
                delta_size: None,
                windows_attempted: 12,
                unsat_count: 10,
                sat_improved: 0,
                neutral_jumps: 1,
                timeouts: 1,
            }],
            sat_windows: vec![
                SatWindowSample {
                    time: t1.clone(),
                    target: "N17L71D12".to_string(),
                    window_k: 14,
                    solve_ms: 66.0,
                    clauses: 79000,
                    cegar_rounds: 3,
                    status: "UNSAT".to_string(),
                },
                SatWindowSample {
                    time: t1.clone(),
                    target: "N17L71D12".to_string(),
                    window_k: 20,
                    solve_ms: 1850.0,
                    clauses: 182000,
                    cegar_rounds: 5,
                    status: "NEUTRAL".to_string(),
                },
            ],
            evolver: vec![EvolverSample {
                time: t1,
                moves_per_s: 125000.0,
                total_moves: 3_750_000,
                neutral_jumps: 1,
                pool_size: 8,
            }],
            ..Default::default()
        })
        .unwrap_or_else(|e| {
            eprintln!("error: {e}");
            process::exit(1);
        });

    let t2 = now_utc_rfc3339();
    let p3 = pub_v
        .publish(&MeasurementPayload {
            status: Some(MeasurementStatus::Completed),
            scoreboard: Some(vec![ScoreboardRow {
                target: "N17L71D12".to_string(),
                published_size: 71,
                published_depth: 12,
                best_size: 71,
                best_depth: 12,
                delta_size: 0,
                delta_depth: 0,
                verify_status: "PASS".to_string(),
                windows_attempted: 12,
                unsat_count: 10,
                sat_improved: 0,
                neutral_jumps: 1,
                timeouts: 1,
                evolver_moves: 3_750_000,
            }]),
            progress: vec![ProgressPoint {
                time: t2.clone(),
                elapsed_s: 31.0,
                best_size: Some(71),
                best_depth: Some(12),
                delta_size: Some(0),
                windows_attempted: 12,
                unsat_count: 10,
                sat_improved: 0,
                neutral_jumps: 1,
                timeouts: 1,
            }],
            events: vec![EventRow {
                time: t2,
                event: "COMPLETED".to_string(),
                detail: "Smoke fixture complete".to_string(),
            }],
            ..Default::default()
        })
        .unwrap_or_else(|e| {
            eprintln!("error: {e}");
            process::exit(1);
        });

    let exp_dir = pub_v.experiment_dir().expect("spool enabled");
    println!("EXP_DIR={}", exp_dir.display());
    println!("DEF={}", exp_dir.join("definitions/00000001.json").display());
    for p in [p1, p2, p3].into_iter().flatten() {
        println!("MEAS={}", p.display());
    }
}

fn parse_flag_value(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn write_network(path: &Path, net: &Network) {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = fs::create_dir_all(parent);
    }
    fs::write(path, net.to_json()).unwrap_or_else(|e| {
        eprintln!("failed to write {}: {e}", path.display());
        process::exit(1);
    });
    println!("wrote {}", path.display());
}

fn cmd_verify(args: &[String]) {
    if args.is_empty() {
        usage();
    }
    let path = Path::new(&args[0]);
    let scalar = has_flag(args, "--scalar");
    let threads = parse_flag_value(args, "--threads")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(1);

    let net = load_network_file(path).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        process::exit(1);
    });
    net.validate_structure().unwrap_or_else(|e| {
        eprintln!("structural error: {e}");
        process::exit(1);
    });

    let t0 = Instant::now();
    let res = if threads > 1 {
        verify_exhaustive_swar_parallel(&net, threads)
    } else {
        verify_exhaustive_swar(&net)
    };
    let swar_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let (_, dead) = net.prune_dead();
    println!(
        "{}: n={} size={} depth={} dead={} swar={} unsorted={}/{} ({:.3} ms)",
        path.display(),
        res.n,
        res.size,
        res.depth,
        dead.len(),
        if res.valid { "PASS" } else { "FAIL" },
        res.unsorted_count,
        res.total_inputs,
        swar_ms
    );
    if !res.valid {
        println!("first_counterexample={:?}", res.first_counterexample);
        process::exit(1);
    }

    if scalar {
        let t1 = Instant::now();
        let sc = verify_exhaustive_scalar(net.n, &net.as_pairs());
        let sc_ms = t1.elapsed().as_secs_f64() * 1000.0;
        match sc {
            Ok(()) => println!("scalar=PASS ({:.3} ms)", sc_ms),
            Err(ce) => {
                println!("scalar=FAIL ce={ce} ({:.3} ms)", sc_ms);
                process::exit(1);
            }
        }
    }
}

fn cmd_audit_baselines(args: &[String]) {
    let dir = parse_flag_value(args, "--dir").unwrap_or_else(|| "baselines".to_string());
    let scalar = has_flag(args, "--scalar");
    let threads = parse_flag_value(args, "--threads")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(1);

    let entries = load_baselines_dir(Path::new(&dir)).unwrap_or_else(|e| {
        eprintln!("error loading baselines: {e}");
        process::exit(1);
    });
    if entries.is_empty() {
        eprintln!("no baselines found in {dir}");
        process::exit(1);
    }

    let mut passed = 0usize;
    let mut failed = 0usize;
    for entry in &entries {
        let net = &entry.network;
        let t0 = Instant::now();
        let res = if threads > 1 {
            verify_exhaustive_swar_parallel(net, threads)
        } else {
            verify_exhaustive_swar(net)
        };
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        let size_ok = net.size() == entry.claimed_size;
        let depth_ok = net.depth() == entry.claimed_depth;
        let scalar_ok = if scalar {
            verify_exhaustive_scalar(net.n, &net.as_pairs()).is_ok()
        } else {
            true
        };
        let ok = res.valid && size_ok && depth_ok && scalar_ok;
        if ok {
            passed += 1;
        } else {
            failed += 1;
        }
        println!(
            "{:<14} n={:2} size={:2}(claim {:2}) depth={:2}(claim {:2}) role={:<12} swar={} scalar={} ({:.2} ms)",
            entry.id,
            entry.n,
            net.size(),
            entry.claimed_size,
            net.depth(),
            entry.claimed_depth,
            entry.role,
            if res.valid { "PASS" } else { "FAIL" },
            if scalar {
                if scalar_ok { "PASS" } else { "FAIL" }
            } else {
                "skip"
            },
            ms
        );
    }
    println!(
        "SUMMARY: total={} passed={} failed={}",
        entries.len(),
        passed,
        failed
    );
    if failed > 0 {
        process::exit(1);
    }
}

fn cmd_evolve(args: &[String]) {
    let n = parse_flag_value(args, "--n")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| usage());
    let size = parse_flag_value(args, "--size")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| usage());
    let max_depth = parse_flag_value(args, "--max-depth").and_then(|s| s.parse::<usize>().ok());
    let mode = parse_flag_value(args, "--mode").unwrap_or_else(|| "sa".to_string());
    let threads = parse_flag_value(args, "--threads")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(4);
    let secs = parse_flag_value(args, "--secs")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(10.0);
    let rng_seed = parse_flag_value(args, "--rng-seed")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(42);
    let pool_max = parse_flag_value(args, "--pool-max")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(32);
    let perturb = parse_flag_value(args, "--perturb")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(6);
    let keep_prefix = parse_flag_value(args, "--keep-prefix")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(0);
    let escape_slack = parse_flag_value(args, "--escape-slack")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(2);
    let out_path = parse_flag_value(args, "--out").map(PathBuf::from);
    let stop_first = has_flag(args, "--stop-first");

    let seeds: Vec<Network> = if let Some(sf) = parse_flag_value(args, "--seed-file") {
        let net = load_network_file(Path::new(&sf)).unwrap_or_else(|e| {
            eprintln!("error loading seed {sf}: {e}");
            process::exit(1);
        });
        vec![net]
    } else {
        Vec::new()
    };

    let cfg = EvolverConfig {
        n,
        target_size: size,
        max_depth,
        threads,
        time_limit_secs: secs,
        seed: rng_seed,
        diversity_pool_max: pool_max,
        perturb_strength: perturb,
        keep_prefix_len: keep_prefix,
        stop_on_first_valid: stop_first,
        ..Default::default()
    };

    let (a2, mut telemetry) = init_telemetry(
        args,
        "evolve",
        &format!("filum evolve N={n} target={size}"),
        "Pure-Rust evolutionary / SorterHunter sorting network search",
    );
    check_a2_or_exit(&a2, &mut telemetry, "evolve");

    let res = match mode.as_str() {
        "hunter" => {
            if seeds.is_empty() {
                eprintln!("error: --mode hunter requires --seed-file");
                process::exit(2);
            }
            sorter_hunter_walk(&seeds, &cfg, escape_slack)
        }
        "sa" => run_evolver(&cfg, &seeds),
        other => {
            eprintln!("unknown --mode '{other}' (expected sa or hunter)");
            process::exit(2);
        }
    };

    let st = &res.stats;
    println!(
        "evolver({mode}) done: steps={} ({:.0}/s) restarts={} cache_zero={} full_verifies={} valid={} distinct={} best_size={} best_depth={} best_err={} elapsed={:.2}s",
        st.total_steps,
        st.total_steps as f64 / st.elapsed_secs.max(1e-6),
        st.restarts,
        st.cache_zero_hits,
        st.full_verifies,
        st.valid_found,
        st.distinct_valid,
        st.best_size,
        st.best_depth,
        st.best_error,
        st.elapsed_secs
    );

    if let Some(ref best) = res.best {
        let vr = verify_exhaustive_swar(best);
        assert!(vr.valid, "internal error: evolver returned invalid network");
        println!(
            "BEST: n={} size={} depth={} valid={}",
            best.n,
            best.size(),
            best.depth(),
            vr.valid
        );
        if let Some(path) = out_path {
            write_network(&path, best);
        }
    }
    let now = now_utc_rfc3339();
    let _ = telemetry.publish(&MeasurementPayload {
        status: Some(MeasurementStatus::Completed),
        progress: vec![ProgressPoint {
            time: now.clone(),
            elapsed_s: st.elapsed_secs,
            best_size: res.best.as_ref().map(|b| b.size() as i64),
            best_depth: res.best.as_ref().map(|b| b.depth() as i64),
            delta_size: None,
            windows_attempted: 0,
            unsat_count: 0,
            sat_improved: i64::from(res.best.is_some()),
            neutral_jumps: 0,
            timeouts: 0,
        }],
        evolver: vec![EvolverSample {
            time: now,
            moves_per_s: st.total_steps as f64 / st.elapsed_secs.max(1e-6),
            total_moves: st.total_steps as i64,
            neutral_jumps: 0,
            pool_size: st.distinct_valid as i64,
        }],
        ..Default::default()
    });
}

fn resolve_marathon_targets(args: &[String]) -> Vec<MarathonTarget> {
    if let Some(in_path) = parse_flag_value(args, "--in") {
        let net = load_network_file(Path::new(&in_path)).unwrap_or_else(|e| {
            eprintln!("error loading {in_path}: {e}");
            process::exit(1);
        });
        let id = net
            .name
            .clone()
            .unwrap_or_else(|| format!("N{}L{}D{}", net.n, net.size(), net.depth()));
        return vec![MarathonTarget {
            id,
            published_size: net.size(),
            published_depth: net.depth(),
            initial_network: net,
        }];
    }

    let baselines_dir =
        parse_flag_value(args, "--baselines-dir").unwrap_or_else(|| "baselines".to_string());
    let entries = load_baselines_dir(Path::new(&baselines_dir)).unwrap_or_else(|e| {
        eprintln!("error loading baselines from {baselines_dir}: {e}");
        process::exit(1);
    });

    let raw_ids: Vec<String> = if let Some(csv) = parse_flag_value(args, "--targets") {
        csv.split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .collect()
    } else if let Some(single) = parse_flag_value(args, "--target") {
        vec![single]
    } else {
        usage()
    };

    if raw_ids.is_empty() {
        eprintln!("error: --targets must contain at least one target ID");
        process::exit(2);
    }

    raw_ids
        .into_iter()
        .map(|tid| {
            let entry = find_baseline(&entries, &tid).unwrap_or_else(|| {
                eprintln!("error: target '{tid}' not found in {baselines_dir}");
                process::exit(2);
            });
            MarathonTarget {
                id: entry.id.clone(),
                published_size: entry.claimed_size,
                published_depth: entry.claimed_depth,
                initial_network: entry.network.clone(),
            }
        })
        .collect()
}

fn cmd_lns(args: &[String]) {
    if has_flag(args, "--help") || has_flag(args, "-h") {
        println!("{}", usage_text());
        return;
    }

    let sched_opt = parse_flag_value(args, "--sched").map(|s| {
        SchedMode::parse(&s).unwrap_or_else(|| {
            eprintln!("unknown --sched '{s}' (expected flat16|ccd0-8t|ccd1-8t|dual16|split-ccd)");
            process::exit(2);
        })
    });
    let marathon_secs = parse_flag_value(args, "--secs").and_then(|s| s.parse::<u64>().ok());

    // Enter continuous unattended split-ccd marathon mode when `--secs` is passed with `--sched split-ccd`
    // (or when `--target`/`--targets` is given with `--sched split-ccd`).
    if sched_opt == Some(SchedMode::SplitCcd)
        && (marathon_secs.is_some()
            || has_flag(args, "--target")
            || has_flag(args, "--targets"))
    {
        use filum::adaptive::Mode;
        let early_abort = match parse_flag_value(args, "--early-abort").as_deref() {
            None if !has_flag(args, "--early-abort") => Mode::Off,
            Some("off") => Mode::Off,
            Some("observe") => Mode::Observe,
            Some("active") => Mode::Active,
            _ => {
                eprintln!("--early-abort requires off, observe or active");
                process::exit(2);
            }
        };
        let targets = resolve_marathon_targets(args);
        let secs = marathon_secs.unwrap_or(3600).max(1);
        let mode_name = parse_flag_value(args, "--mode").unwrap_or_else(|| "reduce".to_string());
        let delta_k = parse_flag_value(args, "--delta")
            .and_then(|s| s.parse::<isize>().ok())
            .unwrap_or(0);
        let marathon_mode = match mode_name.as_str() {
            "reduce" => MarathonMode::ReduceSize,
            "depth" => MarathonMode::CompressDepth {
                target_delta: delta_k,
            },
            other => {
                eprintln!("unknown marathon --mode '{other}' (expected reduce|depth)");
                process::exit(2);
            }
        };
        let out_dir = parse_flag_value(args, "--out-dir")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("results/marathon"));
        let records_dir = parse_flag_value(args, "--records-dir")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                if out_dir.starts_with("/tmp") {
                    out_dir.join("records")
                } else {
                    PathBuf::from("results/records")
                }
            });
        let baselines_dir = parse_flag_value(args, "--baselines-dir")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("baselines"));
        let win_timeout_ms = parse_flag_value(args, "--win-timeout-ms")
            .or_else(|| parse_flag_value(args, "--stage1-ms"))
            .or_else(|| parse_flag_value(args, "--window-ms"))
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(5_000)
            .max(250);
        let escape_slack = parse_flag_value(args, "--escape-slack")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(3)
            .max(1);
        let self_dual = parse_flag_value(args, "--self-dual")
            .map(|s| {
                SelfDualPolicy::parse(&s).unwrap_or_else(|| {
                    eprintln!("unknown --self-dual '{s}' (expected auto|on|off)");
                    process::exit(2);
                })
            })
            .unwrap_or(SelfDualPolicy::Auto);
        let late_cones = has_flag(args, "--late-cones");
        let late_cones_max = parse_flag_value(args, "--late-cones-max")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(2);
        let p5 = MarathonP5Options {
            late_cones,
            late_cones_max,
        };
        let telemetry_secs = parse_flag_value(args, "--telemetry-secs")
            .and_then(|s| s.parse::<f64>().ok())
            .unwrap_or(3.0)
            .clamp(1.0, 60.0);
        let checkpoint_secs = parse_flag_value(args, "--checkpoint-secs")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(300)
            .max(30);
        let max_queue = parse_flag_value(args, "--max-queue")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(64)
            .max(4);
        let rotate_secs = parse_flag_value(args, "--rotate-secs")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(1800)
            .max(60);
        let seed = parse_flag_value(args, "--rng-seed")
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0x5A71_1450_BEEF_CAFE);
        let default_spans = match marathon_mode {
            MarathonMode::ReduceSize => vec![3],
            MarathonMode::CompressDepth { .. } => vec![4],
        };
        let layer_spans: Vec<usize> = parse_flag_value(args, "--layer-spans")
            .map(|csv| {
                csv.split(',')
                    .filter_map(|p| p.trim().parse::<usize>().ok())
                    .filter(|&k| k >= 1 && k <= 8)
                    .collect()
            })
            .filter(|v: &Vec<usize>| !v.is_empty())
            .unwrap_or(default_spans);
        let default_max_window_k = match marathon_mode {
            MarathonMode::ReduceSize => 0,
            MarathonMode::CompressDepth { .. } => 30,
        };
        let max_window_k = parse_flag_value(args, "--max-window-k")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(default_max_window_k);
        let knuth_orbit = parse_flag_value(args, "--knuth-orbit")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(4);
        let ccd0_cpus: Vec<usize> = parse_flag_value(args, "--ccd0-cpus")
            .map(|s| parse_cpu_list(&s))
            .unwrap_or_default();
        let ccd1_cpus: Vec<usize> = parse_flag_value(args, "--ccd1-cpus")
            .map(|s| parse_cpu_list(&s))
            .unwrap_or_default();
        let ccd0_workers = parse_flag_value(args, "--ccd0-workers")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(0);
        let ccd1_workers = parse_flag_value(args, "--ccd1-workers")
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(0);
        let evolver_burst_secs = if secs <= 30 { 2.5 } else { 4.0 };

        let label = targets
            .iter()
            .map(|t| t.id.as_str())
            .collect::<Vec<_>>()
            .join("-");
        let prefix = format!("marathon-{label}");
        let auto_title = {
            let topo = CpuTopology::detect();
            let quota = filum::marathon::detect_cgroup_cpu_quota();
            let (c0, c1, _) = filum::marathon::resolve_split_ccd_cpus(
                &topo,
                &ccd0_cpus,
                &ccd1_cpus,
                ccd0_workers,
                ccd1_workers,
                quota,
            );
            let spans_str = layer_spans
                .iter()
                .map(|s| s.to_string())
                .collect::<Vec<_>>()
                .join(",");
            let to_str = if win_timeout_ms % 1000 == 0 {
                format!("{}s", win_timeout_ms / 1000)
            } else {
                format!("{win_timeout_ms}ms")
            };
            let dur_str = if secs >= 3600 && secs % 3600 == 0 {
                format!("{}h", secs / 3600)
            } else if secs >= 3600 {
                format!("{}h{}m", secs / 3600, (secs % 3600) / 60)
            } else if secs >= 60 && secs % 60 == 0 {
                format!("{}m", secs / 60)
            } else {
                format!("{secs}s")
            };
            let k_str = if max_window_k > 0 {
                format!(" · k<={max_window_k}")
            } else {
                String::new()
            };
            let orb_str = if knuth_orbit > 0 {
                format!(" · orb{knuth_orbit}")
            } else {
                String::new()
            };
            let cone_str = if late_cones {
                format!(" · cones{late_cones_max}")
            } else {
                String::new()
            };
            let target_str = match marathon_mode {
                MarathonMode::ReduceSize => label.clone(),
                MarathonMode::CompressDepth { target_delta } => {
                    let tgt_d = targets
                        .first()
                        .map_or(0, |t| t.published_depth.saturating_sub(1));
                    let d_str = if target_delta > 0 {
                        format!("δ+{target_delta}")
                    } else if target_delta == 0 {
                        "δ0".to_string()
                    } else {
                        format!("δ{target_delta}")
                    };
                    format!("{label}->d{tgt_d}({d_str})")
                }
            };
            format!(
                "{target_str} · {}+{} · {spans_str}L · {to_str}{k_str}{orb_str}{cone_str} · {dur_str}",
                c0.len(),
                c1.len()
            )
        };
        let title = parse_flag_value(args, "--title").unwrap_or(auto_title);
        let (a2, mut telemetry) = init_marathon_telemetry(
            args,
            &prefix,
            &title,
            "Heterogeneous CCD1 SWAR evolver + 4D MAP-Elites + CCD0 pinned incremental CEGAR SAT-LNS marathon",
            telemetry_secs,
            secs as f64,
            early_abort,
        );
        check_a2_or_exit(&a2, &mut telemetry, "marathon");

        let mcfg = MarathonConfig {
            targets,
            mode: marathon_mode,
            secs,
            rotate_secs,
            out_dir,
            records_dir,
            baselines_dir,
            win_timeout_ms,
            escape_slack,
            self_dual,
            max_queue,
            telemetry_secs,
            checkpoint_secs,
            seed,
            layer_spans,
            max_window_k,
            knuth_orbit,
            evolver_burst_secs,
            ccd0_workers,
            ccd1_workers,
            ccd0_cpus,
            ccd1_cpus,
        };
        let _ = run_split_ccd_marathon_controlled(&mcfg, &p5, &a2, &mut telemetry, early_abort);
        return;
    }

    if has_flag(args, "--early-abort") {
        eprintln!("--early-abort requires a split-ccd marathon");
        process::exit(2);
    }
    let net = if let Some(in_path) = parse_flag_value(args, "--in") {
        load_network_file(Path::new(&in_path)).unwrap_or_else(|e| {
            eprintln!("error loading {in_path}: {e}");
            process::exit(1);
        })
    } else if has_flag(args, "--target") {
        let mut t = resolve_marathon_targets(args);
        t.remove(0).initial_network
    } else {
        usage()
    };
    let geom_name = parse_flag_value(args, "--geom").unwrap_or_else(|| "slice".to_string());
    let len = parse_flag_value(args, "--len")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(10);
    let stride = parse_flag_value(args, "--stride")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or((len / 2).max(1));
    let band_wires = parse_flag_value(args, "--band-wires")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(10);
    let layer_span = parse_flag_value(args, "--layer-span")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(3);
    let start_layer_filter =
        parse_flag_value(args, "--start-layer").and_then(|s| s.parse::<usize>().ok());
    let mode_name = parse_flag_value(args, "--mode").unwrap_or_else(|| "reduce".to_string());
    let drop_k = parse_flag_value(args, "--drop")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(1);
    let delta_k = parse_flag_value(args, "--delta")
        .and_then(|s| s.parse::<isize>().ok())
        .unwrap_or(0);
    let allow_extra_wires = parse_flag_value(args, "--allow-extra-wires")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(0);
    let self_dual_policy = parse_flag_value(args, "--self-dual")
        .map(|s| {
            SelfDualPolicy::parse(&s).unwrap_or_else(|| {
                eprintln!("unknown --self-dual '{s}' (expected auto|on|off)");
                process::exit(2);
            })
        })
        .unwrap_or(SelfDualPolicy::Off);
    let max_depth = parse_flag_value(args, "--max-depth")
        .and_then(|s| s.parse::<usize>().ok())
        .or_else(|| {
            (mode_name == "depth").then_some(net.depth().saturating_sub(1))
        });
    let enc_name = parse_flag_value(args, "--encoding").unwrap_or_else(|| "auto".to_string());
    let threads = parse_flag_value(args, "--threads")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(16);
    let round_ms = parse_flag_value(args, "--round-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(8_000);
    let portfolio_ms = parse_flag_value(args, "--portfolio-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(60_000);
    let window_ms = parse_flag_value(args, "--window-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(120_000);
    let initial_seeds = parse_flag_value(args, "--seeds")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(0);
    let batch_size = parse_flag_value(args, "--batch")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(0);
    let seed = parse_flag_value(args, "--rng-seed")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(0x5A71_1450_BEEF_CAFE);
    let stage1_ms = parse_flag_value(args, "--stage1-ms").and_then(|s| s.parse::<u64>().ok());
    let stage2_ms = parse_flag_value(args, "--stage2-ms").and_then(|s| s.parse::<u64>().ok());
    let lpt_sort = !has_flag(args, "--no-lpt");
    let stage2_escalate = !has_flag(args, "--no-escalate");
    let out_path = parse_flag_value(args, "--out").map(PathBuf::from);

    let mode = match mode_name.as_str() {
        "reduce" => LnsMode::ReduceSize { target_drop: drop_k },
        "neutral" => LnsMode::NeutralJump,
        "depth" => LnsMode::CompressDepth {
            max_layers: layer_span.saturating_sub(1).max(1),
            target_delta: delta_k,
        },
        other => {
            eprintln!("unknown --mode '{other}'");
            process::exit(2);
        }
    };
    let encoding = match enc_name.as_str() {
        "auto" => WindowEncoding::Auto,
        "slot" => WindowEncoding::Slot,
        "layer" => WindowEncoding::Layer,
        other => {
            eprintln!("unknown --encoding '{other}'");
            process::exit(2);
        }
    };

    let mut windows = match geom_name.as_str() {
        "slice" => generate_comparator_windows(&net, len, stride),
        "layers" => generate_layer_windows(&net, layer_span),
        "wires" => generate_wire_subset_windows(&net, band_wires, layer_span),
        other => {
            eprintln!("unknown --geom '{other}'");
            process::exit(2);
        }
    };
    if let Some(sl_req) = start_layer_filter {
        windows.retain(|g| match g {
            WindowGeometry::LayerSlice { start_layer, .. }
            | WindowGeometry::WireSubset { start_layer, .. } => *start_layer == sl_req,
            WindowGeometry::ComparatorSlice { .. } => true,
        });
    }
    let cfg = LnsConfig {
        mode,
        encoding,
        max_depth_limit: max_depth,
        allow_extra_wires,
        initial_seeds,
        batch_size,
        round_timeout_ms: round_ms,
        portfolio_threads: threads,
        portfolio_timeout_ms: portfolio_ms,
        window_timeout_ms: window_ms,
        seed,
        ..Default::default()
    };

    let lns_title = parse_flag_value(args, "--title")
        .unwrap_or_else(|| format!("filum lns N={} {geom_name}/{mode_name}", net.n));
    let (a2, mut telemetry) = init_telemetry(
        args,
        "lns",
        &lns_title,
        "Pure-Rust SAT-LNS window re-synthesis powered by nodus",
    );
    check_a2_or_exit(&a2, &mut telemetry, "lns");

    let sd_modes: Vec<bool> = match (net.n.is_multiple_of(2) && net.is_self_dual(), self_dual_policy) {
        (true, SelfDualPolicy::On) => vec![true],
        (true, SelfDualPolicy::Auto) => vec![true, false],
        _ => vec![false],
    };

    let t0 = Instant::now();
    let (status, maybe_net, results) = if let Some(sched) = sched_opt {
        let mut items: Vec<LnsWorkItem> = Vec::new();
        for &sd in &sd_modes {
            for geom in &windows {
                let idx = items.len();
                items.push(LnsWorkItem {
                    orig_index: idx,
                    geom: geom.clone(),
                    extra_layers: 0,
                    self_dual: sd,
                    seed: cfg.seed.wrapping_add(idx as u64 * 0x9E37_79B9),
                    priority_hint: estimate_window_difficulty(&net, geom, 0)
                        + if sd { 1 << 20 } else { 0 },
                });
            }
        }
        if sched == SchedMode::SplitCcd {
            // Heterogeneous split-ccd: CCD1 (high-clock) runs SWAR evolver continuously,
            // pushing deduplicated fresh valid networks into CCD0's live LNS queue.
            let topo = CpuTopology::detect();
            let ev_cpus = sched.evolver_cpus(&topo);
            let stop_ev = Arc::new(AtomicBool::new(false));
            let queue: Arc<Mutex<VecDeque<Network>>> = Arc::new(Mutex::new(VecDeque::new()));
            let seen_fp: Arc<Mutex<HashSet<u64>>> = Arc::new(Mutex::new(HashSet::new()));
            seen_fp
                .lock()
                .unwrap()
                .insert(net.dual_canonical_fingerprint());

            let ev_stop_c = Arc::clone(&stop_ev);
            let ev_queue_c = Arc::clone(&queue);
            let ev_seen_c = Arc::clone(&seen_fp);
            let ev_seed_net = net.clone();
            let ev_threads = ev_cpus.len().max(1);
            let ev_handle = std::thread::spawn(move || {
                let _aff = ScopedAffinity::new(&ev_cpus);
                let target_sz = ev_seed_net.size();
                let ev_seen_sink = Arc::clone(&ev_seen_c);
                let ev_queue_sink = Arc::clone(&ev_queue_c);
                let sink: NetworkSink = Arc::new(move |cand: Network| {
                    if cand.size() <= target_sz
                        && max_depth.is_none_or(|md| cand.depth() <= md)
                        && ev_seen_sink
                            .lock()
                            .unwrap()
                            .insert(cand.dual_canonical_fingerprint())
                    {
                        ev_queue_sink.lock().unwrap().push_back(cand);
                    }
                });
                let ecfg = EvolverConfig {
                    n: ev_seed_net.n,
                    target_size: target_sz,
                    max_depth,
                    threads: ev_threads,
                    time_limit_secs: 3600.0,
                    seed,
                    diversity_pool_max: 64,
                    prune_valid: true,
                    stop_on_first_valid: false,
                    ..Default::default()
                };
                let _ = sorter_hunter_walk_with_control(
                    std::slice::from_ref(&ev_seed_net),
                    &ecfg,
                    2,
                    Some(ev_stop_c),
                    Some(sink),
                );
            });

            let bcfg = LnsBatchConfig {
                sched,
                sat_workers: 0,
                stage1_timeout_ms: stage1_ms,
                stage2_escalate,
                stage2_threads: 0,
                stage2_timeout_ms: stage2_ms,
                lpt_sort,
                stop_on_first_hit: true,
                base_cfg: cfg.clone(),
            };
            let br = run_lns_batch(&net, &items, &bcfg, None);
            let mut best_st = if br.results.iter().any(|r| r.status == LnsStatus::Improved) {
                LnsStatus::Improved
            } else if br.results.iter().any(|r| r.status == LnsStatus::Neutral) {
                LnsStatus::Neutral
            } else if br.results.iter().any(|r| r.status == LnsStatus::Timeout) {
                LnsStatus::Timeout
            } else {
                LnsStatus::Unsat
            };
            let mut best_net = br
                .results
                .iter()
                .find(|r| matches!(r.status, LnsStatus::Improved | LnsStatus::Neutral))
                .and_then(|r| r.network.clone());
            // Drain any fresh CCD1 basins if CCD0 did not yet improve.
            if best_st != LnsStatus::Improved {
                while let Some(fresh) = queue.lock().unwrap().pop_front() {
                    if fresh.size() < net.size() {
                        best_st = LnsStatus::Improved;
                        best_net = Some(fresh);
                        break;
                    }
                }
            }
            stop_ev.store(true, Ordering::Release);
            let _ = ev_handle.join();
            println!(
                "sched=split-ccd s1_ms={:.1} s2_ms={:.1} bar_idle_ms={:.1} s1_unsat={} s1_to={} s2_att={}",
                br.stage1_wall_ms,
                br.stage2_wall_ms,
                br.barrier_idle_ms,
                br.stage1_unsat,
                br.stage1_timeouts,
                br.stage2_attempted
            );
            (best_st, best_net, br.results)
        } else {
            let bcfg = LnsBatchConfig {
                sched,
                sat_workers: 0,
                stage1_timeout_ms: stage1_ms,
                stage2_escalate,
                stage2_threads: 0,
                stage2_timeout_ms: stage2_ms,
                lpt_sort,
                stop_on_first_hit: true,
                base_cfg: cfg.clone(),
            };
            let br = run_lns_batch(&net, &items, &bcfg, None);
            let best_st = if br.results.iter().any(|r| r.status == LnsStatus::Improved) {
                LnsStatus::Improved
            } else if br.results.iter().any(|r| r.status == LnsStatus::Neutral) {
                LnsStatus::Neutral
            } else if br.results.iter().any(|r| r.status == LnsStatus::Timeout) {
                LnsStatus::Timeout
            } else {
                LnsStatus::Unsat
            };
            let best_net = br
                .results
                .iter()
                .find(|r| matches!(r.status, LnsStatus::Improved | LnsStatus::Neutral))
                .and_then(|r| r.network.clone());
            println!(
                "sched={} cpus={:?} s1_ms={:.1} s2_ms={:.1} bar_idle_ms={:.1} s1_unsat={} s1_to={} s2_att={}",
                sched.as_str(),
                br.sat_cpus_used,
                br.stage1_wall_ms,
                br.stage2_wall_ms,
                br.barrier_idle_ms,
                br.stage1_unsat,
                br.stage1_timeouts,
                br.stage2_attempted
            );
            (best_st, best_net, br.results)
        }
    } else {
        sweep_windows(&net, &windows, &cfg)
    };
    let elapsed = t0.elapsed().as_secs_f64();
    let unsat = results.iter().filter(|r| r.status == LnsStatus::Unsat).count();
    let timeout = results.iter().filter(|r| r.status == LnsStatus::Timeout).count();
    let skipped = results.iter().filter(|r| r.status == LnsStatus::Skipped).count();
    println!(
        "lns({geom_name}/{mode_name}) status={status:?} windows={} unsat={} timeout={} skipped={} elapsed={:.2}s",
        results.len(),
        unsat,
        timeout,
        skipped,
        elapsed
    );
    if results.len() <= 32 {
        for (i, r) in results.iter().enumerate() {
            println!(
                "  win[{i:02}]: status={:?} k={} aw={} O(P)={} failPS={} rounds={} clauses={} ms={:.1}",
                r.status,
                r.window_k,
                r.active_wires,
                r.op_size,
                r.failing_ps_count,
                r.telemetry.cegar_rounds,
                r.telemetry.clauses,
                r.telemetry.total_solve_ms
            );
        }
    }
    if let Some(ref best) = maybe_net {
        let rep = filum::marathon::verify_record_double(best);
        assert!(
            rep.valid,
            "internal error: lns returned invalid network ({:?})",
            rep.error
        );
        println!(
            "RESULT: n={} size={}->{} depth={}->{} swar=PASS ({:.1}ms) scalar=PASS ({:.1}ms)",
            best.n,
            net.size(),
            best.size(),
            net.depth(),
            best.depth(),
            rep.swar_ms,
            rep.scalar_ms
        );
        if let Some(path) = out_path {
            write_network(&path, best);
        }
    }
    let now = now_utc_rfc3339();
    let sat_samples: Vec<SatWindowSample> = results
        .iter()
        .take(256)
        .map(|r| SatWindowSample {
            time: now.clone(),
            target: format!("N{}L{}D{}", net.n, net.size(), net.depth()),
            window_k: r.window_k as i64,
            solve_ms: r.telemetry.total_solve_ms,
            clauses: r.telemetry.clauses as i64,
            cegar_rounds: r.telemetry.cegar_rounds as i64,
            status: format!("{:?}", r.status).to_ascii_uppercase(),
        })
        .collect();
    let improved = i64::from(status == LnsStatus::Improved);
    let neutral = i64::from(status == LnsStatus::Neutral);
    let _ = telemetry.publish(&MeasurementPayload {
        status: Some(MeasurementStatus::Completed),
        progress: vec![ProgressPoint {
            time: now,
            elapsed_s: elapsed,
            best_size: Some(maybe_net.as_ref().map_or(net.size(), Network::size) as i64),
            best_depth: Some(maybe_net.as_ref().map_or(net.depth(), Network::depth) as i64),
            delta_size: Some(
                maybe_net.as_ref().map_or(net.size(), Network::size) as i64 - net.size() as i64,
            ),
            windows_attempted: results.len() as i64,
            unsat_count: unsat as i64,
            sat_improved: improved,
            neutral_jumps: neutral,
            timeouts: timeout as i64,
        }],
        sat_windows: sat_samples,
        ..Default::default()
    });
    if a2.stop_requested() {
        let _ = write_checkpoint_atomic(
            &a2.session_dir.join(".a2/last-lns-checkpoint.json"),
            &maybe_net.as_ref().unwrap_or(&net).to_json(),
        );
        process::exit(A2_EXIT_STOPPED);
    }
}

fn cmd_cegar(args: &[String]) {
    let n = parse_flag_value(args, "--n")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| usage());
    let depth = parse_flag_value(args, "--depth")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| usage());
    let max_size = parse_flag_value(args, "--max-size").and_then(|s| s.parse::<usize>().ok());
    let prefix_name = parse_flag_value(args, "--prefix").unwrap_or_else(|| "first".to_string());
    let prefix = match prefix_name.as_str() {
        "none" => PrefixKind::None,
        "first" => PrefixKind::FirstLayerMaximal,
        "green" => PrefixKind::GreenTwoLayer,
        other => {
            eprintln!("unknown --prefix '{other}'");
            process::exit(2);
        }
    };
    let dual_sym = has_flag(args, "--dual-sym");
    let no_endgame = has_flag(args, "--no-endgame");
    let threads = parse_flag_value(args, "--threads")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(16);
    let round_ms = parse_flag_value(args, "--round-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(8_000);
    let portfolio_ms = parse_flag_value(args, "--portfolio-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(60_000);
    let total_ms = parse_flag_value(args, "--total-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(300_000);
    let initial_seeds = parse_flag_value(args, "--seeds")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(32);
    let batch_size = parse_flag_value(args, "--batch")
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(24);
    let certify_dir = parse_flag_value(args, "--certify-dir").map(PathBuf::from);
    let seed = parse_flag_value(args, "--rng-seed")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(0xC0DE_5EED_1234_5678);
    let out_path = parse_flag_value(args, "--out").map(PathBuf::from);

    let mut cfg = CegarConfig::new(n, depth);
    cfg.max_size = max_size;
    cfg.prefix = prefix;
    cfg.dual_symmetric = dual_sym;
    cfg.endgame_adjacent_only = !no_endgame;
    cfg.portfolio_threads = threads;
    cfg.round_timeout_ms = round_ms;
    cfg.portfolio_timeout_ms = portfolio_ms;
    cfg.total_timeout_ms = total_ms;
    cfg.initial_seeds = initial_seeds;
    cfg.batch_size = batch_size;
    cfg.certify_unsat_dir = certify_dir;
    cfg.seed = seed;

    let (a2, mut telemetry) = init_telemetry(
        args,
        "cegar",
        &format!("filum cegar N={n} d={depth}"),
        "Pure-Rust prefix-guided CEGAR synthesis powered by nodus",
    );
    check_a2_or_exit(&a2, &mut telemetry, "cegar");

    let res = synthesize_cegar(&cfg);
    println!(
        "cegar(n={n}, d={depth}, max_size={max_size:?}) status={:?} rounds={} tests={} vars={} clauses={} solve_ms={} lrat_verified={}",
        res.status,
        res.telemetry.cegar_rounds,
        res.final_test_count,
        res.telemetry.vars,
        res.telemetry.clauses,
        res.telemetry.total_solve_ms,
        res.lrat_verified
    );
    if res.status == CegarStatus::Sat
        && let Some(ref net) = res.network
    {
        let vr = verify_exhaustive_swar(net);
        assert!(vr.valid, "internal error: cegar returned invalid network");
        println!(
            "SAT: n={} size={} depth={} swar=PASS",
            net.n,
            net.size(),
            net.depth()
        );
        if let Some(path) = out_path {
            write_network(&path, net);
        }
    }
    let now = now_utc_rfc3339();
    let _ = telemetry.publish(&MeasurementPayload {
        status: Some(match res.status {
            CegarStatus::Timeout => MeasurementStatus::Interrupted,
            _ => MeasurementStatus::Completed,
        }),
        progress: vec![ProgressPoint {
            time: now.clone(),
            elapsed_s: res.telemetry.total_solve_ms / 1000.0,
            best_size: res.network.as_ref().map(|b| b.size() as i64),
            best_depth: res.network.as_ref().map(|b| b.depth() as i64),
            delta_size: None,
            windows_attempted: 1,
            unsat_count: i64::from(res.status == CegarStatus::Unsat),
            sat_improved: i64::from(res.status == CegarStatus::Sat),
            neutral_jumps: 0,
            timeouts: i64::from(res.status == CegarStatus::Timeout),
        }],
        events: vec![EventRow {
            time: now,
            event: format!("{:?}", res.status).to_ascii_uppercase(),
            detail: format!("n={n} d={depth} lrat_verified={}", res.lrat_verified),
        }],
        ..Default::default()
    });
    if res.status == CegarStatus::Timeout {
        process::exit(3);
    }
}

fn cmd_calibrate(args: &[String]) {
    let certify_dir = parse_flag_value(args, "--certify-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::env::temp_dir().join("filum_calibrate"));
    let _ = fs::create_dir_all(&certify_dir);

    let mut cfg_sat = CegarConfig::new(6, 5);
    cfg_sat.portfolio_threads = 1;
    let r_sat = synthesize_cegar(&cfg_sat);
    let sat_ok = r_sat.status == CegarStatus::Sat
        && r_sat
            .network
            .as_ref()
            .is_some_and(|net| verify_exhaustive_scalar(net.n, &net.as_pairs()).is_ok());
    println!(
        "N=6 d5 SAT:   {} rounds={} solve_ms={}",
        if sat_ok { "PASS" } else { "FAIL" },
        r_sat.telemetry.cegar_rounds,
        r_sat.telemetry.total_solve_ms
    );

    let mut cfg_unsat = CegarConfig::new(6, 4);
    cfg_unsat.portfolio_threads = 1;
    cfg_unsat.certify_unsat_dir = Some(certify_dir);
    let r_unsat = synthesize_cegar(&cfg_unsat);
    let unsat_ok = r_unsat.status == CegarStatus::Unsat && r_unsat.lrat_verified;
    println!(
        "N=6 d4 UNSAT: {} lrat_verified={} rounds={} solve_ms={}",
        if unsat_ok { "PASS" } else { "FAIL" },
        r_unsat.lrat_verified,
        r_unsat.telemetry.cegar_rounds,
        r_unsat.telemetry.total_solve_ms
    );
    if !sat_ok || !unsat_ok {
        process::exit(1);
    }
}

fn cmd_topo() {
    let topo = CpuTopology::detect();
    println!("{}", topo.summary());
    println!("ccd0_physical={:?}", topo.ccd0_physical());
    println!("ccd1_physical={:?}", topo.ccd1_physical());
    println!("all_physical={:?}", topo.all_physical());
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    match args[0].as_str() {
        "verify" => cmd_verify(&args[1..]),
        "audit-baselines" => cmd_audit_baselines(&args[1..]),
        "evolve" => cmd_evolve(&args[1..]),
        "lns" => cmd_lns(&args[1..]),
        "cegar" => cmd_cegar(&args[1..]),
        "calibrate" => cmd_calibrate(&args[1..]),
        "topo" => cmd_topo(),
        "visualis-smoke" => cmd_visualis_smoke(&args[1..]),
        _ => usage(),
    }
}
