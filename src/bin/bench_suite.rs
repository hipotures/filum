//! Deterministic benchmark & soundness gate suite for `sortnet` (`S1`, `S2`, `S3`).
//!
//! Strictly built from `baselines/known_best.json` (zero `results/` dependencies).
//! Includes a built-in 100 ms Linux `/proc/stat` per-CPU sampler reporting
//! `avg_busy_cores`, `ccd0_busy` (`0-7,16-23`), `ccd1_busy` (`8-15,24-31`),
//! `p10/p50/p90`, and `stall_pct` (`total_busy <= 2.0` cores).
//!
//! Uses clean subprocess re-exec via `taskset -c <mask>` per scheduling mode so
//! `nodus::PortfolioSolver`'s global `SHARED_POOL` inherits exact CCD affinity.

use std::collections::HashSet;
use std::env;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use nodus::PinMode;
use sortnet::baselines::{BaselineEntry, load_baselines_dir};
use sortnet::cegar_sat::{CegarConfig, CegarStatus, PrefixKind, synthesize_cegar};
use sortnet::evolver::{EvolverConfig, early_layer_ruin_recreate, sorter_hunter_walk};
use sortnet::lns_sat::{
    LnsConfig, LnsMode, LnsStatus, WindowEncoding, WindowGeometry, estimate_window_difficulty,
    optimize_window_with_options,
};
use sortnet::network::{Network, compute_layers};
use sortnet::topology::{CpuTopology, pin_current_thread_to_cpu};
use sortnet::verifier::{verify_exhaustive_scalar, verify_exhaustive_swar_comparators};

// ---------------------------------------------------------------------------
// 100 ms Linux /proc/stat CPU utilization sampler
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default)]
struct CpuJiffies {
    busy: u64,
    total: u64,
}

#[derive(Clone, Copy, Debug, Default)]
struct CpuSample {
    total_busy: f64,
    ccd0_busy: f64,
    ccd1_busy: f64,
}

#[derive(Clone, Debug, Default)]
struct CpuSummary {
    samples: usize,
    avg_busy: f64,
    ccd0_avg: f64,
    ccd1_avg: f64,
    p10_busy: f64,
    p50_busy: f64,
    p90_busy: f64,
    max_busy: f64,
    stall_pct: f64,
}

fn is_ccd0_cpu(cpu: usize) -> bool {
    (cpu <= 7) || (16..=23).contains(&cpu)
}

fn is_ccd1_cpu(cpu: usize) -> bool {
    (8..=15).contains(&cpu) || (24..=31).contains(&cpu)
}

fn read_proc_stat_cpus() -> Vec<(usize, CpuJiffies)> {
    let Ok(text) = fs::read_to_string("/proc/stat") else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(32);
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("cpu") else {
            continue;
        };
        if rest.is_empty() || !rest.as_bytes()[0].is_ascii_digit() {
            continue;
        }
        let mut parts = rest.split_whitespace();
        let Some(idx_s) = parts.next() else {
            continue;
        };
        let Ok(cpu_idx) = idx_s.parse::<usize>() else {
            continue;
        };
        let mut fields = [0u64; 10];
        let mut nfields = 0;
        for f in parts.take(10) {
            if let Ok(v) = f.parse::<u64>() {
                fields[nfields] = v;
                nfields += 1;
            }
        }
        if nfields < 4 {
            continue;
        }
        let total: u64 = fields[..nfields].iter().sum();
        let idle = fields[3] + if nfields > 4 { fields[4] } else { 0 };
        let busy = total.saturating_sub(idle);
        out.push((cpu_idx, CpuJiffies { busy, total }));
    }
    out
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = ((sorted.len() - 1) as f64 * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

struct CpuSampler {
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<CpuSummary>>,
}

impl CpuSampler {
    fn start() -> Self {
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let handle = thread::spawn(move || {
            let mut prev = read_proc_stat_cpus();
            let mut samples: Vec<CpuSample> = Vec::with_capacity(512);
            while !stop_bg.load(Ordering::Relaxed) {
                thread::sleep(Duration::from_millis(100));
                let cur = read_proc_stat_cpus();
                if cur.len() == prev.len() && !cur.is_empty() {
                    let mut total_busy = 0.0;
                    let mut ccd0_busy = 0.0;
                    let mut ccd1_busy = 0.0;
                    for ((id, c), (pid, p)) in cur.iter().zip(prev.iter()) {
                        if id != pid {
                            continue;
                        }
                        let dt = c.total.saturating_sub(p.total);
                        if dt == 0 {
                            continue;
                        }
                        let db = c.busy.saturating_sub(p.busy);
                        let frac = (db as f64) / (dt as f64);
                        total_busy += frac;
                        if is_ccd0_cpu(*id) {
                            ccd0_busy += frac;
                        } else if is_ccd1_cpu(*id) {
                            ccd1_busy += frac;
                        }
                    }
                    samples.push(CpuSample {
                        total_busy,
                        ccd0_busy,
                        ccd1_busy,
                    });
                }
                prev = cur;
            }
            if samples.is_empty() {
                return CpuSummary::default();
            }
            let n = samples.len() as f64;
            let avg_busy = samples.iter().map(|s| s.total_busy).sum::<f64>() / n;
            let ccd0_avg = samples.iter().map(|s| s.ccd0_busy).sum::<f64>() / n;
            let ccd1_avg = samples.iter().map(|s| s.ccd1_busy).sum::<f64>() / n;
            let stalls = samples.iter().filter(|s| s.total_busy <= 2.0).count();
            let mut vals: Vec<f64> = samples.iter().map(|s| s.total_busy).collect();
            vals.sort_by(|a, b| a.total_cmp(b));
            CpuSummary {
                samples: samples.len(),
                avg_busy,
                ccd0_avg,
                ccd1_avg,
                p10_busy: percentile_sorted(&vals, 0.10),
                p50_busy: percentile_sorted(&vals, 0.50),
                p90_busy: percentile_sorted(&vals, 0.90),
                max_busy: *vals.last().unwrap_or(&0.0),
                stall_pct: (stalls as f64) * 100.0 / n,
            }
        });
        Self {
            stop,
            handle: Some(handle),
        }
    }

    fn stop(mut self) -> CpuSummary {
        self.stop.store(true, Ordering::Relaxed);
        self.handle
            .take()
            .and_then(|h| h.join().ok())
            .unwrap_or_default()
    }
}

// ---------------------------------------------------------------------------
// Baseline helpers & dual verification
// ---------------------------------------------------------------------------

fn find_baseline<'a>(catalog: &'a [BaselineEntry], id: &str) -> &'a BaselineEntry {
    catalog
        .iter()
        .find(|e| e.id == id)
        .unwrap_or_else(|| panic!("missing baseline '{id}' in baselines/known_best.json"))
}

fn verify_both(net: &Network) -> Result<(), String> {
    let swar = verify_exhaustive_swar_comparators(net.n, &net.comparators);
    if !swar.valid {
        return Err(format!("SWAR verification FAILED on N={} size={}", net.n, net.size()));
    }
    let pairs: Vec<(usize, usize)> = net
        .comparators
        .iter()
        .map(|c| (c.i as usize, c.j as usize))
        .collect();
    if let Err(ce) = verify_exhaustive_scalar(net.n, &pairs) {
        return Err(format!(
            "SCALAR verification FAILED on N={} size={} ce={ce:#x}",
            net.n,
            net.size()
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Locked S1 (72 windows), S2 (8 cases), S3 (3 workloads) definitions
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct S1Window {
    idx: usize,
    group: &'static str,
    target: &'static str,
    desc: String,
    start_layer: usize,
    num_layers: usize,
    extra_layers: usize,
    self_dual: bool,
}

fn build_s1_windows() -> Vec<S1Window> {
    let mut out = Vec::with_capacity(72);
    let mut push = |group: &'static str,
                    target: &'static str,
                    s: usize,
                    e: usize,
                    extra: usize,
                    sd: bool| {
        let idx = out.len();
        let desc = if extra > 0 {
            format!("L{s}..{e}+{extra}L")
        } else {
            format!("L{s}..{e}")
        };
        out.push(S1Window {
            idx,
            group,
            target,
            desc,
            start_layer: s,
            num_layers: e - s,
            extra_layers: extra,
            self_dual: sd,
        });
    };

    // Group A — Fast Late (24)
    for (t, sd, ranges) in [
        ("N14L51D10", true, [(7, 10), (6, 9), (6, 10)]),
        ("N14L52D9", true, [(6, 9), (5, 8), (5, 9)]),
        ("N15L56D10", false, [(7, 10), (6, 9), (6, 10)]),
        ("N16L60D10", true, [(7, 10), (6, 9), (6, 10)]),
        ("N16L61D9", true, [(6, 9), (5, 8), (5, 9)]),
        ("N17L71D12", false, [(9, 12), (8, 11), (8, 12)]),
        ("N18L78D11", true, [(8, 11), (7, 10), (7, 11)]),
        ("N20L93D11", true, [(8, 11), (7, 10), (7, 11)]),
    ] {
        for (s, e) in ranges {
            push("A", t, s, e, 0, sd);
        }
    }

    // Group B — Medium 3L/4L (28)
    let group_b: &[(&str, bool, &[(usize, usize, usize)])] = &[
        ("N14L51D10", true, &[(4, 7, 0), (3, 6, 0), (3, 7, 0), (4, 6, 1)]),
        ("N15L56D10", false, &[(4, 7, 0), (3, 6, 0), (5, 8, 0), (5, 7, 1)]),
        ("N16L61D9", true, &[(3, 6, 0), (4, 7, 0), (3, 5, 1)]),
        ("N17L71D12", false, &[(5, 8, 0), (4, 7, 0), (6, 9, 0), (5, 7, 1)]),
        ("N17L72D11", false, &[(5, 8, 0), (4, 7, 0), (6, 9, 0)]),
        ("N18L77D12", true, &[(5, 8, 0), (6, 9, 0), (5, 7, 1)]),
        ("N18L78D11", true, &[(4, 7, 0), (5, 8, 0), (6, 8, 1)]),
        ("N19L85D12", false, &[(6, 9, 0), (5, 8, 0)]),
        ("N20L91D12", true, &[(6, 9, 0), (5, 8, 0)]),
    ];
    for &(t, sd, specs) in group_b {
        for &(s, e, ex) in specs {
            push("B", t, s, e, ex, sd);
        }
    }

    // Group C — Hard Early L0..L2 / Escalating (20)
    let group_c: &[(&str, bool, &[(usize, usize, usize)])] = &[
        ("N14L51D10", true, &[(1, 5, 0), (2, 6, 0), (1, 4, 0)]),
        ("N14L52D9", true, &[(1, 4, 0), (2, 5, 0)]),
        ("N16L61D9", true, &[(1, 3, 1), (1, 4, 0), (2, 5, 0)]),
        ("N17L71D12", false, &[(0, 3, 0), (1, 4, 0), (2, 5, 0), (3, 6, 0)]),
        ("N18L77D12", true, &[(2, 5, 0), (3, 6, 0)]),
        ("N19L86D11", false, &[(3, 5, 1), (4, 7, 0)]),
        ("N20L91D12", true, &[(2, 4, 1), (3, 7, 0)]),
        ("N20L93D11", true, &[(4, 7, 0), (5, 9, 0)]),
    ];
    for &(t, sd, specs) in group_c {
        for &(s, e, ex) in specs {
            push("C", t, s, e, ex, sd);
        }
    }

    assert_eq!(out.len(), 72, "S1 must have exactly 72 windows");
    out
}

#[derive(Clone)]
struct S1Row {
    idx: usize,
    group: &'static str,
    target: &'static str,
    desc: String,
    sd: bool,
    status: &'static str,
    k: usize,
    active_wires: usize,
    op_size: usize,
    fail_ps: usize,
    cegar_rounds: usize,
    tests: usize,
    vars: usize,
    clauses: usize,
    escalated: bool,
    wall_ms: f64,
    solve_ms: f64,
    conflicts: u64,
    // Phase timers from SatTelemetry.timers
    t_op_extract_ms: f64,
    t_cnf_build_ms: f64,
    t_solver_init_prefork_ms: f64,
    prefork_ms: f64,
    t_sat_solve_ms: f64,
    t_cegar_verify_ms: f64,
    t_barrier_idle_ms: f64,
}

fn status_str_lns(st: LnsStatus) -> &'static str {
    match st {
        LnsStatus::Improved => "IMPROVED",
        LnsStatus::Neutral => "NEUTRAL",
        LnsStatus::Unsat => "UNSAT",
        LnsStatus::Timeout => "TIMEOUT",
        LnsStatus::Skipped => "SKIPPED",
    }
}

fn status_char_lns(st: &str) -> char {
    st.chars().next().unwrap_or('?')
}

fn run_single_s1(
    w: &S1Window,
    catalog: &[BaselineEntry],
    window_timeout_ms: u64,
    round_timeout_ms: u64,
    portfolio_threads: usize,
    use_sym_break: bool,
) -> Result<S1Row, String> {
    let net = &find_baseline(catalog, w.target).network;
    let geom = WindowGeometry::LayerSlice {
        start_layer: w.start_layer,
        num_layers: w.num_layers,
    };
    let cfg = LnsConfig {
        mode: LnsMode::ReduceSize { target_drop: 1 },
        encoding: WindowEncoding::Layer,
        max_depth_limit: None,
        allow_extra_wires: 0,
        initial_seeds: 32,
        batch_size: 16,
        max_cegar_rounds: 30,
        round_timeout_ms,
        portfolio_threads,
        portfolio_pin: PinMode::Off,
        portfolio_timeout_ms: window_timeout_ms,
        window_timeout_ms,
        use_sym_break,
        seed: 0xB34C_0000u64.wrapping_add((w.idx as u64).wrapping_mul(97)),
        ..Default::default()
    };
    let t0 = Instant::now();
    let res = optimize_window_with_options(net, &geom, &cfg, w.extra_layers, w.self_dual);
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    if res.status == LnsStatus::Improved
        && let Some(ref improved) = res.network
    {
        verify_both(improved)?;
    }

    Ok(S1Row {
        idx: w.idx,
        group: w.group,
        target: w.target,
        desc: w.desc.clone(),
        sd: w.self_dual,
        status: status_str_lns(res.status),
        k: res.window_k,
        active_wires: res.active_wires,
        op_size: res.op_size,
        fail_ps: res.failing_ps_count,
        cegar_rounds: res.telemetry.cegar_rounds,
        tests: res.final_test_count,
        vars: res.telemetry.vars,
        clauses: res.telemetry.clauses,
        escalated: res.telemetry.escalated_to_portfolio,
        wall_ms,
        solve_ms: res.telemetry.total_solve_ms,
        conflicts: res.telemetry.conflicts,
        t_op_extract_ms: res.telemetry.timers.t_op_extract_ms,
        t_cnf_build_ms: res.telemetry.timers.t_cnf_build_ms,
        t_solver_init_prefork_ms: res.telemetry.timers.t_solver_init_prefork_ms,
        prefork_ms: res.telemetry.timers.prefork_ms,
        t_sat_solve_ms: res.telemetry.timers.t_sat_solve_ms,
        t_cegar_verify_ms: res.telemetry.timers.t_cegar_verify_ms,
        t_barrier_idle_ms: res.telemetry.timers.t_barrier_idle_ms,
    })
}

fn mode_mask(mode: &str) -> Option<&'static str> {
    match mode {
        "seq" => None,
        "1t" => Some("0"),
        "8t-ccd0" | "ccd0-8t" | "ccd0-8t-lpt" | "ccd0-8t-2stage" => Some("0-7"),
        "8t-ccd1" | "ccd1-8t" | "ccd1-8t-lpt" | "ccd1-8t-2stage" => Some("8-15"),
        "16t-phys" | "flat16" | "flat16-lpt" | "flat16-2stage" | "dual16" => Some("0-15"),
        _ => None,
    }
}

fn spawn_self_pinned(mask: Option<&str>, args: &[String]) -> Result<(), String> {
    let exe = env::current_exe().map_err(|e| format!("current_exe failed: {e}"))?;
    let mut cmd = if let Some(m) = mask {
        let mut c = Command::new("taskset");
        c.arg("-c").arg(m).arg(&exe);
        c
    } else {
        Command::new(&exe)
    };
    cmd.args(args)
        .arg("--no-spawn")
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    let status = cmd
        .status()
        .map_err(|e| format!("failed to spawn subprocess: {e}"))?;
    if !status.success() {
        return Err(format!("subprocess exited with status {status}"));
    }
    Ok(())
}

fn run_s1(
    tag: &str,
    mode: &str,
    out_dir: &Path,
    catalog: &[BaselineEntry],
    window_timeout_ms: u64,
    round_timeout_ms: u64,
    group_filter: Option<&str>,
    deadline_ms: Option<u64>,
    quiet_csv: bool,
    use_sym_break: bool,
) -> Result<(), String> {
    let mut windows = build_s1_windows();
    if let Some(gf) = group_filter {
        windows.retain(|w| w.group == gf);
    }
    let total_wins = windows.len();
    let sampler = if quiet_csv { None } else { Some(CpuSampler::start()) };
    let wall_t0 = Instant::now();
    let mut rows: Vec<S1Row> = Vec::with_capacity(total_wins);

    if mode == "seq" {
        for w in &windows {
            if let Some(dl) = deadline_ms
                && wall_t0.elapsed().as_millis() as u64 >= dl
            {
                break;
            }
            let r = run_single_s1(
                w,
                catalog,
                window_timeout_ms,
                round_timeout_ms,
                16,
                use_sym_break,
            )?;
            rows.push(r);
        }
    } else {
        let topo = CpuTopology::detect();
        let (workers, use_lpt, stage2_escalate, pin_cpus): (usize, bool, bool, Vec<usize>) =
            match mode {
                "flat16" => (16, false, false, topo.all_physical()),
                "flat16-lpt" => (16, true, false, topo.all_physical()),
                "flat16-2stage" => (16, true, true, topo.all_physical()),
                "dual16" => (8, true, false, topo.all_physical()),
                "ccd0-8t" | "8t-ccd0" => (8, false, false, topo.ccd0_physical().to_vec()),
                "ccd0-8t-lpt" => (8, true, false, topo.ccd0_physical().to_vec()),
                "ccd0-8t-2stage" => (8, true, true, topo.ccd0_physical().to_vec()),
                "ccd1-8t" | "8t-ccd1" => (8, false, false, topo.ccd1_physical().to_vec()),
                "ccd1-8t-lpt" => (8, true, false, topo.ccd1_physical().to_vec()),
                "ccd1-8t-2stage" => (8, true, true, topo.ccd1_physical().to_vec()),
                "16t-phys" => (16, true, false, topo.all_physical()),
                "1t" => (1, false, false, vec![0]),
                other => return Err(format!("unsupported S1 mode: {other}")),
            };
        let port_threads = if mode == "dual16" { 2usize } else { 1usize };
        let rt_ms = if mode == "dual16" {
            round_timeout_ms
        } else {
            window_timeout_ms
        };
        let mut order: Vec<usize> = (0..windows.len()).collect();
        if use_lpt {
            order.sort_by(|&a, &b| {
                let wa = &windows[a];
                let wb = &windows[b];
                let na = &find_baseline(catalog, wa.target).network;
                let nb = &find_baseline(catalog, wb.target).network;
                let ga = WindowGeometry::LayerSlice {
                    start_layer: wa.start_layer,
                    num_layers: wa.num_layers,
                };
                let gb = WindowGeometry::LayerSlice {
                    start_layer: wb.start_layer,
                    num_layers: wb.num_layers,
                };
                let da = estimate_window_difficulty(na, &ga, wa.extra_layers);
                let db = estimate_window_difficulty(nb, &gb, wb.extra_layers);
                db.cmp(&da).then_with(|| a.cmp(&b))
            });
        }
        let next_pos = Arc::new(AtomicUsize::new(0));
        let stop = Arc::new(AtomicBool::new(false));
        let order = Arc::new(order);
        let mut handles = Vec::with_capacity(workers);
        let mut worker_done_ms: Vec<f64> = Vec::with_capacity(workers);
        for wid in 0..workers {
            let next_pos = Arc::clone(&next_pos);
            let stop = Arc::clone(&stop);
            let order = Arc::clone(&order);
            let wins = windows.clone();
            let cat = catalog.to_vec();
            let cpu_id = if !pin_cpus.is_empty() {
                Some(pin_cpus[wid % pin_cpus.len()])
            } else {
                None
            };
            handles.push(thread::spawn(move || -> Result<(Vec<S1Row>, f64), String> {
                if let Some(c) = cpu_id {
                    pin_current_thread_to_cpu(c);
                }
                let mut local = Vec::new();
                loop {
                    if stop.load(Ordering::Relaxed) {
                        break;
                    }
                    if let Some(dl) = deadline_ms
                        && wall_t0.elapsed().as_millis() as u64 >= dl
                    {
                        stop.store(true, Ordering::Relaxed);
                        break;
                    }
                    let pos = next_pos.fetch_add(1, Ordering::Relaxed);
                    if pos >= order.len() {
                        break;
                    }
                    let i = order[pos];
                    let r = run_single_s1(
                        &wins[i],
                        &cat,
                        window_timeout_ms,
                        rt_ms,
                        port_threads,
                        use_sym_break,
                    )?;
                    local.push(r);
                }
                let done_ms = wall_t0.elapsed().as_secs_f64() * 1000.0;
                Ok((local, done_ms))
            }));
        }
        for h in handles {
            let (local, done_ms) = h.join().map_err(|_| "S1 worker panicked".to_string())??;
            worker_done_ms.push(done_ms);
            rows.extend(local);
        }
        let stage1_end_ms = wall_t0.elapsed().as_secs_f64() * 1000.0;
        let idle_tail_ms: f64 = worker_done_ms
            .iter()
            .map(|&d| (stage1_end_ms - d).max(0.0))
            .sum();
        if let Some(first) = rows.first_mut() {
            first.t_barrier_idle_ms += idle_tail_ms;
        }
        // Optional Stage-2 escalation: ONLY for Stage-1 TIMEOUT rows, using full CCD/phys portfolio!
        if stage2_escalate {
            let s2_threads = match mode {
                "flat16-2stage" => 16usize,
                _ => 8usize,
            };
            let to_indices: Vec<usize> = rows
                .iter()
                .enumerate()
                .filter(|(_, r)| r.status == "TIMEOUT")
                .map(|(ri, _)| ri)
                .collect();
            for ri in to_indices {
                let widx = rows[ri].idx;
                let w = &windows[widx];
                let prev_wall = rows[ri].wall_ms;
                let mut r2 = run_single_s1(
                    w,
                    catalog,
                    window_timeout_ms,
                    round_timeout_ms,
                    s2_threads,
                    use_sym_break,
                )?;
                r2.wall_ms += prev_wall;
                rows[ri] = r2;
            }
        }
    }

    let wall_s = wall_t0.elapsed().as_secs_f64();
    let cpu = sampler.map(CpuSampler::stop).unwrap_or_default();
    rows.sort_by_key(|r| r.idx);

    let done = rows.len();
    let unsat = rows.iter().filter(|r| r.status == "UNSAT").count();
    let to = rows.iter().filter(|r| r.status == "TIMEOUT").count();
    let imp = rows.iter().filter(|r| r.status == "IMPROVED").count();
    let skip = rows.iter().filter(|r| r.status == "SKIPPED").count();
    let esc = rows.iter().filter(|r| r.escalated).count();
    let mut wms: Vec<f64> = rows.iter().map(|r| r.wall_ms).collect();
    wms.sort_by(|a, b| a.total_cmp(b));
    let p50 = percentile_sorted(&wms, 0.50);
    let p90 = percentile_sorted(&wms, 0.90);
    let max_ms = *wms.last().unwrap_or(&0.0);
    let sum_op: f64 = rows.iter().map(|r| r.t_op_extract_ms).sum();
    let sum_cnf: f64 = rows.iter().map(|r| r.t_cnf_build_ms).sum();
    let sum_pre: f64 = rows.iter().map(|r| r.t_solver_init_prefork_ms).sum();
    let sum_pfk: f64 = rows.iter().map(|r| r.prefork_ms).sum();
    let sum_sat: f64 = rows.iter().map(|r| r.t_sat_solve_ms).sum();
    let sum_ver: f64 = rows.iter().map(|r| r.t_cegar_verify_ms).sum();
    let sum_bar: f64 = rows.iter().map(|r| r.t_barrier_idle_ms).sum();
    let parity: String = rows.iter().map(|r| status_char_lns(r.status)).collect();

    if !quiet_csv {
        fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;
        let csv_path = out_dir.join(format!("bench_{tag}_s1_{mode}.csv"));
        let mut f = File::create(&csv_path).map_err(|e| format!("create csv failed: {e}"))?;
        writeln!(
            f,
            "idx,group,target,desc,sd,status,k,active_wires,op_size,fail_ps,cegar_rounds,tests,vars,clauses,escalated,wall_ms,solve_ms,conflicts,t_op_extract_ms,t_cnf_build_ms,t_solver_init_prefork_ms,prefork_ms,t_sat_solve_ms,t_cegar_verify_ms,t_barrier_idle_ms"
        )
        .map_err(|e| e.to_string())?;
        for r in &rows {
            writeln!(
                f,
                "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{:.2},{:.2},{},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2}",
                r.idx, r.group, r.target, r.desc, r.sd, r.status, r.k, r.active_wires, r.op_size,
                r.fail_ps, r.cegar_rounds, r.tests, r.vars, r.clauses, r.escalated, r.wall_ms,
                r.solve_ms, r.conflicts, r.t_op_extract_ms, r.t_cnf_build_ms,
                r.t_solver_init_prefork_ms, r.prefork_ms, r.t_sat_solve_ms, r.t_cegar_verify_ms,
                r.t_barrier_idle_ms
            )
            .map_err(|e| e.to_string())?;
        }
    }

    println!(
        "[S1 {tag} {mode}] done={done}/{total_wins} wall={wall_s:.2}s win/s={:.3} UNSAT={unsat} TO={to} IMP={imp} SKIP={skip} esc={esc} p50={p50:.1}ms p90={p90:.1}ms max={max_ms:.1}ms",
        done as f64 / wall_s.max(1e-6)
    );
    if !quiet_csv {
        println!(
            "  phases(ms): op={sum_op:.1} cnf={sum_cnf:.1} pre={sum_pre:.1}(pfk={sum_pfk:.1}) sat={sum_sat:.1} ver={sum_ver:.1} bar={sum_bar:.1}"
        );
        println!(
            "  cpu(/proc/stat, {} samples): avg={:.2} ccd0={:.2} ccd1={:.2} p10={:.2} p50={:.2} p90={:.2} max={:.2} stall_pct={:.1}%",
            cpu.samples, cpu.avg_busy, cpu.ccd0_avg, cpu.ccd1_avg, cpu.p10_busy, cpu.p50_busy,
            cpu.p90_busy, cpu.max_busy, cpu.stall_pct
        );
        println!("  parity: {parity}");
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// S2 — Hard Single-Window Scaling (8 cases)
// ---------------------------------------------------------------------------

fn run_s2_mode(
    tag: &str,
    mode: &str,
    out_dir: &Path,
    catalog: &[BaselineEntry],
    use_sym_break: bool,
) -> Result<(), String> {
    let (threads, lns_rt_ms, cegar_rt_ms) = match mode {
        "1t" => (1usize, 12_000u64, 15_000u64),
        "8t-ccd0" | "8t-ccd1" => (8usize, 2_000u64, 2_000u64),
        "16t-phys" => (16usize, 2_000u64, 2_000u64),
        other => return Err(format!("unsupported S2 mode: {other}")),
    };

    let lns_cases: &[(&str, usize, usize, bool)] = &[
        ("N17L71D12", 2, 5, false),
        ("N17L71D12", 3, 6, false),
        ("N18L77D12", 4, 7, true),
        ("N19L86D11", 4, 7, false),
        ("N20L91D12", 3, 6, true),
        ("N20L93D11", 5, 9, true),
    ];

    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let csv_path = out_dir.join(format!("bench_{tag}_s2_{mode}.csv"));
    let mut f = File::create(&csv_path).map_err(|e| format!("create csv failed: {e}"))?;
    writeln!(
        f,
        "case,kind,status,cegar_rounds,tests,vars,clauses,escalated,wall_ms,solve_ms,conflicts,t_op_ms,t_cnf_ms,t_pre_ms,prefork_ms,t_sat_ms,t_ver_ms,avg_busy,ccd0_busy,ccd1_busy,stall_pct"
    )
    .map_err(|e| e.to_string())?;

    let mut total_wall_ms = 0.0;
    let overall_sampler = CpuSampler::start();

    for (idx, &(target, s, e, sd)) in lns_cases.iter().enumerate() {
        let net = &find_baseline(catalog, target).network;
        let geom = WindowGeometry::LayerSlice {
            start_layer: s,
            num_layers: e - s,
        };
        let cfg = LnsConfig {
            mode: LnsMode::ReduceSize { target_drop: 1 },
            encoding: WindowEncoding::Layer,
            max_depth_limit: None,
            allow_extra_wires: 0,
            initial_seeds: 32,
            batch_size: 16,
            max_cegar_rounds: 30,
            round_timeout_ms: lns_rt_ms,
            portfolio_threads: threads,
            portfolio_pin: PinMode::Off,
            portfolio_timeout_ms: 12_000,
            window_timeout_ms: 12_000,
            use_sym_break,
            seed: 0x5200_0000u64 + idx as u64 * 97,
            ..Default::default()
        };
        let cs = CpuSampler::start();
        let t0 = Instant::now();
        let res = optimize_window_with_options(net, &geom, &cfg, 0, sd);
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let csum = cs.stop();
        total_wall_ms += wall_ms;

        if res.status == LnsStatus::Improved
            && let Some(ref improved) = res.network
        {
            verify_both(improved)?;
        }

        let name = format!("{target}_L{s}..{e}_sd{}", if sd { "T" } else { "F" });
        let st = status_str_lns(res.status);
        println!(
            "[S2 {tag} {mode}] {name}: {st} wall={wall_ms:.1}ms solve={:.1}ms r={} tests={} cls={} esc={} busy={:.2}(c0={:.2},c1={:.2})",
            res.telemetry.total_solve_ms, res.telemetry.cegar_rounds, res.final_test_count,
            res.telemetry.clauses, res.telemetry.escalated_to_portfolio, csum.avg_busy,
            csum.ccd0_avg, csum.ccd1_avg
        );
        let tm = &res.telemetry.timers;
        writeln!(
            f,
            "{name},lns,{st},{},{},{},{},{},{wall_ms:.2},{:.2},{},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.1}",
            res.telemetry.cegar_rounds, res.final_test_count, res.telemetry.vars,
            res.telemetry.clauses, res.telemetry.escalated_to_portfolio,
            res.telemetry.total_solve_ms, res.telemetry.conflicts,
            tm.t_op_extract_ms, tm.t_cnf_build_ms, tm.t_solver_init_prefork_ms,
            tm.prefork_ms, tm.t_sat_solve_ms, tm.t_cegar_verify_ms,
            csum.avg_busy, csum.ccd0_avg, csum.ccd1_avg, csum.stall_pct
        )
        .map_err(|e| e.to_string())?;
    }

    // 2 N=18 d=10 CEGAR prefix probes
    let n18_d11 = &find_baseline(catalog, "N18L78D11").network;
    let first_3_layers: Vec<_> = compute_layers(n18_d11.n, &n18_d11.comparators)
        .into_iter()
        .take(3)
        .flatten()
        .collect();

    let cegar_cases = [
        ("N18d10_Green2L", PrefixKind::GreenTwoLayer, 0x1810_0001u64),
        (
            "N18d10_N18D11_3L",
            PrefixKind::Custom(first_3_layers),
            0x1810_0002u64,
        ),
    ];

    for (name, prefix, seed) in cegar_cases {
        let mut cfg = CegarConfig::new(18, 10);
        cfg.prefix = prefix;
        cfg.dual_symmetric = true;
        cfg.endgame_adjacent_only = true;
        cfg.round_timeout_ms = cegar_rt_ms;
        cfg.portfolio_threads = threads;
        cfg.portfolio_pin = PinMode::Off;
        cfg.portfolio_timeout_ms = 15_000;
        cfg.total_timeout_ms = 15_000;
        cfg.use_sym_break = use_sym_break;
        cfg.seed = seed;

        let cs = CpuSampler::start();
        let t0 = Instant::now();
        let res = synthesize_cegar(&cfg);
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let csum = cs.stop();
        total_wall_ms += wall_ms;

        if res.status == CegarStatus::Sat
            && let Some(ref net) = res.network
        {
            verify_both(net)?;
        }

        let st = match res.status {
            CegarStatus::Sat => "SAT",
            CegarStatus::Unsat => "UNSAT",
            CegarStatus::Timeout => "TIMEOUT",
        };
        println!(
            "[S2 {tag} {mode}] {name}: {st} wall={wall_ms:.1}ms solve={:.1}ms r={} tests={} cls={} esc={} busy={:.2}(c0={:.2},c1={:.2})",
            res.telemetry.total_solve_ms, res.telemetry.cegar_rounds, res.final_test_count,
            res.telemetry.clauses, res.telemetry.escalated_to_portfolio, csum.avg_busy,
            csum.ccd0_avg, csum.ccd1_avg
        );
        let tm = &res.telemetry.timers;
        writeln!(
            f,
            "{name},cegar,{st},{},{},{},{},{},{wall_ms:.2},{:.2},{},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.1}",
            res.telemetry.cegar_rounds, res.final_test_count, res.telemetry.vars,
            res.telemetry.clauses, res.telemetry.escalated_to_portfolio,
            res.telemetry.total_solve_ms, res.telemetry.conflicts,
            tm.t_op_extract_ms, tm.t_cnf_build_ms, tm.t_solver_init_prefork_ms,
            tm.prefork_ms, tm.t_sat_solve_ms, tm.t_cegar_verify_ms,
            csum.avg_busy, csum.ccd0_avg, csum.ccd1_avg, csum.stall_pct
        )
        .map_err(|e| e.to_string())?;
    }

    let overall_cpu = overall_sampler.stop();
    println!(
        "[S2 {tag} {mode}] TOTAL wall={:.2}s avg_busy={:.2} ccd0={:.2} ccd1={:.2} stall_pct={:.1}%",
        total_wall_ms / 1000.0,
        overall_cpu.avg_busy,
        overall_cpu.ccd0_avg,
        overall_cpu.ccd1_avg,
        overall_cpu.stall_pct
    );
    Ok(())
}

// ---------------------------------------------------------------------------
// S3 — Evolver Throughput & Diversity (15.0 s wall-clock each)
// ---------------------------------------------------------------------------

fn distinct_canonical_count(nets: &[Network]) -> usize {
    let mut seen = HashSet::new();
    for net in nets {
        let mut s = String::with_capacity(net.comparators.len() * 6);
        for c in &net.comparators {
            s.push(c.i as char);
            s.push(c.j as char);
        }
        seen.insert(s);
    }
    seen.len()
}

fn run_s3_workloads(
    tag: &str,
    mode: &str,
    threads: usize,
    out_dir: &Path,
    catalog: &[BaselineEntry],
    concurrent_sat_on_ccd0: bool,
) -> Result<(), String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let csv_path = out_dir.join(format!("bench_{tag}_s3_{mode}.csv"));
    let mut f = File::create(&csv_path).map_err(|e| format!("create csv failed: {e}"))?;
    writeln!(
        f,
        "workload,threads,elapsed_s,total_steps,msteps_s,msteps_s_core,full_verifies,valid_found,distinct_valid,basins_s,avg_busy,ccd0_busy,ccd1_busy,stall_pct"
    )
    .map_err(|e| e.to_string())?;

    let workloads = [
        ("hunter_N18L77D12", "N18L77D12", false),
        ("hunter_N20L91D12", "N20L91D12", false),
        ("ruin_N17L71D12_el3", "N17L71D12", true),
    ];

    for (widx, &(wname, target, is_ruin)) in workloads.iter().enumerate() {
        let seed_net = find_baseline(catalog, target).network.clone();
        let mut cfg = EvolverConfig::default();
        cfg.n = seed_net.n;
        cfg.target_size = seed_net.size();
        cfg.max_depth = Some(seed_net.depth() + 2);
        cfg.threads = threads;
        cfg.time_limit_secs = 15.0;
        cfg.diversity_pool_max = 64;
        cfg.self_dual_only = false;
        cfg.seed = 0x5300_0000u64 + (widx as u64) * 1009;
        cfg.stop_on_first_valid = false;

        let sampler = CpuSampler::start();

        let sat_child = if concurrent_sat_on_ccd0 {
            let exe = env::current_exe().map_err(|e| e.to_string())?;
            let mut cmd = Command::new("taskset");
            cmd.args([
                "-c", "0-7",
            ])
            .arg(&exe)
            .args([
                "--tag",
                &format!("{tag}_s3bg"),
                "--suite",
                "s1",
                "--mode",
                "ccd0-8t",
                "--group",
                "B",
                "--deadline-ms",
                "15000",
                "--quiet-csv",
                "--no-spawn",
            ])
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit());
            Some(cmd.spawn().map_err(|e| format!("failed spawning CCD0 SAT: {e}"))?)
        } else {
            None
        };

        let t0 = Instant::now();
        let res = if is_ruin {
            early_layer_ruin_recreate(&seed_net, 3, 2, &cfg)
        } else {
            sorter_hunter_walk(&[seed_net], &cfg, 2)
        };
        let elapsed_s = t0.elapsed().as_secs_f64();

        if let Some(mut child) = sat_child {
            let _ = child.wait();
        }
        let cpu = sampler.stop();

        for net in res.pool.iter().take(4) {
            verify_both(net)?;
        }
        let distinct = res
            .stats
            .distinct_valid
            .max(distinct_canonical_count(&res.pool));
        let msteps_s = (res.stats.total_steps as f64) / 1e6 / elapsed_s.max(1e-6);
        let msteps_core = msteps_s / (threads as f64);
        let basins_s = (distinct as f64) / elapsed_s.max(1e-6);

        println!(
            "[S3 {tag} {mode}] {wname}: elapsed={elapsed_s:.2}s steps={} Msteps/s={msteps_s:.3} ({msteps_core:.3}/core) full_v={} valid={} distinct={distinct} ({basins_s:.2}/s) busy={:.2}(c0={:.2},c1={:.2})",
            res.stats.total_steps, res.stats.full_verifies, res.stats.valid_found,
            cpu.avg_busy, cpu.ccd0_avg, cpu.ccd1_avg
        );
        writeln!(
            f,
            "{wname},{threads},{elapsed_s:.2},{},{msteps_s:.4},{msteps_core:.4},{},{},{distinct},{basins_s:.3},{:.2},{:.2},{:.2},{:.1}",
            res.stats.total_steps, res.stats.full_verifies, res.stats.valid_found,
            cpu.avg_busy, cpu.ccd0_avg, cpu.ccd1_avg, cpu.stall_pct
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// CLI entry point
// ---------------------------------------------------------------------------

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut tag = "A0".to_string();
    let mut suite = "s1".to_string();
    let mut mode = "seq".to_string();
    let mut out_dir = PathBuf::from("results");
    let mut baselines_dir = PathBuf::from("baselines");
    let mut window_timeout_ms = 5_000u64;
    let mut round_timeout_ms = 1_500u64;
    let mut group_filter: Option<String> = None;
    let mut deadline_ms: Option<u64> = None;
    let mut no_spawn = false;
    let mut quiet_csv = false;
    let mut use_sym_break = true;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--tag" => {
                tag = args[i + 1].clone();
                i += 2;
            }
            "--suite" => {
                suite = args[i + 1].clone();
                i += 2;
            }
            "--mode" => {
                mode = args[i + 1].clone();
                i += 2;
            }
            "--out-dir" => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--baselines-dir" => {
                baselines_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--window-timeout-ms" => {
                window_timeout_ms = args[i + 1].parse().expect("u64");
                i += 2;
            }
            "--round-timeout-ms" => {
                round_timeout_ms = args[i + 1].parse().expect("u64");
                i += 2;
            }
            "--group" => {
                group_filter = Some(args[i + 1].clone());
                i += 2;
            }
            "--deadline-ms" => {
                deadline_ms = Some(args[i + 1].parse().expect("u64"));
                i += 2;
            }
            "--no-spawn" => {
                no_spawn = true;
                i += 1;
            }
            "--quiet-csv" => {
                quiet_csv = true;
                i += 1;
            }
            "--no-sym-break" => {
                use_sym_break = false;
                i += 1;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(2);
            }
        }
    }

    let raw_args: Vec<String> = args[1..].to_vec();
    let res = match suite.as_str() {
        "s1" => {
            if !no_spawn && mode != "seq" {
                spawn_self_pinned(mode_mask(&mode), &raw_args)
            } else {
                load_baselines_dir(&baselines_dir).and_then(|cat| {
                    run_s1(
                        &tag,
                        &mode,
                        &out_dir,
                        &cat,
                        window_timeout_ms,
                        round_timeout_ms,
                        group_filter.as_deref(),
                        deadline_ms,
                        quiet_csv,
                        use_sym_break,
                    )
                })
            }
        }
        "s2" => {
            if mode == "all" {
                let mut r = Ok(());
                for m in ["1t", "8t-ccd0", "8t-ccd1", "16t-phys"] {
                    let mut sub_args = vec![
                        "--tag".into(), tag.clone(),
                        "--suite".into(), "s2".into(),
                        "--mode".into(), m.into(),
                        "--out-dir".into(), out_dir.display().to_string(),
                        "--baselines-dir".into(), baselines_dir.display().to_string(),
                    ];
                    if !use_sym_break {
                        sub_args.push("--no-sym-break".into());
                    }
                    r = spawn_self_pinned(mode_mask(m), &sub_args);
                    if r.is_err() {
                        break;
                    }
                }
                r
            } else if !no_spawn {
                spawn_self_pinned(mode_mask(&mode), &raw_args)
            } else {
                load_baselines_dir(&baselines_dir)
                    .and_then(|cat| run_s2_mode(&tag, &mode, &out_dir, &cat, use_sym_break))
            }
        }
        "s3" => {
            if mode == "all" {
                let mut r = Ok(());
                for m in ["8t-ccd1", "8t-ccd0", "16t-phys", "split-ccd"] {
                    let mask = if m == "split-ccd" { Some("8-15") } else { mode_mask(m) };
                    let sub_args = vec![
                        "--tag".into(), tag.clone(),
                        "--suite".into(), "s3".into(),
                        "--mode".into(), m.into(),
                        "--out-dir".into(), out_dir.display().to_string(),
                        "--baselines-dir".into(), baselines_dir.display().to_string(),
                    ];
                    r = spawn_self_pinned(mask, &sub_args);
                    if r.is_err() {
                        break;
                    }
                }
                r
            } else if !no_spawn {
                let mask = if mode == "split-ccd" { Some("8-15") } else { mode_mask(&mode) };
                spawn_self_pinned(mask, &raw_args)
            } else {
                let (threads, bg_sat) = match mode.as_str() {
                    "8t-ccd1" | "8t-ccd0" => (8usize, false),
                    "16t-phys" => (16usize, false),
                    "split-ccd" => (8usize, true),
                    other => {
                        eprintln!("unsupported S3 mode: {other}");
                        std::process::exit(2);
                    }
                };
                load_baselines_dir(&baselines_dir)
                    .and_then(|cat| run_s3_workloads(&tag, &mode, threads, &out_dir, &cat, bg_sat))
            }
        }
        other => Err(format!("unknown --suite {other}")),
    };

    if let Err(e) = res {
        eprintln!("bench_suite error: {e}");
        std::process::exit(1);
    }
}
