//! Parallel LRAT proof generation pool with pipelined external `$HOME/bin/lrat-check`.
//!
//! Decouples CPU-bound 1T `nodus::Solver` (`PROOF == true`) solving from subprocess-bound
//! `$HOME/bin/lrat-check` verification so solver threads never stall waiting on the checker.

use std::fs::{self, File};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, mpsc};
use std::thread::{self, JoinHandle};
use std::time::Instant;

use nodus::{Lit, LratWriter, SolveBudget, SolveStatus, Solver, SolverConfig, SolverStats};

use crate::sat_common::{check_lrat_external, normalize_clause, write_dimacs};

/// A single UNSAT CNF certification request.
#[derive(Clone, Debug)]
pub struct LratJob {
    pub tag: String,
    pub n_vars: usize,
    pub clauses: Vec<Vec<Lit>>,
    pub out_dir: PathBuf,
    pub timeout_ms: Option<u64>,
}

/// Completed certification outcome (including both solve and external check timings).
#[derive(Clone, Debug)]
pub struct LratJobResult {
    pub tag: String,
    pub verified: bool,
    pub cnf_path: Option<PathBuf>,
    pub lrat_path: Option<PathBuf>,
    pub solver_stats: SolverStats,
    pub solve_ms: f64,
    pub check_ms: f64,
    pub error: Option<String>,
}

struct CheckTask {
    tag: String,
    cnf_path: PathBuf,
    lrat_path: PathBuf,
    solver_stats: SolverStats,
    solve_ms: f64,
}

/// Two-stage pipelined pool:
/// Stage 1 runs concurrent 1T `PROOF == true` `nodus::Solver` workers.
/// Stage 2 runs concurrent external `$HOME/bin/lrat-check` verifiers.
pub struct LratPool {
    job_tx: Option<mpsc::Sender<LratJob>>,
    result_rx: mpsc::Receiver<LratJobResult>,
    solve_handles: Vec<JoinHandle<()>>,
    check_handles: Vec<JoinHandle<()>>,
    check_tx_drop: Option<mpsc::Sender<CheckTask>>,
}

impl LratPool {
    /// Creates a new pipelined pool with `solve_workers` solver threads and `check_workers`
    /// external `lrat-check` verifier threads.
    pub fn new(solve_workers: usize, check_workers: usize) -> Self {
        let s_workers = solve_workers.max(1);
        let c_workers = check_workers.max(1);

        let (job_tx, job_rx) = mpsc::channel::<LratJob>();
        let job_rx = Arc::new(Mutex::new(job_rx));

        let (check_tx, check_rx) = mpsc::channel::<CheckTask>();
        let check_rx = Arc::new(Mutex::new(check_rx));

        let (result_tx, result_rx) = mpsc::channel::<LratJobResult>();

        let mut solve_handles = Vec::with_capacity(s_workers);
        for _ in 0..s_workers {
            let rx = Arc::clone(&job_rx);
            let ctx = check_tx.clone();
            let rtx = result_tx.clone();
            solve_handles.push(thread::spawn(move || {
                loop {
                    let job = {
                        let guard = rx.lock().unwrap();
                        guard.recv()
                    };
                    let Ok(job) = job else {
                        break;
                    };
                    match run_solve_stage(job) {
                        Ok(task) => {
                            if ctx.send(task).is_err() {
                                break;
                            }
                        }
                        Err(fail_res) => {
                            let _ = rtx.send(fail_res);
                        }
                    }
                }
            }));
        }

        let mut check_handles = Vec::with_capacity(c_workers);
        for _ in 0..c_workers {
            let rx = Arc::clone(&check_rx);
            let rtx = result_tx.clone();
            check_handles.push(thread::spawn(move || {
                loop {
                    let task = {
                        let guard = rx.lock().unwrap();
                        guard.recv()
                    };
                    let Ok(task) = task else {
                        break;
                    };
                    let res = run_check_stage(task);
                    if rtx.send(res).is_err() {
                        break;
                    }
                }
            }));
        }

        Self {
            job_tx: Some(job_tx),
            result_rx,
            solve_handles,
            check_handles,
            check_tx_drop: Some(check_tx),
        }
    }

    /// Submits an UNSAT certification job without blocking on `lrat-check`.
    pub fn submit(&self, job: LratJob) -> Result<(), String> {
        let tx = self
            .job_tx
            .as_ref()
            .ok_or_else(|| "LratPool already closed".to_string())?;
        tx.send(job)
            .map_err(|_| "LratPool solver workers disconnected".to_string())
    }

    /// Non-blocking poll for any completed [`LratJobResult`].
    pub fn try_recv(&self) -> Option<LratJobResult> {
        self.result_rx.try_recv().ok()
    }

    /// Closes submission, waits for both solver and `lrat-check` stages to finish, and
    /// returns all collected results.
    pub fn drain(mut self) -> Vec<LratJobResult> {
        // Close solve queue and wait for all solve workers to push final check tasks.
        drop(self.job_tx.take());
        for h in self.solve_handles.drain(..) {
            let _ = h.join();
        }
        // Now no more CheckTasks can be produced; close check queue and join checkers.
        drop(self.check_tx_drop.take());
        for h in self.check_handles.drain(..) {
            let _ = h.join();
        }
        let mut results = Vec::new();
        while let Ok(r) = self.result_rx.try_recv() {
            results.push(r);
        }
        results
    }

    /// Convenience one-shot helper: submits all `jobs`, runs both stages concurrently,
    /// and returns every [`LratJobResult`].
    pub fn certify_batch(
        jobs: Vec<LratJob>,
        solve_workers: usize,
        check_workers: usize,
    ) -> Vec<LratJobResult> {
        let pool = Self::new(solve_workers, check_workers);
        for job in jobs {
            let _ = pool.submit(job);
        }
        pool.drain()
    }
}

fn run_solve_stage(job: LratJob) -> Result<CheckTask, LratJobResult> {
    let fail = |msg: String, stats: SolverStats, solve_ms: f64| LratJobResult {
        tag: job.tag.clone(),
        verified: false,
        cnf_path: None,
        lrat_path: None,
        solver_stats: stats,
        solve_ms,
        check_ms: 0.0,
        error: Some(msg),
    };

    if let Err(e) = fs::create_dir_all(&job.out_dir) {
        return Err(fail(
            format!("failed to create {}: {e}", job.out_dir.display()),
            SolverStats::default(),
            0.0,
        ));
    }
    let cnf_path = job.out_dir.join(format!("{}.cnf", job.tag));
    let lrat_path = job.out_dir.join(format!("{}.lrat", job.tag));

    let norm_clauses: Vec<Vec<Lit>> = job
        .clauses
        .iter()
        .filter_map(|c| normalize_clause(c))
        .collect();
    if let Err(e) = write_dimacs(&cnf_path, job.n_vars, &norm_clauses) {
        return Err(fail(e, SolverStats::default(), 0.0));
    }

    let lrat_file = match File::create(&lrat_path) {
        Ok(f) => f,
        Err(e) => {
            return Err(fail(
                format!("failed to create {}: {e}", lrat_path.display()),
                SolverStats::default(),
                0.0,
            ));
        }
    };

    let mut cfg = SolverConfig::default();
    cfg.enable_sym_break = false;
    let mut solver = Solver::new(job.n_vars, cfg);
    solver.attach_lrat(LratWriter::new(Box::new(lrat_file)));
    for cl in &norm_clauses {
        solver.add_clause(cl);
    }

    let budget = SolveBudget {
        timeout_ms: job.timeout_ms,
        ..SolveBudget::default()
    };
    let t0 = Instant::now();
    let status = solver.solve(budget);
    let solve_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let stats = solver.stats();

    if let Err(e) = solver.flush_lrat() {
        return Err(fail(
            format!("failed to flush LRAT proof: {e}"),
            stats,
            solve_ms,
        ));
    }

    if status != SolveStatus::Unsat {
        return Err(LratJobResult {
            tag: job.tag,
            verified: false,
            cnf_path: Some(cnf_path),
            lrat_path: Some(lrat_path),
            solver_stats: stats,
            solve_ms,
            check_ms: 0.0,
            error: Some(format!(
                "expected UNSAT during LRAT certification, got {status:?}"
            )),
        });
    }

    Ok(CheckTask {
        tag: job.tag,
        cnf_path,
        lrat_path,
        solver_stats: stats,
        solve_ms,
    })
}

fn run_check_stage(task: CheckTask) -> LratJobResult {
    let t0 = Instant::now();
    match check_lrat_external(&task.cnf_path, &task.lrat_path) {
        Ok(_) => LratJobResult {
            tag: task.tag,
            verified: true,
            cnf_path: Some(task.cnf_path),
            lrat_path: Some(task.lrat_path),
            solver_stats: task.solver_stats,
            solve_ms: task.solve_ms,
            check_ms: t0.elapsed().as_secs_f64() * 1000.0,
            error: None,
        },
        Err(e) => LratJobResult {
            tag: task.tag,
            verified: false,
            cnf_path: Some(task.cnf_path),
            lrat_path: Some(task.lrat_path),
            solver_stats: task.solver_stats,
            solve_ms: task.solve_ms,
            check_ms: t0.elapsed().as_secs_f64() * 1000.0,
            error: Some(e),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sat_common::lrat_check_binary;

    #[test]
    fn test_lrat_pool_parallel_php_unsat() {
        if lrat_check_binary().is_none() {
            return;
        }
        // Trivial UNSAT clauses: (x0) & (!x0), submitted as 4 concurrent jobs.
        let dir = std::env::temp_dir().join("sortnet_lrat_pool_test");
        let x0 = Lit::pos(0);
        let jobs: Vec<LratJob> = (0..4)
            .map(|i| LratJob {
                tag: format!("tiny_unsat_{i}"),
                n_vars: 1,
                clauses: vec![vec![x0], vec![!x0]],
                out_dir: dir.clone(),
                timeout_ms: Some(5_000),
            })
            .collect();
        let results = LratPool::certify_batch(jobs, 2, 2);
        assert_eq!(results.len(), 4);
        for r in &results {
            assert!(r.verified, "job {} failed: {:?}", r.tag, r.error);
        }
        let _ = fs::remove_dir_all(&dir);
    }
}
