//! Frozen round-two Ridge controller. Only the primary incremental solve is eligible.
use crate::lns_sat::LnsStatus;
use std::sync::LazyLock;

pub const THRESHOLD: f64 = 1.0;
pub const CAP_MS: u64 = 800;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Mode {
    #[default]
    Off,
    Observe,
    Active,
}

pub(crate) const NAMES: [&str; 13] = [
    "Width",
    "Start",
    "Span",
    "Self-dual",
    "Gates",
    "Prefix outputs",
    "Failures",
    "Live pairs",
    "Tests",
    "Clauses",
    "Conflicts",
    "Conflicts/ms",
    "Elapsed ms",
];
const N: usize = NAMES.len();
type X = [f64; N];

fn dot(x: &X, y: &X) -> f64 {
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}

#[derive(Default)]
struct Regression {
    n: usize,
    sum: X,
    gram: [X; N],
    rhs: X,
    total: f64,
}
impl Regression {
    fn add(&mut self, x: &X, y: f64) {
        self.n += 1;
        self.total += y;
        for i in 0..N {
            self.sum[i] += x[i];
            self.rhs[i] += x[i] * y;
            for j in 0..=i {
                self.gram[i][j] += x[i] * x[j];
            }
        }
    }

    // Eliminate the intercept, then solve the positive definite system by Cholesky.
    fn solve(mut self, lambda: f64, intercept_penalty: f64) -> Linear {
        let denom = self.n as f64 + intercept_penalty;
        let l = &mut self.gram;
        let mut b = self.rhs;
        for i in 0..N {
            l[i][i] += lambda;
            for j in 0..=i {
                let mut v = l[i][j] - self.sum[i] * self.sum[j] / denom;
                for k in 0..j {
                    v -= l[i][k] * l[j][k];
                }
                l[i][j] = if i == j { v.sqrt() } else { v / l[j][j] };
            }
            b[i] -= self.sum[i] * self.total / denom;
            for j in 0..i {
                b[i] -= l[i][j] * b[j];
            }
            b[i] /= l[i][i];
        }
        for i in (0..N).rev() {
            for j in i + 1..N {
                b[i] -= l[j][i] * b[j];
            }
            b[i] /= l[i][i];
        }
        Linear {
            intercept: (self.total - dot(&self.sum, &b)) / denom,
            weights: b,
        }
    }
}
struct Linear {
    intercept: f64,
    weights: X,
}
impl Linear {
    fn score(&self, x: &X) -> f64 {
        self.intercept + dot(&self.weights, x)
    }
}

struct Model {
    mean: X,
    scale: X,
    fit: Linear,
    rows: usize,
}

fn transform(mut x: X) -> X {
    for v in &mut x[5..] {
        *v = v.ln_1p();
    }
    x
}

impl Model {
    fn fit() -> Self {
        // Original S1 arm 0, pass 0, rows still live after round two. No
        // censored live observations or positive controls enter calibration.
        let mut data = Vec::new();
        let mut mean = [0.; N];
        let mut m2 = [0.; N];
        for line in include_str!("adaptive/s1.csv").lines().skip(1) {
            let mut fields = line.split(',').map(|s| s.parse::<f64>().unwrap());
            let x = transform(std::array::from_fn(|_| fields.next().unwrap()));
            let label = fields.next().unwrap();
            data.push((x, label));
            for i in 0..N {
                let diff = x[i] - mean[i];
                mean[i] += diff / data.len() as f64;
                m2[i] += diff * (x[i] - mean[i]);
            }
        }
        let rows = data.len();
        let scale = m2.map(|m| if m > 0. { (rows as f64 / m).sqrt() } else { 1. });
        let mut reg = Regression::default();
        for (x, y) in data {
            reg.add(&std::array::from_fn(|i| (x[i] - mean[i]) * scale[i]), y);
        }
        Self {
            mean,
            scale,
            fit: reg.solve(10., 0.),
            rows,
        }
    }
}

static MODEL: LazyLock<Model> = LazyLock::new(Model::fit);
pub(crate) fn calibration() -> (usize, X) {
    (MODEL.rows, MODEL.fit.weights)
}

/// The linear score is deliberately unbounded. It is not a probability.
pub(crate) fn score(x: X) -> f64 {
    let x = transform(x);
    MODEL.fit.score(&std::array::from_fn(|i| {
        (x[i] - MODEL.mean[i]) * MODEL.scale[i]
    }))
}

#[derive(Debug, Default, Clone, Copy)]
pub struct Decision {
    pub score: Option<f64>,
    /// A primary solve crossed the cap while still open past round two.
    pub crossed_cap: bool,
    pub deferred: bool,
}

impl Decision {
    pub fn would_defer(&self, threshold: f64) -> bool {
        self.crossed_cap && self.score.is_some_and(|s| s >= threshold)
    }

    pub(crate) fn finish_round(&mut self, elapsed_ms: f64, capped: bool, interrupted: bool) {
        // A conflict limit can interrupt a solve well before the ML deadline.
        // The incremental solver takes a remaining budget truncated to whole ms.
        self.deferred = capped && interrupted && elapsed_ms + 1.0 >= CAP_MS as f64;
        self.crossed_cap |= self.deferred || elapsed_ms >= CAP_MS as f64;
    }
}

/// Single-slot per-worker retry queue. Allow at most one intervening
/// uncapped window. A retry never changes worker, profile, seed or epoch.
pub struct RetryQueue<T> {
    pending: Option<T>,
    yield_once: bool,
}

impl<T> Default for RetryQueue<T> {
    fn default() -> Self {
        Self {
            pending: None,
            yield_once: false,
        }
    }
}

impl<T> RetryQueue<T> {
    pub fn is_empty(&self) -> bool {
        self.pending.is_none()
    }
    pub fn defer(&mut self, work: T) {
        assert!(self.is_empty());
        self.pending = Some(work);
        self.yield_once = true;
    }
    pub fn take_due(&mut self, urgent: bool) -> Option<T> {
        if std::mem::take(&mut self.yield_once) && !urgent {
            return None;
        }
        self.pending.take()
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Snapshot {
    pub mode: Mode,
    pub scored: u64,
    pub last_score: Option<f64>,
    pub above: u64,
    pub shadow_cuts_09: u64,
    pub shadow_sat_09: u64,
    pub shadow_unsat_09: u64,
    pub would_cut: u64,
    pub sat_at_risk: u64,
    pub unsat_at_risk: u64,
    pub deferred: u64,
    pub retried: u64,
    pub recovered_sat: u64,
    pub recovered_unsat: u64,
    pub expired: u64,
}

impl Snapshot {
    pub(crate) fn record(&mut self, d: Decision, status: Option<LnsStatus>) {
        let Some(score) = d.score else { return };
        self.scored += 1;
        self.last_score = Some(score);
        self.above += u64::from(score >= THRESHOLD);
        let sat = u64::from(status == Some(LnsStatus::Improved));
        let unsat = u64::from(matches!(
            status,
            Some(LnsStatus::Unsat | LnsStatus::Neutral)
        ));
        if self.mode == Mode::Observe && d.would_defer(0.9) {
            self.shadow_cuts_09 += 1;
            self.shadow_sat_09 += sat;
            self.shadow_unsat_09 += unsat;
        }
        if d.would_defer(THRESHOLD) {
            self.would_cut += 1;
            self.sat_at_risk += sat;
            self.unsat_at_risk += unsat;
        }
        self.deferred += u64::from(d.deferred);
    }
    pub(crate) fn retry(&mut self, status: LnsStatus) {
        self.retried += 1;
        self.recovered_sat += u64::from(status == LnsStatus::Improved);
        self.recovered_unsat += u64::from(matches!(status, LnsStatus::Unsat | LnsStatus::Neutral));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ridge_calibration_and_thresholds() {
        assert_eq!(MODEL.rows, 39);
        // Independent reference from the sprint's standardized Python fit.
        let first = score([
            20., 8., 3., 1., 23., 78., 57., 42., 43., 24610., 9., 51.209104, 26.398740,
        ]);
        assert!((first + 0.1356282143357297).abs() < 1e-10);
        assert!(MODEL.fit.weights.iter().all(|v| v.is_finite()));
        assert!((MODEL.fit.intercept - 24. / 39.).abs() < 1e-10);
        let mut d = Decision {
            score: Some(0.9),
            ..Default::default()
        };
        assert!(!d.would_defer(0.9));
        d.crossed_cap = true;
        assert!(d.would_defer(0.9));
        assert!(!d.would_defer(1.0));
    }
    #[test]
    fn retry_only_when_the_controller_budget_interrupts_a_solve() {
        let mut d = Decision::default();
        d.finish_round(350., true, true);
        assert!(!d.deferred && !d.crossed_cap);
        d.finish_round(799.8, true, true);
        assert!(d.deferred && d.crossed_cap);
        let mut d = Decision::default();
        d.finish_round(801., true, false);
        assert!(!d.deferred && d.crossed_cap);
        d.finish_round(850., false, true);
        assert!(!d.deferred);
    }

    #[test]
    fn observation_tracks_both_gates_without_changing_retry_counts() {
        let mut s = Snapshot {
            mode: Mode::Observe,
            ..Default::default()
        };
        let mut d = Decision {
            score: Some(0.91),
            crossed_cap: true,
            deferred: false,
        };
        s.record(d, Some(LnsStatus::Improved));
        d.score = Some(1.0);
        s.record(d, Some(LnsStatus::Neutral));
        d.crossed_cap = false;
        s.record(d, Some(LnsStatus::Improved));
        assert_eq!((s.scored, s.above, s.would_cut), (3, 2, 1));
        assert_eq!((s.sat_at_risk, s.unsat_at_risk, s.deferred), (0, 1, 0));
        assert_eq!(
            (s.shadow_cuts_09, s.shadow_sat_09, s.shadow_unsat_09),
            (2, 1, 1)
        );
    }

    #[test]
    fn bounded_retry_order() {
        let mut q = RetryQueue::default();
        q.defer(42);
        assert_eq!(q.take_due(false), None);
        assert!(!q.is_empty());
        assert_eq!(q.take_due(false), Some(42));
        assert!(q.is_empty());
        q.defer(43);
        assert_eq!(q.take_due(true), Some(43));
        assert!(q.is_empty());
    }
}
