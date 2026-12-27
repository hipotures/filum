//! Pure-Rust Visualis v1 live telemetry producer and native A2 (`angeld`) runtime helpers.
//!
//! Zero external dependencies, zero networking, zero hot-path overhead:
//! - Writes immutable `definitions/<version>.json` and atomic `pending/<uuid>.json`
//!   measurements to `--visualis-spool` / `VISUALIS_SPOOL` (clean no-op when unset).
//! - Uses POSIX `hard_link` + `unlink` (no-replace atomic publication) plus `sync_all`
//!   on both the file and containing directory.
//! - Supports `A2_SESSION`, `A2_RUN_ID`, `.a2/mv-experiment` registration, `.a2/stop`
//!   (exit code `75`), `.a2/pause` waiting, and atomic checkpoint writing.

use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::network::json_escape;

mod ml;

/// Exit code expected by Agent Angel (`angeld`) after honoring `.a2/stop` and checkpointing.
pub const A2_EXIT_STOPPED: i32 = 75;

/// Default Visualis publication cadence in seconds.
pub const DEFAULT_PUBLISH_CADENCE_SECS: f64 = 30.0;

/// Maximum allowed Visualis protocol document size (1 MiB).
pub const MAX_VISUALIS_DOC_BYTES: usize = 1_048_576;

static SEQ_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Control signal returned by [`A2Runtime::check_control`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum A2Control {
    Continue,
    Stop,
}

/// Measurement status values permitted by Visualis v1 `measurement.schema.json`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MeasurementStatus {
    Running,
    Completed,
    Failed,
    Interrupted,
}

impl MeasurementStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Running => "running",
            Self::Completed => "completed",
            Self::Failed => "failed",
            Self::Interrupted => "interrupted",
        }
    }
}

/// Native Agent Angel (`angeld`) runtime environment & control-marker interface.
#[derive(Clone, Debug)]
pub struct A2Runtime {
    pub session: Option<String>,
    pub run_id: Option<String>,
    pub visualis_spool: Option<PathBuf>,
    pub session_dir: PathBuf,
}

impl A2Runtime {
    /// Reads `A2_SESSION`, `A2_RUN_ID`, and `VISUALIS_SPOOL` from the process environment.
    ///
    /// `spool_override` takes precedence over `VISUALIS_SPOOL`.
    pub fn from_env(session_dir: Option<PathBuf>, spool_override: Option<PathBuf>) -> Self {
        let session = env_non_empty("A2_SESSION");
        let run_id = env_non_empty("A2_RUN_ID");
        let visualis_spool = spool_override.or_else(|| env_non_empty("VISUALIS_SPOOL").map(PathBuf::from));
        let session_dir = session_dir.unwrap_or_else(|| PathBuf::from("."));
        Self {
            session,
            run_id,
            visualis_spool,
            session_dir,
        }
    }

    /// Checks `.a2/stop` and `.a2/pause` markers inside `self.session_dir`.
    ///
    /// - If `.a2/stop` exists, returns [`A2Control::Stop`] immediately so the caller can
    ///   checkpoint, publish a terminal `interrupted` measurement, and exit with [`A2_EXIT_STOPPED`].
    /// - While `.a2/pause` exists (and `.a2/stop` does not), sleeps without deleting `.a2/pause`
    ///   until `.a2/pause` is removed by `a2 unpause` or `.a2/stop` appears.
    pub fn check_control(&self) -> A2Control {
        let a2_dir = self.session_dir.join(".a2");
        let stop_path = a2_dir.join("stop");
        let pause_path = a2_dir.join("pause");

        if stop_path.exists() {
            return A2Control::Stop;
        }
        while pause_path.exists() {
            if stop_path.exists() {
                return A2Control::Stop;
            }
            thread::sleep(Duration::from_millis(500));
        }
        A2Control::Continue
    }

    /// Returns `true` iff `.a2/stop` currently exists.
    pub fn stop_requested(&self) -> bool {
        self.session_dir.join(".a2").join("stop").exists()
    }

    /// Atomically writes `.a2/mv-experiment` when `A2_RUN_ID` is set.
    ///
    /// Associates the running A2 run with the published Visualis `experiment_id` so any
    /// `TELEMETRY_REJECTED` alerts route back to this run.
    pub fn register_mv_experiment(&self, experiment_id: &str) -> Result<(), String> {
        let Some(ref run_id) = self.run_id else {
            return Ok(());
        };
        let a2_dir = self.session_dir.join(".a2");
        fs::create_dir_all(&a2_dir)
            .map_err(|e| format!("failed to create {}: {e}", a2_dir.display()))?;
        let line = format!("{run_id} {experiment_id}\n");
        let target = a2_dir.join("mv-experiment");
        write_checkpoint_atomic(&target, &line)
    }
}

/// A single row of the `scoreboard` snapshot dataset.
#[derive(Clone, Debug)]
pub struct ScoreboardRow {
    pub target: String,
    pub published_size: i64,
    pub published_depth: i64,
    pub best_size: i64,
    pub best_depth: i64,
    pub delta_size: i64,
    pub delta_depth: i64,
    pub verify_status: String,
    pub windows_attempted: i64,
    pub unsat_count: i64,
    pub sat_improved: i64,
    pub neutral_jumps: i64,
    pub timeouts: i64,
    pub evolver_moves: i64,
}

/// A single observation appended to `progress`.
#[derive(Clone, Debug)]
pub struct ProgressPoint {
    pub time: String,
    pub elapsed_s: f64,
    pub best_size: Option<i64>,
    pub best_depth: Option<i64>,
    pub delta_size: Option<i64>,
    pub windows_attempted: i64,
    pub unsat_count: i64,
    pub sat_improved: i64,
    pub neutral_jumps: i64,
    pub timeouts: i64,
}

/// A single SAT-LNS window observation appended to `sat_windows`.
#[derive(Clone, Debug)]
pub struct SatWindowSample {
    pub time: String,
    pub target: String,
    pub window_k: i64,
    pub solve_ms: f64,
    pub clauses: i64,
    pub cegar_rounds: i64,
    pub status: String,
}

/// A single evolver/diversification throughput sample appended to `evolver`.
#[derive(Clone, Debug)]
pub struct EvolverSample {
    pub time: String,
    pub moves_per_s: f64,
    pub total_moves: i64,
    pub neutral_jumps: i64,
    pub pool_size: i64,
}

/// A single key/value metadata entry for the `config` snapshot table.
#[derive(Clone, Debug)]
pub struct ConfigRow {
    pub key: String,
    pub value: String,
}

/// A single milestone event appended to `events`.
#[derive(Clone, Debug)]
pub struct EventRow {
    pub time: String,
    pub event: String,
    pub detail: String,
}

/// Definition schema template published as immutable `definitions/<version>.json`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum DefinitionKind {
    #[default]
    Standard,
    Marathon,
    AdaptiveMarathon,
}

impl DefinitionKind {
    fn version(self) -> u32 {
        match self {
            Self::Standard => 1,
            Self::Marathon => 5,
            Self::AdaptiveMarathon => 6,
        }
    }
}

/// A single marathon progress sample.
#[derive(Clone, Debug)]
pub struct MarathonProgressPoint {
    pub time: String,
    pub elapsed_s: f64,
    pub best_size: Option<i64>,
    pub best_depth: Option<i64>,
    pub delta_size: Option<i64>,
    pub unique_basins_fed: i64,
    pub basins_consumed: i64,
    pub ccd1_msteps_per_sec: f64,
    pub ccd0_unsat_per_min: f64,
    pub windows_attempted: i64,
    pub unsat_count: i64,
    pub sat_improved: i64,
    pub neutral_jumps: i64,
    pub timeouts: i64,
    pub queue_depth: i64,
    pub unique_cells_swept: i64,
    pub map_elites_cells: i64,
    pub map_elites_capacity: i64,
}

/// A single SAT-LNS window observation appended to `sat_windows` in marathon mode.
#[derive(Clone, Debug)]
pub struct MarathonWindowSample {
    pub time: String,
    pub target: String,
    pub window_k: i64,
    pub solve_ms: f64,
    pub clauses: i64,
    pub cegar_rounds: i64,
    pub status: String,
    pub self_dual: String,
}

/// A single CCD1 evolver burst sample appended to `evolver` in marathon mode.
#[derive(Clone, Debug)]
pub struct MarathonEvolverSample {
    pub time: String,
    pub msteps_per_s: f64,
    pub basin_rate_per_min: f64,
    pub total_moves: i64,
    pub unique_basins_fed: i64,
    pub pool_size: i64,
    pub mode: String,
}

/// Payload bundle for one immutable Visualis measurement file.
#[derive(Clone, Debug, Default)]
pub struct MeasurementPayload {
    pub status: Option<MeasurementStatus>,
    pub scoreboard: Option<Vec<ScoreboardRow>>,
    pub progress: Vec<ProgressPoint>,
    pub sat_windows: Vec<SatWindowSample>,
    pub evolver: Vec<EvolverSample>,
    pub marathon_progress: Vec<MarathonProgressPoint>,
    pub ml: Option<crate::adaptive::Snapshot>,
    pub marathon_windows: Vec<MarathonWindowSample>,
    pub marathon_evolver: Vec<MarathonEvolverSample>,
    pub config: Option<Vec<ConfigRow>>,
    pub events: Vec<EventRow>,
}

/// Optional Visualis session grouping metadata (set `id` to exact `A2_SESSION`).
#[derive(Clone, Debug)]
pub struct SessionMeta {
    pub id: String,
    pub title: String,
    pub group_id: String,
    pub group_title: String,
    pub planned_trials: Option<u32>,
}

/// Configuration for [`VisualisPublisher`].
#[derive(Clone, Debug)]
pub struct VisualisConfig {
    pub spool_root: Option<PathBuf>,
    pub experiment_id: String,
    pub title: String,
    pub description: String,
    pub session: Option<SessionMeta>,
    pub cadence_secs: f64,
}

/// Pure-Rust Visualis v1 file producer.
///
/// Cleanly no-ops when `spool_root` is `None`.
pub struct VisualisPublisher {
    spool_root: Option<PathBuf>,
    experiment_id: String,
    exp_dir: Option<PathBuf>,
    def_kind: DefinitionKind,
    def_published: bool,
    cadence: Duration,
    run_budget_secs: Option<f64>,
    last_publish: Option<Instant>,
    start_instant: Instant,
    emitted_count: u64,
    bytes_written: u64,
    buffer: MeasurementPayload,
}

impl VisualisPublisher {
    /// Creates a publisher without touching the filesystem until [`Self::init`] is called.
    pub fn new(config: VisualisConfig, a2: Option<&A2Runtime>) -> Result<Self, String> {
        Self::new_with_kind(config, a2, DefinitionKind::Standard)
    }

    /// Creates a publisher configured for continuous `split-ccd` marathon telemetry.
    pub fn new_marathon(config: VisualisConfig, a2: Option<&A2Runtime>) -> Result<Self, String> {
        Self::new_with_kind(config, a2, DefinitionKind::Marathon)
    }

    /// Creates a publisher with an explicit immutable v1 definition template.
    pub fn new_with_kind(
        config: VisualisConfig,
        a2: Option<&A2Runtime>,
        def_kind: DefinitionKind,
    ) -> Result<Self, String> {
        validate_id(&config.experiment_id)?;
        let spool_root = config
            .spool_root
            .or_else(|| a2.and_then(|r| r.visualis_spool.clone()))
            .or_else(|| env_non_empty("VISUALIS_SPOOL").map(PathBuf::from));
        let exp_dir = spool_root.as_ref().map(|r| r.join(&config.experiment_id));
        Ok(Self {
            spool_root,
            experiment_id: config.experiment_id,
            exp_dir,
            def_kind,
            def_published: false,
            cadence: Duration::from_secs_f64(config.cadence_secs.max(1.0)),
            run_budget_secs: None,
            last_publish: None,
            start_instant: Instant::now(),
            emitted_count: 0,
            bytes_written: 0,
            buffer: MeasurementPayload::default(),
        })
    }

    /// Creates a disabled no-op publisher.
    pub fn disabled(experiment_id: impl Into<String>) -> Self {
        Self {
            spool_root: None,
            experiment_id: experiment_id.into(),
            exp_dir: None,
            def_kind: DefinitionKind::Standard,
            def_published: false,
            cadence: Duration::from_secs_f64(DEFAULT_PUBLISH_CADENCE_SECS),
            run_budget_secs: None,
            last_publish: None,
            start_instant: Instant::now(),
            emitted_count: 0,
            bytes_written: 0,
            buffer: MeasurementPayload::default(),
        }
    }

    /// Sets the planned wall-time budget (`run.budget_s` in Visualis v1 definition).
    ///
    /// Must be called before [`Self::init`] so the immutable definition includes the progress bar budget.
    pub fn set_run_budget(&mut self, budget_secs: f64) {
        if budget_secs.is_finite() && budget_secs > 0.0 && budget_secs <= 315_360_000.0 {
            self.run_budget_secs = Some(budget_secs);
        }
    }

    #[inline]
    pub fn is_enabled(&self) -> bool {
        self.spool_root.is_some()
    }

    pub fn experiment_id(&self) -> &str {
        &self.experiment_id
    }

    pub fn experiment_dir(&self) -> Option<&Path> {
        self.exp_dir.as_deref()
    }

    pub fn elapsed_s(&self) -> f64 {
        self.start_instant.elapsed().as_secs_f64()
    }

    pub fn emitted_count(&self) -> u64 {
        self.emitted_count
    }

    pub fn bytes_written(&self) -> u64 {
        self.bytes_written
    }

    /// Returns `true` iff at least `cadence` has elapsed since the previous emission.
    pub fn should_publish(&self) -> bool {
        if !self.is_enabled() {
            return false;
        }
        match self.last_publish {
            None => true,
            Some(prev) => prev.elapsed() >= self.cadence,
        }
    }

    /// Registers `.a2/mv-experiment` (when `A2_RUN_ID` is set) and atomically publishes
    /// immutable `definitions/<version>.json` (reusing if already identical on resume).
    pub fn init(
        &mut self,
        title: &str,
        description: &str,
        session: Option<&SessionMeta>,
        a2: Option<&A2Runtime>,
    ) -> Result<(), String> {
        let Some(ref exp_dir) = self.exp_dir else {
            return Ok(());
        };
        if let Some(rt) = a2 {
            rt.register_mv_experiment(&self.experiment_id)?;
        }

        let def_dir = exp_dir.join("definitions");
        let pend_dir = exp_dir.join("pending");
        fs::create_dir_all(&def_dir)
            .map_err(|e| format!("failed to create {}: {e}", def_dir.display()))?;
        fs::create_dir_all(&pend_dir)
            .map_err(|e| format!("failed to create {}: {e}", pend_dir.display()))?;

        let cadence_s = self.cadence.as_secs_f64().clamp(1.0, 86_400.0);
        let def_json = match self.def_kind {
            DefinitionKind::Standard => build_definition_v1(
                &self.experiment_id,
                title,
                description,
                session,
                self.run_budget_secs,
                Some(cadence_s),
            )?,
            DefinitionKind::Marathon | DefinitionKind::AdaptiveMarathon => build_marathon_definition(
                self.def_kind,
                &self.experiment_id,
                title,
                description,
                session,
                self.run_budget_secs,
                Some(cadence_s),
            )?,
        };
        if def_json.len() > MAX_VISUALIS_DOC_BYTES {
            return Err(format!("definition exceeds 1 MiB limit ({} bytes)", def_json.len()));
        }

        let def_path = def_dir.join(format!("{:08}.json", self.def_kind.version()));
        if def_path.exists() {
            let existing = fs::read_to_string(&def_path)
                .map_err(|e| format!("failed to read existing definition {}: {e}", def_path.display()))?;
            if existing != def_json {
                return Err(format!(
                    "existing definition {} differs from generated definition (bump version instead of overwriting)",
                    def_path.display()
                ));
            }
        } else {
            write_immutable_no_replace(&def_path, def_json.as_bytes())?;
            self.bytes_written += def_json.len() as u64;
        }
        self.def_published = true;
        Ok(())
    }

    /// Emits one immutable measurement file `pending/<uuidv4>.json` immediately.
    ///
    /// Returns `Ok(Some(path))` when written, `Ok(None)` when telemetry is disabled.
    pub fn publish(&mut self, payload: &MeasurementPayload) -> Result<Option<PathBuf>, String> {
        let Some(ref exp_dir) = self.exp_dir else {
            return Ok(None);
        };
        if !self.def_published {
            return Err("VisualisPublisher::init must succeed before publishing measurements".to_string());
        }

        let meas_id = generate_uuid_v4();
        let observed_at = now_utc_rfc3339();
        let json = build_measurement_json(
            &self.experiment_id,
            &meas_id,
            &observed_at,
            self.def_kind,
            payload,
        );
        if json.len() > MAX_VISUALIS_DOC_BYTES {
            return Err(format!("measurement exceeds 1 MiB limit ({} bytes)", json.len()));
        }

        let dest = exp_dir.join("pending").join(format!("{meas_id}.json"));
        write_immutable_no_replace(&dest, json.as_bytes())?;
        self.last_publish = Some(Instant::now());
        self.emitted_count += 1;
        self.bytes_written += json.len() as u64;
        Ok(Some(dest))
    }

    /// Emits a measurement only if `cadence` has elapsed (or `force == true`).
    pub fn publish_if_due(
        &mut self,
        payload: &MeasurementPayload,
        force: bool,
    ) -> Result<Option<PathBuf>, String> {
        if force || self.should_publish() {
            self.publish(payload)
        } else {
            Ok(None)
        }
    }

    /// Buffers a SAT-LNS window sample so fast UNSAT/SAT solves between cadence ticks are never lost.
    ///
    /// Floors `solve_ms` at `0.1` ms to match the positive log-Y axis declared in the v1 definition.
    pub fn record_window(&mut self, mut sample: SatWindowSample) {
        if !self.is_enabled() {
            return;
        }
        if !sample.solve_ms.is_finite() || sample.solve_ms < 0.1 {
            sample.solve_ms = 0.1;
        }
        if self.buffer.sat_windows.len() < 512 {
            self.buffer.sat_windows.push(sample);
        }
    }

    /// Buffers an evolver/diversification throughput sample between cadence ticks.
    pub fn record_evolver(&mut self, sample: EvolverSample) {
        if !self.is_enabled() {
            return;
        }
        if self.buffer.evolver.len() < 256 {
            self.buffer.evolver.push(sample);
        }
    }

    /// Buffers a milestone event between cadence ticks.
    pub fn record_event(&mut self, event: EventRow) {
        if !self.is_enabled() {
            return;
        }
        if self.buffer.events.len() < 128 {
            self.buffer.events.push(event);
        }
    }

    /// Buffers a progress observation point between cadence ticks.
    pub fn record_progress(&mut self, point: ProgressPoint) {
        if !self.is_enabled() {
            return;
        }
        if self.buffer.progress.len() < 256 {
            self.buffer.progress.push(point);
        }
    }

    /// Replaces the buffered `scoreboard` snapshot (sent on next flush).
    pub fn set_scoreboard(&mut self, rows: Vec<ScoreboardRow>) {
        if self.is_enabled() {
            self.buffer.scoreboard = Some(rows);
        }
    }

    /// Replaces the buffered `config` snapshot (sent on next flush).
    pub fn set_config(&mut self, rows: Vec<ConfigRow>) {
        if self.is_enabled() {
            self.buffer.config = Some(rows);
        }
    }

    pub fn record_ml(&mut self, snapshot: crate::adaptive::Snapshot) {
        if self.def_kind == DefinitionKind::AdaptiveMarathon && self.is_enabled() {
            self.buffer.ml = Some(snapshot);
        }
    }

    /// Buffers a marathon progress observation point between cadence ticks.
    pub fn record_marathon_progress(&mut self, point: MarathonProgressPoint) {
        if !self.is_enabled() {
            return;
        }
        if self.buffer.marathon_progress.len() < 256 {
            self.buffer.marathon_progress.push(point);
        }
    }

    /// Buffers a marathon SAT-LNS window sample between cadence ticks.
    ///
    /// Floors `solve_ms` at `0.1` ms to match the positive log-Y axis declared in the definition.
    pub fn record_marathon_window(&mut self, mut sample: MarathonWindowSample) {
        if !self.is_enabled() {
            return;
        }
        if !sample.solve_ms.is_finite() || sample.solve_ms < 0.1 {
            sample.solve_ms = 0.1;
        }
        if self.buffer.marathon_windows.len() < 512 {
            self.buffer.marathon_windows.push(sample);
        }
    }

    /// Buffers a marathon CCD1 evolver burst sample between cadence ticks.
    pub fn record_marathon_evolver(&mut self, sample: MarathonEvolverSample) {
        if !self.is_enabled() {
            return;
        }
        if self.buffer.marathon_evolver.len() < 256 {
            self.buffer.marathon_evolver.push(sample);
        }
    }

    /// Returns `true` if any buffered rows or snapshots are waiting to be flushed.
    pub fn has_buffered_data(&self) -> bool {
        self.buffer.scoreboard.is_some()
            || self.buffer.config.is_some()
            || !self.buffer.progress.is_empty()
            || !self.buffer.sat_windows.is_empty()
            || !self.buffer.evolver.is_empty()
            || self.buffer.ml.is_some()
            || !self.buffer.marathon_progress.is_empty()
            || !self.buffer.marathon_windows.is_empty()
            || !self.buffer.marathon_evolver.is_empty()
            || !self.buffer.events.is_empty()
    }

    /// Flushes all buffered rows if `force` is true or `cadence` has elapsed (or buffer nears cap).
    pub fn flush_buffered_if_due(
        &mut self,
        force: bool,
        status: Option<MeasurementStatus>,
    ) -> Result<Option<PathBuf>, String> {
        if !self.is_enabled() {
            return Ok(None);
        }
        let near_cap = self.buffer.sat_windows.len() >= 480
            || self.buffer.evolver.len() >= 240
            || self.buffer.progress.len() >= 240
            || self.buffer.marathon_windows.len() >= 480
            || self.buffer.marathon_evolver.len() >= 240
            || self.buffer.marathon_progress.len() >= 240;
        if !force && !near_cap && !self.should_publish() {
            return Ok(None);
        }
        if !force && status.is_none() && !self.has_buffered_data() {
            return Ok(None);
        }
        let mut payload = std::mem::take(&mut self.buffer);
        payload.status = status;
        self.publish(&payload)
    }

    /// Flushes all remaining buffered rows with a terminal status (`completed`, `failed`, or `interrupted`).
    pub fn flush_buffered_terminal(
        &mut self,
        status: MeasurementStatus,
    ) -> Result<Option<PathBuf>, String> {
        self.flush_buffered_if_due(true, Some(status))
    }
}

/// Generates a unique `filum-<prefix>-<short_hex>` experiment ID (<= 80 ASCII chars).
pub fn make_experiment_id(prefix: &str) -> String {
    let clean: String = prefix
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '-'
            }
        })
        .collect();
    let short_uuid = generate_uuid_v4();
    let suffix = &short_uuid[..13]; // includes first '-'
    let max_prefix = 80usize.saturating_sub(1 + suffix.len());
    let p = &clean[..clean.len().min(max_prefix)];
    if p.is_empty() {
        format!("filum-{short_uuid}")
    } else {
        format!("{p}-{suffix}")
    }
}

/// Generates a real RFC 4122 UUIDv4 string using `/dev/urandom` (with time+PID fallback).
pub fn generate_uuid_v4() -> String {
    let mut b = [0u8; 16];
    let ok = File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut b))
        .is_ok();
    if !ok {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos() as u64;
        let seq = SEQ_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id() as u64;
        let mut x = nanos ^ pid.rotate_left(19) ^ seq.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        for chunk in b.chunks_exact_mut(8) {
            x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            x ^= x >> 31;
            chunk.copy_from_slice(&x.to_le_bytes());
        }
    }
    b[6] = (b[6] & 0x0f) | 0x40; // version 4
    b[8] = (b[8] & 0x3f) | 0x80; // variant 10xx
    format!(
        "{:02x}{:02x}{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]
    )
}

/// Returns current UTC timestamp formatted as RFC 3339 with millisecond precision and trailing `Z`.
pub fn now_utc_rfc3339() -> String {
    let dur = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let secs = dur.as_secs() as i64;
    let millis = dur.subsec_millis();
    format_utc_rfc3339(secs, millis)
}

/// Converts Unix seconds + milliseconds to UTC RFC 3339 string (Howard Hinnant's civil_from_days).
pub fn format_utc_rfc3339(unix_secs: i64, millis: u32) -> String {
    let days = unix_secs.div_euclid(86_400);
    let secs_of_day = unix_secs.rem_euclid(86_400);
    let hour = secs_of_day / 3_600;
    let minute = (secs_of_day % 3_600) / 60;
    let second = secs_of_day % 60;

    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64; // [0, 146096]
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365; // [0, 399]
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100); // [0, 365]
    let mp = (5 * doy + 2) / 153; // [0, 11]
    let d = doy - (153 * mp + 2) / 5 + 1; // [1, 31]
    let m = if mp < 10 { mp + 3 } else { mp - 9 }; // [1, 12]
    let year = if m <= 2 { y + 1 } else { y };

    format!("{year:04}-{m:02}-{d:02}T{hour:02}:{minute:02}:{second:02}.{millis:03}Z")
}

/// Validates a Visualis identifier (`^[A-Za-z0-9_-]{1,80}$`).
pub fn validate_id(id: &str) -> Result<(), String> {
    if id.is_empty() || id.len() > 80 {
        return Err(format!("Visualis identifier length {} out of [1, 80]: '{id}'", id.len()));
    }
    if !id
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(format!("Visualis identifier contains invalid chars: '{id}'"));
    }
    Ok(())
}

/// Atomically writes a **new, immutable** file without ever replacing an existing path.
///
/// Protocol sequence:
/// 1. Create unique non-`.json` temporary file in the same directory (`create_new(true)`).
/// 2. Write payload, `flush()`, `sync_all()`.
/// 3. `fs::hard_link(tmp, dest)` (POSIX atomic no-replace!).
/// 4. Remove temporary link.
/// 5. `sync_all()` parent directory for power-loss durability.
pub fn write_immutable_no_replace(dest: &Path, bytes: &[u8]) -> Result<(), String> {
    let dir = dest
        .parent()
        .ok_or_else(|| format!("destination has no parent directory: {}", dest.display()))?;
    let seq = SEQ_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(
        ".{}.tmp.{}.{}",
        dest.file_name().and_then(|s| s.to_str()).unwrap_or("doc"),
        std::process::id(),
        seq
    );
    let tmp_path = dir.join(tmp_name);

    {
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .map_err(|e| format!("failed to create temp file {}: {e}", tmp_path.display()))?;
        f.write_all(bytes)
            .map_err(|e| format!("failed to write temp file {}: {e}", tmp_path.display()))?;
        f.flush()
            .map_err(|e| format!("failed to flush temp file {}: {e}", tmp_path.display()))?;
        f.sync_all()
            .map_err(|e| format!("failed to sync temp file {}: {e}", tmp_path.display()))?;
    }

    let link_res = fs::hard_link(&tmp_path, dest);
    let _ = fs::remove_file(&tmp_path);
    link_res.map_err(|e| format!("atomic no-replace link {} failed: {e}", dest.display()))?;

    if let Ok(d) = File::open(dir) {
        let _ = d.sync_all();
    }
    Ok(())
}

/// Atomically writes/replaces a mutable checkpoint or A2 registration file.
pub fn write_checkpoint_atomic(dest: &Path, content: &str) -> Result<(), String> {
    let dir = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(dir)
        .map_err(|e| format!("failed to create {}: {e}", dir.display()))?;
    let seq = SEQ_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(
        ".{}.tmp.{}.{}",
        dest.file_name().and_then(|s| s.to_str()).unwrap_or("ckpt"),
        std::process::id(),
        seq
    );
    let tmp_path = dir.join(tmp_name);

    {
        let mut f = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp_path)
            .map_err(|e| format!("failed to create checkpoint temp {}: {e}", tmp_path.display()))?;
        f.write_all(content.as_bytes())
            .map_err(|e| format!("failed to write checkpoint temp {}: {e}", tmp_path.display()))?;
        f.flush()
            .map_err(|e| format!("failed to flush checkpoint temp {}: {e}", tmp_path.display()))?;
        f.sync_all()
            .map_err(|e| format!("failed to sync checkpoint temp {}: {e}", tmp_path.display()))?;
    }

    fs::rename(&tmp_path, dest)
        .map_err(|e| format!("failed to rename checkpoint {} -> {}: {e}", tmp_path.display(), dest.display()))?;
    if let Ok(d) = File::open(dir) {
        let _ = d.sync_all();
    }
    Ok(())
}

fn env_non_empty(key: &str) -> Option<String> {
    std::env::var(key).ok().filter(|v| !v.trim().is_empty())
}

fn fmt_opt_i64(v: Option<i64>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn fmt_f64_json(v: f64) -> String {
    if v.is_finite() {
        format!("{v:.3}")
    } else {
        "null".to_string()
    }
}

fn fmt_f64_json_prec(v: f64, prec: usize) -> String {
    if v.is_finite() {
        format!("{v:.prec$}")
    } else {
        "null".to_string()
    }
}

fn format_session_json(session: Option<&SessionMeta>) -> Result<String, String> {
    if let Some(s) = session {
        validate_id(&s.id)?;
        validate_id(&s.group_id)?;
        let planned = if let Some(pt) = s.planned_trials {
            format!(", \"planned_trials\": {pt}")
        } else {
            String::new()
        };
        Ok(format!(
            "  \"session\": {{\"id\": {}, \"title\": {}, \"group_id\": {}, \"group_title\": {}{}}},\n",
            json_escape(&s.id),
            json_escape(&s.title),
            json_escape(&s.group_id),
            json_escape(&s.group_title),
            planned
        ))
    } else {
        Ok(String::new())
    }
}

fn format_run_json(budget_s: Option<f64>, cadence_s: Option<f64>) -> String {
    let mut parts = Vec::new();
    if let Some(b) = budget_s
        && b.is_finite()
        && b > 0.0
        && b <= 315_360_000.0
    {
        parts.push(format!("\"budget_s\": {b:.1}"));
    }
    if let Some(c) = cadence_s
        && c.is_finite()
        && c > 0.0
        && c <= 86_400.0
    {
        parts.push(format!("\"cadence_s\": {c:.1}"));
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!("  \"run\": {{{}}},\n", parts.join(", "))
    }
}

fn build_definition_v1(
    experiment_id: &str,
    title: &str,
    description: &str,
    session: Option<&SessionMeta>,
    budget_s: Option<f64>,
    cadence_s: Option<f64>,
) -> Result<String, String> {
    let session_json = format_session_json(session)?;
    let run_json = format_run_json(budget_s, cadence_s);

    Ok(format!(
        r#"{{
  "protocol_version": 1,
  "experiment_id": {exp_id},
  "version": 1,
  "title": {title},
  "description": {desc},
{session_json}{run_json}  "datasets": [
    {{
      "id": "scoreboard",
      "mode": "snapshot",
      "dimensions": [
        {{"id": "target", "type": "string", "label": "Target", "domain": "categorical"}},
        {{"id": "published_size", "type": "integer", "label": "Published size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "published_depth", "type": "integer", "label": "Published depth", "unit": "layers", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "best_size", "type": "integer", "label": "Best verified size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "best_depth", "type": "integer", "label": "Best verified depth", "unit": "layers", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "delta_size", "type": "integer", "label": "Delta size vs record", "unit": "CE", "domain": "discrete", "quantization": 1}},
        {{"id": "delta_depth", "type": "integer", "label": "Delta depth vs record", "unit": "layers", "domain": "discrete", "quantization": 1}},
        {{"id": "verify_status", "type": "string", "label": "2^N verify", "domain": "categorical"}},
        {{"id": "windows_attempted", "type": "integer", "label": "Windows", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "unsat_count", "type": "integer", "label": "UNSAT", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "sat_improved", "type": "integer", "label": "Improved", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "neutral_jumps", "type": "integer", "label": "Neutral jumps", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "timeouts", "type": "integer", "label": "Timeouts", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "evolver_moves", "type": "integer", "label": "Evolver moves", "domain": "discrete", "min": 0, "max": null, "quantization": 1}}
      ]
    }},
    {{
      "id": "progress",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "elapsed_s", "type": "number", "label": "Elapsed wall", "unit": "s", "domain": "continuous", "min": 0, "max": null, "precision": 1}},
        {{"id": "best_size", "type": "integer", "label": "Best size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1, "nullable": true}},
        {{"id": "best_depth", "type": "integer", "label": "Best depth", "unit": "layers", "domain": "discrete", "min": 0, "max": null, "quantization": 1, "nullable": true}},
        {{"id": "delta_size", "type": "integer", "label": "Delta vs record", "unit": "CE", "domain": "discrete", "quantization": 1, "nullable": true}},
        {{"id": "windows_attempted", "type": "integer", "label": "Windows attempted", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "unsat_count", "type": "integer", "label": "UNSAT", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "sat_improved", "type": "integer", "label": "SAT improved", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "neutral_jumps", "type": "integer", "label": "Neutral jumps", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "timeouts", "type": "integer", "label": "Timeouts", "domain": "discrete", "min": 0, "max": null, "quantization": 1}}
      ]
    }},
    {{
      "id": "sat_windows",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "target", "type": "string", "label": "Target", "domain": "categorical"}},
        {{"id": "window_k", "type": "integer", "label": "Window size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "solve_ms", "type": "number", "label": "Solve time (>= 0.1 ms)", "unit": "ms", "domain": "continuous", "min": 0.1, "max": null, "precision": 1}},
        {{"id": "clauses", "type": "integer", "label": "Clauses", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "cegar_rounds", "type": "integer", "label": "CEGAR rounds", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "status", "type": "string", "label": "Status", "domain": "categorical"}}
      ]
    }},
    {{
      "id": "evolver",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "moves_per_s", "type": "number", "label": "Move rate", "unit": "moves/s", "domain": "continuous", "min": 0, "max": null, "precision": 0}},
        {{"id": "total_moves", "type": "integer", "label": "Total moves", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "neutral_jumps", "type": "integer", "label": "Neutral jumps", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "pool_size", "type": "integer", "label": "Pool size", "unit": "nets", "domain": "discrete", "min": 0, "max": null, "quantization": 1}}
      ]
    }},
    {{
      "id": "config",
      "mode": "snapshot",
      "dimensions": [
        {{"id": "key", "type": "string", "label": "Parameter", "domain": "categorical"}},
        {{"id": "value", "type": "string", "label": "Value", "domain": "categorical"}}
      ]
    }},
    {{
      "id": "events",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "event", "type": "string", "label": "Event", "domain": "categorical"}},
        {{"id": "detail", "type": "string", "label": "Detail", "domain": "categorical"}}
      ]
    }}
  ],
  "widgets": [
    {{
      "id": "kpi_best_delta",
      "title": "Best delta vs record (CE)",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "delta_size",
      "reduce": "min"
    }},
    {{
      "id": "kpi_windows",
      "title": "Windows attempted",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "windows_attempted",
      "reduce": "last"
    }},
    {{
      "id": "kpi_unsat",
      "title": "UNSAT windows",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "unsat_count",
      "reduce": "last"
    }},
    {{
      "id": "kpi_neutral",
      "title": "Neutral jumps",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "neutral_jumps",
      "reduce": "last"
    }},
    {{
      "id": "scoreboard_table",
      "title": "Target Scoreboard (vs Dec 2026 baselines)",
      "kind": "table",
      "datasets": ["scoreboard"]
    }},
    {{
      "id": "progress_chart",
      "title": "Delta vs Published Record & Cumulative Windows",
      "kind": "chart",
      "datasets": ["progress"],
      "option": {{
        "xAxis": {{"type": "time", "name": "UTC"}},
        "yAxis": [
          {{"type": "value", "name": "Delta size (CE)", "scale": true, "minInterval": 1}},
          {{"type": "value", "name": "Windows attempted", "min": 0, "minInterval": 1, "position": "right"}}
        ],
        "series": [
          {{
            "name": "Delta vs record",
            "type": "line",
            "step": "end",
            "showSymbol": true,
            "encode": {{"x": "time", "y": "delta_size", "tooltip": ["elapsed_s", "best_size", "best_depth", "windows_attempted"]}},
            "markLine": {{"data": [{{"yAxis": 0, "name": "Record"}}]}}
          }},
          {{
            "name": "Windows attempted",
            "type": "line",
            "step": "end",
            "yAxisIndex": 1,
            "showSymbol": false,
            "encode": {{"x": "time", "y": "windows_attempted", "tooltip": ["unsat_count", "neutral_jumps", "timeouts"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "sat_latency_chart",
      "title": "SAT-LNS Solve Time (log) vs Window Size",
      "kind": "chart",
      "datasets": ["sat_windows"],
      "option": {{
        "xAxis": {{"type": "value", "name": "Window k (CE)", "min": 0, "minInterval": 1}},
        "yAxis": {{"type": "log", "name": "Solve time (ms, >= 0.1)"}},
        "series": [
          {{
            "name": "Window",
            "type": "scatter",
            "symbolSize": 7,
            "encode": {{"x": "window_k", "y": "solve_ms", "tooltip": ["target", "status", "clauses", "cegar_rounds"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "sat_clauses_chart",
      "title": "CEGAR Rounds vs Clause Count",
      "kind": "chart",
      "datasets": ["sat_windows"],
      "option": {{
        "xAxis": {{"type": "value", "name": "Clauses", "min": 0, "minInterval": 1}},
        "yAxis": {{"type": "value", "name": "CEGAR rounds", "min": 0, "minInterval": 1}},
        "series": [
          {{
            "name": "Rounds",
            "type": "scatter",
            "symbolSize": 7,
            "encode": {{"x": "clauses", "y": "cegar_rounds", "tooltip": ["target", "window_k", "solve_ms", "status"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "evolver_chart",
      "title": "Evolver Throughput & Pool Size",
      "kind": "chart",
      "datasets": ["evolver"],
      "option": {{
        "xAxis": {{"type": "time", "name": "UTC"}},
        "yAxis": [
          {{"type": "value", "name": "moves/s", "min": 0}},
          {{"type": "value", "name": "Pool size (nets)", "min": 0, "minInterval": 1, "position": "right"}}
        ],
        "series": [
          {{
            "name": "moves/s",
            "type": "line",
            "showSymbol": false,
            "encode": {{"x": "time", "y": "moves_per_s", "tooltip": ["total_moves", "neutral_jumps"]}}
          }},
          {{
            "name": "Pool size",
            "type": "line",
            "yAxisIndex": 1,
            "showSymbol": false,
            "encode": {{"x": "time", "y": "pool_size", "tooltip": ["neutral_jumps"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "config_table",
      "title": "Run Metadata & Config",
      "kind": "table",
      "datasets": ["config"]
    }},
    {{
      "id": "events_table",
      "title": "Milestones & Events",
      "kind": "table",
      "datasets": ["events"]
    }}
  ],
  "layout": [
    {{
      "title": "Overview",
      "panels": [
        {{
          "title": "Lifetime Counters",
          "columns": 4,
          "widgets": ["kpi_best_delta", "kpi_windows", "kpi_unsat", "kpi_neutral"]
        }},
        {{
          "title": "Scoreboard",
          "columns": 1,
          "widgets": ["scoreboard_table"]
        }},
        {{
          "title": "Objective Progress",
          "columns": 1,
          "widgets": ["progress_chart"]
        }}
      ]
    }},
    {{
      "title": "Diagnostics",
      "panels": [
        {{
          "title": "SAT-LNS & nodus Scaling",
          "columns": 2,
          "widgets": ["sat_latency_chart", "sat_clauses_chart"]
        }},
        {{
          "title": "Diversification & Config",
          "columns": 2,
          "widgets": ["evolver_chart", "config_table"]
        }},
        {{
          "title": "Events",
          "columns": 1,
          "widgets": ["events_table"]
        }}
      ]
    }}
  ]
}}
"#,
        exp_id = json_escape(experiment_id),
        title = json_escape(title),
        desc = json_escape(description),
        session_json = session_json,
        run_json = run_json,
    ))
}

fn build_marathon_definition(
    kind: DefinitionKind,
    experiment_id: &str,
    title: &str,
    description: &str,
    session: Option<&SessionMeta>,
    budget_s: Option<f64>,
    cadence_s: Option<f64>,
) -> Result<String, String> {
    let session_json = format_session_json(session)?;
    let run_json = format_run_json(budget_s, cadence_s);

    let (datasets, widgets, section) = if kind == DefinitionKind::AdaptiveMarathon {
        (ml::DATASETS, ml::WIDGETS, ml::SECTION)
    } else {
        ("", "", "")
    };
    Ok(format!(
        r#"{{
  "protocol_version": 1,
  "experiment_id": {exp_id},
  "version": {version},
  "title": {title},
  "description": {desc},
{session_json}{run_json}  "datasets": [{datasets}
    {{
      "id": "scoreboard",
      "mode": "snapshot",
      "dimensions": [
        {{"id": "target", "type": "string", "label": "Target", "domain": "categorical"}},
        {{"id": "published_size", "type": "integer", "label": "Published size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "published_depth", "type": "integer", "label": "Published depth", "unit": "layers", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "best_size", "type": "integer", "label": "Best verified size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "best_depth", "type": "integer", "label": "Best verified depth", "unit": "layers", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "delta_size", "type": "integer", "label": "Delta size vs record", "unit": "CE", "domain": "discrete", "quantization": 1}},
        {{"id": "delta_depth", "type": "integer", "label": "Delta depth vs record", "unit": "layers", "domain": "discrete", "quantization": 1}},
        {{"id": "verify_status", "type": "string", "label": "2^N verify", "domain": "categorical"}},
        {{"id": "windows_attempted", "type": "integer", "label": "Windows", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "unsat_count", "type": "integer", "label": "UNSAT", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "sat_improved", "type": "integer", "label": "Improved", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "neutral_jumps", "type": "integer", "label": "Neutral jumps", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "timeouts", "type": "integer", "label": "Timeouts", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "evolver_moves", "type": "integer", "label": "Evolver moves", "domain": "discrete", "min": 0, "max": null, "quantization": 1}}
      ]
    }},
    {{
      "id": "progress",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "elapsed_s", "type": "number", "label": "Elapsed wall", "unit": "s", "domain": "continuous", "min": 0, "max": null, "precision": 1}},
        {{"id": "best_size", "type": "integer", "label": "Best verified size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1, "nullable": true}},
        {{"id": "best_depth", "type": "integer", "label": "Best verified depth", "unit": "layers", "domain": "discrete", "min": 0, "max": null, "quantization": 1, "nullable": true}},
        {{"id": "delta_size", "type": "integer", "label": "Delta vs record", "unit": "CE", "domain": "discrete", "quantization": 1, "nullable": true}},
        {{"id": "unique_basins_fed", "type": "integer", "label": "Unique basins fed", "unit": "nets", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "basins_consumed", "type": "integer", "label": "Basins swept by SAT", "unit": "nets", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "ccd1_msteps_per_sec", "type": "number", "label": "CCD1 throughput (rolling)", "unit": "Msteps/s", "domain": "continuous", "min": 0, "max": null, "precision": 2}},
        {{"id": "ccd0_unsat_per_min", "type": "number", "label": "CCD0 UNSAT rate", "unit": "UNSAT/min", "domain": "continuous", "min": 0, "max": null, "precision": 1}},
        {{"id": "windows_attempted", "type": "integer", "label": "Windows done", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "unsat_count", "type": "integer", "label": "UNSAT", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "sat_improved", "type": "integer", "label": "SAT improved", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "neutral_jumps", "type": "integer", "label": "Neutral jumps", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "timeouts", "type": "integer", "label": "Timeouts", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "queue_depth", "type": "integer", "label": "Archive queue depth", "unit": "nets", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "map_elites_cells", "type": "integer", "label": "MAP-Elites cells", "unit": "cells", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "map_elites_capacity", "type": "integer", "label": "MAP-Elites capacity", "unit": "cells", "domain": "discrete", "min": 1, "max": null, "quantization": 1}}
      ]
    }},
    {{
      "id": "cell_coverage",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "unique_cells_swept", "type": "integer", "label": "Distinct cells swept since reset", "unit": "cells", "domain": "discrete", "min": 0, "max": null, "quantization": 1}}
      ]
    }},
    {{
      "id": "sat_windows",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "target", "type": "string", "label": "Target", "domain": "categorical"}},
        {{"id": "window_k", "type": "integer", "label": "Window size", "unit": "CE", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "solve_ms", "type": "number", "label": "Solve time (>= 0.1 ms)", "unit": "ms", "domain": "continuous", "min": 0.1, "max": null, "precision": 1}},
        {{"id": "clauses", "type": "integer", "label": "Clauses", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "cegar_rounds", "type": "integer", "label": "CEGAR rounds", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "status", "type": "string", "label": "Status", "domain": "categorical"}},
        {{"id": "self_dual", "type": "string", "label": "Symmetry mode", "domain": "categorical"}}
      ]
    }},
    {{
      "id": "evolver",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "msteps_per_s", "type": "number", "label": "CCD1 rate", "unit": "Msteps/s", "domain": "continuous", "min": 0, "max": null, "precision": 2}},
        {{"id": "basin_rate_per_min", "type": "number", "label": "Distinct basin rate", "unit": "nets/min", "domain": "continuous", "min": 0, "max": null, "precision": 1}},
        {{"id": "total_moves", "type": "integer", "label": "Total moves", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "unique_basins_fed", "type": "integer", "label": "Unique basins fed", "unit": "nets", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "pool_size", "type": "integer", "label": "Burst pool size", "unit": "nets", "domain": "discrete", "min": 0, "max": null, "quantization": 1}},
        {{"id": "mode", "type": "string", "label": "Evolver mode", "domain": "categorical"}}
      ]
    }},
    {{
      "id": "config",
      "mode": "snapshot",
      "dimensions": [
        {{"id": "key", "type": "string", "label": "Parameter", "domain": "categorical"}},
        {{"id": "value", "type": "string", "label": "Value", "domain": "categorical"}}
      ]
    }},
    {{
      "id": "events",
      "mode": "append",
      "dimensions": [
        {{"id": "time", "type": "time", "label": "UTC time", "domain": "temporal"}},
        {{"id": "event", "type": "string", "label": "Event", "domain": "categorical"}},
        {{"id": "detail", "type": "string", "label": "Detail", "domain": "categorical"}}
      ]
    }}
  ],
  "widgets": [{widgets}
    {{
      "id": "kpi_best_size",
      "title": "Best verified size (CE)",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "best_size",
      "reduce": "min"
    }},
    {{
      "id": "kpi_best_depth",
      "title": "Best verified depth",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "best_depth",
      "reduce": "last"
    }},
    {{
      "id": "kpi_best_delta",
      "title": "Best delta vs record (CE)",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "delta_size",
      "reduce": "min"
    }},
    {{
      "id": "kpi_unique_basins_fed",
      "title": "Unique basins fed",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "unique_basins_fed",
      "reduce": "last"
    }},
    {{
      "id": "kpi_ccd1_msteps_per_sec",
      "title": "CCD1 Msteps/s",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "ccd1_msteps_per_sec",
      "reduce": "last"
    }},
    {{
      "id": "kpi_ccd0_unsat_per_min",
      "title": "CCD0 UNSAT/min",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "ccd0_unsat_per_min",
      "reduce": "last"
    }},
    {{
      "id": "kpi_windows_done",
      "title": "Windows done",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "windows_attempted",
      "reduce": "last"
    }},
    {{
      "id": "kpi_timeouts",
      "title": "Timeouts",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "timeouts",
      "reduce": "last"
    }},
    {{
      "id": "kpi_elapsed_s",
      "title": "Elapsed wall (s)",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "elapsed_s",
      "reduce": "last"
    }},
    {{
      "id": "kpi_basins_consumed",
      "title": "Basins swept by SAT",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "basins_consumed",
      "reduce": "last"
    }},
    {{
      "id": "kpi_unique_cells_swept",
      "title": "Distinct cells swept since reset",
      "kind": "kpi",
      "datasets": ["cell_coverage"],
      "field": "unique_cells_swept",
      "reduce": "last"
    }},
    {{
      "id": "kpi_map_elites_cells",
      "title": "MAP-Elites cells",
      "kind": "kpi",
      "datasets": ["progress"],
      "field": "map_elites_cells",
      "reduce": "last"
    }},
    {{
      "id": "scoreboard_table",
      "title": "Target Scoreboard (SWAR + Scalar 2^N verified)",
      "kind": "table",
      "datasets": ["scoreboard"]
    }},
    {{
      "id": "progress_chart",
      "title": "Delta vs Published Record & Cumulative Windows",
      "kind": "chart",
      "datasets": ["progress"],
      "option": {{
        "xAxis": {{"type": "time", "name": "UTC"}},
        "yAxis": [
          {{"type": "value", "name": "Delta size (CE)", "scale": true, "minInterval": 1}},
          {{"type": "value", "name": "Windows done", "min": 0, "minInterval": 1, "position": "right"}}
        ],
        "series": [
          {{
            "name": "Delta vs record",
            "type": "line",
            "step": "end",
            "showSymbol": true,
            "encode": {{"x": "time", "y": "delta_size", "tooltip": ["elapsed_s", "best_size", "best_depth", "windows_attempted"]}},
            "markLine": {{"data": [{{"yAxis": 0, "name": "Record"}}]}}
          }},
          {{
            "name": "Windows done",
            "type": "line",
            "step": "end",
            "yAxisIndex": 1,
            "showSymbol": false,
            "encode": {{"x": "time", "y": "windows_attempted", "tooltip": ["unsat_count", "neutral_jumps", "timeouts"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "throughput_chart",
      "title": "CCD1 Evolver Rate & CCD0 UNSAT Rate",
      "kind": "chart",
      "datasets": ["progress"],
      "option": {{
        "xAxis": {{"type": "time", "name": "UTC"}},
        "yAxis": [
          {{"type": "value", "name": "CCD1 (Msteps/s)", "min": 0}},
          {{"type": "value", "name": "CCD0 (UNSAT/min)", "min": 0, "position": "right"}}
        ],
        "series": [
          {{
            "name": "CCD1 Msteps/s",
            "type": "line",
            "showSymbol": false,
            "encode": {{"x": "time", "y": "ccd1_msteps_per_sec", "tooltip": ["elapsed_s", "unique_basins_fed"]}}
          }},
          {{
            "name": "CCD0 UNSAT/min",
            "type": "line",
            "yAxisIndex": 1,
            "showSymbol": false,
            "encode": {{"x": "time", "y": "ccd0_unsat_per_min", "tooltip": ["unsat_count", "timeouts"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "basins_chart",
      "title": "Basins Fed vs Swept, Queue Depth & MAP-Elites Coverage",
      "kind": "chart",
      "datasets": ["progress", "cell_coverage"],
      "option": {{
        "xAxis": {{"type": "time", "name": "UTC"}},
        "yAxis": [
          {{"type": "value", "name": "Basins (nets)", "min": 0, "minInterval": 1}},
          {{"type": "value", "name": "Queue / cells", "min": 0, "minInterval": 1, "position": "right"}}
        ],
        "series": [
          {{
            "name": "Unique basins fed",
            "type": "line",
            "step": "end",
            "showSymbol": false,
            "encode": {{"x": "time", "y": "unique_basins_fed", "tooltip": ["elapsed_s", "basins_consumed"]}}
          }},
          {{
            "name": "Basins swept by SAT",
            "type": "line",
            "step": "end",
            "showSymbol": false,
            "encode": {{"x": "time", "y": "basins_consumed", "tooltip": ["elapsed_s", "windows_attempted"]}}
          }},
          {{
            "name": "Queue depth",
            "type": "line",
            "step": "end",
            "yAxisIndex": 1,
            "showSymbol": false,
            "encode": {{"x": "time", "y": "queue_depth", "tooltip": ["windows_attempted"]}}
          }},
          {{
            "name": "Distinct cells swept",
            "type": "line",
            "datasetIndex": 1,
            "step": "end",
            "yAxisIndex": 1,
            "showSymbol": false,
            "encode": {{"x": "time", "y": "unique_cells_swept"}}
          }},
          {{
            "name": "MAP-Elites cells",
            "type": "line",
            "step": "end",
            "yAxisIndex": 1,
            "showSymbol": false,
            "encode": {{"x": "time", "y": "map_elites_cells", "tooltip": ["map_elites_capacity", "basins_consumed"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "sat_latency_chart",
      "title": "CCD0 SAT-LNS Solve Time (log) vs Window Size",
      "kind": "chart",
      "datasets": ["sat_windows"],
      "option": {{
        "xAxis": {{"type": "value", "name": "Window k (CE)", "min": 0, "minInterval": 1}},
        "yAxis": {{"type": "log", "name": "Solve time (ms, >= 0.1)"}},
        "series": [
          {{
            "name": "Window",
            "type": "scatter",
            "symbolSize": 7,
            "encode": {{"x": "window_k", "y": "solve_ms", "tooltip": ["target", "status", "self_dual", "clauses", "cegar_rounds"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "evolver_chart",
      "title": "CCD1 Burst Rate & Distinct Basin Rate",
      "kind": "chart",
      "datasets": ["evolver"],
      "option": {{
        "xAxis": {{"type": "time", "name": "UTC"}},
        "yAxis": [
          {{"type": "value", "name": "CCD1 (Msteps/s)", "min": 0}},
          {{"type": "value", "name": "Basins/min (nets/min)", "min": 0, "position": "right"}}
        ],
        "series": [
          {{
            "name": "Burst Msteps/s",
            "type": "scatter",
            "symbolSize": 7,
            "encode": {{"x": "time", "y": "msteps_per_s", "tooltip": ["mode", "total_moves", "pool_size"]}}
          }},
          {{
            "name": "Basins/min",
            "type": "scatter",
            "yAxisIndex": 1,
            "symbolSize": 6,
            "encode": {{"x": "time", "y": "basin_rate_per_min", "tooltip": ["unique_basins_fed", "mode"]}}
          }}
        ]
      }}
    }},
    {{
      "id": "config_table",
      "title": "Run Metadata & Config",
      "kind": "table",
      "datasets": ["config"]
    }},
    {{
      "id": "events_table",
      "title": "Milestones, Neutral Jumps & Record Hits",
      "kind": "table",
      "datasets": ["events"]
    }}
  ],
  "layout": [
    {{
      "title": "Overview",
      "panels": [
        {{
          "title": "Objective & Basins",
          "columns": 4,
          "widgets": ["kpi_best_size", "kpi_best_depth", "kpi_best_delta", "kpi_unique_basins_fed"]
        }},
        {{
          "title": "CCD Throughput & Budget",
          "columns": 4,
          "widgets": ["kpi_ccd1_msteps_per_sec", "kpi_ccd0_unsat_per_min", "kpi_windows_done", "kpi_timeouts"]
        }},
        {{
          "title": "Consumption, Archive & Wall Clock",
          "columns": 3,
          "widgets": ["kpi_basins_consumed", "kpi_unique_cells_swept", "kpi_map_elites_cells", "kpi_elapsed_s"]
        }},
        {{
          "title": "Scoreboard",
          "columns": 1,
          "widgets": ["scoreboard_table"]
        }},
        {{
          "title": "Objective Progress",
          "columns": 1,
          "widgets": ["progress_chart"]
        }}
      ]
    }},
{section}    {{
      "title": "Chiplet Diagnostics",
      "panels": [
        {{
          "title": "Throughput & NetworkSink Queue",
          "columns": 2,
          "widgets": ["throughput_chart", "basins_chart"]
        }},
        {{
          "title": "SAT-LNS Window Latency & CCD1 Bursts",
          "columns": 2,
          "widgets": ["sat_latency_chart", "evolver_chart"]
        }},
        {{
          "title": "Run Config",
          "columns": 1,
          "widgets": ["config_table"]
        }},
        {{
          "title": "Events",
          "columns": 1,
          "widgets": ["events_table"]
        }}
      ]
    }}
  ]
}}
"#,
        version = kind.version(),
        exp_id = json_escape(experiment_id),
        title = json_escape(title),
        desc = json_escape(description),
        session_json = session_json,
        run_json = run_json,
    ))
}

fn build_measurement_json(
    experiment_id: &str,
    measurement_id: &str,
    observed_at: &str,
    def_kind: DefinitionKind,
    payload: &MeasurementPayload,
) -> String {
    let mut ds_parts = Vec::new();
    if def_kind == DefinitionKind::AdaptiveMarathon && let Some(s) = &payload.ml {
        ds_parts.push(ml::datasets(s, observed_at));
    }

    if let Some(ref rows) = payload.scoreboard {
        let mut items = Vec::with_capacity(rows.len());
        for r in rows {
            items.push(format!(
                "{{\"target\":{},\"published_size\":{},\"published_depth\":{},\"best_size\":{},\"best_depth\":{},\"delta_size\":{},\"delta_depth\":{},\"verify_status\":{},\"windows_attempted\":{},\"unsat_count\":{},\"sat_improved\":{},\"neutral_jumps\":{},\"timeouts\":{},\"evolver_moves\":{}}}",
                json_escape(&r.target),
                r.published_size,
                r.published_depth,
                r.best_size,
                r.best_depth,
                r.delta_size,
                r.delta_depth,
                json_escape(&r.verify_status),
                r.windows_attempted,
                r.unsat_count,
                r.sat_improved,
                r.neutral_jumps,
                r.timeouts,
                r.evolver_moves
            ));
        }
        ds_parts.push(format!("\"scoreboard\":[{}]", items.join(",")));
    }

    if def_kind == DefinitionKind::Standard && !payload.progress.is_empty() {
        let mut items = Vec::with_capacity(payload.progress.len());
        for p in &payload.progress {
            items.push(format!(
                "{{\"time\":{},\"elapsed_s\":{},\"best_size\":{},\"best_depth\":{},\"delta_size\":{},\"windows_attempted\":{},\"unsat_count\":{},\"sat_improved\":{},\"neutral_jumps\":{},\"timeouts\":{}}}",
                json_escape(&p.time),
                fmt_f64_json(p.elapsed_s),
                fmt_opt_i64(p.best_size),
                fmt_opt_i64(p.best_depth),
                fmt_opt_i64(p.delta_size),
                p.windows_attempted,
                p.unsat_count,
                p.sat_improved,
                p.neutral_jumps,
                p.timeouts
            ));
        }
        ds_parts.push(format!("\"progress\":[{}]", items.join(",")));
    }

    if def_kind != DefinitionKind::Standard && !payload.marathon_progress.is_empty() {
        let mut items = Vec::with_capacity(payload.marathon_progress.len());
        let mut coverage = Vec::with_capacity(payload.marathon_progress.len());
        for p in &payload.marathon_progress {
            coverage.push(format!(
                "{{\"time\":{},\"unique_cells_swept\":{}}}",
                json_escape(&p.time),
                p.unique_cells_swept
            ));
            items.push(format!(
                "{{\"time\":{},\"elapsed_s\":{},\"best_size\":{},\"best_depth\":{},\"delta_size\":{},\"unique_basins_fed\":{},\"basins_consumed\":{},\"ccd1_msteps_per_sec\":{},\"ccd0_unsat_per_min\":{},\"windows_attempted\":{},\"unsat_count\":{},\"sat_improved\":{},\"neutral_jumps\":{},\"timeouts\":{},\"queue_depth\":{},\"map_elites_cells\":{},\"map_elites_capacity\":{}}}",
                json_escape(&p.time),
                fmt_f64_json_prec(p.elapsed_s, 1),
                fmt_opt_i64(p.best_size),
                fmt_opt_i64(p.best_depth),
                fmt_opt_i64(p.delta_size),
                p.unique_basins_fed,
                p.basins_consumed,
                fmt_f64_json_prec(p.ccd1_msteps_per_sec, 3),
                fmt_f64_json_prec(p.ccd0_unsat_per_min, 2),
                p.windows_attempted,
                p.unsat_count,
                p.sat_improved,
                p.neutral_jumps,
                p.timeouts,
                p.queue_depth,
                p.map_elites_cells,
                p.map_elites_capacity
            ));
        }
        ds_parts.push(format!("\"cell_coverage\":[{}]", coverage.join(",")));
        ds_parts.push(format!("\"progress\":[{}]", items.join(",")));
    }

    if def_kind == DefinitionKind::Standard && !payload.sat_windows.is_empty() {
        let mut items = Vec::with_capacity(payload.sat_windows.len());
        for w in &payload.sat_windows {
            items.push(format!(
                "{{\"time\":{},\"target\":{},\"window_k\":{},\"solve_ms\":{},\"clauses\":{},\"cegar_rounds\":{},\"status\":{}}}",
                json_escape(&w.time),
                json_escape(&w.target),
                w.window_k,
                fmt_f64_json(if w.solve_ms.is_finite() { w.solve_ms.max(0.1) } else { 0.1 }),
                w.clauses,
                w.cegar_rounds,
                json_escape(&w.status)
            ));
        }
        ds_parts.push(format!("\"sat_windows\":[{}]", items.join(",")));
    }

    if def_kind != DefinitionKind::Standard && !payload.marathon_windows.is_empty() {
        let mut items = Vec::with_capacity(payload.marathon_windows.len());
        for w in &payload.marathon_windows {
            items.push(format!(
                "{{\"time\":{},\"target\":{},\"window_k\":{},\"solve_ms\":{},\"clauses\":{},\"cegar_rounds\":{},\"status\":{},\"self_dual\":{}}}",
                json_escape(&w.time),
                json_escape(&w.target),
                w.window_k,
                fmt_f64_json(if w.solve_ms.is_finite() { w.solve_ms.max(0.1) } else { 0.1 }),
                w.clauses,
                w.cegar_rounds,
                json_escape(&w.status),
                json_escape(&w.self_dual)
            ));
        }
        ds_parts.push(format!("\"sat_windows\":[{}]", items.join(",")));
    }

    if def_kind == DefinitionKind::Standard && !payload.evolver.is_empty() {
        let mut items = Vec::with_capacity(payload.evolver.len());
        for e in &payload.evolver {
            items.push(format!(
                "{{\"time\":{},\"moves_per_s\":{},\"total_moves\":{},\"neutral_jumps\":{},\"pool_size\":{}}}",
                json_escape(&e.time),
                fmt_f64_json(e.moves_per_s),
                e.total_moves,
                e.neutral_jumps,
                e.pool_size
            ));
        }
        ds_parts.push(format!("\"evolver\":[{}]", items.join(",")));
    }

    if def_kind != DefinitionKind::Standard && !payload.marathon_evolver.is_empty() {
        let mut items = Vec::with_capacity(payload.marathon_evolver.len());
        for e in &payload.marathon_evolver {
            items.push(format!(
                "{{\"time\":{},\"msteps_per_s\":{},\"basin_rate_per_min\":{},\"total_moves\":{},\"unique_basins_fed\":{},\"pool_size\":{},\"mode\":{}}}",
                json_escape(&e.time),
                fmt_f64_json_prec(e.msteps_per_s, 3),
                fmt_f64_json_prec(e.basin_rate_per_min, 2),
                e.total_moves,
                e.unique_basins_fed,
                e.pool_size,
                json_escape(&e.mode)
            ));
        }
        ds_parts.push(format!("\"evolver\":[{}]", items.join(",")));
    }

    if let Some(ref rows) = payload.config {
        let mut items = Vec::with_capacity(rows.len());
        for c in rows {
            items.push(format!(
                "{{\"key\":{},\"value\":{}}}",
                json_escape(&c.key),
                json_escape(&c.value)
            ));
        }
        ds_parts.push(format!("\"config\":[{}]", items.join(",")));
    }

    if !payload.events.is_empty() {
        let mut items = Vec::with_capacity(payload.events.len());
        for ev in &payload.events {
            items.push(format!(
                "{{\"time\":{},\"event\":{},\"detail\":{}}}",
                json_escape(&ev.time),
                json_escape(&ev.event),
                json_escape(&ev.detail)
            ));
        }
        ds_parts.push(format!("\"events\":[{}]", items.join(",")));
    }

    let status_field = match payload.status {
        Some(s) => format!("\"status\":{},", json_escape(s.as_str())),
        None => String::new(),
    };

    format!(
        "{{\"protocol_version\":1,\"experiment_id\":{},\"measurement_id\":{},\"definition_version\":{},\"observed_at\":{},{} \"datasets\":{{{}}}}}\n",
        json_escape(experiment_id),
        json_escape(measurement_id),
        def_kind.version(),
        json_escape(observed_at),
        status_field,
        ds_parts.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn early_abort_widgets_only_appear_in_the_opt_in_definition() {
        let kind = DefinitionKind::AdaptiveMarathon;
        let def = build_marathon_definition(kind, "test", "test", "test", None, None, None).unwrap();
        assert!(def.contains("\"version\": 6"));
        assert!(def.contains("\"id\":\"ml_scores\""));
        assert!(def.contains("\"id\": \"cell_coverage\""));
        let mut payload = MeasurementPayload {
            ml: Some(crate::adaptive::Snapshot::default()),
            ..Default::default()
        };
        let encode = |kind, p: &MeasurementPayload| {
            build_measurement_json("test", "sample", "2026-12-01T00:00:00Z", kind, p)
        };
        assert!(encode(kind, &payload).contains("\"score\":null"));
        payload.ml.as_mut().unwrap().last_score = Some(1.25);
        assert!(encode(kind, &payload).contains("\"score\":1.25"));
        let plain = encode(DefinitionKind::Marathon, &payload);
        assert!(plain.contains("\"definition_version\":5"));
        assert!(!plain.contains("ml_state"));
    }

    #[test]
    fn test_utc_rfc3339_epoch_and_known_date() {
        assert_eq!(format_utc_rfc3339(0, 0), "1970-01-01T00:00:00.000Z");
        // 2026-12-26T00:00:00.500Z = 1798243200s
        assert_eq!(
            format_utc_rfc3339(1_798_243_200, 500),
            "2026-12-26T00:00:00.500Z"
        );
    }

    #[test]
    fn test_uuid_v4_format_and_uniqueness() {
        let a = generate_uuid_v4();
        let b = generate_uuid_v4();
        assert_eq!(a.len(), 36);
        assert_eq!(&a[14..15], "4");
        assert_ne!(a, b);
        assert!(validate_id(&a).is_ok());
    }

    #[test]
    fn test_no_replace_rejects_collision() {
        let dir = std::env::temp_dir().join(format!("filum_noreplace_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let dest = dir.join("00000001.json");
        write_immutable_no_replace(&dest, b"{}").unwrap();
        assert!(write_immutable_no_replace(&dest, b"{}").is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_buffered_publish_and_solve_ms_floor() {
        let dir = std::env::temp_dir().join(format!("filum_buf_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let mut pub_v = VisualisPublisher::new(
            VisualisConfig {
                spool_root: Some(dir.clone()),
                experiment_id: "filum-buf-test".to_string(),
                title: "buf test".to_string(),
                description: "test".to_string(),
                session: None,
                cadence_secs: 60.0,
            },
            None,
        )
        .unwrap();
        pub_v.init("buf test", "test", None, None).unwrap();
        let now = now_utc_rfc3339();
        pub_v.record_window(SatWindowSample {
            time: now.clone(),
            target: "N14L51D10".to_string(),
            window_k: 12,
            solve_ms: 0.0,
            clauses: 1000,
            cegar_rounds: 1,
            status: "UNSAT".to_string(),
        });
        pub_v.record_evolver(EvolverSample {
            time: now.clone(),
            moves_per_s: 50000.0,
            total_moves: 100000,
            neutral_jumps: 0,
            pool_size: 4,
        });
        pub_v.record_event(EventRow {
            time: now.clone(),
            event: "TICK".to_string(),
            detail: "buffered".to_string(),
        });
        pub_v.record_progress(ProgressPoint {
            time: now,
            elapsed_s: 1.0,
            best_size: Some(51),
            best_depth: Some(10),
            delta_size: Some(0),
            windows_attempted: 1,
            unsat_count: 1,
            sat_improved: 0,
            neutral_jumps: 0,
            timeouts: 0,
        });
        assert!(pub_v.has_buffered_data());
        let p = pub_v
            .flush_buffered_terminal(MeasurementStatus::Completed)
            .unwrap()
            .expect("terminal flush should write file");
        assert!(!pub_v.has_buffered_data());
        let content = fs::read_to_string(&p).unwrap();
        assert!(content.contains("\"solve_ms\":0.100"));
        assert!(content.contains("\"status\":\"completed\""));
        assert!(content.contains("\"evolver\":["));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_marathon_buffered_publish() {
        let dir = std::env::temp_dir().join(format!("filum_mar_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let mut pub_v = VisualisPublisher::new_marathon(
            VisualisConfig {
                spool_root: Some(dir.clone()),
                experiment_id: "filum-mar-test".to_string(),
                title: "mar test".to_string(),
                description: "test".to_string(),
                session: None,
                cadence_secs: 3.0,
            },
            None,
        )
        .unwrap();
        pub_v.set_run_budget(300.0);
        pub_v.init("mar test", "test", None, None).unwrap();
        let def_txt = fs::read_to_string(dir.join("filum-mar-test/definitions/00000005.json")).unwrap();
        assert!(def_txt.contains("\"budget_s\": 300.0"));
        assert!(def_txt.contains("\"cadence_s\": 3.0"));
        let now = now_utc_rfc3339();
        pub_v.record_marathon_progress(MarathonProgressPoint {
            time: now.clone(),
            elapsed_s: 5.2,
            best_size: Some(93),
            best_depth: Some(11),
            delta_size: Some(0),
            unique_basins_fed: 7,
            basins_consumed: 2,
            ccd1_msteps_per_sec: 0.08,
            ccd0_unsat_per_min: 12.0,
            windows_attempted: 3,
            unsat_count: 1,
            sat_improved: 0,
            neutral_jumps: 0,
            timeouts: 2,
            queue_depth: 5,
            unique_cells_swept: 1,
            map_elites_cells: 12,
            map_elites_capacity: 96,
        });
        pub_v.record_marathon_window(MarathonWindowSample {
            time: now.clone(),
            target: "N20L93D11".to_string(),
            window_k: 18,
            solve_ms: 0.0,
            clauses: 90000,
            cegar_rounds: 3,
            status: "UNSAT".to_string(),
            self_dual: "self-dual".to_string(),
        });
        pub_v.record_marathon_evolver(MarathonEvolverSample {
            time: now,
            msteps_per_s: 0.085,
            basin_rate_per_min: 30.0,
            total_moves: 400_000,
            unique_basins_fed: 7,
            pool_size: 4,
            mode: "hunter".to_string(),
        });
        let p = pub_v
            .flush_buffered_terminal(MeasurementStatus::Completed)
            .unwrap()
            .expect("terminal flush should write file");
        let content = fs::read_to_string(&p).unwrap();
        assert!(content.contains("\"unique_basins_fed\":7"));
        assert!(content.contains("\"unique_cells_swept\":1"));
        assert!(content.contains("\"map_elites_cells\":12"));
        assert!(content.contains("\"map_elites_capacity\":96"));
        assert!(content.contains("\"self_dual\":\"self-dual\""));
        assert!(content.contains("\"msteps_per_s\":0.085"));
        assert!(content.contains("\"solve_ms\":0.100"));
        let _ = fs::remove_dir_all(&dir);
    }
}
