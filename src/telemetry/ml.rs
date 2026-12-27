//! Optional Visualis dashboard for the frozen round-two controller.
use super::{fmt_f64_json_prec, json_escape};
use crate::adaptive::{CAP_MS, NAMES, Snapshot, THRESHOLD, calibration};

pub(super) const DATASETS: &str = r#"
    {"id":"ml_state","mode":"snapshot","dimensions":[
      {"id":"metric","type":"string","label":"SAT controller","domain":"categorical"},
      {"id":"value","type":"string","label":"Current value","domain":"categorical"}]},
    {"id":"ml_live","mode":"append","dimensions":[
      {"id":"time","type":"time","label":"UTC","domain":"temporal"},
      {"id":"scored","type":"integer","label":"Scored windows","domain":"discrete","min":0,"max":null,"quantization":1},
      {"id":"above","type":"integer","label":"Above or at threshold","domain":"discrete","min":0,"max":null,"quantization":1},
      {"id":"cuts","type":"integer","label":"Over threshold and cap","domain":"discrete","min":0,"max":null,"quantization":1},
      {"id":"retries","type":"integer","label":"Retries","domain":"discrete","min":0,"max":null,"quantization":1},
      {"id":"score","type":"number","label":"Latest score","domain":"continuous","min":null,"max":null,"precision":5,"nullable":true},
      {"id":"threshold","type":"number","label":"Threshold","domain":"continuous","min":null,"max":null,"precision":5}]},
    {"id":"ml_features","mode":"snapshot","dimensions":[
      {"id":"feature","label":"Feature","type":"string","domain":"categorical"},
      {"id":"weight","label":"Standardized coefficient","type":"number","domain":"continuous","min":null,"max":null,"precision":6}]},
"#;

pub(super) const WIDGETS: &str = r#"
    {"id":"ml_scored","title":"Round-two decisions","kind":"kpi","datasets":["ml_live"],"field":"scored","reduce":"last"},
    {"id":"ml_above","title":"Score at or above threshold","kind":"kpi","datasets":["ml_live"],"field":"above","reduce":"last"},
    {"id":"ml_cuts","title":"Above threshold and cap","kind":"kpi","datasets":["ml_live"],"field":"cuts","reduce":"last"},
    {"id":"ml_retries","title":"Completed retries","kind":"kpi","datasets":["ml_live"],"field":"retries","reduce":"last"},
    {"id":"ml_status","title":"Model, false aborts and retry outcomes","kind":"table","datasets":["ml_state"]},
    {"id":"ml_weights","title":"Signed Ridge coefficients per standard deviation","kind":"chart","datasets":["ml_features"],"option":{
      "xAxis":{"type":"value","name":"Weight"},"yAxis":{"type":"category","inverse":true},
      "series":[{"datasetIndex":0,"type":"bar","name":"Coefficient","encode":{"x":"weight","y":"feature","tooltip":["feature","weight"]}}]}},
    {"id":"ml_scores","title":"Latest completed decision per sample","kind":"chart","datasets":["ml_live"],"option":{
      "legend":{},"xAxis":{"type":"time","name":"UTC"},"yAxis":{"type":"value","name":"Score","scale":true},
      "series":[{"name":"Ridge","datasetIndex":0,"type":"line","showSymbol":false,"encode":{"x":"time","y":"score","tooltip":["score"]}},
      {"name":"Threshold","datasetIndex":0,"type":"line","showSymbol":false,"encode":{"x":"time","y":"threshold","tooltip":["threshold"]}}]}},
    {"id":"ml_activity","title":"Cumulative decisions","kind":"chart","datasets":["ml_live"],"option":{
      "legend":{},"xAxis":{"type":"time","name":"UTC"},"yAxis":{"type":"value","name":"Windows","scale":false},
      "series":[{"name":"Scored","datasetIndex":0,"type":"line","showSymbol":false,"encode":{"x":"time","y":"scored","tooltip":["scored"]}},
      {"name":"Over both limits","datasetIndex":0,"type":"line","showSymbol":false,"encode":{"x":"time","y":"cuts","tooltip":["cuts"]}},
      {"name":"Retried","datasetIndex":0,"type":"line","showSymbol":false,"encode":{"x":"time","y":"retries","tooltip":["retries"]}}]}},
"#;

pub(super) const SECTION: &str = r#"
    {"title":"ML · Round-two early abort","panels":[
      {"title":"Activity since launch","columns":4,"widgets":["ml_scored","ml_above","ml_cuts","ml_retries"]},
      {"title":"Decisions and budget","columns":2,"widgets":["ml_scores","ml_activity"]},
      {"title":"Frozen model and outcomes","columns":2,"widgets":["ml_status","ml_weights"]}]},
"#;

pub(super) fn datasets(s: &Snapshot, utc: &str) -> String {
    let (rows, weights) = calibration();
    let mut ranked = NAMES.into_iter().zip(weights).collect::<Vec<_>>();
    ranked.sort_by(|a, b| b.1.abs().total_cmp(&a.1.abs()));
    let features = ranked
        .into_iter()
        .map(|(name, w)| {
            format!(
                r#"{{"feature":{},"weight":{}}}"#,
                json_escape(name),
                fmt_f64_json_prec(w, 8)
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    let state = [
        ("Mode", format!("{:?}", s.mode)),
        (
            "Model",
            format!("Ridge · frozen S1 · {rows} rows · lambda 10"),
        ),
        (
            "Decision rule",
            format!("Score >= {THRESHOLD:.1} and {CAP_MS} ms cap"),
        ),
        (
            "Observe 0.9 cuts / SAT / UNSAT at risk",
            if s.mode == crate::adaptive::Mode::Observe {
                format!(
                    "{} / {} / {}",
                    s.shadow_cuts_09, s.shadow_sat_09, s.shadow_unsat_09
                )
            } else {
                "Disabled".to_string()
            },
        ),
        (
            "Uncut SAT / UNSAT at risk",
            format!("{} / {}", s.sat_at_risk, s.unsat_at_risk),
        ),
        (
            "Deferred / expired",
            format!("{} / {}", s.deferred, s.expired),
        ),
        (
            "Pending or retrying",
            (s.deferred - s.retried - s.expired).to_string(),
        ),
        (
            "Retry SAT / UNSAT",
            format!("{} / {}", s.recovered_sat, s.recovered_unsat),
        ),
    ]
    .into_iter()
    .map(|(k, v)| {
        format!(
            r#"{{"metric":{},"value":{}}}"#,
            json_escape(k),
            json_escape(&v)
        )
    })
    .collect::<Vec<_>>()
    .join(",");
    format!(
        r#""ml_state":[{state}],"ml_features":[{features}],"ml_live":[{{"time":{},"scored":{},"above":{},"cuts":{},"retries":{},"score":{},"threshold":{THRESHOLD}}}]"#,
        json_escape(utc),
        s.scored,
        s.above,
        s.would_cut,
        s.retried,
        s.last_score
            .map_or_else(|| "null".to_owned(), |v| fmt_f64_json_prec(v, 8))
    )
}
