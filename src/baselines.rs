//! Baseline network loading (`baselines/known_best.json` and single-network files)
//! plus verified small built-in sorting networks for tests and calibration.

use crate::network::{JsonValue, Network, parse_json};
use std::fs;
use std::path::Path;

/// A baseline sorting network entry loaded from `baselines/`.
#[derive(Clone, Debug)]
pub struct BaselineEntry {
    pub id: String,
    pub n: usize,
    pub claimed_size: usize,
    pub claimed_depth: usize,
    pub role: String,
    pub source: String,
    pub url: Option<String>,
    pub network: Network,
}

/// Loads all entries from a `known_best.json`-style catalog (or a bare JSON array).
pub fn load_known_best_json(path: &Path) -> Result<Vec<BaselineEntry>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let val = parse_json(&raw)
        .map_err(|e| format!("failed to parse JSON {}: {e}", path.display()))?;

    let list = if let Some(obj) = val.as_object() {
        obj.get("networks")
            .and_then(JsonValue::as_array)
            .ok_or_else(|| format!("{}: expected 'networks' array", path.display()))?
    } else if let Some(arr) = val.as_array() {
        arr
    } else {
        return Err(format!("{}: expected object or array root", path.display()));
    };

    let mut entries = Vec::with_capacity(list.len());
    for (idx, item) in list.iter().enumerate() {
        let obj = item
            .as_object()
            .ok_or_else(|| format!("{}: entry #{idx} is not an object", path.display()))?;
        let network = Network::from_json_value(item)
            .map_err(|e| format!("{}: entry #{idx}: {e}", path.display()))?;
        let id = obj
            .get("id")
            .or_else(|| obj.get("name"))
            .and_then(JsonValue::as_str)
            .map(str::to_string)
            .unwrap_or_else(|| format!("N{}L{}D{}", network.n, network.size(), network.depth()));
        let claimed_size = obj
            .get("size")
            .and_then(JsonValue::as_usize)
            .unwrap_or_else(|| network.size());
        let claimed_depth = obj
            .get("depth")
            .and_then(JsonValue::as_usize)
            .unwrap_or_else(|| network.depth());
        let role = obj
            .get("role")
            .and_then(JsonValue::as_str)
            .unwrap_or("unknown")
            .to_string();
        let source = obj
            .get("source")
            .and_then(JsonValue::as_str)
            .unwrap_or("unknown")
            .to_string();
        let url = obj
            .get("url")
            .and_then(JsonValue::as_str)
            .map(str::to_string);

        let mut net = network;
        if net.name.is_none() {
            net.name = Some(id.clone());
        }
        if net.source.is_none() {
            net.source = Some(source.clone());
        }

        entries.push(BaselineEntry {
            id,
            n: net.n,
            claimed_size,
            claimed_depth,
            role,
            source,
            url,
            network: net,
        });
    }
    Ok(entries)
}

/// Loads a single network from a JSON or plain-text file (auto-detected).
pub fn load_network_file(path: &Path) -> Result<Network, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let trimmed = raw.trim_start();
    if trimmed.starts_with('{') {
        Network::from_json(&raw).map_err(|e| format!("{}: {e}", path.display()))
    } else {
        Network::from_text(&raw).map_err(|e| format!("{}: {e}", path.display()))
    }
}

/// Loads baselines from a directory (prefers `known_best.json` if present).
pub fn load_baselines_dir(dir: &Path) -> Result<Vec<BaselineEntry>, String> {
    let catalog = dir.join("known_best.json");
    if catalog.exists() {
        return load_known_best_json(&catalog);
    }

    let rd = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory {}: {e}", dir.display()))?;
    let mut paths = Vec::new();
    for entry in rd {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let p = entry.path();
        if matches!(
            p.extension().and_then(|s| s.to_str()),
            Some("json") | Some("txt")
        ) {
            paths.push(p);
        }
    }
    paths.sort();

    let mut out = Vec::new();
    for p in paths {
        let net = load_network_file(&p)?;
        let id = net
            .name
            .clone()
            .unwrap_or_else(|| p.file_stem().and_then(|s| s.to_str()).unwrap_or("net").to_string());
        let source = net.source.clone().unwrap_or_else(|| p.display().to_string());
        out.push(BaselineEntry {
            id,
            n: net.n,
            claimed_size: net.size(),
            claimed_depth: net.depth(),
            role: "file".to_string(),
            source,
            url: None,
            network: net,
        });
    }
    Ok(out)
}

/// Finds a baseline entry by exact `id` match (case-insensitive) or prefix match.
pub fn find_baseline<'a>(entries: &'a [BaselineEntry], query: &str) -> Option<&'a BaselineEntry> {
    let q = query.to_ascii_lowercase();
    entries
        .iter()
        .find(|e| e.id.to_ascii_lowercase() == q)
        .or_else(|| entries.iter().find(|e| e.id.to_ascii_lowercase().starts_with(&q)))
}

/// Returns a built-in known-optimal small sorting network for `n` in `{2,3,4,5,6,8,9,10}`.
pub fn builtin_network(n: usize) -> Option<Network> {
    let (pairs, name, source): (&[(usize, usize)], &str, &str) = match n {
        2 => (&[(0, 1)], "N2L1D1", "optimal"),
        3 => (&[(0, 2), (0, 1), (1, 2)], "N3L3D3", "optimal"),
        4 => (
            &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)],
            "N4L5D3",
            "optimal",
        ),
        5 => (
            &[
                (0, 3), (1, 4),
                (0, 2), (1, 3),
                (0, 1), (2, 4),
                (1, 2), (3, 4),
                (2, 3),
            ],
            "N5L9D5",
            "optimal (Knuth)",
        ),
        6 => (
            &[
                (0, 5), (1, 3), (2, 4),
                (1, 2), (3, 4),
                (0, 3), (2, 5),
                (0, 1), (2, 3), (4, 5),
                (1, 2), (3, 4),
            ],
            "N6L12D5",
            "optimal (Knuth)",
        ),
        8 => (
            &[
                (0, 2), (1, 3), (4, 6), (5, 7),
                (0, 4), (1, 5), (2, 6), (3, 7),
                (0, 1), (2, 3), (4, 5), (6, 7),
                (2, 4), (3, 5),
                (1, 4), (3, 6),
                (1, 2), (3, 4), (5, 6),
            ],
            "N8L19D6",
            "optimal (Knuth / Batcher)",
        ),
        9 => (
            &[
                (0, 1), (3, 4), (6, 7),
                (1, 2), (4, 5), (7, 8),
                (0, 1), (3, 4), (6, 7),
                (0, 3), (3, 6), (0, 3),
                (1, 4), (4, 7), (1, 4),
                (2, 5), (5, 8), (2, 5),
                (1, 3), (5, 7),
                (2, 6), (4, 6), (2, 4),
                (2, 3), (5, 6),
            ],
            "N9L25D8",
            "optimal size 25 (Floyd / Knuth)",
        ),
        10 => (
            &[
                (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
                (0, 3), (5, 8), (1, 4), (6, 9),
                (0, 2), (3, 6), (7, 9),
                (0, 1), (2, 4), (5, 7), (8, 9),
                (1, 2), (3, 5), (4, 6), (7, 8),
                (1, 3), (4, 7), (2, 5), (6, 8),
                (2, 3), (4, 5), (6, 7),
                (3, 4), (5, 6),
            ],
            "N10L29D9",
            "optimal size 29 (Waksman / Knuth)",
        ),
        _ => return None,
    };
    let mut net = Network::from_pairs(n, pairs);
    net.name = Some(name.to_string());
    net.source = Some(source.to_string());
    Some(net)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verifier::{verify_exhaustive_scalar, verify_exhaustive_swar};

    #[test]
    fn test_all_builtin_networks_valid_both_verifiers() {
        let expected = [
            (2, 1, 1),
            (3, 3, 3),
            (4, 5, 3),
            (5, 9, 5),
            (6, 12, 5),
            (8, 19, 6),
            (9, 25, 8),
            (10, 29, 9),
        ];
        for (n, size, _depth) in expected {
            let net = builtin_network(n).expect("builtin exists");
            assert_eq!(net.size(), size, "size mismatch for n={n}");
            let res = verify_exhaustive_swar(&net);
            assert!(
                res.valid,
                "SWAR failed on builtin n={n} (first ce={:?}, unsorted={})",
                res.first_counterexample, res.unsorted_count
            );
            assert_eq!(
                verify_exhaustive_scalar(n, &net.as_pairs()),
                Ok(()),
                "scalar failed on builtin n={n}"
            );
        }
    }

    #[test]
    fn test_known_best_schema_parser() {
        let sample = r#"{
            "schema_version": 1,
            "networks": [
                {
                    "id": "N4L5D3",
                    "n": 4,
                    "size": 5,
                    "depth": 3,
                    "role": "min_size",
                    "source": "optimal",
                    "url": "https://example.com",
                    "layers": [[[0,2],[1,3]],[[0,1],[2,3]],[[1,2]]],
                    "comparators": [[0,2],[1,3],[0,1],[2,3],[1,2]]
                }
            ]
        }"#;
        let tmp = std::env::temp_dir().join("sortnet_test_known_best.json");
        fs::write(&tmp, sample).unwrap();
        let entries = load_known_best_json(&tmp).unwrap();
        let _ = fs::remove_file(&tmp);
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].id, "N4L5D3");
        assert_eq!(entries[0].claimed_size, 5);
        assert_eq!(entries[0].claimed_depth, 3);
        assert_eq!(entries[0].network.size(), 5);
        assert_eq!(entries[0].network.depth(), 3);
        assert!(find_baseline(&entries, "n4l5d3").is_some());
    }
}
