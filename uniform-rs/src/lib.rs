use pyo3::prelude::*;

fn verify_json(path: &str) -> Result<String, String> {
    if path.trim().is_empty() {
        return Err("certificate path must not be empty".to_string());
    }
    serde_json::to_string(&uniform_scan::cert::verify_certificate_file(path.as_ref()))
        .map_err(|err| format!("failed to serialize verification report: {err}"))
}

fn exact_json(request: &str) -> Result<String, String> {
    uniform_scan::solvers::request(request)
}

#[pyfunction]
fn verify(path: &str) -> PyResult<String> {
    verify_json(path).map_err(pyo3::exceptions::PyValueError::new_err)
}

#[pyfunction]
fn exact(request: &str) -> PyResult<String> {
    exact_json(request).map_err(pyo3::exceptions::PyValueError::new_err)
}

#[pymodule]
fn uniform_rs(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_function(wrap_pyfunction!(exact, module)?)?;
    module.add_function(wrap_pyfunction!(verify, module)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn exact_lp_returns_expected_rational_solution() {
        let req =
            r#"{"op":"lp","a":[["1","1"],["2","1"],["-1","0"]],"b":["3","4","-1"],"c":["3","2"]}"#;
        let out = exact_json(req).expect("LP request should succeed");
        let parsed: serde_json::Value = serde_json::from_str(&out).expect("valid JSON");
        assert_eq!(parsed["x"], serde_json::json!(["1", "2"]));
        assert_eq!(parsed["value"], serde_json::json!("7"));
    }

    #[test]
    fn exact_rejects_invalid_payload_without_panicking() {
        assert!(exact_json("not-json").is_err());
        assert!(exact_json(r#"{"op":"unknown_op"}"#).is_err());
    }

    #[test]
    fn verify_rejects_empty_path_and_handles_missing_file() {
        assert!(verify_json("   ").is_err());
        let missing = verify_json("nonexistent_certificate_12345.cert.json")
            .expect("missing file returns structured FAIL report");
        let parsed: serde_json::Value = serde_json::from_str(&missing).expect("valid JSON");
        assert_eq!(parsed["ok"], serde_json::json!(false));
    }

    #[test]
    fn verify_accepts_repo_certificate() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("workspace parent");
        let cert = root
            .join("certificates")
            .join("solan_vieille_4p_quitting.cert.json");
        let out = verify_json(cert.to_str().expect("utf8 path")).expect("verify succeeds");
        let parsed: serde_json::Value = serde_json::from_str(&out).expect("valid JSON");
        assert_eq!(parsed["ok"], serde_json::json!(true));
    }
}
