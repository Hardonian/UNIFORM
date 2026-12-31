use pyo3::prelude::*;

#[pyfunction]
fn verify(path: &str) -> String {
    serde_json::to_string(&uniform_scan::cert::verify_certificate_file(path.as_ref())).unwrap()
}

#[pymodule]
fn uniform_rs(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_function(wrap_pyfunction!(verify, module)?)
}
