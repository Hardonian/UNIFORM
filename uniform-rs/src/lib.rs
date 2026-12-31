use pyo3::prelude::*;

#[pyfunction]
fn verify(path: &str) -> String {
    serde_json::to_string(&uniform_scan::cert::verify_certificate_file(path.as_ref())).unwrap()
}

#[pyfunction]
fn exact(request: &str) -> PyResult<String> {
    uniform_scan::solvers::request(request).map_err(pyo3::exceptions::PyValueError::new_err)
}

#[pymodule]
fn uniform_rs(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_function(wrap_pyfunction!(exact, module)?)?;
    module.add_function(wrap_pyfunction!(verify, module)?)
}
