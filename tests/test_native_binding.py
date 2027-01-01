import json
from pathlib import Path

import pytest

from uniform_lab.exact_engine import exact
from uniform_lab.native import verify


def test_native_module_exports() -> None:
    uniform_rs = pytest.importorskip("uniform_rs")
    assert callable(uniform_rs.verify)
    assert callable(uniform_rs.exact)


def test_native_parity() -> None:
    pytest.importorskip("uniform_rs")
    certs = sorted(Path("certificates").glob("*.cert.json"))
    assert certs, "expected repository certificates"
    for path in certs:
        native_result = verify(path, native=True)
        cli_result = verify(path, native=False)
        assert native_result == cli_result
        assert native_result["ok"] is True


def test_native_exact_lp_and_nash_smoke() -> None:
    uniform_rs = pytest.importorskip("uniform_rs")
    lp_req = {
        "op": "lp",
        "a": [["1", "1"], ["2", "1"], ["-1", "0"]],
        "b": ["3", "4", "-1"],
        "c": ["3", "2"],
    }
    raw_out = uniform_rs.exact(json.dumps(lp_req))
    assert isinstance(raw_out, str)
    parsed = json.loads(raw_out)
    assert parsed["x"] == ["1", "2"]
    assert parsed["value"] == "7"
    assert exact(lp_req, native=True) == exact(lp_req, native=False)

    nash_req = {
        "op": "nash",
        "a": [["1", "0"], ["0", "1"]],
        "b": [["0", "1"], ["1", "0"]],
    }
    assert exact(nash_req, native=True) == exact(nash_req, native=False)


def test_native_error_propagation_no_panic(tmp_path: Path) -> None:
    uniform_rs = pytest.importorskip("uniform_rs")
    with pytest.raises(ValueError):
        uniform_rs.exact("not valid json")
    with pytest.raises(ValueError):
        uniform_rs.exact(json.dumps({"op": "unknown_op"}))
    with pytest.raises(ValueError):
        uniform_rs.verify("   ")

    missing = tmp_path / "does_not_exist.cert.json"
    report = json.loads(uniform_rs.verify(str(missing)))
    assert report["ok"] is False
    assert report["status"] == "FAIL"
    assert report["errors"]
