import json
from pathlib import Path

from scripts.bump_version import plan
from scripts.check_no_float_in_exact import python_issues, rust_issues


def test_python_audit():
    for bad in [
        "float(1)",
        "import math as m\nm.sqrt(4)",
        "from math import sin",
        "x = 1e-4",
        "x/y",
        "a/=2",
        "import builtins\nbuiltins.float(1)",
    ]:
        assert python_issues(bad)
    assert not python_issues('x / Fraction(2)\nPath("ok") / "file"\n# float(1)\n"3.2"')


def test_rust_audit():
    for bad in ["let x:f32=0;", "let a=1e2;", "let a=1.0;", "x as f64", "let x=1f32;"]:
        assert rust_issues(bad)
    assert not rust_issues('/* /* 1.2 */ f32 */ let x = r#"f64"#; // 1.234\n for i in 0..3 {}')


def test_dry_run():
    before = Path("README.md").read_bytes()
    changes = plan("v2.0.0-rc3")
    assert changes["VERSION"] == "2.0.0-rc3\n"
    assert "2.0.0rc3" in changes["pyproject.toml"]
    assert json.loads(changes[".zenodo.json"])["version"] == "2.0.0-rc3"
    assert before == Path("README.md").read_bytes()


def test_combined_float_audit(tmp_path):
    from scripts.check_no_float_in_exact import audit_paths

    for name, source in [
        ("src/uniform_lab/sample.py", "x = numerator / denominator"),
        ("tools/uniform_cert/sample.py", "import numpy"),
        ("tools/uniform_interop/sample.py", "x = 0.25"),
        ("rust-scanner/src/lib.rs", "let n = 1f32;"),
    ]:
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source, encoding="utf-8")
    result = audit_paths(root=tmp_path)
    assert not result["ok"] and result["files_checked"] == 4
    assert len({item["path"] for item in result["findings"]}) == 4
