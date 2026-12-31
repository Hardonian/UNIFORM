"""Phase 12.5 tests: zero-float AST auditor, trust-boundary auditor, and version bumper."""

from __future__ import annotations

from pathlib import Path

from scripts.bump_version import bump_version, check_version_consistency, parse_release_version
from scripts.check_no_float_in_exact import audit_file, audit_paths
from scripts.check_trust_boundaries import run_trust_audit

ROOT = Path(__file__).resolve().parents[1]


def test_zero_float_ast_auditor_passes_repo_and_catches_violations(tmp_path: Path) -> None:
    repo_report = audit_paths(root=ROOT)
    assert repo_report["files_checked"] >= 15
    assert repo_report["ok"] is True, f"Unexpected float findings: {repo_report['findings']}"

    bad_file = tmp_path / "bad_exact.py"
    bad_file.write_text(
        "\n".join(
            [
                "import numpy as np",
                "from math import sqrt",
                "def f(x):",
                "    y = 0.5",
                "    return float(x) + sqrt(y)",
            ]
        ),
        encoding="utf-8",
    )
    findings = audit_file(bad_file, root=tmp_path)
    kinds = {f.kind for f in findings}
    assert "forbidden_import" in kinds
    assert "forbidden_math_import" in kinds
    assert "float_literal" in kinds
    assert "float_call" in kinds

    # Legitimate isinstance(x, float) float-rejection guard + math.gcd must be allowed!
    good_file = tmp_path / "good_exact.py"
    good_file.write_text(
        "\n".join(
            [
                "from math import gcd",
                "def reject_float(x):",
                "    if isinstance(x, float):",
                "        raise TypeError('no floats')",
                "    return gcd(int(x), 6)",
            ]
        ),
        encoding="utf-8",
    )
    assert audit_file(good_file, root=tmp_path) == []


def test_bump_version_and_consistency_on_temp_repo(tmp_path: Path) -> None:
    assert parse_release_version("2.0.0-rc4") == ("2.0.0-rc4", "2.0.0rc4")
    assert parse_release_version("v2.0.0rc4") == ("2.0.0-rc4", "2.0.0rc4")
    assert parse_release_version("2.1.0") == ("2.1.0", "2.1.0")

    (tmp_path / "src" / "uniform_lab" / "web").mkdir(parents=True)
    (tmp_path / "scripts").mkdir(parents=True)
    (tmp_path / "pyproject.toml").write_text('version = "1.0.0rc1"\n', encoding="utf-8")
    (tmp_path / "src" / "uniform_lab" / "__init__.py").write_text(
        '__version__ = "1.0.0rc1"\n', encoding="utf-8"
    )
    (tmp_path / "CITATION.cff").write_text('version: "2.0.0-rc3"\n', encoding="utf-8")
    (tmp_path / "scripts" / "build_cert_bundle.py").write_text(
        'RELEASE_VERSION = "2.0.0-rc3"\n', encoding="utf-8"
    )
    (tmp_path / "src" / "uniform_lab" / "web" / "index.html").write_text(
        '<strong id="meta-version-badge">v2.0.0-rc3</strong>\n', encoding="utf-8"
    )

    before = check_version_consistency(tmp_path)
    assert before["ok"] is False

    res = bump_version("2.0.0-rc4", root=tmp_path)
    assert res["ok"] is True
    assert len(res["updated_files"]) == 5

    after = check_version_consistency(tmp_path)
    assert after["ok"] is True
    assert after["canonical_version"] == "2.0.0-rc4"


def test_trust_boundary_audit_core_checks() -> None:
    report = run_trust_audit(root=ROOT, allow_version_drift=True)
    assert report["ok"] is True, f"Trust audit failed: {report}"
    assert report["checks"]["zero_float_exact_ast"]["ok"] is True
    assert report["checks"]["lean_forbidden_tokens"]["ok"] is True
    assert report["checks"]["sha256sums_integrity"]["ok"] is True
    assert report["checks"]["certificate_provenance"]["ok"] is True
