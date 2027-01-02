"""Unit tests for scripts/check_smt_proofs.py (--strict and --json CLI behavior)."""

from __future__ import annotations

import importlib.util
import json
import subprocess
from pathlib import Path
from types import ModuleType

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = REPO_ROOT / "scripts" / "check_smt_proofs.py"


def _load_script_module() -> ModuleType:
    spec = importlib.util.spec_from_file_location("check_smt_proofs_script", SCRIPT_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_default_skip_when_no_checkers_installed(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    mod = _load_script_module()
    monkeypatch.setattr(mod.shutil, "which", lambda _name: None)

    rc = mod.main(["--search-dir", str(tmp_path)])
    captured = capsys.readouterr()

    assert rc == 0
    assert "SKIPPED" in captured.out


def test_json_output_when_no_checkers_installed(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    mod = _load_script_module()
    monkeypatch.setattr(mod.shutil, "which", lambda _name: None)

    rc = mod.main(["--search-dir", str(tmp_path), "--json"])
    captured = capsys.readouterr()

    assert rc == 0
    payload = json.loads(captured.out)
    assert payload["verdict"] == "SKIPPED_NOT_INSTALLED"
    assert payload["strict"] is False
    assert payload["checked"] == 0
    assert payload["failures"] == 0
    assert payload["proofs"] == []
    assert payload["checkers"]["carcara"]["installed"] is False
    assert payload["checkers"]["carcara"]["version"] is None
    assert payload["checkers"]["drat-trim"]["installed"] is False
    assert payload["checkers"]["drat-trim"]["version"] is None
    assert set(payload["missing_checkers"]) == {"carcara", "drat-trim"}


def test_strict_exits_nonzero_when_no_checkers_installed(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    mod = _load_script_module()
    monkeypatch.setattr(mod.shutil, "which", lambda _name: None)

    rc = mod.main(["--search-dir", str(tmp_path), "--strict", "--json"])
    captured = capsys.readouterr()

    assert rc == 1
    payload = json.loads(captured.out)
    assert payload["verdict"] == "SKIPPED_NOT_INSTALLED"
    assert payload["strict"] is True


def test_strict_exits_nonzero_when_one_checker_missing(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    mod = _load_script_module()
    monkeypatch.setattr(
        mod.shutil,
        "which",
        lambda name: "/usr/bin/carcara" if name == "carcara" else None,
    )
    monkeypatch.setattr(mod, "_probe_version", lambda path: "carcara 1.1.0" if path else None)

    rc = mod.main(["--search-dir", str(tmp_path), "--strict", "--json"])
    captured = capsys.readouterr()

    assert rc == 1
    payload = json.loads(captured.out)
    assert payload["verdict"] == "SKIPPED_NOT_INSTALLED"
    assert payload["missing_checkers"] == ["drat-trim"]
    assert payload["checkers"]["carcara"]["version"] == "carcara 1.1.0"


def test_json_verified_and_failed_proofs(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    mod = _load_script_module()
    smt2 = tmp_path / "query.smt2"
    proof = tmp_path / "query.alethe"
    smt2.write_text("(check-sat)\n", encoding="utf-8")
    proof.write_text("(assume h1 true)\n(step t1 (cl) :rule hole)\n", encoding="utf-8")

    monkeypatch.setattr(
        mod.shutil,
        "which",
        lambda name: f"/usr/bin/{name}",
    )

    def _fake_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if "--version" in cmd or "-v" in cmd:
            ver = f"{Path(cmd[0]).name} 1.2.3\n"
            return subprocess.CompletedProcess(cmd, 0, stdout=ver, stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="valid\n", stderr="")

    monkeypatch.setattr(mod.confinement, "run", _fake_run)

    rc = mod.main(["--search-dir", str(tmp_path), "--strict", "--json"])
    captured = capsys.readouterr()
    assert rc == 0
    payload = json.loads(captured.out)
    assert payload["verdict"] == "VERIFIED"
    assert payload["checked"] == 1
    assert payload["failures"] == 0
    assert payload["checkers"]["carcara"]["version"] == "carcara 1.2.3"
    assert payload["checkers"]["drat-trim"]["version"] == "drat-trim 1.2.3"
    assert len(payload["proofs"]) == 1
    assert payload["proofs"][0]["checker"] == "carcara"
    assert payload["proofs"][0]["verdict"] == "VERIFIED"
    assert payload["proofs"][0]["proof_path"].endswith("query.alethe")

    # Now simulate a checker failure
    def _fake_run_fail(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if "--version" in cmd or "-v" in cmd:
            ver = f"{Path(cmd[0]).name} 1.2.3\n"
            return subprocess.CompletedProcess(cmd, 0, stdout=ver, stderr="")
        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="invalid proof step")

    monkeypatch.setattr(mod.confinement, "run", _fake_run_fail)

    rc_fail = mod.main(["--search-dir", str(tmp_path), "--json"])
    captured_fail = capsys.readouterr()
    assert rc_fail == 1
    payload_fail = json.loads(captured_fail.out)
    assert payload_fail["verdict"] == "FAILED"
    assert payload_fail["failures"] == 1
    assert payload_fail["proofs"][0]["verdict"] == "FAILED"


def test_checker_env_override_and_invalid_env_error(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    mod = _load_script_module()
    fake_carcara = tmp_path / "carcara-bin"
    fake_carcara.write_text("#!/bin/sh\n", encoding="utf-8")
    monkeypatch.setenv("CARCARA_BIN", str(fake_carcara))
    monkeypatch.delenv("DRAT_TRIM_BIN", raising=False)
    monkeypatch.setattr(mod.shutil, "which", lambda _name: None)
    monkeypatch.setattr(mod, "_probe_version", lambda path: "carcara 1.2.0" if path else None)

    rc = mod.main(["--search-dir", str(tmp_path), "--json"])
    payload = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert payload["checkers"]["carcara"]["installed"] is True
    assert payload["checkers"]["carcara"]["source"] == "env:CARCARA_BIN"
    assert payload["checkers"]["carcara"]["path"] == str(fake_carcara.resolve())

    monkeypatch.setenv("CARCARA_BIN", str(tmp_path / "does-not-exist"))
    rc_bad = mod.main(["--search-dir", str(tmp_path), "--json"])
    bad_payload = json.loads(capsys.readouterr().out)
    assert rc_bad == 1
    assert bad_payload["verdict"] == "CONFIG_ERROR"
    assert "CARCARA_BIN" in bad_payload["message"]
