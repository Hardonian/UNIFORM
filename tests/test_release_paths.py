import subprocess
from pathlib import Path

import pytest

from uniform_lab import pipeline, repro, windows_box


@pytest.mark.parametrize("missing", [False, True])
def test_required_gates(monkeypatch, tmp_path, missing):
    monkeypatch.setattr(repro, "find_repo_root", lambda start: tmp_path)
    monkeypatch.setattr(repro.shutil, "which", lambda name: None if missing else name)
    monkeypatch.setattr(Path, "home", lambda: tmp_path)
    for f in [
        "rust-scanner/Cargo.toml",
        "lean/lean-toolchain",
        "scripts/check_statement_lock.py",
        "scripts/check_lean_axioms.py",
    ]:
        path = tmp_path / f
        path.parent.mkdir(exist_ok=True)
        path.touch()
    calls = []

    def record(cmd, **kw):
        calls.append(cmd)
        return subprocess.CompletedProcess(cmd, 0, "ok", "")

    monkeypatch.setattr(subprocess, "run", record)
    result = repro.run_repro()
    assert result["ok"] is not missing
    if missing:
        assert sum(s["returncode"] == 127 for s in result["steps"]) == 2
    else:
        assert ["lake", "build", "Uniform", "UniformTest"] in calls
        assert ["cargo", "clippy", "--", "-D", "warnings"] in calls
        assert any("check_lean_axioms" in " ".join(c) for c in calls)


@pytest.mark.parametrize("failure", [None, "build", "lock", "audit"])
def test_autopilot_fail_closed(tmp_path, monkeypatch, failure):
    monkeypatch.setattr(pipeline, "pipeline", lambda p: {"artifacts": str(tmp_path), "ok": True})
    commands = iter(["build", "lock", "audit"])

    def run(cmd, **kw):
        stage = next(commands)
        return subprocess.CompletedProcess(cmd, int(failure == stage), stage, "")

    monkeypatch.setattr(subprocess, "run", run)
    report = pipeline.autopilot(tmp_path / "fixture")
    assert report["status"] == "PROPOSED"
    assert report["ok"] is (failure is None)
    assert ("audit" in report) == (failure in (None, "audit"))
    assert (tmp_path / "autopilot.json").exists()


def test_stage_checker_copies_inputs(tmp_path, monkeypatch):
    source = tmp_path / "cadical.exe"
    source.write_bytes(b"placeholder")
    cnf = tmp_path / "problem.cnf"
    cnf.write_text("p cnf 0 0")
    work = tmp_path / "workspace"
    work.mkdir()
    monkeypatch.chdir(work)
    proof = tmp_path / "proof.drat"
    args, out = windows_box._stage([str(source), str(cnf), str(proof)])
    assert out == proof and all(Path(a).parent == work for a in args)
    assert Path(args[1]).read_bytes() == cnf.read_bytes()
    assert not Path(args[2]).exists()


def test_stage_binding_only_copies_selected_package(tmp_path, monkeypatch):
    base = tmp_path / "base"
    base.mkdir()
    for directory in ("DLLs", "Lib", "Lib/site-packages", "z3", "cvc5"):
        (base / directory).mkdir()
    for f in (
        "python.exe",
        "python313.dll",
        "Lib/main.py",
        "Lib/site-packages/extra.py",
        "z3/__init__.py",
        "cvc5/__init__.py",
    ):
        (base / f).touch()
    work = tmp_path / "workspace"
    work.mkdir()
    monkeypatch.chdir(work)
    monkeypatch.setattr(windows_box.sys, "executable", str(base / "python.exe"))
    monkeypatch.setattr(windows_box.sys, "base_prefix", str(base))
    monkeypatch.syspath_prepend(str(base))
    args, out = windows_box._stage(
        [str(base / "python.exe"), "-m", "uniform_lab.solver_worker", "q", "z3"]
    )
    assert out is None and Path(args[0]).is_file()
    assert (work / "z3/__init__.py").exists() and not (work / "cvc5").exists()
    assert not (work / "Lib/site-packages").exists()
