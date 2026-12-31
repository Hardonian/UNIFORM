from __future__ import annotations

import importlib.util
import shutil
import subprocess
from importlib.util import find_spec
from pathlib import Path

import pytest

import uniform_lab.solver as solver_module
from uniform_lab.solver import build_solver_artifact, persist_solver_artifact

REPO_ROOT = Path(__file__).resolve().parent.parent
HARNESS_PATH = REPO_ROOT / "scripts" / "check_smt_proofs.py"
SPEC = importlib.util.spec_from_file_location("uniform_check_smt_proofs", HARNESS_PATH)
assert SPEC is not None and SPEC.loader is not None
proof_harness = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(proof_harness)


def test_native_cvc5_proof_discovery_prefers_paired_query(tmp_path: Path) -> None:
    proof = tmp_path / "cvc5.native-proof.txt"
    query = tmp_path / "cvc5.native-proof.smt2"
    proof.write_text(
        "(\n(assume a0 p)\n(step t0 (cl) :rule resolution :premises (a0))\n)\n",
        encoding="utf-8",
    )
    query.write_text("(assert p)\n(check-sat)\n", encoding="utf-8")

    assert proof_harness._discover_alethe_pairs(tmp_path) == [(proof, query)]


def test_cvc5_proof_command_requests_standalone_alethe(monkeypatch, tmp_path: Path) -> None:
    query = tmp_path / "query.smt2"
    query.write_text("(assert false)\n(check-sat)\n(get-model)\n", encoding="utf-8")
    captured = {}

    def fake_run(command, **kwargs):
        captured["command"] = command
        captured["kwargs"] = kwargs
        return subprocess.CompletedProcess(
            command,
            0,
            stdout=(
                "unsat\n(\n(assume a0 false)\n(step t0 (cl) :rule resolution :premises (a0))\n)\n"
            ),
            stderr="",
        )

    monkeypatch.setattr(solver_module.confinement, "run", fake_run)
    proof = solver_module._run_command_line_proof("/usr/bin/cvc5", "cvc5", query, 5.0)

    command = captured["command"]
    assert "--dump-proofs" in command
    assert "--proof-format-mode=alethe" in command
    assert "--produce-proofs" not in command
    assert "(get-model)" not in captured["kwargs"]["input"]
    assert "(check-sat)" in captured["kwargs"]["input"]
    assert proof is not None
    assert "declare-const" not in proof


def _persist_cvc5_unsat_artifact(tmp_path: Path):
    output = tmp_path / "artifacts"
    output.mkdir()
    query = output / "query.smt2"
    query.write_text(
        "(set-logic QF_UF)\n"
        "(declare-const p Bool)\n"
        "(assert p)\n"
        "(assert (not p))\n"
        "(check-sat)\n"
        "(get-model)\n",
        encoding="utf-8",
    )
    artifact = build_solver_artifact(query, "cvc5", produce_proof=True)
    persist_solver_artifact(artifact, output)
    return output, query, artifact


def test_cvc5_alethe_proof_is_persisted_with_exact_query(tmp_path: Path) -> None:
    if shutil.which("cvc5") is None:
        pytest.skip("cvc5 command-line solver is not installed")

    output, query, artifact = _persist_cvc5_unsat_artifact(tmp_path)

    assert artifact.run.status == "unsat"
    assert artifact.run.proof is not None
    assert "(assume " in artifact.run.proof
    assert "(step " in artifact.run.proof
    assert "declare-const" not in artifact.run.proof
    proof = output / "cvc5.native-proof.txt"
    paired_query = output / "cvc5.native-proof.smt2"
    assert paired_query.read_bytes() == query.read_bytes()
    assert proof_harness._discover_alethe_pairs(output) == [(proof, paired_query)]


@pytest.mark.proofcheck
def test_carcara_accepts_persisted_cvc5_proof(tmp_path: Path, capsys) -> None:
    if shutil.which("cvc5") is None or shutil.which("carcara") is None:
        pytest.skip("cvc5 and carcara are required for the semantic Alethe gate")

    output, _, _ = _persist_cvc5_unsat_artifact(tmp_path)

    assert proof_harness.main(["--search-dir", str(output)]) == 0
    captured = capsys.readouterr()
    assert "PASS [carcara]" in captured.out
    assert "PASS: all 1 semantic UNSAT proof check(s) verified." in captured.out
    assert captured.err == ""


@pytest.mark.proofcheck
def test_python_binding_cvc5_proof_is_real_alethe(tmp_path: Path, monkeypatch, capsys) -> None:
    if find_spec("cvc5") is None or shutil.which("carcara") is None:
        pytest.skip("cvc5 Python bindings and carcara are required for this Alethe gate")

    with monkeypatch.context() as context:
        context.setattr(solver_module.shutil, "which", lambda _name: None)
        output, _, artifact = _persist_cvc5_unsat_artifact(tmp_path)

    assert artifact.run.backend == "python-binding-subprocess"
    assert artifact.run.proof is not None
    assert "Proof object at 0x" not in artifact.run.proof
    assert "(assume " in artifact.run.proof
    assert "(step " in artifact.run.proof
    assert proof_harness.main(["--search-dir", str(output)]) == 0
    captured = capsys.readouterr()
    assert "PASS [carcara]" in captured.out
    assert "PASS: all 1 semantic UNSAT proof check(s) verified." in captured.out
    assert captured.err == ""


@pytest.mark.proofcheck
def test_drat_trim_accepts_cadical_proof(tmp_path: Path, capsys) -> None:
    if shutil.which("cadical") is None or shutil.which("drat-trim") is None:
        pytest.skip("cadical and drat-trim are required for the semantic DRAT gate")

    cnf = tmp_path / "trivial.cnf"
    proof = tmp_path / "trivial.drat"
    cnf.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")
    from uniform_lab import confinement

    completed = confinement.run(
        [shutil.which("cadical") or "cadical", "--no-binary", str(cnf), str(proof)],
        timeout=120,
        check=False,
        capture_output=True,
        text=True,
    )
    assert completed.returncode == 20, completed.stdout + completed.stderr

    assert proof_harness.main(["--search-dir", str(tmp_path)]) == 0
    captured = capsys.readouterr()
    assert "PASS [drat-trim]" in captured.out
    assert "PASS: all 1 semantic UNSAT proof check(s) verified." in captured.out
    assert captured.err == ""


def test_alethe_discovery_ignores_proofs_without_a_paired_query(tmp_path: Path) -> None:
    (tmp_path / "orphan.alethe").write_text("(\n)\n", encoding="utf-8")

    assert proof_harness._discover_alethe_pairs(tmp_path) == []


@pytest.mark.proofcheck
def test_carcara_rejects_a_tampered_cvc5_proof(tmp_path: Path, capsys) -> None:
    if shutil.which("cvc5") is None or shutil.which("carcara") is None:
        pytest.skip("cvc5 and carcara are required for the semantic Alethe gate")

    output, _, _ = _persist_cvc5_unsat_artifact(tmp_path)
    # A syntactically plausible proof that never derives the empty clause.
    (output / "cvc5.native-proof.txt").write_text("(\n)\n", encoding="utf-8")

    assert proof_harness.main(["--search-dir", str(output)]) == 1
    captured = capsys.readouterr()
    assert "FAIL [carcara]" in captured.err
    assert "FAIL: 1/1 semantic UNSAT proof check(s) failed." in captured.err
    assert "PASS" not in captured.out


def test_drat_verdict_parser_handles_trivial_unsat_exit_code() -> None:
    # Upstream drat-trim prints "s VERIFIED" yet exits 1 on trivially-UNSAT inputs.
    assert proof_harness._drat_accepts(1, "c trivial UNSAT\ns VERIFIED\n") is True
    assert proof_harness._drat_accepts(0, "s VERIFIED\n") is True
    assert proof_harness._drat_accepts(1, "s NOT VERIFIED\n") is False
    assert proof_harness._drat_accepts(0, "no verdict printed") is False
    assert proof_harness._drat_accepts(0, "s NOT VERIFIED\ns VERIFIED\n") is False


def test_carcara_verdict_parser_requires_explicit_valid_line() -> None:
    assert proof_harness._carcara_accepts(0, "valid\n") is True
    assert proof_harness._carcara_accepts(0, "invalid\n") is False
    assert proof_harness._carcara_accepts(0, "") is False
    assert proof_harness._carcara_accepts(1, "valid\n") is False


@pytest.mark.proofcheck
def test_drat_trim_accepts_trivial_unsat_despite_exit_status(tmp_path: Path, capsys) -> None:
    if shutil.which("drat-trim") is None:
        pytest.skip("drat-trim is required for the semantic DRAT gate")

    cnf = tmp_path / "trivial.cnf"
    cnf.write_text("p cnf 1 1\n0\n", encoding="utf-8")
    (tmp_path / "trivial.drat").write_text("", encoding="utf-8")

    assert proof_harness.main(["--search-dir", str(tmp_path)]) == 0
    captured = capsys.readouterr()
    assert "PASS [drat-trim]" in captured.out
    assert "PASS: all 1 semantic UNSAT proof check(s) verified." in captured.out
    assert captured.err == ""


@pytest.mark.proofcheck
def test_drat_trim_rejects_an_invalid_proof(tmp_path: Path, capsys) -> None:
    if shutil.which("drat-trim") is None:
        pytest.skip("drat-trim is required for the semantic DRAT gate")

    cnf = tmp_path / "satisfiable.cnf"
    cnf.write_text("p cnf 1 1\n1 0\n", encoding="utf-8")
    (tmp_path / "satisfiable.drat").write_text("", encoding="utf-8")

    assert proof_harness.main(["--search-dir", str(tmp_path)]) == 1
    captured = capsys.readouterr()
    assert "FAIL [drat-trim]" in captured.err
    assert "FAIL: 1/1 semantic UNSAT proof check(s) failed." in captured.err
    assert "PASS" not in captured.out


def test_harness_reports_skip_when_no_checker_is_installed(
    monkeypatch, tmp_path: Path, capsys
) -> None:
    monkeypatch.setattr(proof_harness.shutil, "which", lambda _name: None)

    assert proof_harness.main(["--search-dir", str(tmp_path)]) == 0
    captured = capsys.readouterr()
    assert "SKIPPED" in captured.out
    assert "NOT performed" in captured.out
    assert "PASS" not in captured.out
