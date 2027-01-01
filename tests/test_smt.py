from fractions import Fraction
from pathlib import Path

import pytest

import uniform_lab.solver as solver_module
from tests._smt_gate import require_smt_solver
from uniform_lab.quitting import QuittingGame, periodic_regret_certificate
from uniform_lab.smt import (
    evaluate_rational,
    export_periodic_qfnra,
    parse_solver_model,
    profile_from_model,
)
from uniform_lab.solver import (
    build_solver_artifact,
    format_solver_diagnostics,
    persist_solver_artifact,
    preflight_solver_diagnostics,
    resolve_solver_binary,
    run_solver,
)


def test_export_is_honestly_scoped_and_qfnra() -> None:
    game = QuittingGame(1, {1: (Fraction(1),)}, (Fraction(0),))
    text = export_periodic_qfnra(game, 2, Fraction(1, 10))
    assert "(set-logic QF_NRA)" in text
    assert "UNSAT excludes only this bounded strategy class" in text
    assert "d_0_3_1" in text


def test_model_parser_handles_solver_rational_syntax() -> None:
    model = parse_solver_model(
        "sat\n(model (define-fun q_0_0 () Real (/ 1.0 2.0)) "
        "(define-fun q_0_1 () Real (- (/ 3 4)))))"
    )
    assert model.status == "sat"
    assert model.rationals == {"q_0_0": Fraction(1, 2), "q_0_1": Fraction(-3, 4)}
    assert evaluate_rational(["/", "7", "9"]) == Fraction(7, 9)


def test_model_parser_handles_z3_standalone_definitions() -> None:
    model = parse_solver_model("sat\n(define-fun q_0_0 () Real (/ 1.0 2.0))")
    assert model.rationals["q_0_0"] == Fraction(1, 2)


@pytest.mark.parametrize("solver", ["z3", "cvc5"])
def test_optional_solver_binding_round_trip(solver: str, tmp_path: Path) -> None:
    require_smt_solver(solver)
    game = QuittingGame(1, {1: (Fraction(0),)}, (Fraction(0),))
    path = tmp_path / "query.smt2"
    path.write_text(export_periodic_qfnra(game, 1, Fraction(0)), encoding="utf-8")
    run = run_solver(path, solver)
    assert run.returncode == 0
    model = parse_solver_model(run.stdout)
    profile = profile_from_model(game, 1, model)
    assert periodic_regret_certificate(game, profile).maximum_regret == 0


def test_solver_artifact_hash_and_independent_check(tmp_path: Path) -> None:
    require_smt_solver("z3")
    game = QuittingGame(1, {1: (Fraction(0),)}, (Fraction(0),))
    query = tmp_path / "query.smt2"
    query.write_text(export_periodic_qfnra(game, 1, Fraction(0)), encoding="utf-8")
    artifact = build_solver_artifact(query, "z3", game=game, period=1, epsilon=Fraction(0))
    assert artifact.run.status == "sat"
    assert artifact.independent_verification == "passed"
    assert artifact.game_sha256 is not None and len(artifact.game_sha256) == 64
    path = persist_solver_artifact(artifact, tmp_path / "artifact")
    assert path.exists()
    assert len(artifact.query_sha256) == 64


def test_z3_native_unsat_proof_is_retained_when_requested(tmp_path: Path) -> None:
    require_smt_solver("z3")
    query = tmp_path / "unsat.smt2"
    query.write_text("(set-logic QF_LRA)\n(assert false)\n(check-sat)\n", encoding="utf-8")
    run = run_solver(query, "z3", produce_proof=True)
    assert run.status == "unsat"
    assert run.proof


def test_python_binding_has_a_hard_parent_timeout(monkeypatch, tmp_path: Path) -> None:
    query = tmp_path / "query.smt2"
    query.write_text("(check-sat)\n", encoding="utf-8")
    monkeypatch.delenv("Z3_BIN", raising=False)
    monkeypatch.setattr(solver_module.shutil, "which", lambda _name: None)

    def expire(*args, **kwargs):
        raise solver_module.subprocess.TimeoutExpired(args[0], kwargs["timeout"])

    monkeypatch.setattr(solver_module.subprocess, "run", expire)
    run = run_solver(query, "z3", timeout=Fraction(1, 100))
    assert run.status == "timeout"
    assert run.timed_out is True
    assert run.returncode == 124


def test_direct_python_binding_direct_z3(tmp_path: Path) -> None:
    require_smt_solver("z3", require_python_binding=True)
    from uniform_lab.solver import _run_python_binding_direct

    query = tmp_path / "sat.smt2"
    query.write_text("(check-sat)\n", encoding="utf-8")
    run = _run_python_binding_direct(query, "z3", timeout=5.0, produce_proof=False)
    assert run.status == "sat"


def test_direct_python_binding_direct_cvc5(tmp_path: Path) -> None:
    require_smt_solver("cvc5", require_python_binding=True)
    from uniform_lab.solver import _run_python_binding_direct

    query = tmp_path / "sat_cvc5.smt2"
    query.write_text("(check-sat)\n", encoding="utf-8")
    run = _run_python_binding_direct(query, "cvc5", timeout=5.0, produce_proof=False)
    assert run.status == "sat"


def test_solver_hard_timeout_enforced(tmp_path: Path) -> None:
    require_smt_solver("z3")
    query = tmp_path / "timeout_query.smt2"
    # Coupled 6-variable QF_NRA system that cannot be solved within 50ms
    decls = "\n".join(f"(declare-fun x{i} () Real)" for i in range(6))
    bounds = "\n".join(f"(assert (and (< 0.0 x{i}) (< x{i} 10.0)))" for i in range(6))
    query.write_text(
        "(set-logic QF_NRA)\n"
        f"{decls}\n"
        f"{bounds}\n"
        "(assert (= (+ (* x0 x1 x2) (* x3 x4 x5) (- (* x0 x3 x4))) 17.0))\n"
        "(assert (= (+ (* x0 x0 x1) (* x2 x2 x3) (* x4 x4 x5) (- (* x1 x3 x5))) 23.0))\n"
        "(assert (= (+ (* x0 x2 x5) (* x1 x3 x4) (* x0 x1 x5)) 11.0))\n"
        "(assert (= (+ (* x0 x0) (* x1 x1) (* x2 x2) (* x3 x3) (* x4 x4) (* x5 x5)) 29.0))\n"
        "(check-sat)\n",
        encoding="utf-8",
    )
    run = run_solver(query, "z3", timeout=0.05)
    assert run.timed_out is True
    assert run.status == "timeout"
    assert run.elapsed_seconds < 4.0


def test_resolve_solver_binary_priority_and_invalid_override(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    fake_z3 = tmp_path / "z3-custom"
    fake_z3.write_text("#!/bin/sh\n", encoding="utf-8")
    resolved, source = resolve_solver_binary("z3", env={"Z3_BIN": str(fake_z3)})
    assert resolved == str(fake_z3.resolve())
    assert source == "env:Z3_BIN"

    with pytest.raises(FileNotFoundError, match="Z3_BIN"):
        resolve_solver_binary("z3", env={"Z3_BIN": str(tmp_path / "missing-z3")})

    toolchain_dir = tmp_path / "toolchain"
    toolchain_dir.mkdir()
    tc_cvc5 = toolchain_dir / "cvc5"
    tc_cvc5.write_text("#!/bin/sh\n", encoding="utf-8")

    monkeypatch.setattr(
        solver_module.shutil,
        "which",
        lambda name: str(tc_cvc5) if name == str(tc_cvc5) else None,
    )
    tc_path, tc_source = resolve_solver_binary("cvc5", env={}, extra_dirs=(toolchain_dir,))
    assert tc_path == str(tc_cvc5)
    assert tc_source == "toolchain"


def test_preflight_solver_diagnostics_reports_real_solvers_and_missing_hints(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    diag = preflight_solver_diagnostics(("z3", "cvc5"))
    rendered = format_solver_diagnostics(diag)
    assert "SMT solver pre-flight diagnostics:" in rendered
    for solver in ("z3", "cvc5"):
        assert diag[solver]["available"] is True
        assert diag[solver]["version"]
        assert f"- {solver}: OK" in rendered

    monkeypatch.setattr(solver_module.shutil, "which", lambda _name: None)
    monkeypatch.setattr(solver_module.importlib.util, "find_spec", lambda _name: None)
    missing = preflight_solver_diagnostics(("z3",), env={})
    assert missing["z3"]["available"] is False
    assert missing["z3"]["backend"] == "missing"
    assert "Z3_BIN" in (missing["z3"]["install_hint"] or "")
    assert "MISSING" in format_solver_diagnostics(missing)


def test_require_smt_solver_fails_without_silent_skip(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("Z3_BIN", raising=False)
    monkeypatch.delenv("UNIFORM_ALLOW_MISSING_SMT", raising=False)
    monkeypatch.setattr(solver_module.shutil, "which", lambda _name: None)
    monkeypatch.setattr(solver_module.importlib.util, "find_spec", lambda _name: None)

    with pytest.raises(pytest.fail.Exception, match="Z3_BIN"):
        require_smt_solver("z3")

    monkeypatch.setenv("UNIFORM_ALLOW_MISSING_SMT", "1")
    with pytest.raises(pytest.skip.Exception, match="MISSING"):
        require_smt_solver("z3")
