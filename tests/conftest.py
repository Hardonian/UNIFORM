import json
import subprocess
from pathlib import Path

import pytest

from tests._smt_gate import configure_smt_gates
from uniform_lab.solver import preflight_solver_diagnostics


def pytest_addoption(parser: pytest.Parser) -> None:
    parser.addoption(
        "--allow-missing-smt",
        action="store_true",
        default=False,
        help="Allow skipping Z3/CVC5 tests when solvers are intentionally absent.",
    )
    parser.addoption(
        "--require-proofcheck",
        action="store_true",
        default=False,
        help=(
            "Fail instead of skipping when external proof checkers "
            "(carcara/drat-trim/cadical/cvc5 CLI) are absent."
        ),
    )


def pytest_configure(config: pytest.Config) -> None:
    marker_expr = str(config.getoption("-m") or "")
    explicit_proofcheck = "proofcheck" in marker_expr and "not proofcheck" not in marker_expr
    configure_smt_gates(
        allow_missing_smt=bool(config.getoption("--allow-missing-smt")),
        require_proofcheck=bool(config.getoption("--require-proofcheck")) or explicit_proofcheck,
    )


def pytest_report_header(config: pytest.Config) -> list[str]:
    del config
    diag = preflight_solver_diagnostics(("z3", "cvc5"))
    parts = []
    for name in ("z3", "cvc5"):
        info = diag[name]
        if info["available"]:
            loc = info["executable"] or f"python:{name}"
            parts.append(f"{name}={info['backend']}({loc}, v{info['version']})")
        else:
            parts.append(f"{name}=MISSING")
    return ["uniform-smt: " + " | ".join(parts)]


@pytest.fixture(scope="session")
def rust_binary():
    import shutil

    if not shutil.which("cargo"):
        pytest.skip("Cargo is unavailable")
    proc = subprocess.run(
        [
            "cargo",
            "build",
            "--manifest-path",
            "rust-scanner/Cargo.toml",
            "--bin",
            "uniform_cert_rs",
            "--message-format=json",
        ],
        check=True,
        text=True,
        capture_output=True,
    )
    return next(
        Path(o["executable"])
        for line in proc.stdout.splitlines()
        if (o := json.loads(line)).get("executable")
    )
