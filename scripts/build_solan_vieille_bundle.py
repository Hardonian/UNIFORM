"""Build a self-contained Solan-Vieille (2003) reproducibility handoff bundle.

Outputs under ``dist/solan_vieille_bundle/`` (gitignored):
  - ``solan_vieille_2002.json`` (verbatim copy of the game fixture)
  - ``solan_vieille_rational_witness.json`` (exact ``x=1/4, z=1/4``, regret ``128/6475``)
  - ``solan_vieille_algebraic_witness.json`` (exact algebraic period-2 equilibrium certificate)
  - ``SolanVieille2002Witness.lean`` (exported Lean 4 certificate, compiled if ``lake`` exists)
  - ``bundle_manifest.json`` (payoff bound, scale factor, versions, git HEAD, SHA-256s)
"""

from __future__ import annotations

import hashlib
import importlib.metadata
import json
import os
import platform
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

from uniform_lab.algebraic import certify_algebraic_profile, load_algebraic_profile
from uniform_lab.io import (
    atomic_write_bytes,
    atomic_write_text,
    load_json,
    load_quitting_game,
)
from uniform_lab.lean_exporter import export_lean_certificate, resolve_namespace
from uniform_lab.quitting import (
    QuittingGame,
    normalize_profile,
    periodic_regret_certificate,
)
from uniform_lab.rational import rational_object

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
BUNDLE_DIR = REPO_ROOT / "dist" / "solan_vieille_bundle"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

_AXIOM_DEPS_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
_NO_AXIOMS_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _env_with_elan() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        current = env.get("PATH", "")
        if str(elan_bin) not in current.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{current}" if current else str(elan_bin)
    return env


def _probe_version(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
) -> str | None:
    exe = shutil.which(cmd[0], path=env.get("PATH") if env else None)
    if exe is None:
        return None
    try:
        completed = subprocess.run(
            [exe, *cmd[1:]],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=15,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if completed.returncode != 0:
        return None
    first_line = (completed.stdout or completed.stderr).strip().splitlines()
    return first_line[0].strip() if first_line else None


def _probe_solvers() -> dict[str, str | None]:
    solvers: dict[str, str | None] = {"z3": None, "cvc5": None}
    for pkg_name, key in (("z3-solver", "z3"), ("cvc5", "cvc5")):
        try:
            solvers[key] = importlib.metadata.version(pkg_name)
        except importlib.metadata.PackageNotFoundError:
            solvers[key] = None
    return solvers


def _git_head() -> str | None:
    completed = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
        timeout=15,
    )
    return completed.stdout.strip() if completed.returncode == 0 else None


def _verify_lean_module(
    lean_code: str,
    namespace: str,
    period: int,
    env: dict[str, str],
) -> dict[str, Any]:
    lake = shutil.which("lake", path=env.get("PATH"))
    if lake is None:
        return {"status": "skipped", "reason": "lake not found on PATH"}

    theorem_names = [
        *(f"{namespace}.phase{idx}_regrets_recomputed" for idx in range(period)),
        f"{namespace}.certificate_regret_bound",
        f"{namespace}.maximum_regret_attained",
    ]
    axiom_checks = "\n".join(f"#print axioms {name}" for name in theorem_names)

    with tempfile.TemporaryDirectory(prefix="uniform_bundle_lean_") as tmp_dir:
        tmp_file = Path(tmp_dir) / "SolanVieilleBundleVerify.lean"
        tmp_file.write_text(f"{lean_code}\n{axiom_checks}\n", encoding="utf-8", newline="\n")
        try:
            completed = subprocess.run(
                [lake, "env", "lean", str(tmp_file)],
                cwd=LEAN_DIR,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=300,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise RuntimeError(f"Lean verification failed to run: {exc}") from exc

    if completed.returncode != 0:
        raise RuntimeError(
            f"Lean verification failed for bundle module (rc={completed.returncode}):\n"
            f"{completed.stdout}\n{completed.stderr}"
        )

    axioms_by_theorem: dict[str, list[str]] = {}
    for raw_line in completed.stdout.splitlines():
        line = raw_line.strip()
        if match := _AXIOM_DEPS_RE.match(line):
            axioms = sorted(item.strip() for item in match.group(2).split(",") if item.strip())
            axioms_by_theorem[match.group(1)] = axioms
        elif match := _NO_AXIOMS_RE.match(line):
            axioms_by_theorem[match.group(1)] = []

    for name in theorem_names:
        if name not in axioms_by_theorem:
            raise RuntimeError(f"Missing axiom report for {name}")
        disallowed = set(axioms_by_theorem[name]) - ALLOWED_AXIOMS
        if disallowed:
            raise RuntimeError(f"Theorem {name} uses disallowed axioms: {sorted(disallowed)}")

    return {
        "status": "verified",
        "namespace": namespace,
        "axioms": axioms_by_theorem,
    }


def build_bundle(output_dir: Path = BUNDLE_DIR) -> Path:
    resolved_output = output_dir.resolve()
    allowed_root = (REPO_ROOT / "dist").resolve()
    if resolved_output == REPO_ROOT or not resolved_output.is_relative_to(allowed_root):
        raise ValueError(f"bundle output directory must stay under {allowed_root}")
    output_dir = resolved_output
    if output_dir.exists():
        shutil.rmtree(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)

    # 1. Copy solan_vieille_2002.json
    game_src = REPO_ROOT / "examples" / "solan_vieille_2002.json"
    game_dst = output_dir / "solan_vieille_2002.json"
    atomic_write_bytes(game_dst, game_src.read_bytes())

    game = load_quitting_game(game_src)
    all_payoffs = list(game.continuation) + [v for vec in game.payoffs.values() for v in vec]
    payoff_bound = max(abs(v) for v in all_payoffs)
    if payoff_bound != Fraction(4):
        raise ValueError(f"Unexpected Solan-Vieille payoff bound: {payoff_bound}")

    # 2. Exact rational witness (x = 1/4, z = 1/4, regret = 128/6475)
    raw_profile = [
        [Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(0)],
        [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1, 4)],
    ]
    profile = normalize_profile(game, raw_profile)
    rational_cert = periodic_regret_certificate(game, profile)
    if rational_cert.maximum_regret != Fraction(128, 6475):
        raise ValueError(
            f"Unexpected rational witness max regret: {rational_cert.maximum_regret}"
        )
    rescaled_game = QuittingGame(
        players=game.players,
        continuation=tuple(value / 4 for value in game.continuation),
        payoffs={
            mask: tuple(value / 4 for value in vec) for mask, vec in game.payoffs.items()
        },
        title=game.title,
        provenance=dict(game.provenance),
    )
    rescaled_cert = periodic_regret_certificate(
        rescaled_game, normalize_profile(rescaled_game, raw_profile)
    )
    if rescaled_cert.maximum_regret != Fraction(32, 6475):
        raise ValueError(
            f"Unexpected 1/4-rescaled max regret: {rescaled_cert.maximum_regret}"
        )

    rational_witness_payload = {
        "schema": "uniform.solan-vieille-rational-witness/v1",
        "rational_schema": "uniform.rational-num-den/v1",
        "game": "solan_vieille_2002.json",
        "parameters": {"x": "1/4", "z": "1/4"},
        "parameters_num_den": {
            "x": rational_object(Fraction(1, 4)),
            "z": rational_object(Fraction(1, 4)),
        },
        "profile": [
            ["1/4", "0", "1/4", "0"],
            ["0", "1/4", "0", "1/4"],
        ],
        "profile_num_den": [
            [rational_object(value) for value in phase] for phase in profile
        ],
        "maximum_regret_num_den": rational_object(rational_cert.maximum_regret),
        "rescaled_payoff_bound": "1",
        "rescaled_maximum_regret": "32/6475",
        "rescaled_maximum_regret_num_den": rational_object(rescaled_cert.maximum_regret),
        "certificate": rational_cert.to_dict(),
    }
    rational_dst = output_dir / "solan_vieille_rational_witness.json"
    atomic_write_text(
        rational_dst, json.dumps(rational_witness_payload, indent=2, sort_keys=True) + "\n"
    )

    # 3. Exact algebraic witness output JSON
    alg_src = REPO_ROOT / "examples" / "profiles" / "solan_vieille_period2_exact_algebraic.json"
    alg_data = load_json(alg_src)
    field, alg_profile = load_algebraic_profile(game, alg_data)
    alg_cert = certify_algebraic_profile(game, field, alg_profile)
    if not alg_cert.exact_equilibrium_in_scope:
        raise ValueError("Algebraic Solan-Vieille witness did not certify as exact equilibrium")

    alg_dst = output_dir / "solan_vieille_algebraic_witness.json"
    atomic_write_text(
        alg_dst, json.dumps(alg_cert.to_dict(), indent=2, sort_keys=True) + "\n"
    )

    # 4. Freshly exported Lean module (verified if lake is present)
    env = _env_with_elan()
    namespace = resolve_namespace(None, "solan_vieille_2002", game.players, rational_cert.period)
    lean_code = export_lean_certificate(game, rational_cert, game_name="solan_vieille_2002")
    lean_dst = output_dir / "SolanVieille2002Witness.lean"
    atomic_write_text(lean_dst, lean_code)
    lean_verification = _verify_lean_module(lean_code, namespace, rational_cert.period, env)

    # 5. Bundle manifest with versions, git HEAD, and SHA-256 checksums
    bundle_files = sorted(p for p in output_dir.iterdir() if p.is_file())
    checksums = {
        p.name: {
            "sha256": _sha256(p),
            "bytes": p.stat().st_size,
        }
        for p in bundle_files
    }

    manifest = {
        "schema": "uniform.reproducibility-bundle-manifest/v1",
        "bundle_name": "solan_vieille_2002",
        "payoff_bound": 4,
        "schiffner_scale_factor": "1/4",
        "git_commit": _git_head(),
        "versions": {
            "python": platform.python_version(),
            "lean": _probe_version(["lake", "env", "lean", "--version"], cwd=LEAN_DIR, env=env),
            "lake": _probe_version(["lake", "--version"], cwd=LEAN_DIR, env=env),
            "rustc": _probe_version(["rustc", "--version"], env=env),
            "cargo": _probe_version(["cargo", "--version"], env=env),
            "solvers": _probe_solvers(),
        },
        "lean_verification": lean_verification,
        "files": checksums,
    }
    manifest_dst = output_dir / "bundle_manifest.json"
    atomic_write_text(
        manifest_dst, json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    )
    return manifest_dst


def main() -> int:
    manifest_path = build_bundle()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    print(f"Built Solan-Vieille reproducibility bundle: {manifest_path.parent}")
    print(f"  git_commit:             {manifest['git_commit']}")
    print(f"  payoff_bound:           {manifest['payoff_bound']}")
    print(f"  schiffner_scale_factor: {manifest['schiffner_scale_factor']}")
    print(f"  lean_verification:      {manifest['lean_verification']['status']}")
    print(f"  files ({len(manifest['files'])}):")
    for fname, info in manifest["files"].items():
        print(f"    - {fname} ({info['bytes']} bytes, sha256={info['sha256'][:16]}...)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
