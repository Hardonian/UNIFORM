#!/usr/bin/env python3
"""Comparator-style statement-hash lock for UNIFORM's top-level Lean theorems.

Extracts canonical, fully explicit Lean kernel types (and predicate bodies for
specification definitions) directly from the compiled Lean 4.36.0 environment,
hashes each with SHA-256, and verifies them against ``lean/statement-lock.json``
so refactors cannot silently weaken any theorem statement or specification.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEAN_DIR = REPO_ROOT / "lean"
DEFAULT_LOCK_PATH = DEFAULT_LEAN_DIR / "statement-lock.json"
BASELINE_COMMIT = "ccd3099"

# Pre-existing Phase 5 (CardozoAbsorbing2026), Phase 6 (CardozoQuittingSPE2026),
# and Solan-Vieille (2002/2003) theorems whose exact types are locked verbatim.
LOCKED_THEOREMS: tuple[str, ...] = (
    # Phase 5: Uniform.CardozoAbsorbing2026 & core stepping stones
    "Uniform.CardozoAbsorbing2026.quittingGame_isAbsorbingGame",
    "Uniform.CardozoAbsorbing2026.exists_limiting_minmax",
    "Uniform.CardozoAbsorbing2026.local_label_degree_comparison",
    "Uniform.CardozoAbsorbing2026.exists_strict_floor_of_priceMinimum",
    "Uniform.CardozoAbsorbing2026.safeProductProposition_of_floor_selection",
    "Uniform.CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError",
    "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
    "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite",
    "Uniform.Cardozo.exists_uniform_equilibrium_absorbing_card_le_one",
    "Uniform.Cardozo.exists_uniform_equilibrium_quitting_card_le_two",
    "Uniform.Cardozo.solanVieille2002_isAbsorbingGame",
    "Uniform.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret",
    # Phase 6: Uniform.CardozoQuittingSPE2026
    "Uniform.CardozoQuittingSPE2026.subgameDelivers_iff_update",
    "Uniform.CardozoQuittingSPE2026.subgameDelivers_of_period_one",
    "Uniform.CardozoQuittingSPE2026.periodic_of_pure_initial",
    "Uniform.CardozoQuittingSPE2026.not_five_player_stationary",
    "Uniform.CardozoQuittingSPE2026.five_initial_dominance",
    "Uniform.CardozoQuittingSPE2026.five_pure_initial",
    "Uniform.CardozoQuittingSPE2026.five_threat_gain",
    "Uniform.CardozoQuittingSPE2026.solo_residual",
    "Uniform.CardozoQuittingSPE2026.solo_preference",
    "Uniform.CardozoQuittingSPE2026.mixed_residual",
    "Uniform.CardozoQuittingSPE2026.at_most_four",
    "Uniform.CardozoQuittingSPE2026.five_finite",
    "Uniform.CardozoQuittingSPE2026.five_behavioral",
    "Uniform.CardozoQuittingSPE2026.contingent_five",
    "Uniform.CardozoQuittingSPE2026.open_harmful_solo",
    "Uniform.CardozoQuittingSPE2026.open_mixed_three_four",
    "Uniform.CardozoQuittingSPE2026.open_five_exclusion",
    # Solan-Vieille (2002/2003) exact rational regret theorems
    "Uniform.MathEconLib991.SolanVieille2002.rawPayoff_abs_le_four",
    "Uniform.MathEconLib991.SolanVieille2002.rawPayoff_attains_four",
    "Uniform.MathEconLib991.SolanVieille2002.rescaledPayoff_abs_le_one",
    "Uniform.MathEconLib991.SolanVieille2026_placeholder",  # filtered below if absent
)

# Remove placeholder if accidentally present; keep exact canonical list.
LOCKED_THEOREMS = tuple(
    name for name in LOCKED_THEOREMS if not name.endswith("_placeholder")
) + (
    "Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMax",
    "Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMaxRescaled",
    "Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RescaledRegretScale",
    "Uniform.MathEconLib991.SolanVieille2002.solanVieille2002Scaled_stream_scale",
    "Uniform.MathEconLib991.SolanVieille2002.onePlayerMDP_two_step_survival_product",
)

# Specification definitions whose type AND body are locked so predicates cannot be weakened.
LOCKED_DEFINITIONS: tuple[str, ...] = (
    "Uniform.MathEconLib991.Game.Delivers",
    "Uniform.MathEconLib991.Game.IsUniformEquilibriumPayoff",
    "Uniform.CardozoAbsorbing2026.IsAbsorbingState",
    "Uniform.CardozoAbsorbing2026.IsAbsorbingGame",
    "Uniform.CardozoQuittingSPE2026.IsPeriodicProfile",
    "Uniform.CardozoQuittingSPE2026.SubgameDelivers",
    "Uniform.CardozoQuittingSPE2026.IsUndiscountedSubgamePerfectEpsEq",
    "Uniform.CardozoQuittingSPE2026.HasPureInitialEquilibrium",
    "Uniform.CardozoQuittingSPE2026.CardozoQuittingSPEAtMostFourStmt",
    "Uniform.CardozoQuittingSPE2026.CardozoQuittingSPEFivePlayerCounterexampleStmt",
    "Uniform.CardozoQuittingSPE2026.CardozoQuittingSPESoloQuitPreferenceStmt",
    "Uniform.CardozoQuittingSPE2026.ContingentFiveStmt",
    "Uniform.CardozoQuittingSPE2026.SoloResidual",
    "Uniform.CardozoQuittingSPE2026.MixedResidual",
    "Uniform.CardozoQuittingSPE2026.fiveGame",
    "Uniform.MathEconLib991.SolanVieille2002.solanVieilleQuittingGame",
    "Uniform.MathEconLib991.SolanVieille2002.rawPayoffNat",
    "Uniform.MathEconLib991.SolanVieille2002.phase0",
    "Uniform.MathEconLib991.SolanVieille2002.phase1",
)

_MARKER = "LOCK_ENTRY_JSON:"


def _lake_env_and_path() -> tuple[dict[str, str], str | None]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        current = env.get("PATH", "")
        if str(elan_bin) not in current.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{current}" if current else str(elan_bin)
    return env, shutil.which("lake", path=env.get("PATH"))


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _build_extractor_lean(theorems: tuple[str, ...], definitions: tuple[str, ...]) -> str:
    thm_items = ", ".join(f"`{name}" for name in theorems)
    def_items = ", ".join(f"`{name}" for name in definitions)
    return f"""import Lean
import Uniform

open Lean

private def renderCanonical (e : Expr) : MetaM String := do
  withOptions (fun o =>
    let o := o.setBool `pp.universes true
    let o := o.setBool `pp.explicit true
    let o := o.setBool `pp.fullNames true
    o.setBool `pp.proofs false) do
    let fmt ← Meta.ppExpr e
    return fmt.pretty 1000000

private def renderReadable (e : Expr) : MetaM String := do
  withOptions (fun o =>
    let o := o.setBool `pp.universes false
    o.setBool `pp.explicit false) do
    let fmt ← Meta.ppExpr e
    return fmt.pretty 1000000

#eval show MetaM Unit from do
  let env ← getEnv
  let thms : List Name := [{thm_items}]
  let defs : List Name := [{def_items}]
  for name in thms do
    match env.find? name with
    | none =>
      let j := Json.mkObj [("kind", "theorem"), ("name", name.toString), ("missing", true)]
      IO.println s!"{_MARKER}{{j.compress}}"
    | some info =>
      let tyCanon ← renderCanonical info.type
      let tyRead ← renderReadable info.type
      let lparams := info.levelParams.map (fun p => Json.str p.toString)
      let j := Json.mkObj [
        ("kind", "theorem"),
        ("name", name.toString),
        ("level_params", Json.arr lparams.toArray),
        ("canonical_type", tyCanon),
        ("readable_type", tyRead)
      ]
      IO.println s!"{_MARKER}{{j.compress}}"
  for name in defs do
    match env.find? name with
    | none =>
      let j := Json.mkObj [("kind", "definition"), ("name", name.toString), ("missing", true)]
      IO.println s!"{_MARKER}{{j.compress}}"
    | some info =>
      let tyCanon ← renderCanonical info.type
      let valCanon ← match info.value? with
        | some v => renderCanonical v
        | none => pure "<inductive_or_opaque>"
      let lparams := info.levelParams.map (fun p => Json.str p.toString)
      let j := Json.mkObj [
        ("kind", "definition"),
        ("name", name.toString),
        ("level_params", Json.arr lparams.toArray),
        ("canonical_type", tyCanon),
        ("canonical_value", valCanon)
      ]
      IO.println s!"{_MARKER}{{j.compress}}"
"""


def extract_live_snapshot(
    lean_dir: Path,
    *,
    timeout: float = 300.0,
) -> dict[str, Any]:
    """Query the compiled Lean environment for exact canonical signatures."""
    env, lake = _lake_env_and_path()
    if lake is None:
        return {"ok": False, "error": "lake not found on PATH"}

    lean_src = _build_extractor_lean(LOCKED_THEOREMS, LOCKED_DEFINITIONS)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix=".lean",
            prefix=".uniform_stmt_lock_",
            dir=lean_dir,
            encoding="utf-8",
            newline="\n",
            delete=False,
        ) as handle:
            handle.write(lean_src)
            tmp_path = Path(handle.name)
        completed = subprocess.run(
            [lake, "env", "lean", tmp_path.name],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {"ok": False, "error": f"failed to run Lean statement extractor: {exc}"}
    finally:
        if tmp_path is not None:
            tmp_path.unlink(missing_ok=True)

    if completed.returncode != 0:
        return {
            "ok": False,
            "error": f"Lean statement extractor exited with {completed.returncode}",
            "stdout": completed.stdout,
            "stderr": completed.stderr,
        }

    theorems: dict[str, dict[str, Any]] = {}
    definitions: dict[str, dict[str, Any]] = {}
    missing: list[str] = []

    for line in completed.stdout.splitlines():
        if not line.startswith(_MARKER):
            continue
        payload = json.loads(line[len(_MARKER) :])
        name = str(payload["name"])
        if payload.get("missing"):
            missing.append(name)
            continue
        kind = str(payload["kind"])
        level_params = [str(p) for p in payload.get("level_params", [])]
        canonical_type = str(payload["canonical_type"])
        type_hash = _sha256_text(json.dumps([level_params, canonical_type]))
        if kind == "theorem":
            theorems[name] = {
                "level_params": level_params,
                "type_sha256": type_hash,
                "readable_type": str(payload.get("readable_type", "")),
            }
        else:
            canonical_value = str(payload.get("canonical_value", ""))
            value_hash = _sha256_text(canonical_value)
            definitions[name] = {
                "level_params": level_params,
                "type_sha256": type_hash,
                "value_sha256": value_hash,
            }

    if missing:
        return {
            "ok": False,
            "error": f"missing locked declarations: {missing}",
            "missing": missing,
        }

    toolchain = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    return {
        "ok": True,
        "schema_version": 1,
        "baseline_commit": BASELINE_COMMIT,
        "lean_toolchain": toolchain,
        "theorem_count": len(theorems),
        "definition_count": len(definitions),
        "theorems": theorems,
        "definitions": definitions,
    }


def verify_lock(
    lean_dir: Path,
    lock_path: Path,
    *,
    timeout: float = 300.0,
) -> dict[str, Any]:
    """Compare live Lean kernel signatures against the checked-in lock manifest."""
    if not lock_path.exists():
        return {"ok": False, "error": f"lock manifest not found: {lock_path}"}

    expected = json.loads(lock_path.read_text(encoding="utf-8"))
    live = extract_live_snapshot(lean_dir, timeout=timeout)
    if not live.get("ok"):
        return live

    mismatches: list[dict[str, Any]] = []
    expected_theorems: dict[str, dict[str, Any]] = expected.get("theorems", {})
    live_theorems: dict[str, dict[str, Any]] = live.get("theorems", {})

    for name, exp_entry in sorted(expected_theorems.items()):
        got_entry = live_theorems.get(name)
        if got_entry is None:
            mismatches.append({"kind": "theorem", "name": name, "reason": "missing_in_live"})
        elif (
            got_entry["type_sha256"] != exp_entry["type_sha256"]
            or got_entry["level_params"] != exp_entry["level_params"]
        ):
            mismatches.append(
                {
                    "kind": "theorem",
                    "name": name,
                    "reason": "type_hash_mismatch",
                    "expected": exp_entry["type_sha256"],
                    "actual": got_entry["type_sha256"],
                }
            )

    expected_defs: dict[str, dict[str, Any]] = expected.get("definitions", {})
    live_defs: dict[str, dict[str, Any]] = live.get("definitions", {})

    for name, exp_entry in sorted(expected_defs.items()):
        got_entry = live_defs.get(name)
        if got_entry is None:
            mismatches.append({"kind": "definition", "name": name, "reason": "missing_in_live"})
        elif (
            got_entry["type_sha256"] != exp_entry["type_sha256"]
            or got_entry["value_sha256"] != exp_entry["value_sha256"]
            or got_entry["level_params"] != exp_entry["level_params"]
        ):
            mismatches.append(
                {
                    "kind": "definition",
                    "name": name,
                    "reason": "definition_hash_mismatch",
                    "expected_type": exp_entry["type_sha256"],
                    "actual_type": got_entry["type_sha256"],
                    "expected_value": exp_entry["value_sha256"],
                    "actual_value": got_entry["value_sha256"],
                }
            )

    return {
        "ok": not mismatches,
        "baseline_commit": expected.get("baseline_commit"),
        "lean_toolchain": live.get("lean_toolchain"),
        "locked_theorems_checked": len(expected_theorems),
        "locked_definitions_checked": len(expected_defs),
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, default=DEFAULT_LEAN_DIR)
    parser.add_argument("--lock-file", type=Path, default=DEFAULT_LOCK_PATH)
    parser.add_argument("--write", action="store_true", help="Write/refresh the lock manifest")
    parser.add_argument("--json", dest="json_output", action="store_true")
    parser.add_argument("--timeout", type=float, default=300.0)
    args = parser.parse_args(argv)

    if args.write:
        snapshot = extract_live_snapshot(args.lean_dir, timeout=args.timeout)
        if not snapshot.get("ok"):
            print(json.dumps(snapshot, indent=2, sort_keys=True), file=sys.stderr)
            return 1
        manifest = {k: v for k, v in snapshot.items() if k != "ok"}
        args.lock_file.write_text(
            json.dumps(manifest, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        if args.json_output:
            print(json.dumps(snapshot, indent=2, sort_keys=True))
        else:
            print(
                f"WROTE {args.lock_file}: {snapshot['theorem_count']} theorems, "
                f"{snapshot['definition_count']} definitions locked."
            )
        return 0

    result = verify_lock(args.lean_dir, args.lock_file, timeout=args.timeout)
    if args.json_output:
        printable = {k: v for k, v in result.items() if k not in {"stdout", "stderr"}}
        print(json.dumps(printable, indent=2, sort_keys=True))
    elif result["ok"]:
        print(
            f"PASS: statement-hash lock verified ({result['locked_theorems_checked']} theorems, "
            f"{result['locked_definitions_checked']} definitions match baseline "
            f"{result['baseline_commit']})"
        )
    else:
        print(f"FAIL: {result.get('error', 'statement-hash lock mismatch')}", file=sys.stderr)
        for item in result.get("mismatches", []):
            print(f"  {item}", file=sys.stderr)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
