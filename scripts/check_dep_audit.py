#!/usr/bin/env python3
"""Transitive dependency inclusion/exclusion audit & multi-kernel replay for UNIFORM.

Modeled on ``Verify.lean`` / ``verify.py`` from ``mhcardozo/absorbing-games-lean``:

1. Walks the compiled Lean 4.36.0 environment directly via ``ConstantInfo.type.getUsedConstants``
   and ``ConstantInfo.value.getUsedConstants`` (bypassing Lean's module dependency cache) from
   each audited target theorem in ``Uniform.Audit.Interface`` and ``Uniform.Phase7``.
2. Asserts every target's required proof-step dependencies are genuinely present in its
   transitive constant cone (ruling out vacuous or trivialized proofs).
3. Asserts every target's exclusion list and global forbidden namespace prefixes
   (``Uniform.Frontier.``, ``Uniform.Examples.``, ``UniformTest.``) and forbidden proof escapes
   (``sorryAx``, ``Lean.ofReduceBool``, ``Lean.ofTrustSubst``) are strictly absent (ruling out
   shortcut dependencies, circularity, or frontier leakage).
4. Optionally (``--check-kernels``) probes and runs Lean 4.36.0's built-in independent kernel
   checkers (``leanchecker``, ``leanchecker-paranoid``, and ``leanexport`` + ``nanoda_bin`` with
   a negative-control axiom-rejection test) and records exact binary availability, versions, and
   exit codes.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEAN_DIR = REPO_ROOT / "lean"
ALLOWED_AXIOMS: tuple[str, ...] = ("Classical.choice", "Quot.sound", "propext")
GLOBAL_FORBIDDEN_CONSTANTS: tuple[str, ...] = (
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofTrustSubst",
)
GLOBAL_FORBIDDEN_PREFIXES: tuple[str, ...] = (
    "Uniform.Frontier.",
    "Uniform.Examples.",
    "UniformTest.",
)
_SUMMARY_MARKER = "UNIFORM_DEP_AUDIT_JSON:"


@dataclass(frozen=True)
class AuditTargetSpec:
    """Required and excluded transitive constants for a single audited Lean declaration."""

    target: str
    required: tuple[str, ...]
    excluded: tuple[str, ...]
    excluded_prefixes: tuple[str, ...] = ()


AUDIT_TARGETS: tuple[AuditTargetSpec, ...] = (
    AuditTargetSpec(
        target="Uniform.Phase7.cardozo_corollary_one",
        required=(
            "Uniform.Phase7.Law.unique",
            "Uniform.Phase7.AbsGame.unique_law",
            "Uniform.Phase7.AbsGame.law_integrals",
            "Uniform.Phase7.Draws.head_tail",
            "Uniform.Phase7.Draws.integrate",
            "Uniform.Phase7.Cesaro.drop",
            "Uniform.Phase7.Cesaro.of_debt",
            "Uniform.Phase7.Cesaro.neg_upper",
            "Uniform.Phase7.ae_bounded",
            "Uniform.Phase7.ae_fourth",
            "Uniform.Phase7.Adaptive.increment",
            "Uniform.Phase7.AbsGame.Policy.ae_visits",
            "Uniform.Phase7.AbsGame.Policy.ae_survival",
            "Uniform.Phase7.AbsGame.Policy.expected_upper_via_survival",
            "Uniform.Phase7.AbsGame.sanctions",
            "Uniform.Phase7.Detection.Data.identify_finite",
            "Uniform.Phase7.Tree.pure_best",
            "Uniform.Phase7.Tree.pure_identify",
            "Uniform.Phase7.AbsGame.tree_estimates",
            "Uniform.Phase7.AbsGame.survival_law",
            "Uniform.Phase7.Samples.strong_law_risk",
            "Uniform.Phase7.AbsGame.Paired.common_draw",
            "Uniform.Phase7.AbsGame.Paired.prefix",
            "Uniform.Phase7.AbsGame.Paired.split_cost",
            "Uniform.Phase7.AbsGame.Paired.coupling",
            "Uniform.Phase7.AbsGame.Paired.transfer",
            "Uniform.Phase7.AbsGame.ae_live_error",
            "Uniform.Phase7.AbsGame.expected_upper_via_alarms",
            "Uniform.Phase7.AbsGame.safe_estimates",
            "Uniform.Phase7.AbsGame.clear_forever",
            "Uniform.CardozoAbsorbing2026.exists_limiting_minmax",
            "Uniform.CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError",
            "Uniform.Cardozo.exists_safe_play_of_safeProductProposition",
        ),
        excluded=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite",
            "Uniform.Audit.Interface.absorbing_uniform_equilibrium",
            "Uniform.Audit.Interface.quitting_uniform_equilibrium",
            "Uniform.Cardozo.isUniformEquilibrium_of_safe_play",
            "Uniform.Cardozo.exists_uniform_equilibrium_of_safeProductProposition",
            "Uniform.Cardozo.deviator_identification_bound",
            "Uniform.Cardozo.exists_uniform_equilibrium_of_mu_zero",
            "Uniform.Cardozo.exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy",
            "Uniform.MathEconLib991.OneStepTree.detection_bound",
            "Uniform.Phase7.cardozo_theorem_one",
            "Uniform.Phase7.isUniformEquilibriumPayoff_of_pathwiseAchieves",
        ),
        excluded_prefixes=("Uniform.CardozoQuittingSPE2026.", "Uniform.CardozoSPE."),
    ),
    AuditTargetSpec(
        target="Uniform.Phase7.cardozo_theorem_one",
        required=(
            "Uniform.Phase7.cardozo_corollary_one",
            "Uniform.Phase7.TwoForms.pathwiseUniform",
            "Uniform.Phase7.Law.unique",
            "Uniform.Phase7.AbsGame.unique_law",
            "Uniform.Phase7.AbsGame.Paired.prefix",
            "Uniform.Phase7.AbsGame.Paired.transfer",
            "Uniform.Phase7.Tree.pure_identify",
        ),
        excluded=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite",
            "Uniform.Cardozo.isUniformEquilibrium_of_safe_play",
            "Uniform.Cardozo.deviator_identification_bound",
            "Uniform.Phase7.isUniformEquilibriumPayoff_of_pathwiseAchieves",
        ),
        excluded_prefixes=("Uniform.CardozoQuittingSPE2026.", "Uniform.CardozoSPE."),
    ),
    AuditTargetSpec(
        target="Uniform.Phase7.Tree.pure_identify",
        required=(
            "Uniform.Phase7.Tree.pure_best",
            "Uniform.Phase7.Detection.Data.identify_finite",
            "Uniform.Phase7.Tree.pair_leaf",
            "Uniform.Phase7.Tree.realized",
            "Uniform.Phase7.Tree.same_leaf",
        ),
        excluded=(
            "Uniform.Cardozo.deviator_identification_bound",
            "Uniform.MathEconLib991.OneStepTree.detection_bound",
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            "Uniform.Phase7.cardozo_corollary_one",
        ),
    ),
    AuditTargetSpec(
        target="Uniform.Phase7.WeightedTree.detection_bound",
        required=(
            "Uniform.Phase7.WeightedTree.two_mul_expectedGoodAux_le_potential",
            "Uniform.MathEconLib991.OneStepTree.prob_bound_of_quadratic",
        ),
        excluded=(
            "Uniform.MathEconLib991.OneStepTree.detection_bound",
            "Uniform.Cardozo.deviator_identification_bound",
            "Uniform.Phase7.cardozo_corollary_one",
        ),
    ),
    AuditTargetSpec(
        target="Uniform.Phase7.isUniformEquilibriumPayoff_of_pathwiseAchieves",
        required=(
            "Uniform.Phase7.AbsGame.law",
            "Uniform.Phase7.AbsGame.law_integrals",
            "Uniform.Phase7.AbsGame.finite_formula",
            "Uniform.Cardozo.isUniformEquilibriumPayoff_extend_iff",
        ),
        excluded=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite",
            "Uniform.Phase7.cardozo_corollary_one",
            "Uniform.Phase7.cardozo_theorem_one",
        ),
    ),
    AuditTargetSpec(
        target="Uniform.Audit.Interface.phase7_cardozo_corollary_one",
        required=(
            "Uniform.Phase7.cardozo_corollary_one",
            "Uniform.Phase7.Law.unique",
            "Uniform.Phase7.AbsGame.Paired.transfer",
            "Uniform.Phase7.Tree.pure_identify",
        ),
        excluded=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            "Uniform.Audit.Interface.absorbing_uniform_equilibrium",
            "Uniform.Phase7.cardozo_theorem_one",
        ),
    ),
    AuditTargetSpec(
        target="Uniform.Audit.Interface.phase7_cardozo_theorem_one",
        required=(
            "Uniform.Phase7.cardozo_theorem_one",
            "Uniform.Phase7.cardozo_corollary_one",
            "Uniform.Phase7.TwoForms.pathwiseUniform",
        ),
        excluded=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            "Uniform.Audit.Interface.absorbing_uniform_equilibrium",
        ),
    ),
    AuditTargetSpec(
        target="Uniform.Audit.Interface.absorbing_uniform_equilibrium",
        required=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            "Uniform.CardozoAbsorbing2026.exists_limiting_minmax",
            "Uniform.CardozoAbsorbing2026.local_label_degree_comparison",
            "Uniform.CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError",
        ),
        excluded=(),
        excluded_prefixes=("Uniform.Phase7.", "Uniform.CardozoQuittingSPE2026."),
    ),
    AuditTargetSpec(
        target="Uniform.Audit.Interface.quitting_uniform_equilibrium",
        required=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite",
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
        ),
        excluded=(),
        excluded_prefixes=("Uniform.Phase7.", "Uniform.CardozoQuittingSPE2026."),
    ),
    AuditTargetSpec(
        target="Uniform.Audit.Interface.quitting_spe_at_most_four",
        required=(
            "Uniform.CardozoQuittingSPE2026.at_most_four",
            "Uniform.CardozoQuittingSPE2026.solo_residual",
            "Uniform.CardozoQuittingSPE2026.mixed_residual",
        ),
        excluded=(
            "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
        ),
        excluded_prefixes=("Uniform.Phase7.",),
    ),
    AuditTargetSpec(
        target="Uniform.Audit.Interface.quitting_spe_five_behavioral_exclusion",
        required=(
            "Uniform.CardozoQuittingSPE2026.five_behavioral",
            "Uniform.CardozoQuittingSPE2026.Counterexample.no_period",
            "Uniform.CardozoQuittingSPE2026.uniformTail_of_spe",
        ),
        excluded=(),
        excluded_prefixes=("Uniform.Phase7.",),
    ),
    AuditTargetSpec(
        target="Uniform.Audit.Interface.solan_vieille_delivers_discounted",
        required=(
            "Uniform.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret",
            "Uniform.MathEconLib991.SolanVieille2002.solanVieille_any_deviation_discounted_le_value0_add_regret",
        ),
        excluded=(),
        excluded_prefixes=("Uniform.Phase7.",),
    ),
)

KERNEL_CHECK_MODULES: tuple[str, ...] = (
    "Uniform.Audit.Interface",
    "Uniform.Audit.RationalCertificate",
    "Uniform.CardozoAbsorbing2026",
    "Uniform.CardozoQuittingSPE2026",
    "Uniform.Phase7.TreeIdentification",
    "Uniform.Phase7.Draws",
    "Uniform.Phase7.PathwisePunishment",
    "Uniform.Phase7.PathwiseSafePlay",
    "Uniform.Phase7.PlayLaw",
    "UniformTest.AntiVacuity",
)

# Phase 5 absorbing/quitting, Solan--Vieille, and all 6 Phase 7 exports replayed via
# leanexport + Rust nanoda_bin (<60s CI-safe). Phase 6 SPE (including the 10^30 circuit
# exclusion) is replayed in full by both leanchecker and leanchecker-paranoid above.
NANODA_EXPORT_DECLS: tuple[str, ...] = (
    "Uniform.Audit.Interface.absorbing_uniform_equilibrium",
    "Uniform.Audit.Interface.quitting_uniform_equilibrium",
    "Uniform.Audit.Interface.solan_vieille_delivers_discounted",
    "Uniform.Audit.Interface.phase7_cardozo_corollary_one",
    "Uniform.Audit.Interface.phase7_cardozo_theorem_one",
    "Uniform.Audit.Interface.phase7_absorbing_two_forms",
    "Uniform.Audit.Interface.phase7_pathwise_implies_uniform_equilibrium",
    "Uniform.Audit.Interface.phase7_tree_pure_identify",
    "Uniform.Audit.Interface.phase7_weighted_tree_detection_bound",
)


def _lake_env_and_path() -> tuple[dict[str, str], str | None]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        current = env.get("PATH", "")
        if str(elan_bin) not in current.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{current}" if current else str(elan_bin)
    return env, shutil.which("lake", path=env.get("PATH"))


def evaluate_cone_against_spec(
    cone: set[str],
    spec: AuditTargetSpec,
    global_forbidden: tuple[str, ...] = GLOBAL_FORBIDDEN_CONSTANTS,
    global_forbidden_prefixes: tuple[str, ...] = GLOBAL_FORBIDDEN_PREFIXES,
) -> dict[str, Any]:
    """Validate a single target's transitive constant cone against ``spec``."""
    target_present = spec.target in cone
    missing_required = [name for name in spec.required if name not in cone]
    forbidden_set = set(spec.excluded) | set(global_forbidden)
    present_excluded = sorted(name for name in forbidden_set if name in cone)
    all_prefixes = (*global_forbidden_prefixes, *spec.excluded_prefixes)
    prefix_hits = sorted(
        name for name in cone if any(name.startswith(prefix) for prefix in all_prefixes)
    )
    ok = (
        target_present
        and not missing_required
        and not present_excluded
        and not prefix_hits
    )
    return {
        "target": spec.target,
        "ok": ok,
        "target_present": target_present,
        "cone_size": len(cone),
        "required_checked": len(spec.required),
        "excluded_checked": len(forbidden_set),
        "missing_required": missing_required,
        "present_excluded": present_excluded,
        "forbidden_prefix_hits": prefix_hits,
    }


def _build_dep_audit_lean_script(specs: tuple[AuditTargetSpec, ...]) -> str:
    target_entries: list[str] = []
    for spec in specs:
        req_list = ", ".join(f"`{name}" for name in spec.required)
        exc_list = ", ".join(
            f"`{name}" for name in (*spec.excluded, *GLOBAL_FORBIDDEN_CONSTANTS)
        )
        pref_list = ", ".join(
            f'"{p}"' for p in (*GLOBAL_FORBIDDEN_PREFIXES, *spec.excluded_prefixes)
        )
        target_entries.append(
            f"  (`{spec.target}, #[{req_list}], #[{exc_list}], #[{pref_list}])"
        )
    joined_entries = ",\n".join(target_entries)
    return f"""import Lean
import Uniform

open Lean

private def collectCone (env : Environment) (root : Name) : MetaM (Bool × NameSet) := do
  if (env.find? root).isNone then
    return (false, {{}})
  let mut seen : NameSet := {{}}
  let mut todo : List Name := [root]
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for dep in ci.type.getUsedConstants do
        if !seen.contains dep then todo := dep :: todo
      match ci with
      | .thmInfo v =>
        for dep in v.value.getUsedConstants do
          if !seen.contains dep then todo := dep :: todo
      | .defnInfo v =>
        for dep in v.value.getUsedConstants do
          if !seen.contains dep then todo := dep :: todo
      | .opaqueInfo v =>
        for dep in v.value.getUsedConstants do
          if !seen.contains dep then todo := dep :: todo
      | .inductInfo v =>
        for c in v.ctors do
          if !seen.contains c then todo := c :: todo
      | _ => pure ()
  return (true, seen)

#eval show MetaM Unit from do
  let env ← getEnv
  let specs : Array (Name × Array Name × Array Name × Array String) := #[
{joined_entries}
  ]
  let mut results : Array Json := #[]
  for (target, reqs, excs, prefs) in specs do
    let (present, cone) ← collectCone env target
    let mut coneSize : Nat := 0
    let mut prefHits : Array String := #[]
    for n in cone do
      coneSize := coneSize + 1
      let s := n.toString
      if prefs.any (fun p => s.startsWith p) then
        prefHits := prefHits.push s
    let missingReq := reqs.filter (fun r => !cone.contains r)
    let hitExc := excs.filter (fun e => cone.contains e)
    let ok := present && missingReq.isEmpty && hitExc.isEmpty && prefHits.isEmpty
    results := results.push (Json.mkObj [
      ("target", Json.str target.toString),
      ("ok", Json.bool ok),
      ("target_present", Json.bool present),
      ("cone_size", Json.num coneSize),
      ("required_checked", Json.num reqs.size),
      ("excluded_checked", Json.num excs.size),
      ("missing_required", Json.arr (missingReq.map (fun n => Json.str n.toString))),
      ("present_excluded", Json.arr (hitExc.map (fun n => Json.str n.toString))),
      ("forbidden_prefix_hits", Json.arr (prefHits.qsort (· < ·) |>.map Json.str))
    ])
  let payload := Json.mkObj [("targets", Json.arr results)]
  IO.println s!"{_SUMMARY_MARKER}{{payload.compress}}"
"""


def run_transitive_dep_audit(
    lean_dir: Path = DEFAULT_LEAN_DIR,
    specs: tuple[AuditTargetSpec, ...] = AUDIT_TARGETS,
) -> dict[str, Any]:
    """Run the ``ConstantInfo.value.getUsedConstants`` transitive dependency audit."""
    env, lake_bin = _lake_env_and_path()
    if lake_bin is None:
        return {"ok": False, "error": "lake binary not found on PATH"}

    script_text = _build_dep_audit_lean_script(specs)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        suffix=".lean",
        prefix=".uniform_dep_audit_",
        dir=lean_dir,
        delete=False,
    ) as tmp:
        tmp.write(script_text)
        tmp_path = Path(tmp.name)

    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", tmp_path.name],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    payload: dict[str, Any] | None = None
    for line in proc.stdout.splitlines():
        if line.startswith(_SUMMARY_MARKER):
            payload = json.loads(line[len(_SUMMARY_MARKER) :])
            break

    if proc.returncode != 0 or payload is None:
        return {
            "ok": False,
            "returncode": proc.returncode,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }

    targets: list[dict[str, Any]] = list(payload.get("targets", []))
    all_ok = bool(targets) and all(bool(item.get("ok")) for item in targets)
    return {
        "ok": all_ok,
        "targets_audited": len(targets),
        "targets": targets,
    }


def _toolchain_bin_dir(lean_dir: Path, env: dict[str, str], lake_bin: str) -> Path | None:
    proc = subprocess.run(
        [lake_bin, "env", "lean", "--print-prefix"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None
    prefix = Path(proc.stdout.strip())
    bin_dir = prefix / "bin"
    return bin_dir if bin_dir.is_dir() else None


def _resolve_tool_in_dir(bin_dir: Path, stem: str) -> Path | None:
    for suffix in ("", ".exe"):
        candidate = bin_dir / f"{stem}{suffix}"
        if candidate.is_file():
            return candidate
    return None


def run_multikernel_replay(
    lean_dir: Path = DEFAULT_LEAN_DIR,
    modules: tuple[str, ...] = KERNEL_CHECK_MODULES,
    export_module: str = "Uniform.Audit.Interface",
    export_decls: tuple[str, ...] = NANODA_EXPORT_DECLS,
    skip_leanchecker: bool = False,
) -> dict[str, Any]:
    """Probe and execute built-in Lean 4.36.0 independent kernel checkers."""
    env, lake_bin = _lake_env_and_path()
    if lake_bin is None:
        return {"ok": False, "error": "lake binary not found on PATH"}

    bin_dir = _toolchain_bin_dir(lean_dir, env, lake_bin)
    if bin_dir is None:
        return {"ok": False, "error": "could not resolve Lean toolchain bin directory"}

    lean_ver_proc = subprocess.run(
        [lake_bin, "env", "lean", "--version"],
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    lean_version = lean_ver_proc.stdout.strip()

    probed: dict[str, bool] = {
        name: _resolve_tool_in_dir(bin_dir, name) is not None
        for name in ("leanchecker", "leanchecker-paranoid", "leanexport", "nanoda_bin", "lean4lean")
    }

    checkers_run: list[dict[str, Any]] = []
    overall_ok = True

    for checker_name in ("leanchecker", "leanchecker-paranoid"):
        if skip_leanchecker or not probed[checker_name]:
            continue
        proc = subprocess.run(
            [lake_bin, "env", checker_name, "-v", *modules],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        ok = proc.returncode == 0
        overall_ok = overall_ok and ok
        checkers_run.append(
            {
                "checker": checker_name,
                "ok": ok,
                "returncode": proc.returncode,
                "modules_checked": len(modules),
            }
        )

    nanoda_bin = _resolve_tool_in_dir(bin_dir, "nanoda_bin")
    if probed["leanexport"] and nanoda_bin is not None:
        ver_proc = subprocess.run(
            [str(nanoda_bin), "-h"],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        nanoda_version = next(
            (ln.strip() for ln in ver_proc.stdout.splitlines() if ln.strip()),
            ver_proc.stderr.strip(),
        )
        with tempfile.TemporaryDirectory(prefix="uniform_nanoda_") as tmpdir_str:
            tmpdir = Path(tmpdir_str)
            export_path = tmpdir / "export.ndjson"
            with export_path.open("wb") as out_f:
                exp_proc = subprocess.run(
                    [lake_bin, "env", "leanexport", export_module, "--", *export_decls],
                    cwd=lean_dir,
                    env=env,
                    stdout=out_f,
                    stderr=subprocess.PIPE,
                    check=False,
                )
            if exp_proc.returncode != 0:
                overall_ok = False
                checkers_run.append(
                    {
                        "checker": "nanoda_bin",
                        "ok": False,
                        "stage": "leanexport",
                        "returncode": exp_proc.returncode,
                        "stderr": exp_proc.stderr.decode("utf-8", errors="replace"),
                    }
                )
            else:
                cfg_ok_path = tmpdir / "nanoda_ok.json"
                cfg_ok_path.write_text(
                    json.dumps(
                        {
                            "export_file_path": str(export_path),
                            "permitted_axioms": list(ALLOWED_AXIOMS),
                            "unpermitted_axiom_hard_error": True,
                            "nat_extension": True,
                            "string_extension": True,
                            "print_success_message": True,
                        }
                    ),
                    encoding="utf-8",
                )
                nan_ok = subprocess.run(
                    [str(nanoda_bin), str(cfg_ok_path)],
                    cwd=lean_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                # Negative control: removing Classical.choice must fail!
                cfg_neg_path = tmpdir / "nanoda_neg.json"
                cfg_neg_path.write_text(
                    json.dumps(
                        {
                            "export_file_path": str(export_path),
                            "permitted_axioms": ["Quot.sound", "propext"],
                            "unpermitted_axiom_hard_error": True,
                            "nat_extension": True,
                            "string_extension": True,
                            "print_success_message": True,
                        }
                    ),
                    encoding="utf-8",
                )
                nan_neg = subprocess.run(
                    [str(nanoda_bin), str(cfg_neg_path)],
                    cwd=lean_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                ok = nan_ok.returncode == 0 and nan_neg.returncode != 0
                overall_ok = overall_ok and ok
                checkers_run.append(
                    {
                        "checker": "nanoda_bin",
                        "version": nanoda_version,
                        "ok": ok,
                        "returncode": nan_ok.returncode,
                        "negative_control_rejected_missing_choice": nan_neg.returncode != 0,
                        "negative_control_returncode": nan_neg.returncode,
                        "declarations_exported": len(export_decls),
                        "export_bytes": export_path.stat().st_size,
                        "stdout": nan_ok.stdout.strip(),
                    }
                )

    independent_count = sum(1 for item in checkers_run if item.get("ok"))
    min_required = 1 if skip_leanchecker else 2
    return {
        "ok": overall_ok and independent_count >= min_required,
        "lean_version": lean_version,
        "toolchain_bin": bin_dir.name,
        "probed_binaries": probed,
        "independent_checkers_passed": independent_count,
        "checkers": checkers_run,
    }


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for transitive dependency exclusion audit and multi-kernel replay."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-dir",
        type=Path,
        default=DEFAULT_LEAN_DIR,
        help="Path to Lean Lake workspace (default: ./lean)",
    )
    parser.add_argument(
        "--check-kernels",
        action="store_true",
        help="Also run independent built-in toolchain kernel checkers (leanchecker, "
        "leanchecker-paranoid, and leanexport + nanoda_bin with negative control).",
    )
    parser.add_argument(
        "--skip-leanchecker",
        action="store_true",
        help="Skip leanchecker and leanchecker-paranoid inside --check-kernels (useful in CI "
        "when those checkers already ran as separate verbose steps).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON report.",
    )
    args = parser.parse_args(argv)

    dep_report = run_transitive_dep_audit(args.lean_dir)
    report: dict[str, Any] = {
        "ok": bool(dep_report.get("ok")),
        "dependency_audit": dep_report,
    }

    if args.check_kernels:
        kernel_report = run_multikernel_replay(
            args.lean_dir, skip_leanchecker=args.skip_leanchecker
        )
        report["multikernel_replay"] = kernel_report
        report["ok"] = bool(report["ok"]) and bool(kernel_report.get("ok"))

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        print(
            f"[{status}] Transitive dependency audit: "
            f"{dep_report.get('targets_audited', 0)} targets checked"
        )
        for item in dep_report.get("targets", []):
            t_ok = "OK" if item.get("ok") else "FAIL"
            print(
                f"  - [{t_ok}] {item['target']} "
                f"(cone={item['cone_size']}, req={item['required_checked']}, "
                f"exc={item['excluded_checked']})"
            )
            if not item.get("ok"):
                print(f"      missing_required={item['missing_required']}")
                print(f"      present_excluded={item['present_excluded']}")
                print(f"      forbidden_prefix_hits={item['forbidden_prefix_hits']}")
        if "multikernel_replay" in report:
            kr = report["multikernel_replay"]
            k_ok = "PASS" if kr.get("ok") else "FAIL"
            print(
                f"[{k_ok}] Multi-kernel replay: "
                f"{kr.get('independent_checkers_passed', 0)} independent checkers passed"
            )
            for ck in kr.get("checkers", []):
                print(f"  - {ck['checker']}: ok={ck['ok']} rc={ck.get('returncode')}")

    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
