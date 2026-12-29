"""Unit tests for scripts/check_dep_audit.py transitive dependency cone validation."""

from __future__ import annotations

from scripts.check_dep_audit import (
    AUDIT_TARGETS,
    GLOBAL_FORBIDDEN_CONSTANTS,
    KERNEL_CHECK_MODULES,
    NANODA_EXPORT_DECLS,
    AuditTargetSpec,
    evaluate_cone_against_spec,
)


def test_evaluate_cone_passes_when_required_present_and_excluded_absent() -> None:
    spec = AuditTargetSpec(
        target="Uniform.Phase7.demo",
        required=("Uniform.Phase7.stepA", "Uniform.Phase7.stepB"),
        excluded=("Uniform.Cardozo.shortcut",),
        excluded_prefixes=("Uniform.CardozoSPE.",),
    )
    cone = {
        "Uniform.Phase7.demo",
        "Uniform.Phase7.stepA",
        "Uniform.Phase7.stepB",
        "Mathlib.MeasureTheory.Measure",
    }
    res = evaluate_cone_against_spec(cone, spec)
    assert res["ok"] is True
    assert res["missing_required"] == []
    assert res["present_excluded"] == []
    assert res["forbidden_prefix_hits"] == []


def test_evaluate_cone_detects_missing_required_and_excluded_and_prefixes() -> None:
    spec = AuditTargetSpec(
        target="Uniform.Phase7.demo",
        required=("Uniform.Phase7.stepA", "Uniform.Phase7.stepB"),
        excluded=("Uniform.Cardozo.shortcut",),
        excluded_prefixes=("Uniform.CardozoSPE.",),
    )
    cone = {
        "Uniform.Phase7.demo",
        "Uniform.Phase7.stepA",
        "Uniform.Cardozo.shortcut",
        "Uniform.Frontier.experimental",
        "Uniform.CardozoSPE.helper",
        "sorryAx",
    }
    res = evaluate_cone_against_spec(cone, spec)
    assert res["ok"] is False
    assert res["missing_required"] == ["Uniform.Phase7.stepB"]
    assert res["present_excluded"] == ["Uniform.Cardozo.shortcut", "sorryAx"]
    assert res["forbidden_prefix_hits"] == [
        "Uniform.CardozoSPE.helper",
        "Uniform.Frontier.experimental",
    ]


def test_audit_targets_cover_phase7_and_interface_exports() -> None:
    names = {spec.target for spec in AUDIT_TARGETS}
    assert "Uniform.Phase7.cardozo_corollary_one" in names
    assert "Uniform.Phase7.cardozo_theorem_one" in names
    assert "Uniform.Phase7.Tree.pure_identify" in names
    assert "Uniform.Phase7.WeightedTree.detection_bound" in names
    assert "Uniform.Phase7.isUniformEquilibriumPayoff_of_pathwiseAchieves" in names
    assert "Uniform.Audit.Interface.phase7_cardozo_corollary_one" in names
    assert "Uniform.Audit.Interface.absorbing_uniform_equilibrium" in names
    assert "sorryAx" in GLOBAL_FORBIDDEN_CONSTANTS


def test_multikernel_lists_cover_phase7_and_interface_exports() -> None:
    for mod in (
        "Uniform.Audit.Interface",
        "Uniform.Phase7.TreeIdentification",
        "Uniform.Phase7.Draws",
        "Uniform.Phase7.PathwisePunishment",
        "Uniform.Phase7.PathwiseSafePlay",
        "Uniform.Phase7.PlayLaw",
        "UniformTest.AntiVacuity",
    ):
        assert mod in KERNEL_CHECK_MODULES
    for decl in (
        "Uniform.Audit.Interface.absorbing_uniform_equilibrium",
        "Uniform.Audit.Interface.quitting_uniform_equilibrium",
        "Uniform.Audit.Interface.solan_vieille_delivers_discounted",
        "Uniform.Audit.Interface.phase7_cardozo_corollary_one",
        "Uniform.Audit.Interface.phase7_cardozo_theorem_one",
        "Uniform.Audit.Interface.phase7_absorbing_two_forms",
        "Uniform.Audit.Interface.phase7_pathwise_implies_uniform_equilibrium",
        "Uniform.Audit.Interface.phase7_tree_pure_identify",
        "Uniform.Audit.Interface.phase7_weighted_tree_detection_bound",
    ):
        assert decl in NANODA_EXPORT_DECLS
