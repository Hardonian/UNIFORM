#!/usr/bin/env python3
"""Exact rational JSON witness exporter and validator for UNIFORM worked examples.

Exports deterministic, exact-rational (``{"num": p, "den": q}`` + canonical ``"p/q"``)
JSON witness files under ``artifacts/witnesses/`` for all seven machine-checked
Lean 4 worked examples in ``lean/Uniform/Examples/``:

1. ``fearon_preventive_war.json``
2. ``schelling_escalation.json``
3. ``blotto_3front.json``
4. ``rubinstein_sanctions.json``
5. ``alliance_deterrence.json``
6. ``tariff_war_monitoring.json``
7. ``blotto_asymmetric.json``
plus ``manifest.json`` with deterministic SHA-256 digests.

Every exported witness is independently cross-checked with Python ``fractions.Fraction``
arithmetic (zero floating-point values) before emission, ready for direct ingestion by
Wafer State's rival AI or downstream exact-arithmetic pipelines.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT_DIR = REPO_ROOT / "artifacts" / "witnesses"
SCHEMA_VERSION = "uniform.witness.v1"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"


def q_obj(val: Fraction) -> dict[str, Any]:
    """Encode an exact ``Fraction`` as a canonical JSON object with no floats."""
    return {
        "num": val.numerator,
        "den": val.denominator,
        "str": f"{val.numerator}/{val.denominator}" if val.denominator != 1 else str(val.numerator),
    }


def _front_score(a: int, b: int) -> Fraction:
    if a > b:
        return Fraction(1)
    if a < b:
        return Fraction(-1)
    return Fraction(0)


def _blotto_score(x: tuple[int, int, int], y: tuple[int, int, int]) -> Fraction:
    return sum((_front_score(a, b) for a, b in zip(x, y, strict=True)), Fraction(0))


def _allocations_3front(budget: int) -> list[tuple[int, int, int]]:
    out: list[tuple[int, int, int]] = []
    for a in range(budget + 1):
        for b in range(budget + 1 - a):
            out.append((a, b, budget - a - b))
    return out


def build_fearon_witness() -> dict[str, Any]:
    """Build and exact-check the Fearon (1995) preventive-war witness."""
    p0 = Fraction(4, 5)
    p1 = Fraction(1, 5)
    c0 = Fraction(1, 10)
    c1 = Fraction(1, 10)
    lam = Fraction(1, 5)
    beta = Fraction(1) - lam

    w0_d = p0 - c0
    w0_r = (Fraction(1) - p0) - c1
    w1_d = p1 - c0
    w1_r = (Fraction(1) - p1) - c1
    peace_d = Fraction(4, 5)
    peace_r = Fraction(1, 5)
    lam_thresh = (p0 - c0 - (p1 + c1)) / (Fraction(1) - (p1 + c1))
    beta_thresh = Fraction(1) - lam_thresh
    decliner_ceiling = lam * Fraction(1) + beta * (p1 + c1)
    attack_gap = w0_d - decliner_ceiling

    assert w0_d == Fraction(7, 10) and w0_r == Fraction(1, 10)
    assert w1_d == Fraction(1, 10) and w1_r == Fraction(7, 10)
    assert peace_d > w0_d and peace_r > w0_r
    assert lam_thresh == Fraction(4, 7) and beta_thresh == Fraction(3, 7)
    assert decliner_ceiling == Fraction(11, 25) and attack_gap == Fraction(13, 50)
    assert decliner_ceiling < w0_d

    return {
        "schema": SCHEMA_VERSION,
        "id": "fearon_preventive_war",
        "lean_module": "Uniform.Examples.FearonPreventiveWar",
        "headline_theorems": [
            "Uniform.Examples.FearonPreventiveWar.no_peaceful_SPE",
            "Uniform.Examples.FearonPreventiveWar.witness_threshold_iff",
            "Uniform.Examples.FearonPreventiveWar.witness_fearon_paradox",
        ],
        "players": ["decliner", "riser"],
        "parameters": {
            "p0": q_obj(p0),
            "p1": q_obj(p1),
            "c0": q_obj(c0),
            "c1": q_obj(c1),
            "offers": [q_obj(Fraction(1, 5)), q_obj(Fraction(4, 5)), q_obj(Fraction(1))],
            "lambda": q_obj(lam),
            "beta": q_obj(beta),
        },
        "thresholds": {
            "commitment_failure_lambda_lt": q_obj(lam_thresh),
            "commitment_failure_beta_gt": q_obj(beta_thresh),
        },
        "strategies": {
            "pareto_dominating_peace": {
                "decliner": {"peace0": "peace", "peace1": "peace"},
                "riser": {"peace0": q_obj(peace_d), "peace1": q_obj(peace_d)},
            },
            "unilateral_attack_decliner": {"peace0": "attack", "peace1": "attack"},
        },
        "payoffs": {
            "war0": {"decliner": q_obj(w0_d), "riser": q_obj(w0_r)},
            "war1": {"decliner": q_obj(w1_d), "riser": q_obj(w1_r)},
            "peace_profile": {"decliner": q_obj(peace_d), "riser": q_obj(peace_r)},
            "decliner_peaceful_ceiling": q_obj(decliner_ceiling),
            "decliner_min_attack_gain": q_obj(attack_gap),
        },
        "verdict": {
            "peace_pareto_dominates_war": True,
            "peaceful_spe_exists_at_witness": False,
        },
    }


def build_schelling_witness() -> dict[str, Any]:
    """Build and exact-check the Schelling (1960) / Powell brinkmanship witness."""
    cost_d = Fraction(3)
    lam = Fraction(1, 4)
    beta = Fraction(1) - lam
    q_min = lam / (beta * cost_d)
    q_max = Fraction(1) / (Fraction(1) + cost_d)

    q_cred = Fraction(1, 6)
    q_fail = Fraction(1, 12)
    q_doom = Fraction(1)

    def_payoff_cred = beta * (Fraction(1) - q_cred * (Fraction(1) + cost_d))
    chal_gain_fail = lam - beta * q_fail * cost_d
    def_payoff_doom = beta * (Fraction(1) - q_doom * (Fraction(1) + cost_d))

    assert q_min == Fraction(1, 9) and q_max == Fraction(1, 4)
    assert q_min <= q_cred <= q_max
    assert def_payoff_cred == Fraction(1, 4) and def_payoff_cred > 0
    assert q_fail < q_min and chal_gain_fail == Fraction(1, 16) and chal_gain_fail > 0
    assert q_doom > q_max and def_payoff_doom == Fraction(-9, 4) and def_payoff_doom < 0

    return {
        "schema": SCHEMA_VERSION,
        "id": "schelling_escalation",
        "lean_module": "Uniform.Examples.SchellingEscalation",
        "headline_theorems": [
            "Uniform.Examples.SchellingEscalation.escalation_equilibrium_iff",
            "Uniform.Examples.SchellingEscalation.witness_deterrence_threshold_iff",
            "Uniform.Examples.SchellingEscalation.witness_defender_credible_against_test_iff",
            "Uniform.Examples.SchellingEscalation.witness_schelling_credibility_window",
        ],
        "players": ["defender", "challenger"],
        "parameters": {
            "catastrophe_cost_D": q_obj(cost_d),
            "lambda": q_obj(lam),
            "beta": q_obj(beta),
        },
        "thresholds": {
            "deterrence_q_ge": q_obj(q_min),
            "defender_test_credible_q_le": q_obj(q_max),
        },
        "strategies": {
            "escalation_equilibrium": {
                "defender": {"crisis": "escalate"},
                "challenger": {"crisis": "retreat"},
            },
            "challenger_period_two_test": {
                "even_phase_mod2_0": "escalate",
                "odd_phase_mod2_1": "retreat",
            },
        },
        "witness_points": {
            "credible_deterrent": {
                "q": q_obj(q_cred),
                "is_discounted_nash": True,
                "on_path_payoffs": {
                    "defender": q_obj(Fraction(1)),
                    "challenger": q_obj(Fraction(0)),
                },
                "defender_payoff_vs_test": q_obj(def_payoff_cred),
            },
            "below_deterrence_threshold": {
                "q": q_obj(q_fail),
                "is_discounted_nash": False,
                "challenger_payoff_vs_escalate": q_obj(chal_gain_fail),
            },
            "deterministic_doom": {
                "q": q_obj(q_doom),
                "is_discounted_nash": True,
                "defender_payoff_vs_test": q_obj(def_payoff_doom),
                "credible_against_one_round_test": False,
            },
        },
    }


def build_blotto_3front_witness() -> dict[str, Any]:
    """Build and exact-check the symmetric discrete 3-front Colonel Blotto (B=4) witness."""
    support = [(2, 2, 0), (2, 0, 2), (0, 2, 2)]
    weight = Fraction(1, 3)
    assert weight * len(support) == Fraction(1)

    all_allocs = _allocations_3front(4)
    assert len(all_allocs) == 15
    for x in all_allocs:
        exp_val = sum((weight * _blotto_score(x, y) for y in support), Fraction(0))
        assert exp_val <= Fraction(0)
    for x in support:
        exp_val = sum((weight * _blotto_score(x, y) for y in support), Fraction(0))
        assert exp_val == Fraction(0)

    return {
        "schema": SCHEMA_VERSION,
        "id": "blotto_3front",
        "lean_module": "Uniform.Examples.Blotto3Front",
        "headline_theorems": [
            "Uniform.Examples.Blotto3Front.no_pure_nash_equilibrium",
            "Uniform.Examples.Blotto3Front.blottoMixedGame_isNash",
            "Uniform.Examples.Blotto3Front.blottoRepeatedGame_isUniformEquilibriumPayoff",
        ],
        "players": ["colA", "colB"],
        "parameters": {
            "fronts": 3,
            "budget_colA": 4,
            "budget_colB": 4,
            "pure_allocation_count": len(all_allocs),
        },
        "equilibrium_value": {
            "colA": q_obj(Fraction(0)),
            "colB": q_obj(Fraction(0)),
        },
        "strategies": {
            "colA_mixed_equilibrium": [
                {"allocation": list(a), "prob": q_obj(weight)} for a in support
            ],
            "colB_mixed_equilibrium": [
                {"allocation": list(a), "prob": q_obj(weight)} for a in support
            ],
        },
        "verdict": {
            "pure_nash_exists": False,
            "mixed_nash_exact": True,
            "uniform_equilibrium_repeated": True,
        },
    }


def build_rubinstein_witness() -> dict[str, Any]:
    """Build and exact-check the Rubinstein (1982) sanctions outside-option witness."""
    lam = Fraction(1, 3)
    delta = Fraction(1) - lam
    w_thresh = delta / (Fraction(1) + delta)
    w_nonbind = Fraction(1, 3)
    w_bind = Fraction(1, 2)

    share_a_nonbind = Fraction(1) - max(w_thresh, w_nonbind)
    share_b_nonbind = Fraction(1) - delta * share_a_nonbind
    share_a_bind = Fraction(1) - max(w_thresh, w_bind)
    share_b_bind = Fraction(1) - delta * share_a_bind

    assert delta == Fraction(2, 3) and w_thresh == Fraction(2, 5)
    assert share_a_nonbind == Fraction(3, 5) and share_b_nonbind == Fraction(3, 5)
    assert share_a_bind == Fraction(1, 2) and share_b_bind == Fraction(2, 3)

    return {
        "schema": SCHEMA_VERSION,
        "id": "rubinstein_sanctions",
        "lean_module": "Uniform.Examples.RubinsteinSanctions",
        "headline_theorems": [
            "Uniform.Examples.RubinsteinSanctions.rubinstein_unique_spe_split",
            "Uniform.Examples.RubinsteinSanctions.outside_option_binds_iff",
            "Uniform.Examples.RubinsteinSanctions.witness_binding_threshold_iff",
            "Uniform.Examples.RubinsteinSanctions.witness_rubinstein_sanctions",
        ],
        "players": ["proposerA", "responderB"],
        "parameters": {
            "lambda": q_obj(lam),
            "delta": q_obj(delta),
            "wA": q_obj(Fraction(0)),
            "offers": [
                q_obj(Fraction(1, 3)),
                q_obj(Fraction(2, 5)),
                q_obj(Fraction(1, 2)),
                q_obj(Fraction(3, 5)),
            ],
        },
        "thresholds": {
            "outside_option_binds_wB_gt": q_obj(w_thresh),
        },
        "witness_points": {
            "non_binding_sanctions": {
                "wB": q_obj(w_nonbind),
                "binds": False,
                "turnA_split": {
                    "proposerA": q_obj(share_a_nonbind),
                    "responderB": q_obj(Fraction(1) - share_a_nonbind),
                },
                "turnB_split": {
                    "proposerA": q_obj(Fraction(1) - share_b_nonbind),
                    "responderB": q_obj(share_b_nonbind),
                },
            },
            "binding_sanctions": {
                "wB": q_obj(w_bind),
                "binds": True,
                "turnA_split": {
                    "proposerA": q_obj(share_a_bind),
                    "responderB": q_obj(Fraction(1) - share_a_bind),
                },
                "turnB_split": {
                    "proposerA": q_obj(Fraction(1) - share_b_bind),
                    "responderB": q_obj(share_b_bind),
                },
            },
        },
    }


def build_alliance_witness() -> dict[str, Any]:
    """Build and exact-check the 3-player NATO extended-deterrence witness."""
    c_a = Fraction(1, 2)
    lam = Fraction(1, 4)
    beta = Fraction(1) - lam
    r_cred = Fraction(3, 4)
    r_cheap = Fraction(1, 4)

    collapse_payoffs = {
        "challenger": beta * Fraction(1),
        "target": beta * Fraction(-1),
        "ally": beta * (-r_cheap),
    }

    assert r_cred >= c_a and r_cheap < c_a
    assert collapse_payoffs["challenger"] == Fraction(3, 4)
    assert collapse_payoffs["target"] == Fraction(-3, 4)
    assert collapse_payoffs["ally"] == Fraction(-3, 16)

    return {
        "schema": SCHEMA_VERSION,
        "id": "alliance_deterrence",
        "lean_module": "Uniform.Examples.AllianceDeterrence",
        "headline_theorems": [
            "Uniform.Examples.AllianceDeterrence.nato_credible_iff",
            "Uniform.Examples.AllianceDeterrence.witness_nato_threshold_iff",
            "Uniform.Examples.AllianceDeterrence.cheapTalkCollapseProfile_isSPE",
            "Uniform.Examples.AllianceDeterrence.witness_alliance_deterrence",
        ],
        "players": ["challenger", "target", "ally"],
        "parameters": {
            "defense_cost_cA": q_obj(c_a),
            "lambda": q_obj(lam),
            "beta": q_obj(beta),
        },
        "thresholds": {
            "nato_spe_credible_R_ge": q_obj(c_a),
        },
        "strategies": {
            "nato_deterrence": {
                "challenger": {"peace": "hold"},
                "target": {"attack": "resist"},
                "ally": {"attack": "defend"},
            },
            "cheap_talk_collapse": {
                "challenger": {"peace": "invade"},
                "target": {"attack": "yield"},
                "ally": {"attack": "abandon"},
            },
        },
        "witness_points": {
            "credible_commitment": {
                "R": q_obj(r_cred),
                "nato_profile_is_spe": True,
                "on_path_payoffs": {
                    "challenger": q_obj(Fraction(0)),
                    "target": q_obj(Fraction(1)),
                    "ally": q_obj(Fraction(1)),
                },
                "ally_attack_subgame_margin": q_obj(r_cred - c_a),
            },
            "cheap_talk": {
                "R": q_obj(r_cheap),
                "nato_profile_is_spe": False,
                "collapse_profile_is_spe": True,
                "collapse_payoffs": {k: q_obj(v) for k, v in collapse_payoffs.items()},
            },
        },
    }


def build_tariff_witness() -> dict[str, Any]:
    """Build and exact-check the repeated tariff-war imperfect-monitoring witness."""
    alpha = Fraction(1, 10)
    pi = Fraction(9, 10)
    ratio = Fraction(2) * pi - Fraction(3) * alpha
    lam_max = ratio / (Fraction(1) + ratio)
    beta_min = Fraction(1) - lam_max

    lam_coop = Fraction(1, 2)
    v_coop = Fraction(1) + (Fraction(2) * lam_coop) / (
        lam_coop + (Fraction(1) - lam_coop) * alpha
    )
    lam_break = Fraction(3, 4)
    v_break = Fraction(1) + (Fraction(2) * lam_break) / (
        lam_break + (Fraction(1) - lam_break) * alpha
    )
    dev_break = lam_break * Fraction(4) + (Fraction(1) - lam_break) * (
        (Fraction(1) - pi) * v_break + pi
    )

    assert ratio == Fraction(3, 2)
    assert lam_max == Fraction(3, 5) and beta_min == Fraction(2, 5)
    assert v_coop == Fraction(31, 11)
    assert v_break == Fraction(91, 31) and dev_break == Fraction(409, 124)
    assert dev_break - v_break == Fraction(45, 124)

    return {
        "schema": SCHEMA_VERSION,
        "id": "tariff_war_monitoring",
        "lean_module": "Uniform.Examples.TariffWarMonitoring",
        "headline_theorems": [
            "Uniform.Examples.TariffWarMonitoring.grimTrigger_discounted_coop",
            "Uniform.Examples.TariffWarMonitoring.grimTrigger_equilibrium_iff",
            "Uniform.Examples.TariffWarMonitoring.witness_patience_threshold_iff",
            "Uniform.Examples.TariffWarMonitoring.witness_tariff_monitoring",
        ],
        "players": ["countryA", "countryB"],
        "parameters": {
            "false_alarm_alpha": q_obj(alpha),
            "detection_pi": q_obj(pi),
            "stage_payoffs": {
                "low_low": [q_obj(Fraction(3)), q_obj(Fraction(3))],
                "high_low": [q_obj(Fraction(4)), q_obj(Fraction(0))],
                "low_high": [q_obj(Fraction(0)), q_obj(Fraction(4))],
                "high_high": [q_obj(Fraction(1)), q_obj(Fraction(1))],
            },
        },
        "thresholds": {
            "cooperation_lambda_le": q_obj(lam_max),
            "cooperation_beta_ge": q_obj(beta_min),
        },
        "strategies": {
            "grim_trigger": {
                "coop": "low_tariff",
                "tariffWar": "high_tariff",
            },
        },
        "witness_points": {
            "patient_cooperation": {
                "lambda": q_obj(lam_coop),
                "beta": q_obj(Fraction(1) - lam_coop),
                "is_discounted_nash": True,
                "coop_value": q_obj(v_coop),
            },
            "impatient_breakdown": {
                "lambda": q_obj(lam_break),
                "beta": q_obj(Fraction(1) - lam_break),
                "is_discounted_nash": False,
                "coop_value": q_obj(v_break),
                "one_shot_defect_payoff": q_obj(dev_break),
                "deviation_gain": q_obj(dev_break - v_break),
            },
        },
    }


def build_blotto_asymmetric_witness() -> dict[str, Any]:
    """Build and exact-check the asymmetric 3-front Colonel Blotto (B1=5 vs B2=3) witness."""
    strong_supp = [
        (2, 2, 1),
        (2, 1, 2),
        (1, 2, 2),
        (3, 1, 1),
        (1, 3, 1),
        (1, 1, 3),
    ]
    weak_supp = [
        (3, 0, 0),
        (0, 3, 0),
        (0, 0, 3),
        (2, 1, 0),
        (1, 0, 2),
        (0, 2, 1),
    ]
    w = Fraction(1, 6)
    val = Fraction(7, 6)
    assert w * len(strong_supp) == Fraction(1) and w * len(weak_supp) == Fraction(1)

    all_strong = _allocations_3front(5)
    all_weak = _allocations_3front(3)
    assert len(all_strong) == 21 and len(all_weak) == 10

    for y in all_weak:
        floor_val = sum((w * _blotto_score(x, y) for x in strong_supp), Fraction(0))
        assert floor_val >= val
    for x in all_strong:
        cap_val = sum((w * _blotto_score(x, y) for y in weak_supp), Fraction(0))
        assert cap_val <= val

    return {
        "schema": SCHEMA_VERSION,
        "id": "blotto_asymmetric",
        "lean_module": "Uniform.Examples.BlottoAsymmetric",
        "headline_theorems": [
            "Uniform.Examples.BlottoAsymmetric.strong_guarantee_ge_seven_sixths",
            "Uniform.Examples.BlottoAsymmetric.weak_cap_le_seven_sixths",
            "Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_isNash",
            "Uniform.Examples.BlottoAsymmetric.no_pure_nash_equilibrium",
            "Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_isUniformEquilibriumPayoff",
        ],
        "players": ["strong", "weak"],
        "parameters": {
            "fronts": 3,
            "budget_strong": 5,
            "budget_weak": 3,
            "strong_pure_allocations": len(all_strong),
            "weak_pure_allocations": len(all_weak),
        },
        "equilibrium_value": {
            "strong": q_obj(val),
            "weak": q_obj(-val),
        },
        "strategies": {
            "strong_mixed_equilibrium": [
                {"allocation": list(a), "prob": q_obj(w)} for a in strong_supp
            ],
            "weak_mixed_equilibrium": [
                {"allocation": list(a), "prob": q_obj(w)} for a in weak_supp
            ],
        },
        "verdict": {
            "pure_nash_exists": False,
            "mixed_nash_exact": True,
            "strong_win_margin_floor": q_obj(val),
            "uniform_equilibrium_repeated": True,
        },
    }


def build_all_witnesses() -> dict[str, dict[str, Any]]:
    """Build and validate all seven exact-rational example witnesses."""
    builders = [
        build_fearon_witness,
        build_schelling_witness,
        build_blotto_3front_witness,
        build_rubinstein_witness,
        build_alliance_witness,
        build_tariff_witness,
        build_blotto_asymmetric_witness,
    ]
    out: dict[str, dict[str, Any]] = {}
    for builder in builders:
        payload = builder()
        out[f"{payload['id']}.json"] = payload
    return out


def _render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def export_or_check(out_dir: Path, *, check_only: bool) -> dict[str, Any]:
    """Write all witness JSONs + manifest, or verify on-disk files match exactly."""
    witnesses = build_all_witnesses()
    manifest_entries: list[dict[str, Any]] = []
    rendered: dict[str, str] = {}

    for filename in sorted(witnesses):
        payload = witnesses[filename]
        text = _render_json(payload)
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        rendered[filename] = text
        manifest_entries.append(
            {
                "file": filename,
                "id": payload["id"],
                "lean_module": payload["lean_module"],
                "headline_theorems": payload["headline_theorems"],
                "sha256": digest,
            }
        )

    manifest = {
        "schema": SCHEMA_VERSION,
        "lean_toolchain": LEAN_TOOLCHAIN,
        "wafer_state_compatible": True,
        "witness_count": len(manifest_entries),
        "witnesses": manifest_entries,
    }
    rendered["manifest.json"] = _render_json(manifest)

    if check_only:
        mismatches: list[str] = []
        for filename, expected_text in rendered.items():
            path = out_dir / filename
            if not path.is_file():
                mismatches.append(f"missing:{filename}")
            elif path.read_text(encoding="utf-8") != expected_text:
                mismatches.append(f"drift:{filename}")
        return {
            "ok": not mismatches,
            "mode": "check",
            "out_dir": str(out_dir),
            "witness_count": len(manifest_entries),
            "mismatches": mismatches,
        }

    out_dir.mkdir(parents=True, exist_ok=True)
    for filename, text in rendered.items():
        (out_dir / filename).write_text(text, encoding="utf-8", newline="\n")

    return {
        "ok": True,
        "mode": "export",
        "out_dir": str(out_dir),
        "witness_count": len(manifest_entries),
        "files": sorted(rendered.keys()),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify on-disk witness JSONs match deterministic exact-rational output.",
    )
    args = parser.parse_args(argv)

    result = export_or_check(args.output_dir, check_only=args.check)
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
