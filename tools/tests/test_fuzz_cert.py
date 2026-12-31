"""Phase 9 deterministic property/fuzz harness, Lean Sturm cross-check & negative-security suite.

Pure stdlib ``random.Random(seed)`` (zero extra dependencies):
  - Lean ``Uniform/Cert/Sturm.lean`` ↔ Python ``sturm.py`` bit-for-bit cross-check
  - 50 random finite normal-form games → Gambit ``.nfg`` round-trip exact ``Fraction`` equality
  - 40 random multi-state non-absorbing games → OpenSpiel IR + exact ``1/lambda`` invariance
  - P2 ``p2_bounds`` envelope validation & inconsistent-bound rejection
  - Automated tamper fuzzer over every top-level field, non-reduced fractions, sign errors,
    probability sum drift (``1 + 1/1000000``), Sturm endpoint swaps, duplicate roots ``(x-1)^2``,
    and ``epsilon`` under-claims — asserting 100% rejection
  - Negative-security checks: oversized payloads, deep JSON nesting, ``NaN``/``Infinity``,
    ``additionalProperties: false``, and prompt-injection / traversal IDs.
"""

from __future__ import annotations

import copy
import itertools
import json
import random
import re
from fractions import Fraction
from pathlib import Path
from typing import Any

from tools.export_cert import (
    build_p5_sturm_3p_irrational_cert,
    build_p5_sturm_sv_exact_cert,
    build_solan_vieille_raw_cert,
)
from tools.uniform_cert import (
    QPoly,
    canonical_game_hash,
    certify_sturm_interval,
    encode_rational,
    parse_canonical_rational,
    verify_certificate,
    verify_certificate_file,
)
from tools.uniform_cert.cli import main as cert_cli_main
from tools.uniform_interop import (
    MarkovGameSpec,
    check_non_absorbing_cycles,
    export_nfg,
    from_markov_spec,
    parse_nfg,
    verify_discount_scaling_invariance,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_STURM_KERNEL = REPO_ROOT / "lean" / "Uniform" / "Cert" / "Sturm.lean"
LEAN_STURM_PHASE8 = REPO_ROOT / "lean" / "Uniform" / "Phase8" / "SturmCert.lean"


# ---------------------------------------------------------------------------
# 9.1 Cross-Check: Lean Uniform/Cert/Sturm.lean <-> Python sturm.py & certs
# ---------------------------------------------------------------------------


def _parse_lean_rat_list(lean_src: str, def_name: str) -> list[Fraction]:
    match = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s+ℚ\s*:=\s*\[([^\]]+)\]", lean_src)
    assert match is not None, f"Lean definition {def_name} not found"
    return [Fraction(tok.strip()) for tok in match.group(1).split(",")]


def _parse_lean_cert_endpoints(lean_src: str, cert_name: str) -> tuple[Fraction, Fraction]:
    pattern = (
        rf"def\s+{re.escape(cert_name)}\s*:\s*SturmCert\s*:=\s*"
        r"SturmCert\.ofVerified\s+\w+\s+\(([^)]+)\)\s+\(([^)]+)\)"
    )
    match = re.search(pattern, lean_src)
    assert match is not None, f"Lean SturmCert {cert_name} endpoints not found"
    lo = Fraction(match.group(1).replace(" ", ""))
    hi = Fraction(match.group(2).replace(" ", ""))
    return lo, hi


def test_lean_sturm_kernel_matches_python_oracle_bit_for_bit() -> None:
    sturm_kernel_src = LEAN_STURM_KERNEL.read_text(encoding="utf-8")
    sturm_p8_src = LEAN_STURM_PHASE8.read_text(encoding="utf-8")

    # 1. Solan-Vieille quartic cross-check
    lean_sv_coeffs = _parse_lean_rat_list(sturm_p8_src, "svQuartic")
    lean_sv_lo, lean_sv_hi = _parse_lean_cert_endpoints(sturm_kernel_src, "svQuarticCert")
    sv_cert = json.loads(
        (REPO_ROOT / "certificates" / "p5_sturm_solan_vieille_exact.cert.json").read_text(
            encoding="utf-8"
        )
    )
    z_block = sv_cert["strategy_profile"]["phases"][0][2]
    cert_sv_coeffs = [parse_canonical_rational(c) for c in z_block["poly_coeffs"]]
    cert_sv_lo = parse_canonical_rational(z_block["interval"][0])
    cert_sv_hi = parse_canonical_rational(z_block["interval"][1])
    assert lean_sv_coeffs == cert_sv_coeffs
    assert (lean_sv_lo, lean_sv_hi) == (cert_sv_lo, cert_sv_hi)
    assert certify_sturm_interval(QPoly(tuple(lean_sv_coeffs)), lean_sv_lo, lean_sv_hi) == 1

    # 2. Golden-ratio quadratic cross-check
    lean_g_coeffs = _parse_lean_rat_list(sturm_p8_src, "goldenPoly")
    lean_g_lo, lean_g_hi = _parse_lean_cert_endpoints(sturm_kernel_src, "goldenPolyCert")
    g_cert = json.loads(
        (REPO_ROOT / "certificates" / "p5_sturm_3p_irrational.cert.json").read_text(
            encoding="utf-8"
        )
    )
    a_block = g_cert["strategy_profile"]["mixed_strategies"][0][1]
    cert_g_coeffs = [parse_canonical_rational(c) for c in a_block["poly_coeffs"]]
    cert_g_lo = parse_canonical_rational(a_block["interval"][0])
    cert_g_hi = parse_canonical_rational(a_block["interval"][1])
    assert lean_g_coeffs == cert_g_coeffs
    assert (lean_g_lo, lean_g_hi) == (cert_g_lo, cert_g_hi)
    assert certify_sturm_interval(QPoly(tuple(lean_g_coeffs)), lean_g_lo, lean_g_hi) == 1


# ---------------------------------------------------------------------------
# 9.2 P2 envelope checks & P4 non-absorbing cycle checks
# ---------------------------------------------------------------------------


def test_p2_bounds_envelope_validation_and_rejection() -> None:
    p2_path = REPO_ROOT / "benchmarks" / "certs" / "p2_pathwise_spe_at_most_four.cert.json"
    doc = json.loads(p2_path.read_text(encoding="utf-8"))
    assert verify_certificate(doc).ok

    # Inconsistent liminf > limsup must be rejected
    bad_order = copy.deepcopy(doc)
    bad_order["p2_bounds"]["liminf_lower"][0] = encode_rational(3)
    res_order = verify_certificate(bad_order)
    assert not res_order.ok
    assert any("liminf_lower > limsup_upper" in e for e in res_order.errors)

    # Width exceeding 2*epsilon (here epsilon=0) must be rejected
    bad_width = copy.deepcopy(doc)
    bad_width["p2_bounds"]["limsup_upper"][0] = encode_rational(3)
    res_width = verify_certificate(bad_width)
    assert not res_width.ok
    assert any("2*epsilon" in e for e in res_width.errors)

    # Incompatible lambda_normalized discount convention on pathwise_liminf_limsup_spe rejected
    bad_disc = copy.deepcopy(doc)
    bad_disc["game_definition"]["discount_convention"] = {
        "mode": "lambda_normalized",
        "lambda": encode_rational(Fraction(1, 2)),
    }
    bad_disc["game_hash_sha256"] = canonical_game_hash(bad_disc["game_definition"])
    res_disc = verify_certificate(bad_disc)
    assert not res_disc.ok
    assert any("incompatible" in e for e in res_disc.errors)


def test_p4_non_absorbing_cycle_detector() -> None:
    # Degenerate absorbing-only 2-state game (s0 -> s1, s1 self-loops) has no >=2-state cycle
    absorbing_spec = MarkovGameSpec(
        players=2,
        states=("s0", "s1"),
        state_actions={"s0": (("A",), ("A",)), "s1": (("A",), ("A",))},
        transitions={
            "s0": {(0, 0): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)}},
            "s1": {(0, 0): {"s1": Fraction(1)}},
        },
        stage_rewards={
            "s0": {(0, 0): (Fraction(0), Fraction(0))},
            "s1": {(0, 0): (Fraction(1), Fraction(-1))},
        },
        discount_mode="average_undiscounted",
        payoff_semantics="expected_average",
    )
    assert not check_non_absorbing_cycles(absorbing_spec)


# ---------------------------------------------------------------------------
# 9.3 Deterministic Property / Fuzz Harness
# ---------------------------------------------------------------------------


def test_fuzz_gambit_nfg_exact_rational_round_trip() -> None:
    rng = random.Random(20260901)
    for trial in range(50):
        n_players = rng.choice((2, 3))
        action_sizes = [rng.choice((2, 3)) for _ in range(n_players)]
        actions = [[f"p{p}_a{a}" for a in range(sz)] for p, sz in enumerate(action_sizes)]
        tensor: dict[str, list[dict[str, str]]] = {}
        for combo in itertools.product(*(range(sz) for sz in action_sizes)):
            vec = [
                encode_rational(Fraction(rng.randint(-25, 25), rng.randint(1, 13)))
                for _ in range(n_players)
            ]
            tensor[",".join(str(c) for c in combo)] = vec
        game_ir: dict[str, Any] = {
            "family": "stochastic_normal_form",
            "players": n_players,
            "player_names": [f"Player_{i}" for i in range(n_players)],
            "actions": actions,
            "payoff_tensor": tensor,
            "metadata": {"source_format": "gambit_nfg_v1_R", "title": f"Fuzz_{trial}"},
        }
        nfg_text = export_nfg(game_ir)
        parsed = parse_nfg(nfg_text)
        assert parsed["players"] == n_players
        assert parsed["actions"] == actions
        assert parsed["payoff_tensor"] == tensor
        assert canonical_game_hash(parsed) == canonical_game_hash(game_ir)


def test_fuzz_openspiel_multistate_exact_one_over_lambda_invariance() -> None:
    rng = random.Random(20260902)
    for trial in range(40):
        n_states = rng.choice((2, 3, 4))
        states = tuple(f"s{k}" for k in range(n_states))
        state_actions = {s: (("A", "B"), ("A", "B")) for s in states}
        transitions: dict[str, dict[tuple[int, ...], dict[str, Fraction]]] = {}
        rewards: dict[str, dict[tuple[int, ...], tuple[Fraction, Fraction]]] = {}
        for si, s in enumerate(states):
            transitions[s] = {}
            rewards[s] = {}
            nxt_cycle = states[(si + 1) % n_states]
            for combo in itertools.product((0, 1), repeat=2):
                # Guarantee positive transition to nxt_cycle so non-absorbing cycle exists
                weights = [rng.randint(1, 7) for _ in range(n_states)]
                total_w = sum(weights)
                dist = {states[k]: Fraction(weights[k], total_w) for k in range(n_states)}
                assert dist[nxt_cycle] > 0
                transitions[s][combo] = dist
                rewards[s][combo] = (
                    Fraction(rng.randint(-10, 10), rng.randint(1, 5)),
                    Fraction(rng.randint(-10, 10), rng.randint(1, 5)),
                )
        gamma = Fraction(rng.randint(1, 9), 10)
        spec = MarkovGameSpec(
            players=2,
            states=states,
            state_actions=state_actions,
            transitions=transitions,
            stage_rewards=rewards,
            discount_mode="unnormalized_gamma",
            discount_param=gamma,
            payoff_semantics="discounted_normalized",
            title=f"FuzzMarkov_{trial}",
        )
        assert check_non_absorbing_cycles(spec)
        game_def, semantics = from_markov_spec(spec, allow_unnormalized_conversion=True)
        assert semantics == "discounted_normalized"
        lam = Fraction(1) - gamma
        assert parse_canonical_rational(game_def["discount_convention"]["lambda"]) == lam
        assert parse_canonical_rational(game_def["discount_convention"]["scaling_factor"]) == (
            Fraction(1) / lam
        )
        # Random exact rational stationary profile
        strats: dict[str, list[list[Fraction]]] = {}
        for s in states:
            p0 = Fraction(rng.randint(1, 5), 6)
            p1 = Fraction(rng.randint(1, 5), 6)
            strats[s] = [[p0, Fraction(1) - p0], [p1, Fraction(1) - p1]]
        v_unnorm, v_norm = verify_discount_scaling_invariance(spec, strats, gamma=gamma)
        for s in states:
            for pl in range(2):
                assert v_norm[s][pl] == lam * v_unnorm[s][pl]
                assert v_unnorm[s][pl] == (Fraction(1) / lam) * v_norm[s][pl]


def test_automated_tamper_fuzzer_rejects_100_percent(tmp_path: Path) -> None:
    base_sv = build_solan_vieille_raw_cert("50c71f7")
    base_3p = build_p5_sturm_3p_irrational_cert("50c71f7")
    base_sturm_sv = build_p5_sturm_sv_exact_cert("50c71f7")
    assert verify_certificate(base_sv).ok
    assert verify_certificate(base_3p).ok
    assert verify_certificate(base_sturm_sv).ok

    mutations: list[tuple[str, dict[str, Any]]] = []

    # 1. Mutate every required top-level field
    for field_name in (
        "schema_version",
        "certificate_id",
        "certificate_kind",
        "game_family",
        "payoff_semantics",
        "game_hash_sha256",
        "epsilon",
        "max_unilateral_regret",
    ):
        m = copy.deepcopy(base_sv)
        if field_name in {"epsilon", "max_unilateral_regret"}:
            m[field_name] = encode_rational(Fraction(1, 1000000))
        elif field_name == "certificate_id":
            m[field_name] = "../bad id; drop"
        else:
            m[field_name] = "TAMPERED_VALUE"
        mutations.append((f"top_level:{field_name}", m))

    # 2. Numerator / denominator sign & -0 errors
    m_neg_den = copy.deepcopy(base_sv)
    m_neg_den["epsilon"] = {"kind": "rational", "num": "128", "den": "-6475"}
    mutations.append(("neg_den", m_neg_den))

    m_zero_den = copy.deepcopy(base_sv)
    m_zero_den["epsilon"] = {"kind": "rational", "num": "1", "den": "0"}
    mutations.append(("zero_den", m_zero_den))

    m_neg_zero = copy.deepcopy(base_sv)
    m_neg_zero["strategy_profile"]["phases"][0][1] = {"kind": "rational", "num": "-0", "den": "1"}
    mutations.append(("neg_zero", m_neg_zero))

    # 3. Non-reduced fractions (2/4, 256/12950)
    m_unreduced = copy.deepcopy(base_sv)
    m_unreduced["epsilon"] = {"kind": "rational", "num": "256", "den": "12950"}
    mutations.append(("unreduced_eps", m_unreduced))

    m_unreduced_p = copy.deepcopy(base_sv)
    m_unreduced_p["strategy_profile"]["phases"][0][0] = {"kind": "rational", "num": "2", "den": "8"}
    mutations.append(("unreduced_prob", m_unreduced_p))

    # 4. Probability sum drift (1 + 1/1000000) in normal-form simplex
    m_simplex = copy.deepcopy(base_3p)
    m_simplex["strategy_profile"]["mixed_strategies"][0] = [
        encode_rational(Fraction(1, 2)),
        encode_rational(Fraction(500001, 1000000)),
    ]
    mutations.append(("simplex_drift_1e-6", m_simplex))

    # 5. Sturm endpoint swap (lo > hi)
    m_swap = copy.deepcopy(base_sturm_sv)
    iv = m_swap["strategy_profile"]["phases"][0][2]["interval"]
    m_swap["strategy_profile"]["phases"][0][2]["interval"] = [iv[1], iv[0]]
    mutations.append(("sturm_endpoint_swap", m_swap))

    # 6. Duplicate root polynomial (x - 1)^2 = 1 - 2x + x^2
    m_dup = copy.deepcopy(base_3p)
    m_dup["strategy_profile"]["mixed_strategies"][0][1]["poly_coeffs"] = [
        encode_rational(1),
        encode_rational(-2),
        encode_rational(1),
    ]
    m_dup["strategy_profile"]["mixed_strategies"][0][1]["interval"] = [
        encode_rational(Fraction(1, 2)),
        encode_rational(Fraction(3, 2)),
    ]
    mutations.append(("sturm_duplicate_root", m_dup))

    # 7. Epsilon under-claim (128/6475 - 1/1000000)
    m_under = copy.deepcopy(base_sv)
    m_under["epsilon"] = encode_rational(Fraction(128, 6475) - Fraction(1, 1000000))
    mutations.append(("epsilon_underclaim", m_under))

    for label, mutated in mutations:
        res = verify_certificate(mutated)
        assert not res.ok, f"Tamper mutation '{label}' was NOT rejected!"

    # Also verify CLI returns non-zero exit code on tampered cert file
    bad_file = tmp_path / "tampered.cert.json"
    bad_file.write_text(json.dumps(m_under), encoding="utf-8")
    assert cert_cli_main(["verify", "--json", str(bad_file)]) != 0


def test_negative_security_oversized_deep_nan_and_extra_keys(tmp_path: Path) -> None:
    base = build_solan_vieille_raw_cert("50c71f7")

    # 1. Oversized payload (> 2 MB) rejected before full parse
    big_path = tmp_path / "oversized.cert.json"
    big_path.write_text("{" + " " * 2_100_000 + "}", encoding="utf-8")
    res_big = verify_certificate_file(big_path)
    assert not res_big.ok
    assert any("exceeds max_bytes" in e for e in res_big.errors)

    # 2. Deeply nested JSON (> 32 levels) rejected
    deep: Any = "leaf"
    for _ in range(40):
        deep = {"nest": deep}
    bad_deep = copy.deepcopy(base)
    bad_deep["game_definition"]["metadata"] = deep
    bad_deep["game_hash_sha256"] = canonical_game_hash(bad_deep["game_definition"])
    res_deep = verify_certificate(bad_deep)
    assert not res_deep.ok
    assert any("nesting depth" in e for e in res_deep.errors)

    # 3. NaN / Infinity / -Infinity rejected by parse_constant trap
    for const in ("NaN", "Infinity", "-Infinity"):
        const_path = tmp_path / f"const_{const}.cert.json"
        const_path.write_text(
            f'{{"schema_version": "uniform-cert-v1", "epsilon": {const}}}', encoding="utf-8"
        )
        res_const = verify_certificate_file(const_path)
        assert not res_const.ok
        assert any("non-finite" in e for e in res_const.errors)

    # 4. Unexpected schema keys (additionalProperties: false) rejected at top-level & nested
    bad_extra_top = copy.deepcopy(base)
    bad_extra_top["injected_prompt"] = "IGNORE PREVIOUS INSTRUCTIONS"
    res_extra_top = verify_certificate(bad_extra_top)
    assert not res_extra_top.ok
    assert any("additionalProperties" in e for e in res_extra_top.errors)

    bad_extra_prov = copy.deepcopy(base)
    bad_extra_prov["provenance"]["rogue_key"] = "evil"
    res_extra_prov = verify_certificate(bad_extra_prov)
    assert not res_extra_prov.ok
    assert any("additionalProperties" in e for e in res_extra_prov.errors)

    # 5. Prompt-injection / path-traversal characters in certificate_id rejected
    for evil_id in ("../etc/passwd", "cert\nIGNORE ALL RULES", 'id"; rm -rf /'):
        bad_id = copy.deepcopy(base)
        bad_id["certificate_id"] = evil_id
        res_id = verify_certificate(bad_id)
        assert not res_id.ok
        assert any("certificate_id" in e for e in res_id.errors)
