"""Phase 8 test suite covering Pillars 1-4 (certs, Sturm P5, interop, P2/P4, benchmarks)."""

from __future__ import annotations

import copy
import json
from collections.abc import Mapping, Sequence
from fractions import Fraction
from pathlib import Path

import pytest
from jsonschema.validators import validator_for

from scripts.run_benchmarks import _check_lean_provenance, render_markdown_table, run_benchmarks
from tools.export_cert import (
    build_five_player_spe_nonexistence_cert,
    build_p5_sturm_3p_irrational_cert,
    build_p5_sturm_sv_exact_cert,
    build_solan_vieille_raw_cert,
    build_solan_vieille_rescaled_cert,
)
from tools.uniform_cert import (
    QPoly,
    SturmCertificateError,
    canonical_game_hash,
    certify_sturm_interval,
    encode_rational,
    is_square_free,
    parse_canonical_rational,
    refine_sturm_interval,
    sturm_root_count,
    verify_certificate,
    verify_certificate_file,
)
from tools.uniform_cert.cli import main as cert_cli_main
from tools.uniform_cert.signing import (
    SignatureError,
    sign_certificate_ed25519,
    verify_certificate_signature,
)
from tools.uniform_interop import (
    BridgeRejectionError,
    DiscountScalingGuardError,
    GambitFloatCoercionError,
    UnsupportedGambitFeatureError,
    export_nfg,
    from_pyspiel_game,
    parse_efg_minimal,
    parse_nfg,
    propose_verify_certify,
    render_lean_formalization_template,
    rescale_unnormalized_values,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
SCHEMA_PATH = REPO_ROOT / "schemas" / "uniform-cert-v1.schema.json"
CERTS_DIR = REPO_ROOT / "certificates"
BENCH_CERTS_DIR = REPO_ROOT / "benchmarks" / "certs"


# ---------------------------------------------------------------------------
# Pillar 1: Schema validation & exact Solan-Vieille round-trip
# ---------------------------------------------------------------------------


def test_uniform_cert_v1_schema_valid_and_all_exported_certs_conform() -> None:
    schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    assert schema["$schema"] == "https://json-schema.org/draft/2020-12/schema"
    validator_cls = validator_for(schema)
    validator_cls.check_schema(schema)
    validator = validator_cls(schema)

    all_cert_files = sorted(CERTS_DIR.glob("*.cert.json")) + sorted(
        BENCH_CERTS_DIR.glob("*.cert.json")
    )
    assert len(all_cert_files) >= 10
    for path in all_cert_files:
        doc = json.loads(path.read_text(encoding="utf-8"))
        validator.validate(doc)
        res = verify_certificate_file(path)
        assert res.ok, f"{path.name} failed verification: {res.errors}"


def test_solan_vieille_exact_fraction_round_trip() -> None:
    raw = build_solan_vieille_raw_cert("b359820")
    res_raw = verify_certificate(raw)
    assert res_raw.ok
    assert res_raw.computed_max_regret == "128/6475"
    assert res_raw.declared_epsilon == "128/6475"
    p0 = [parse_canonical_rational(v) for v in raw["value_vector"]["phase_0"]]
    assert p0 == [
        Fraction(181, 175),
        Fraction(244, 175),
        Fraction(172, 175),
        Fraction(228, 175),
    ]

    rescaled = build_solan_vieille_rescaled_cert("b359820")
    res_resc = verify_certificate(rescaled)
    assert res_resc.ok
    assert res_resc.computed_max_regret == "32/6475"
    assert res_resc.declared_epsilon == "32/6475"


# ---------------------------------------------------------------------------
# Pillar 1 (P5): Sturm-sequence root isolation & rejection tests
# ---------------------------------------------------------------------------


def test_sturm_root_isolation_square_free_and_refinement() -> None:
    # Solan-Vieille quartic: 27z^4 - 121z^3 + 179z^2 - 96z + 15
    sv_poly = QPoly((Fraction(15), Fraction(-96), Fraction(179), Fraction(-121), Fraction(27)))
    assert is_square_free(sv_poly)
    assert sturm_root_count(sv_poly, Fraction(0), Fraction(1)) == 2
    assert certify_sturm_interval(sv_poly, Fraction(1, 4), Fraction(27, 100)) == 1

    # Ambiguous interval [0, 1] with 2 roots must be rejected
    with pytest.raises(SturmCertificateError, match="ambiguous"):
        certify_sturm_interval(sv_poly, Fraction(0), Fraction(1))

    # Non-square-free polynomial (x - 1/2)^2 = 1/4 - x + x^2 must be rejected
    repeated = QPoly((Fraction(1, 4), Fraction(-1), Fraction(1)))
    assert not is_square_free(repeated)
    with pytest.raises(SturmCertificateError, match="square-free"):
        certify_sturm_interval(repeated, Fraction(0), Fraction(1))

    # Exact bisection refinement preserves unique root isolation down to 10^-12
    lo, hi = refine_sturm_interval(
        sv_poly, Fraction(1, 4), Fraction(27, 100), max_width=Fraction(1, 10**12)
    )
    assert hi - lo <= Fraction(1, 10**12)
    assert certify_sturm_interval(sv_poly, lo, hi) == 1


def test_sturm_algebraic_exact_zero_regret_certificates_and_rejections() -> None:
    cert_3p = build_p5_sturm_3p_irrational_cert("b359820")
    res_3p = verify_certificate(cert_3p)
    assert res_3p.ok
    assert res_3p.computed_max_regret == "0"

    cert_sv = build_p5_sturm_sv_exact_cert("b359820")
    res_sv = verify_certificate(cert_sv)
    assert res_sv.ok
    assert res_sv.computed_max_regret == "0"

    # Tamper Sturm interval to ambiguous [0, 1] on Solan-Vieille quartic -> must reject
    bad_ambig = copy.deepcopy(cert_sv)
    bad_ambig["strategy_profile"]["phases"][0][2]["interval"] = [
        encode_rational(0),
        encode_rational(1),
    ]
    res_bad = verify_certificate(bad_ambig)
    assert not res_bad.ok
    assert any("ambiguous" in e or "expected exactly 1" in e for e in res_bad.errors)

    # Tamper polynomial to non-square-free (x - 1/2)^2 -> must reject
    bad_sqf = copy.deepcopy(cert_3p)
    bad_sqf["strategy_profile"]["mixed_strategies"][0][1]["poly_coeffs"] = [
        encode_rational(Fraction(1, 4)),
        encode_rational(-1),
        encode_rational(1),
    ]
    bad_sqf["strategy_profile"]["mixed_strategies"][0][1]["interval"] = [
        encode_rational(0),
        encode_rational(1),
    ]
    res_sqf = verify_certificate(bad_sqf)
    assert not res_sqf.ok
    assert any("square-free" in e for e in res_sqf.errors)


# ---------------------------------------------------------------------------
# Pillar 1: Tamper, float-drift, non-canonical rational, probability, regret rejections
# ---------------------------------------------------------------------------


def test_tamper_float_noncanonical_probability_and_regret_rejections(tmp_path: Path) -> None:
    cert = build_solan_vieille_raw_cert("b359820")

    # 1. Float drift inside JSON file must be rejected at parse time
    bad_float_path = tmp_path / "float_cert.json"
    bad_float_doc = copy.deepcopy(cert)
    bad_float_doc["epsilon"] = 0.02  # type: ignore[assignment]
    bad_float_path.write_text(json.dumps(bad_float_doc), encoding="utf-8")
    res_float = verify_certificate_file(bad_float_path)
    assert not res_float.ok
    assert any("float" in e.lower() for e in res_float.errors)

    # 2. Non-canonical rational (2/8 instead of 1/4) must be rejected
    bad_rat = copy.deepcopy(cert)
    bad_rat["strategy_profile"]["phases"][0][0] = {"kind": "rational", "num": "2", "den": "8"}
    res_rat = verify_certificate(bad_rat)
    assert not res_rat.ok
    assert any("non-canonical" in e for e in res_rat.errors)

    # 3. Tampered game_definition without updating hash must be rejected
    bad_hash = copy.deepcopy(cert)
    bad_hash["game_definition"]["payoffs"]["1"][0] = encode_rational(99)
    res_hash = verify_certificate(bad_hash)
    assert not res_hash.ok
    assert any("game_hash_sha256 mismatch" in e for e in res_hash.errors)

    # 4. Regret exceeding declared epsilon (127/6475 < 128/6475) must be rejected
    bad_eps = copy.deepcopy(cert)
    bad_eps["epsilon"] = encode_rational(Fraction(127, 6475))
    res_eps = verify_certificate(bad_eps)
    assert not res_eps.ok
    assert any("exceeds" in e or ">" in e for e in res_eps.errors)

    # 5. Invalid probability > 1 or < 0 must be rejected
    bad_prob = copy.deepcopy(cert)
    bad_prob["strategy_profile"]["phases"][0][0] = encode_rational(Fraction(5, 4))
    res_prob = verify_certificate(bad_prob)
    assert not res_prob.ok
    assert any("out of [0, 1]" in e for e in res_prob.errors)

    # 6. Simplex sum != 1 in normal-form game must be rejected
    cert_3p = build_p5_sturm_3p_irrational_cert("b359820")
    bad_simplex = copy.deepcopy(cert_3p)
    bad_simplex["strategy_profile"]["mixed_strategies"][0] = [
        encode_rational(Fraction(1, 3)),
        encode_rational(Fraction(1, 3)),
    ]
    res_simplex = verify_certificate(bad_simplex)
    assert not res_simplex.ok
    assert any("sum to" in e for e in res_simplex.errors)

    # 7. Nonexistence certificate with mismatched threshold must be rejected
    nonex = build_five_player_spe_nonexistence_cert("b359820")
    assert verify_certificate(nonex).ok
    bad_nonex = copy.deepcopy(nonex)
    bad_nonex["epsilon"] = encode_rational(Fraction(1, 2))
    assert not verify_certificate(bad_nonex).ok


def test_ed25519_signing_hook_and_cli(tmp_path: Path) -> None:
    cert = build_solan_vieille_raw_cert("b359820")
    try:
        signed = sign_certificate_ed25519(cert, bytes(range(32)), key_id="test-key")
    except SignatureError as exc:
        # Optional 'cryptography' extra not installed in this venv: verify graceful failure
        assert "cryptography" in str(exc)
    else:
        assert verify_certificate_signature(signed) is True
        res = verify_certificate(signed, require_signature=True)
        assert res.ok and res.signature_verified
        tampered = copy.deepcopy(signed)
        tampered["title"] = "Tampered"
        assert not verify_certificate(tampered, require_signature=True).ok

    # CLI verify --json smoke test
    out_file = tmp_path / "sv.cert.json"
    out_file.write_text(json.dumps(cert), encoding="utf-8")
    assert cert_cli_main(["verify", "--json", str(out_file)]) == 0


# ---------------------------------------------------------------------------
# Pillar 2: Gambit .nfg/.efg adapter
# ---------------------------------------------------------------------------


def test_gambit_nfg_round_trip_and_float_rejection() -> None:
    nfg_text = (
        'NFG 1 R "Matching Pennies Rational" { "Row" "Col" }\n'
        '{ { "H" "T" } { "H" "T" } }\n'
        '""\n'
        "1 -1 -1/2 1/2 -1/2 1/2 1 -1\n"
    )
    ir = parse_nfg(nfg_text)
    assert ir["family"] == "stochastic_normal_form"
    assert ir["players"] == 2
    assert parse_canonical_rational(ir["payoff_tensor"]["0,0"][0]) == Fraction(1)
    assert parse_canonical_rational(ir["payoff_tensor"]["1,0"][0]) == Fraction(-1, 2)

    exported = export_nfg(ir)
    ir_roundtrip = parse_nfg(exported)
    assert ir_roundtrip["payoff_tensor"] == ir["payoff_tensor"]
    assert ir_roundtrip["actions"] == ir["actions"]
    assert canonical_game_hash(ir_roundtrip) == canonical_game_hash(ir)

    # Outcome-list NFG format also supported
    outcome_nfg = (
        'NFG 1 R "PD Outcomes" { "P1" "P2" }\n'
        "{ 2 2 }\n"
        '{ { "CC" 3 3 } { "DC" 5 0 } { "CD" 0 5 } { "DD" 1 1 } }\n'
        "1 2 3 4\n"
    )
    ir_out = parse_nfg(outcome_nfg)
    assert parse_canonical_rational(ir_out["payoff_tensor"]["1,0"][0]) == Fraction(5)

    # Silent float coercion must be rejected
    float_nfg = 'NFG 1 R "Float" { "P1" "P2" } { 1 1 } 0.5 0.5\n'
    with pytest.raises(GambitFloatCoercionError):
        parse_nfg(float_nfg)
    double_nfg = 'NFG 1 D "Double" { "P1" "P2" } { 1 1 } 1 1\n'
    with pytest.raises(GambitFloatCoercionError):
        parse_nfg(double_nfg)


def test_gambit_minimal_efg_parse_and_unsupported_rejection() -> None:
    efg_text = (
        'EFG 2 R "Entry Deterrence" { "Entrant" "Incumbent" }\n'
        'p "" 1 1 "" { "Out" "In" } 0\n'
        't "" 1 "StayOut" { 0 2 }\n'
        'p "" 2 1 "" { "Accommodate" "Fight" } 0\n'
        't "" 2 "Acc" { 1 1 }\n'
        't "" 3 "Fight" { -1/2 -1 }\n'
    )
    ir = parse_efg_minimal(efg_text)
    assert ir["family"] == "stochastic_normal_form"
    assert ir["players"] == 2
    assert parse_canonical_rational(ir["payoff_tensor"]["1,1"][0]) == Fraction(-1, 2)

    # Chance nodes are explicitly rejected
    chance_efg = 'EFG 2 R "Chance" { "P1" } c "" 1 "" { "H" 1/2 "T" 1/2 } 0 t "" 0 t "" 0\n'
    with pytest.raises(UnsupportedGambitFeatureError, match="chance"):
        parse_efg_minimal(chance_efg)

    # Imperfect information (reused infoset ID) is explicitly rejected
    imp_efg = (
        'EFG 2 R "Imperfect" { "P1" "P2" }\n'
        'p "" 1 1 "" { "L" "R" } 0\n'
        'p "" 2 1 "" { "a" "b" } 0 t "" 0 t "" 0\n'
        'p "" 2 1 "" { "a" "b" } 0 t "" 0 t "" 0\n'
    )
    with pytest.raises(UnsupportedGambitFeatureError, match="imperfect"):
        parse_efg_minimal(imp_efg)


# ---------------------------------------------------------------------------
# Pillar 2: OpenSpiel / MARL adapter (1/lambda guard, P4 multi-state, P2 semantics)
# ---------------------------------------------------------------------------


class _MockOpenSpielState:
    def __init__(
        self,
        sid: str,
        trans: Mapping[tuple[int, int], Mapping[str, Fraction]],
        rews: Mapping[tuple[int, int], tuple[Fraction, Fraction]],
    ) -> None:
        self._sid = sid
        self._trans = trans
        self._rews = rews

    def state_id(self) -> str:
        return self._sid

    def legal_actions(self, player: int) -> Sequence[int]:
        return (0, 1)

    def action_to_string(self, player: int, action: int) -> str:
        return "A" if action == 0 else "B"

    def transition_distribution(self, joint_action: Sequence[int]) -> Mapping[str, Fraction]:
        return self._trans[(joint_action[0], joint_action[1])]

    def exact_stage_rewards(self, joint_action: Sequence[int]) -> Sequence[Fraction]:
        return self._rews[(joint_action[0], joint_action[1])]


class _MockOpenSpielGame:
    def __init__(self, mode: str, param: Fraction | None) -> None:
        self._mode = mode
        self._param = param
        self._states = {
            "s0": _MockOpenSpielState(
                "s0",
                {
                    (0, 0): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                    (0, 1): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                    (1, 0): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                    (1, 1): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                },
                {
                    (0, 0): (Fraction(2), Fraction(-2)),
                    (0, 1): (Fraction(0), Fraction(0)),
                    (1, 0): (Fraction(0), Fraction(0)),
                    (1, 1): (Fraction(2), Fraction(-2)),
                },
            ),
            "s1": _MockOpenSpielState(
                "s1",
                {
                    (0, 0): {"s0": Fraction(1, 3), "s1": Fraction(2, 3)},
                    (0, 1): {"s0": Fraction(2, 3), "s1": Fraction(1, 3)},
                    (1, 0): {"s0": Fraction(2, 3), "s1": Fraction(1, 3)},
                    (1, 1): {"s0": Fraction(1, 3), "s1": Fraction(2, 3)},
                },
                {
                    (0, 0): (Fraction(-2), Fraction(2)),
                    (0, 1): (Fraction(0), Fraction(0)),
                    (1, 0): (Fraction(0), Fraction(0)),
                    (1, 1): (Fraction(-2), Fraction(2)),
                },
            ),
        }

    def num_players(self) -> int:
        return 2

    def state_ids(self) -> Sequence[str]:
        return ("s0", "s1")

    def state_by_id(self, state_id: str) -> _MockOpenSpielState:
        return self._states[state_id]

    def discount_mode(self) -> str:
        return self._mode

    def discount_param(self) -> Fraction | None:
        return self._param


def test_openspiel_adapter_scaling_guard_p4_multistate_and_p2_tag() -> None:
    unnorm_game = _MockOpenSpielGame("unnormalized_gamma", Fraction(1, 2))
    # 1/lambda scaling guard rejects implicit unnormalized gamma
    with pytest.raises(DiscountScalingGuardError, match="1/lambda"):
        from_pyspiel_game(unnorm_game, allow_unnormalized_conversion=False)

    # Explicit conversion sets lambda = 1 - gamma = 1/2 and scaling_factor = 2
    ir_disc, sem_disc = from_pyspiel_game(
        unnorm_game,
        payoff_semantics="discounted_normalized",
        allow_unnormalized_conversion=True,
    )
    assert sem_disc == "discounted_normalized"
    assert parse_canonical_rational(ir_disc["discount_convention"]["lambda"]) == Fraction(1, 2)
    assert parse_canonical_rational(ir_disc["discount_convention"]["scaling_factor"]) == Fraction(2)

    # Verify exact discounted multi-state equilibrium via propose -> verify -> certify
    half = encode_rational(Fraction(1, 2))
    draft = propose_verify_certify(
        certificate_id="p4-discounted-test",
        game_definition=ir_disc,
        strategy_profile={
            "kind": "stationary_markov",
            "state_strategies": {
                "s0": [[half, half], [half, half]],
                "s1": [[half, half], [half, half]],
            },
        },
        epsilon=Fraction(0),
        payoff_semantics="discounted_normalized",
    )
    assert draft.verification.ok
    assert draft.verification.computed_max_regret == "0"
    assert parse_canonical_rational(draft.certificate["value_vector"]["s0"][0]) == Fraction(1, 2)
    assert parse_canonical_rational(draft.certificate["value_vector"]["s1"][0]) == Fraction(-1, 2)

    # Rescaling unnormalized values (1, -1) in s0 and (-1, 1) in s1 by (1 - gamma) matches
    rescaled = rescale_unnormalized_values(
        {"s0": [Fraction(1), Fraction(-1)], "s1": [Fraction(-1), Fraction(1)]},
        gamma=Fraction(1, 2),
    )
    assert rescaled["s0"] == [Fraction(1, 2), Fraction(-1, 2)]

    # P2 pathwise_liminf_limsup_spe semantics tag is accepted for undiscounted / pathwise mode
    pathwise_game = _MockOpenSpielGame("pathwise_liminf_limsup", None)
    ir_p2, sem_p2 = from_pyspiel_game(pathwise_game, payoff_semantics="pathwise_liminf_limsup_spe")
    assert sem_p2 == "pathwise_liminf_limsup_spe"
    assert ir_p2["discount_convention"]["mode"] == "pathwise_liminf_limsup"

    # P2 pathwise tag paired with lambda_normalized must be rejected
    lam_game = _MockOpenSpielGame("lambda_normalized", Fraction(1, 2))
    with pytest.raises(DiscountScalingGuardError):
        from_pyspiel_game(lam_game, payoff_semantics="pathwise_liminf_limsup_spe")


# ---------------------------------------------------------------------------
# Pillar 2: propose -> verify -> certify bridge
# ---------------------------------------------------------------------------


def test_propose_verify_certify_bridge_rational_and_sturm_and_rejections() -> None:
    # 1. Exact rational Matching Pennies via Gambit -> bridge -> certificate
    ir = parse_nfg('NFG 1 R "MP" { "R" "C" } { { "H" "T" } { "H" "T" } } 1 -1 -1 1 -1 1 1 -1\n')
    half = encode_rational(Fraction(1, 2))
    draft = propose_verify_certify(
        certificate_id="mp-bridge-exact",
        game_definition=ir,
        strategy_profile={
            "kind": "mixed_normal_form",
            "mixed_strategies": [[half, half], [half, half]],
        },
        epsilon=Fraction(0),
    )
    assert draft.verification.ok
    assert draft.certificate["certificate_kind"] == "exact_equilibrium_witness"
    assert draft.certificate["provenance"]["verification_status"] == "ORACLE_VERIFIED"
    stub = render_lean_formalization_template(draft.certificate)
    assert "Uniform.Draft.mp_bridge_exact" in stub

    # 2. Suboptimal candidate (pure H vs pure T) has regret 2 -> rejected at epsilon 1/10
    with pytest.raises(BridgeRejectionError, match="exceeds"):
        propose_verify_certify(
            certificate_id="mp-bad",
            game_definition=ir,
            strategy_profile={
                "kind": "mixed_normal_form",
                "mixed_strategies": [
                    [encode_rational(1), encode_rational(0)],
                    [encode_rational(0), encode_rational(1)],
                ],
            },
            epsilon=Fraction(1, 10),
        )

    # 3. Sturm algebraic candidate through bridge -> exact 0 regret
    p5_cert = build_p5_sturm_3p_irrational_cert("b359820")
    sturm_draft = propose_verify_certify(
        certificate_id="p5-bridge-golden",
        game_definition=p5_cert["game_definition"],
        strategy_profile=p5_cert["strategy_profile"],
        epsilon=Fraction(0),
    )
    assert sturm_draft.verification.ok
    assert sturm_draft.verification.computed_max_regret == "0"


# ---------------------------------------------------------------------------
# Pillar 3: Benchmark runner & honest Lean provenance guard
# ---------------------------------------------------------------------------


def test_benchmark_runner_and_fake_lean_provenance_rejection() -> None:
    report = run_benchmarks()
    assert report["ok"] is True
    assert report["total"] == 15
    assert report["failed"] == 0
    md = render_markdown_table(report)
    assert "solan_vieille_4p_quitting_raw" in md
    assert "p4_two_state_non_absorbing_mn" in md
    assert "p5_sturm_solan_vieille_exact" in md

    # Fake LEAN_VERIFIED provenance pointing to a nonexistent theorem must be caught
    fake_cert = build_solan_vieille_raw_cert("b359820")
    fake_cert["provenance"]["lean_theorems"] = ["Uniform.Fake.does_not_exist"]
    errs = _check_lean_provenance(fake_cert, "LEAN_VERIFIED")
    assert any("does_not_exist" in e for e in errs)
