"""Corrupt genuine receipts, including rehashed semantic mutations."""

import json
import subprocess
from copy import deepcopy
from pathlib import Path

import pytest

from tools.uniform_cert import canonical_game_hash, encode_rational, verify_certificate_file


def corpus():
    def read(name):
        return json.loads(Path(name + ".cert.json").read_bytes())

    base = read("certificates/two_player_absorbing_witness")
    p2 = read("benchmarks/certs/p2_pathwise_spe_at_most_four")
    p4 = read("benchmarks/certs/p4_two_state_non_absorbing_discounted")
    p5 = read("certificates/p5_sturm_3p_irrational")

    def raw(doc):
        return json.dumps(doc, separators=(",", ":")).encode()

    def mutate(doc, path, value, rehash=False):
        obj = deepcopy(doc)
        keys = path.split("/")
        target = obj
        for k in keys[:-1]:
            target = target[int(k) if isinstance(target, list) else k]
        target[int(keys[-1]) if isinstance(target, list) else keys[-1]] = value
        if rehash:
            obj["game_hash_sha256"] = canonical_game_hash(obj["game_definition"])
        return raw(obj)

    for key in base:
        if key not in {"title", "payoff_bound"}:
            yield "missing-" + key, raw({k: v for k, v in base.items() if k != key})
    for i, x in enumerate(["", "trailing\n", "bad id", "x/y", "α", 2, True]):
        yield f"id-{i}", mutate(base, "certificate_id", x)
    for field in [
        "game_definition",
        "strategy_profile",
        "provenance",
        "epsilon",
        "game_definition/absorbing_table",
        "strategy_profile/quit_probabilities/0",
    ]:
        yield "extra-" + field, mutate(base, field + "/rogue", 1, True)
    for key in ["den", "num"]:
        for i, bad in enumerate(
            [
                "0" if key == "den" else "-0",
                "-1" if key == "den" else "+2",
                "01",
                "1.0",
                "1\n",
                "",
                1,
                False,
            ]
        ):
            yield f"{key}-{i}", mutate(base, "epsilon/" + key, bad)
    for name, x in {
        "float": 0.00000001,
        "exponent": 1e25,
        "nan": float("nan"),
        "inf": float("inf"),
        "negative-inf": float("-inf"),
    }.items():
        yield name, mutate(base, "epsilon", x)
    yield "duplicate", b'{"epsilon":0,' + raw(base)[1:]
    yield "nested-duplicate", raw(base).replace(b'"num":', b'"nu\\u006d":"0","num":', 1)
    yield "oversize", raw(base).ljust(2_000_001)
    yield "invalid-utf8", b"\xff" + raw(base)
    deep = {}
    for _ in range(31):
        deep = {"nest": deep}
    yield "depth", mutate(base, "game_definition/metadata", deep, True)
    yield "bad-hash", mutate(base, "game_hash_sha256", "1" * 64)
    yield "unreduced", mutate(base, "epsilon", {"kind": "rational", "num": "2", "den": "4"})
    for key in ["liminf_lower", "limsup_upper"]:
        for i, x in enumerate([[], [encode_rational(0)], None]):
            yield f"{key}-{i}", mutate(p2, "p2_bounds/" + key, x)
        yield key + "-width", mutate(p2, "p2_bounds/" + key + "/0", encode_rational(100))
    yield "p2-extra", mutate(p2, "p2_bounds/unexpected", True)
    yield (
        "p2-state",
        mutate(
            p4, "p2_bounds", {k: [encode_rational(0)] * 2 for k in ("limsup_upper", "liminf_lower")}
        ),
    )
    yield "regret", mutate(p4, "max_unilateral_regret", encode_rational(1))
    yield "value", mutate(p4, "value_vector/s0/0", encode_rational(10))
    yield "simplex", mutate(p4, "strategy_profile/state_strategies/s0/0/0", encode_rational(0))
    yield (
        "transition",
        mutate(p4, "game_definition/transitions/s0/0,0", {"s1": encode_rational(0)}, True),
    )
    yield (
        "reward-timing",
        mutate(
            p4,
            "game_definition/stage_rewards/s0",
            p4["game_definition"]["stage_rewards"]["s1"],
            True,
        ),
    )
    yield (
        "discount-scale",
        mutate(p4, "game_definition/discount_convention/scaling_factor", encode_rational(3), True),
    )
    yield "unnormalized-values", mutate(p4, "value_vector/s0/0", encode_rational(1))
    yield "wrong-period", mutate(p2, "strategy_profile/period", 4)
    root = "strategy_profile/mixed_strategies/0/0/"
    for name, x in [
        ("interval/1", encode_rational(-1)),
        ("square_free", False),
        ("sign_changes", True),
        ("expr_coeffs", [encode_rational(9)]),
        ("poly_coeffs/2", encode_rational(0)),
    ]:
        yield "sturm-" + name, mutate(p5, root + name, x)


CASES = dict(corpus())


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


@pytest.mark.parametrize("case", list(CASES))
def test_reject_both(case, tmp_path, rust_binary):
    assert len(set(CASES.values())) >= 50
    path = tmp_path / "bad.json"
    path.write_bytes(CASES[case])
    res = verify_certificate_file(path)
    assert not res.ok and res.errors
    rust = subprocess.run([rust_binary, "verify", path, "--json"], capture_output=True, timeout=15)
    assert rust.returncode == 1
    report = json.loads(rust.stdout)
    assert report["ok"] is False and report["errors"]
