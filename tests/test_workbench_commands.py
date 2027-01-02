import json
from pathlib import Path

import pytest

from uniform_lab.cli import main
from uniform_lab.workbench import diff

CERT = "certificates/two_player_absorbing_witness.cert.json"


def invoke(capsys, args, code=0, flag="--json"):
    assert main([*map(str, args), flag]) == code
    raw = capsys.readouterr().out
    if flag == "--jsonl":
        assert len(raw.splitlines()) == 1
    doc = json.loads(raw)
    assert doc["schema"] == "uniform.cli.v1" and doc["ok"] == (code == 0)
    assert doc["exit_code"] == code and doc["command"] == args[0]
    return doc["result"]


@pytest.mark.parametrize(
    "args",
    [
        ["bench", "run"],
        ["lean", "audit"],
        ["repro"],
        ["cert", "verify", CERT],
        ["validate-game", "examples/one_player_zero.json"],
    ],
)
def test_actions(args, capsys):
    result = invoke(capsys, args)
    assert result.get("ok", result.get("valid"))
    if args[0] == "repro":
        assert result["benchmarks"]["passed"] == 15 and result["certificates"]
    if args[0] == "lean":
        assert result["scope"] == "source only"


def test_bundle(tmp_path, capsys):
    result = invoke(capsys, ["bundle", "build", "--output-dir", tmp_path])
    assert result["benchmarks"]["failed"] == 0
    assert b"\r" not in (tmp_path / "SHA256SUMS").read_bytes()
    assert json.loads((tmp_path / "RELEASE_SCORECARD.json").read_bytes()) == result


def test_doctor_and_failures(capsys):
    result = invoke(capsys, ["doctor"], flag="--jsonl")
    assert result["lean"]["matches"] and result["tools"]["cadical"]["hint"]
    assert invoke(capsys, ["cert", "verify", "README.md"], 1)["results"][0]["errors"]
    assert invoke(capsys, ["cert", "verify"], 2) is None
    assert invoke(capsys, ["validate-game", "missing"], 2) is None


def test_interop(tmp_path, capsys):
    path = tmp_path / "matching.nfg"
    path.write_text(
        'NFG 1 R "Matching" { "P1" "P2" } { 2 2 } "" 1 -1 -1 1 -1 1 1 -1', encoding="utf-8"
    )
    result = invoke(capsys, ["interop", "gambit", path])
    assert result["game_definition"]["payoff_tensor"]["0,0"][1]["num"] == "-1"
    spec = {
        "players": 1,
        "states": ["s"],
        "state_actions": {"s": [["a"]]},
        "transitions": {"s": {"0": {"s": 1}}},
        "stage_rewards": {"s": {"0": ["1/3"]}},
        "discount_mode": "unnormalized_gamma",
        "discount_param": "2/3",
    }
    path.write_text(json.dumps(spec), encoding="utf-8")
    invoke(capsys, ["interop", "openspiel", path], 2)
    result = invoke(capsys, ["interop", "openspiel", path, "--convert-gamma"])
    assert result["game_definition"]["discount_convention"]["scaling_factor"]["num"] == "3"


def test_diff(tmp_path, capsys):
    a = Path("benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json")
    doc = json.loads(a.read_bytes())
    for table in ["transitions", "stage_rewards"]:
        row = next(iter(next(iter(doc["game_definition"][table].values())).values()))
        value = row[0] if isinstance(row, list) else next(iter(row.values()))
        value.update(num="1", den="7")
    doc["max_unilateral_regret"].update(num="1", den="7")
    b = tmp_path / "changed.json"
    b.write_text(json.dumps(doc), encoding="utf-8")
    rows = invoke(capsys, ["diff", a, b], flag="--jsonl")["changes"]
    assert len(rows) == 3 and rows[-1]["delta"] == "1/7"
    doc = json.loads(Path("certificates/p5_sturm_3p_irrational.cert.json").read_bytes())
    import copy

    other = copy.deepcopy(doc)
    other["strategy_profile"]["mixed_strategies"][0][0]["interval"][0].update(num="1", den="5")
    assert "/interval/0" in diff(doc, other)["changes"][0]["path"]
