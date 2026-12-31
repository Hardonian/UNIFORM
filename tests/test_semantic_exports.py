import json
import subprocess
from pathlib import Path

import pytest

from tools.uniform_cert import canonical_game_hash, verify_certificate_file
from tools.uniform_interop.witnesses import export
from uniform_lab.cli import main

FARKAS = {"matrix": [["1/2", "1"], [-1, -2]], "bounds": ["1/3", -1]}
STURM = {"poly_coeffs": [-2, 0, 1], "interval": [1, 2]}


@pytest.mark.parametrize("kind,data", [("farkas", FARKAS), ("sturm", STURM)])
def test_export_roundtrip(kind, data, capsys, tmp_path, rust_binary):
    path = tmp_path / "data.json"
    path.write_text(json.dumps(data), encoding="utf-8")
    assert main(["export-" + kind, str(path), "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["schema"] == "uniform.cli.v1" and report["ok"]
    doc = report["result"]
    import jsonschema

    jsonschema.validate(doc, json.loads(Path("schemas/uniform-cert-v1.schema.json").read_bytes()))

    def both(ok):
        path.write_text(json.dumps(doc), encoding="utf-8")
        assert verify_certificate_file(path).ok is ok
        proc = subprocess.run([rust_binary, "verify", path, "--json"], capture_output=True)
        assert proc.returncode == int(not ok)
        assert json.loads(proc.stdout)["ok"] is ok

    both(True)
    assert main(["cert", "verify", str(path), "--rust", "--jsonl"]) == 0
    assert json.loads(capsys.readouterr().out)["result"]["results"][0]["rust"]["ok"]
    proof = doc["game_definition"]["metadata"]["proof"]
    if kind == "farkas":
        proof["multipliers"][0]["num"] = "-1"
    else:
        proof["chain"][-1][0] = "-2"
    both(False)
    doc["game_hash_sha256"] = canonical_game_hash(doc["game_definition"])
    both(False)


def test_lean_stdout_and_bad_inputs(tmp_path, capsys):
    file = tmp_path / "in.json"
    file.write_text(json.dumps(FARKAS), encoding="utf-8")
    assert main(["export-farkas", str(file), "--lean"]) == 0
    code = capsys.readouterr().out
    assert "linarith only [h0, h1]" in code and "(1 / 2) * x0" in code
    assert "sorry" not in code
    for bad in [
        dict(FARKAS, multipliers=[-1, 0]),
        dict(FARKAS, bounds=[1, 2]),
        dict(FARKAS, multipliers=[1, 1]),
    ]:
        with pytest.raises(ValueError):
            export("farkas", bad)
    with pytest.raises(ValueError):
        export("sturm", dict(STURM, interval=[-2, 2]))


def test_strict_mixed_dominance():
    data = {"dominance": {"target": [0, 0], "alternatives": [[2, -1], [-1, 2]]}}
    doc = export("farkas", data)
    assert doc["nonexistence_claim"]["excluded_class"] == "farkas"
    data["dominance"]["target"] = [1, 1]
    with pytest.raises(ValueError, match="feasible"):
        export("farkas", data)
