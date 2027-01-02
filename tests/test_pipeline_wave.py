import pytest

from uniform_lab.cli import main
from uniform_lab.pipeline import settings


def test_manifest_and_completion(tmp_path, capsys):
    path = tmp_path / "uniform.toml"
    assert settings(path)["period"] == 1
    path.write_text("[grid]\nperiod=true")
    with pytest.raises(ValueError):
        settings(path)
    for shell in ("bash", "fish", "zsh", "powershell"):
        assert main(["completion", shell]) == 0
        assert "diff-game" in capsys.readouterr().out


def test_pipeline_replays_cached_proposals(tmp_path, monkeypatch):
    import json
    import subprocess

    from uniform_lab.pipeline import pipeline
    from uniform_lab.workbench import ROOT

    monkeypatch.chdir(tmp_path)
    game = ROOT / "examples/one_player_zero.json"

    def fake_lean(cmd, **kw):
        lines = kw["input"].count("#print axioms")
        return subprocess.CompletedProcess(cmd, 0, "depends on axioms: [propext]\n" * lines, "")

    monkeypatch.setattr(subprocess, "run", fake_lean)
    assert pipeline(game)["cache_hit"] is False
    assert pipeline(game)["cache_hit"] is True
    entry = next(tmp_path.glob(".uniform-cache/*/profile.json"))
    data = json.loads(entry.read_text())
    data["maximum_regret"] = "1"
    entry.write_text(json.dumps(data))
    with pytest.raises(ValueError, match="replay"):
        pipeline(game)


def test_campaign_events_and_resume(tmp_path, monkeypatch, capsys):
    import json

    from uniform_lab import solver
    from uniform_lab.workbench import ROOT

    pytest.importorskip("z3")
    monkeypatch.chdir(tmp_path)
    cmd = [
        "solve-campaign",
        str(ROOT / "examples/one_player_zero.json"),
        "--period",
        "1",
        "--epsilon",
        "0",
        "--solvers",
        "z3",
        "--output-dir",
        "results",
        "--resume",
        "--jsonl",
    ]
    assert main(cmd) == 0
    events = [json.loads(line) for line in capsys.readouterr().out.splitlines()]
    assert events[0]["event"] == "solver" and events[-1]["ok"]
    monkeypatch.setattr(solver, "run_solver", lambda *args, **kw: pytest.fail("cache missed"))
    assert main(cmd) == 0
    assert "cached-model" in capsys.readouterr().out
