import pytest
from uniform_lab.pipeline import settings
from uniform_lab.cli import main


def test_manifest_and_completion(tmp_path, capsys):
    path = tmp_path / "uniform.toml"
    assert settings(path)["period"] == 1
    path.write_text("[grid]\nperiod=true")
    with pytest.raises(ValueError):
        settings(path)
    for shell in ("bash", "fish", "zsh", "powershell"):
        assert main(["completion", shell]) == 0
        assert "diff-game" in capsys.readouterr().out
