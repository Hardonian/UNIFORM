from unittest.mock import Mock

import pytest

from uniform_lab import plugins


def test_explicit_plugin(monkeypatch):
    ep = Mock(value="demo:run")
    ep.name = "demo"
    monkeypatch.setattr(plugins, "entry_points", lambda **kw: [ep])
    assert plugins.discover() == {"demo": "demo:run"}
    with pytest.raises(PermissionError):
        plugins.load("demo", trusted={})
    ep.load.assert_not_called()
    plugins.load("demo", trusted=plugins.discover())
    ep.load.assert_called_once()
