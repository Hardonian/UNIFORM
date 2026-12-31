"""Discovery is metadata-only. Loading executes trusted, explicitly selected code."""

from importlib.metadata import entry_points
from typing import Any


def discover() -> dict[str, str]:
    found = {}
    for ep in entry_points(group="uniform.plugins"):
        if ep.name in found:
            raise ValueError("ambiguous plugin name")
        found[ep.name] = ep.value
    return found


def load(name: str, *, trusted: dict[str, str]) -> Any:
    matches = list(entry_points(group="uniform.plugins", name=name))
    if len(matches) != 1 or matches[0].value != trusted.get(name):
        raise PermissionError("plugin missing, ambiguous or untrusted")
    return matches[0].load()
