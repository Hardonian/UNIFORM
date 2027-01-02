"""Optional in-process Rust verifier with identical CLI fallback."""

import importlib
import json
from pathlib import Path
from typing import Any


def verify(path: Path, *, native: bool = True) -> dict[str, Any]:
    if native:
        try:
            binding = importlib.import_module("uniform_rs")
        except ModuleNotFoundError:
            pass
        else:
            return dict(json.loads(binding.verify(str(path))))
    from .workbench import _installed_replay

    return _installed_replay(path)
