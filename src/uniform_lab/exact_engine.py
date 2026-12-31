"""Native exact solvers with a matching JSON-stdin transport."""

import importlib
import json
import shutil
import subprocess
from collections.abc import Mapping
from fractions import Fraction
from typing import Any

from .absorption import successor_graph
from .polytopes import PolytopeFamily, RationalPolytope
from .quitting import QuittingGame
from .workbench import ROOT


def exact(request: Mapping[str, Any], *, native: bool = True) -> dict[str, Any]:
    raw = json.dumps(request, default=str, allow_nan=False)
    if native:
        try:
            run = importlib.import_module("uniform_rs").exact
        except (ImportError, AttributeError):
            pass
        else:
            return dict(json.loads(run(raw)))
    manifest = ROOT.joinpath("rust-scanner", "Cargo.toml")
    cmd = (
        ["cargo", "run", "--locked", "--quiet", "--manifest-path", str(manifest), "--", "exact"]
        if manifest.is_file()
        else [shutil.which("uniform-scan") or "uniform-scan", "exact"]
    )
    proc = subprocess.run(cmd, input=raw, text=True, capture_output=True, timeout=180)
    if proc.returncode:
        raise ValueError(proc.stderr)
    return dict(json.loads(proc.stdout))


def aps_step(
    game: QuittingGame, sets: Mapping[int, PolytopeFamily], *, native: bool = True
) -> dict[int, PolytopeFamily]:
    result = {}
    for i, successors in enumerate(successor_graph(game)):
        quit_row = game.payoffs[1 << i]
        images = []
        for j in successors:
            for poly in sets.get(j, PolytopeFamily()).polytopes:
                data = exact(
                    {
                        "op": "aps",
                        "quit": list(map(str, quit_row)),
                        "player": i,
                        "vertices": [list(map(str, x)) for x in poly.vertices],
                    },
                    native=native,
                )
                if data["vertices"]:
                    images.append(
                        RationalPolytope(tuple(tuple(map(Fraction, x)) for x in data["vertices"]))
                    )
        if all(x >= 0 for x in quit_row):
            images.append(RationalPolytope((quit_row,)))
        result[i] = PolytopeFamily(tuple(images))
    return result
