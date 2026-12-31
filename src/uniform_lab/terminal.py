"""Optional Textual shell for bounded grid replay."""

import asyncio
import importlib
import json
from pathlib import Path
from typing import Any

from .grid import periodic_grid_search
from .io import load_quitting_game
from .quitting import QuittingGame
from .resources import load_example
from .workbench import ROOT


def dashboard(path: Path | None = None) -> Any:
    try:
        app = importlib.import_module("textual.app")
        ui = importlib.import_module("textual.widgets")
    except ImportError as exc:
        raise RuntimeError("uniform shell requires textual (uv pip install textual)") from exc
    game = (
        load_quitting_game(path)
        if path
        else QuittingGame.from_dict(load_example("one_player_zero.json"))
    )
    if game.players > 8:
        raise ValueError("interactive grid supports up to eight players")
    score = ROOT.joinpath("docs", "RELEASE_SCORECARD.json")
    report = json.loads(score.read_text("utf8")) if score.exists() else {}
    audit = report.get("axiom_gate", {})

    class Monitor(app.App):  # type: ignore[misc,name-defined]
        TITLE = "UNIFORM   /   Exact grid"
        BINDINGS = [("q", "quit", "Quit"), ("r", "replay", "Replay")]
        CSS = """Screen {layout: grid; grid-size: 2 2; padding: 1;}
        Static {border: round $accent; padding: 1; height: 100%;}"""

        def compose(self) -> Any:
            yield ui.Header()
            yield ui.Static(f"Game   /   {game.players} players\n{game.title}", markup=False)
            yield ui.Static("Waiting", id="search")
            yield ui.Static(
                f"Release audit   /   {audit.get('status', 'unavailable')}\n"
                f"{audit.get('theorem_count', '?')} theorems   •   "
                f"{audit.get('custom_axioms', '?')} custom axioms"
            )
            yield ui.Static("No proposal", id="receipt")
            yield ui.Footer()

        def on_mount(self) -> None:
            self.action_replay()

        def action_replay(self) -> None:
            self.run_worker(self.search(), exclusive=True)

        async def search(self) -> None:
            best = None
            count = 0
            for i in range(4):
                result = await asyncio.to_thread(
                    periodic_grid_search,
                    game,
                    3,
                    1,
                    keep=1,
                    shard_index=i,
                    shard_count=4,
                    max_profiles=32,
                )
                count += result.evaluated_profiles
                candidate = result.candidates[0]
                if best is None or candidate.maximum_regret < best.maximum_regret:
                    best = candidate
                self.query_one("#search").update(
                    f"Grid   /   {i + 1} of 4 shards\n{count} profiles tested"
                )
                self.query_one("#receipt").update(
                    f"PROPOSED   /   exact regret {best.maximum_regret}\n{best.profile}"
                )

    return Monitor()
