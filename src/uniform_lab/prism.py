"""Explicit PRISM subset with one controller choosing joint actions."""

import re
from fractions import Fraction
from pathlib import Path

from .rational import parse_rational
from .stochastic import StochasticGame


def render(game: StochasticGame, smg: bool) -> str:
    lines = ["smg" if smg else "mdp", "// actions " + " ".join(map(str, game.action_counts))]
    if smg:
        lines.append("player controller M endplayer")
    lines.extend(["module M", f"s : [0..{game.states - 1}] init 0;"])
    rewards = [list[str]() for _ in game.action_counts]
    for key, row in sorted(game.transitions.items()):
        state, joint = key
        guard = "[a" + "_".join(map(str, joint)) + f"] s={state}"
        choices = [f"{p}:(s'={j})" for j, p in enumerate(row) if p]
        lines.append(guard + " -> " + " + ".join(choices) + ";")
        for block, value in zip(rewards, game.payoffs[key], strict=True):
            block.append(f"{guard} : {value};")
    lines.append("endmodule")
    for i, block in enumerate(rewards):
        lines.extend([f'rewards "P{i}"', *block, "endrewards"])
    return "\n".join(lines) + "\n"


def export_model(game: StochasticGame, path: Path) -> None:
    if path.suffix not in (".nm", ".prism", ".smg"):
        raise ValueError("unsupported model suffix")
    path.write_text(render(game, path.suffix == ".smg"), encoding="utf8", newline="\n")


def import_model(path: Path) -> StochasticGame:
    text = path.read_text("utf8")

    def field(pattern: str) -> str:
        m = re.search(pattern, text)
        if not m:
            raise ValueError("unsupported PRISM model")
        return m[1]

    counts = tuple(map(int, field(r"// actions ([0-9 ]+)").split()))
    n = int(field(r"s : \[0\.\.(\d+)\]")) + 1
    if n > 512 or not counts or len(counts) > 32:
        raise ValueError("model size limit")
    total = n
    for count in counts:
        total *= count
        if not 1 <= total <= 100000:
            raise ValueError("action count limit")
    rows = {}
    pay = {}
    guard = r"\[a([0-9_]+)\] s=(\d+)"
    for joint, state, branches in re.findall(guard + r" -> (.+);", text):
        key = (int(state), tuple(map(int, joint.split("_"))))
        row = [Fraction() for _ in range(n)]
        for p, j in re.findall(r"([0-9/]+):\(s'=(\d+)\)", branches):
            if int(j) >= n:
                raise ValueError("target out of range")
            row[int(j)] += parse_rational(p)
        rows[key] = tuple(row)
        pay[key] = list[Fraction]()
    for joint, state, value in re.findall(guard + r" : ([-0-9/]+);", text):
        pay[int(state), tuple(map(int, joint.split("_")))].append(parse_rational(value))
    game = StochasticGame(n, counts, {k: tuple(v) for k, v in pay.items()}, rows)
    if render(game, text.startswith("smg")) != text:
        raise ValueError("outside canonical explicit PRISM subset")
    return game
