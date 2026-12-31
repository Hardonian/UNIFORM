"""Exact explicit-state PRISM interchange for labelled MDPs and turn-based SMGs."""

import re
from dataclasses import dataclass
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


Key = tuple[int, str]


@dataclass
class ExplicitModel:
    """One finite variable and named commands. Owners are indexed by action."""

    module: str
    variable: str
    states: int
    initial: int
    owners: dict[str, str]
    transitions: dict[Key, dict[int, Fraction]]
    rewards: dict[str, dict[Key, Fraction]]

    def render(self) -> str:
        lines = ["smg" if self.owners else "mdp"]
        for name in sorted(set(self.owners.values())):
            labels = ", ".join(f"[{a}]" for a, p in sorted(self.owners.items()) if p == name)
            lines.append(f"player {name} {labels} endplayer")
        v = self.variable
        lines.extend(
            [f"module {self.module}", f"{v} : [0..{self.states - 1}] init {self.initial};"]
        )
        for (i, a), row in sorted(self.transitions.items()):
            rhs = " + ".join(f"{p}:({v}'={j})" for j, p in sorted(row.items()))
            lines.append(f"[{a}] {v}={i} -> {rhs};")
        lines.append("endmodule")
        for block, entries in self.rewards.items():
            lines.append(f'rewards "{block}"')
            lines.extend(f"[{a}] {v}={i} : {p};" for (i, a), p in sorted(entries.items()))
            lines.append("endrewards")
        return "\n".join(lines) + "\n"

    def write(self, path: Path) -> None:
        text = self.render()
        if parse_model(text) != self:
            raise ValueError("invalid model")
        path.write_text(text, encoding="utf8", newline="\n")


def parse_model(text: str) -> ExplicitModel:
    """Consume the entire model. Reject deadlocks and ambiguous ownership."""
    if len(text) > 8_000_000:
        raise ValueError("model size limit")
    source = re.sub(r"//[^\n]*", "", text).strip()
    pos = 0
    ident = r"[A-Za-z_]\w*"
    rat = r"\d+(?:\s*/\s*\d+)?"

    def take(pattern: str) -> tuple[str, ...]:
        nonlocal pos
        m = re.compile(pattern + r"\s*").match(source, pos)
        if not m:
            raise ValueError(f"unsupported PRISM syntax at {pos}")
        pos = m.end()
        return m.groups()

    def number(raw: str) -> Fraction:
        return parse_rational("".join(raw.split()))

    (kind,) = take(r"(smg|mdp)\b")
    owners: dict[str, str] = {}
    players: set[str] = set()
    controller = None
    while source.startswith("player", pos):
        (name,) = take(rf"player\s+({ident})\s+")
        if name in players or kind != "smg":
            raise ValueError("invalid player")
        players.add(name)
        if source.startswith("[", pos):
            while True:
                (label,) = take(rf"\[\s*({ident})\s*\]")
                if label in owners:
                    raise ValueError("duplicate owner")
                owners[label] = name
                if not source.startswith(",", pos):
                    break
                take(",")
        elif controller is None:
            controller = (take(rf"({ident})\s+")[0], name)
        else:
            raise ValueError("multiple module owners")
        take(r"endplayer\b")
    (module,) = take(rf"module\s+({ident})\s+")
    if controller and (owners or controller[0] != module):
        raise ValueError("ambiguous module owner")
    v, hi, initial = take(rf"({ident})\s*:\s*\[\s*0\s*\.\.\s*(\d+)\s*\]\s*init\s+(\d+)\s*;")
    n = int(hi) + 1
    if n > 512 or int(initial) >= n:
        raise ValueError("invalid state range")
    guard = rf"\[\s*({ident})\s*\]\s*{v}\s*=\s*(\d+)\s*"
    transitions: dict[Key, dict[int, Fraction]] = {}
    by_state: dict[int, str] = {}
    while source.startswith("[", pos):
        action, state = take(guard + "->")
        i = int(state)
        if i >= n or (i, action) in transitions or len(transitions) >= 100000:
            raise ValueError("invalid command")
        if controller:
            owners[action] = controller[1]
        if kind == "smg" and (
            action not in owners or by_state.setdefault(i, owners[action]) != owners[action]
        ):
            raise ValueError("expected one player per state")
        row: dict[int, Fraction] = {}
        while True:
            prob, target = take(rf"(?:({rat})\s*:\s*)?\(\s*{v}\s*'\s*=\s*(\d+)\s*\)")
            j = int(target)
            if j >= n:
                raise ValueError("target out of range")
            row[j] = row.get(j, Fraction()) + number(prob or "1")
            if not source.startswith("+", pos):
                break
            take(r"\+")
        take(";")
        if sum(row.values()) != 1:
            raise ValueError("invalid probability mass")
        transitions[i, action] = row
    take(r"endmodule\b")
    if len({i for i, a in transitions}) != n or owners.keys() - {a for i, a in transitions}:
        raise ValueError("deadlock or unused owner")
    rewards: dict[str, dict[Key, Fraction]] = {}
    while pos < len(source):
        (block,) = take(rf'rewards\s+"({ident})"')
        if block in rewards:
            raise ValueError("duplicate reward block")
        rewards[block] = {}
        while source.startswith("[", pos):
            action, state, value = take(guard + rf":\s*(-?{rat})\s*;")
            key = int(state), action
            if key not in transitions or key in rewards[block]:
                raise ValueError("invalid reward guard")
            rewards[block][key] = number(value)
        take(r"endrewards\b")
    return ExplicitModel(module, v, n, int(initial), owners, transitions, rewards)


def read_model(path: Path) -> ExplicitModel:
    return parse_model(path.read_text("utf8"))


def import_model(path: Path) -> StochasticGame:
    """Recover joint action indices only from UNIFORM's annotated projection."""
    text = path.read_text("utf8")
    annotation = re.search(r"^// actions ([0-9 ]+)$", text, re.M)
    if not annotation:
        raise ValueError("use read_model for unannotated models")
    model = parse_model(text)
    counts = tuple(map(int, annotation[1].split()))
    if not counts or len(counts) > 32 or model.initial or len(set(model.owners.values())) > 1:
        raise ValueError("invalid joint action projection")
    total = model.states
    for count in counts:
        total *= count
        if not 1 <= total <= 100000:
            raise ValueError("action count limit")
    if set(model.rewards) != {f"P{k}" for k in range(len(counts))}:
        raise ValueError("reward blocks do not match players")
    rows = {}
    pay = {}
    for (i, a), dist in model.transitions.items():
        if not re.fullmatch(r"a\d+(?:_\d+)*", a):
            raise ValueError("unsupported joint action")
        joint = tuple(map(int, a[1:].split("_")))
        if a != "a" + "_".join(map(str, joint)):
            raise ValueError("ambiguous index")
        rows[i, joint] = tuple(dist.get(j, Fraction()) for j in range(model.states))
        pay[i, joint] = tuple(
            model.rewards[f"P{k}"].get((i, a), Fraction()) for k in range(len(counts))
        )
    return StochasticGame(model.states, counts, pay, rows)
