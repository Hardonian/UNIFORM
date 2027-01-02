"""Gambit `.nfg` / minimal `.efg` interop adapter with exact rational payoffs.

Strictly forbids silent float coercion: payoffs in Gambit files must be exact integers
or exact rational fractions ``p/q``. Decimal/scientific literals raise
:class:`GambitFloatCoercionError`.
"""

from __future__ import annotations

import itertools
import re
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from tools.uniform_cert.numbers import encode_rational, parse_canonical_rational
from tools.uniform_cert.verifier import canonical_game_hash


class GambitParseError(ValueError):
    """Raised when a Gambit `.nfg` or `.efg` file is syntactically malformed."""


class GambitFloatCoercionError(GambitParseError):
    """Raised when a Gambit file contains floating-point/decimal payoffs."""


class UnsupportedGambitFeatureError(GambitParseError):
    """Raised when an `.efg` or `.nfg` file uses features outside the exact supported subset."""


_EXACT_RAT_RE = re.compile(r"^-?\d+(?:/[1-9]\d*)?$")
_TOKEN_RE = re.compile(r'"(?:\\.|[^"\\])*"|[{}(),]|[^\s{}(),]+')


def _tokenize_gambit(text: str) -> list[str]:
    return _TOKEN_RE.findall(text)


def _unquote(tok: str) -> str:
    if len(tok) >= 2 and tok[0] == '"' and tok[-1] == '"':
        return tok[1:-1].replace('\\"', '"').replace("\\\\", "\\")
    raise GambitParseError(f"expected quoted string, got {tok!r}")


def _parse_exact_payoff_token(tok: str) -> Fraction:
    if "." in tok or "e" in tok.lower():
        raise GambitFloatCoercionError(
            f"floating-point/decimal literal {tok!r} forbidden (no silent float coercion); "
            "use exact integer or p/q rational notation"
        )
    if not _EXACT_RAT_RE.match(tok):
        raise GambitParseError(f"invalid exact rational token {tok!r}")
    return Fraction(tok)


def _read_brace_list(tokens: list[str], pos: int) -> tuple[list[str], int]:
    if pos >= len(tokens) or tokens[pos] != "{":
        raise GambitParseError(f"expected '{{' at token {pos}")
    pos += 1
    items: list[str] = []
    while pos < len(tokens) and tokens[pos] != "}":
        if tokens[pos] == ",":
            pos += 1
            continue
        items.append(tokens[pos])
        pos += 1
    if pos >= len(tokens) or tokens[pos] != "}":
        raise GambitParseError("unterminated '{' block")
    return items, pos + 1


def _nfg_profile_order(action_sizes: list[int]) -> list[tuple[int, ...]]:
    """Gambit `.nfg` column-major (Fortran) profile order: player 0 varies fastest."""
    rev_combos = list(itertools.product(*(range(sz) for sz in reversed(action_sizes))))
    return [tuple(reversed(c)) for c in rev_combos]


def parse_nfg(text: str) -> dict[str, Any]:
    """Parse a Gambit `.nfg` normal-form game (payoff-list or outcome-list) into UNIFORM IR.

    Returns a ``uniform-cert-v1`` ``game_definition`` with ``family="stochastic_normal_form"``
    plus its deterministic ``game_hash_sha256`` in ``metadata``.
    """
    tokens = _tokenize_gambit(text)
    if len(tokens) < 5 or tokens[0] != "NFG" or tokens[1] != "1":
        raise GambitParseError("expected Gambit header 'NFG 1 R ...'")
    fmt_tag = tokens[2]
    if fmt_tag == "D":
        raise GambitFloatCoercionError(
            "Gambit 'NFG 1 D' (double-precision float) format is rejected; use exact 'NFG 1 R'"
        )
    if fmt_tag != "R":
        raise GambitParseError(f"unsupported NFG numeric type {fmt_tag!r}; expected 'R'")

    title = _unquote(tokens[3])
    pos = 4
    raw_players, pos = _read_brace_list(tokens, pos)
    player_names = [_unquote(p) for p in raw_players]
    n_players = len(player_names)
    if n_players < 1:
        raise GambitParseError("NFG must declare at least one player")

    if pos >= len(tokens) or tokens[pos] != "{":
        raise GambitParseError("expected strategies block '{ ... }'")

    # Distinguish strategic form with named strategies {{ "a" "b" } { "c" "d" }}
    # vs compact action counts { 2 2 }
    actions: list[list[str]] = []
    if pos + 1 < len(tokens) and tokens[pos + 1] == "{":
        pos += 1  # consume outer '{'
        for p_idx in range(n_players):
            raw_acts, pos = _read_brace_list(tokens, pos)
            if not raw_acts:
                raise GambitParseError(f"player {p_idx} has empty action list")
            actions.append([_unquote(a) for a in raw_acts])
        if pos >= len(tokens) or tokens[pos] != "}":
            raise GambitParseError("expected closing '}' for named strategy lists")
        pos += 1
    else:
        raw_counts, pos = _read_brace_list(tokens, pos)
        if len(raw_counts) != n_players:
            raise GambitParseError(
                f"action count list length {len(raw_counts)} != player count {n_players}"
            )
        for p_idx, tok in enumerate(raw_counts):
            if not tok.isdigit() or int(tok) < 1:
                raise GambitParseError(f"invalid action count {tok!r} for player {p_idx}")
            cnt = int(tok)
            actions.append([f"a{k}" for k in range(cnt)])

    # Optional comment string before outcomes/payoffs
    if pos < len(tokens) and tokens[pos].startswith('"'):
        pos += 1

    action_sizes = [len(a) for a in actions]
    profiles = _nfg_profile_order(action_sizes)
    n_profiles = len(profiles)

    # Check if outcomes table `{ { "name" p1 p2 } ... }` is present
    payoff_tensor: dict[str, list[dict[str, str]]] = {}
    if pos < len(tokens) and tokens[pos] == "{":
        pos += 1  # enter outcomes block
        outcomes: list[list[Fraction]] = []
        while pos < len(tokens) and tokens[pos] != "}":
            if tokens[pos] == ",":
                pos += 1
                continue
            raw_out, pos = _read_brace_list(tokens, pos)
            if not raw_out:
                raise GambitParseError("empty outcome entry")
            idx_start = 1 if raw_out[0].startswith('"') else 0
            nums = raw_out[idx_start:]
            if len(nums) != n_players:
                raise GambitParseError(
                    f"outcome payoff length {len(nums)} != player count {n_players}"
                )
            outcomes.append([_parse_exact_payoff_token(tok) for tok in nums])
        if pos >= len(tokens) or tokens[pos] != "}":
            raise GambitParseError("unterminated outcomes block")
        pos += 1
        remaining = [t for t in tokens[pos:] if t != ","]
        if len(remaining) != n_profiles:
            raise GambitParseError(f"expected {n_profiles} outcome indices, found {len(remaining)}")
        for combo, idx_tok in zip(profiles, remaining, strict=True):
            if not idx_tok.isdigit():
                raise GambitParseError(f"invalid outcome index {idx_tok!r}")
            o_idx = int(idx_tok)
            if o_idx == 0:
                vec = [Fraction(0)] * n_players
            elif 1 <= o_idx <= len(outcomes):
                vec = outcomes[o_idx - 1]
            else:
                raise GambitParseError(f"outcome index {o_idx} out of range 0..{len(outcomes)}")
            payoff_tensor[",".join(str(c) for c in combo)] = [encode_rational(v) for v in vec]
    else:
        remaining = [t for t in tokens[pos:] if t != ","]
        expected = n_profiles * n_players
        if len(remaining) != expected:
            raise GambitParseError(
                f"expected {expected} payoff entries ({n_profiles} profiles x {n_players} "
                f"players), found {len(remaining)}"
            )
        for p_idx, combo in enumerate(profiles):
            slice_toks = remaining[p_idx * n_players : (p_idx + 1) * n_players]
            vec = [_parse_exact_payoff_token(t) for t in slice_toks]
            payoff_tensor[",".join(str(c) for c in combo)] = [encode_rational(v) for v in vec]

    game_def: dict[str, Any] = {
        "family": "stochastic_normal_form",
        "players": n_players,
        "player_names": player_names,
        "actions": actions,
        "payoff_tensor": payoff_tensor,
        "metadata": {
            "source_format": "gambit_nfg_v1_R",
            "title": title,
        },
    }
    return game_def


def export_nfg(game_ir: Mapping[str, Any], *, title: str | None = None) -> str:
    """Emit a valid exact-rational Gambit ``NFG 1 R`` file from a UNIFORM normal-form game IR."""
    if game_ir.get("family") != "stochastic_normal_form":
        raise GambitParseError(
            f"export_nfg requires family='stochastic_normal_form', got {game_ir.get('family')!r}"
        )
    n_players = int(game_ir["players"])
    actions = game_ir.get("actions")
    tensor = game_ir.get("payoff_tensor")
    if not isinstance(actions, list) or len(actions) != n_players:
        raise GambitParseError("invalid actions list in game_ir")
    if not isinstance(tensor, Mapping):
        raise GambitParseError("missing payoff_tensor in game_ir")

    raw_meta = game_ir.get("metadata")
    meta: Mapping[str, Any] = raw_meta if isinstance(raw_meta, Mapping) else {}
    doc_title = title or str(meta.get("title") or "UNIFORM Game")
    raw_names = game_ir.get("player_names")
    if isinstance(raw_names, list) and len(raw_names) == n_players:
        player_names = [str(x) for x in raw_names]
    else:
        player_names = [f"Player {i + 1}" for i in range(n_players)]

    def _quote(s: str) -> str:
        escaped = s.replace("\\", "\\\\").replace('"', '\\"')
        return f'"{escaped}"'

    players_blk = "{ " + " ".join(_quote(p) for p in player_names) + " }"
    actions_blk = (
        "{ "
        + " ".join("{ " + " ".join(_quote(str(a)) for a in acts) + " }" for acts in actions)
        + " }"
    )
    profiles = _nfg_profile_order([len(a) for a in actions])
    payoff_tokens: list[str] = []
    for combo in profiles:
        key = ",".join(str(c) for c in combo)
        if key not in tensor:
            raise GambitParseError(f"payoff_tensor missing joint action '{key}'")
        vec = tensor[key]
        if not isinstance(vec, list) or len(vec) != n_players:
            raise GambitParseError(f"payoff_tensor['{key}'] must have length {n_players}")
        for i, item in enumerate(vec):
            frac = parse_canonical_rational(item, field=f"payoff_tensor['{key}'][{i}]")
            payoff_tokens.append(
                f"{frac.numerator}/{frac.denominator}"
                if frac.denominator != 1
                else str(frac.numerator)
            )
    header = f"NFG 1 R {_quote(doc_title)} {players_blk}"
    return f'{header}\n\n{actions_blk}\n""\n\n{" ".join(payoff_tokens)}\n'


# ---------------------------------------------------------------------------
# Minimal documented `.efg` subset parser (perfect-information finite trees)
# ---------------------------------------------------------------------------


@dataclass
class _EfgTerminal:
    payoffs: list[Fraction]


@dataclass
class _EfgDecision:
    player: int  # 0-based
    infoset_id: int
    action_labels: list[str]
    children: list[_EfgTerminal | _EfgDecision]


def parse_efg_minimal(
    text: str,
    *,
    extended: bool = False,
    behavior: Mapping[tuple[int, int], list[Fraction]] | None = None,
) -> dict[str, Any]:
    """Parse a documented minimal Gambit ``EFG 2 R`` subset into reduced normal-form UNIFORM IR.

    Supported subset:
      - Exact rational header ``EFG 2 R`` (``EFG 2 D`` rejected).
      - Finite perfect-information player decision nodes ``p`` (distinct infoset IDs per node)
        and terminal nodes ``t`` with explicit exact rational payoff vectors.

    Unsupported features (explicitly rejected via :class:`UnsupportedGambitFeatureError`):
      - Chance nodes ``c``.
      - Imperfect information (reused infoset IDs for the same player).
      - Outcome references without inline payoff vectors.
    """
    tokens = _tokenize_gambit(text)
    if len(tokens) < 5 or tokens[0] != "EFG" or tokens[1] != "2":
        raise GambitParseError("expected Gambit header 'EFG 2 R ...'")
    if tokens[2] == "D":
        raise GambitFloatCoercionError("Gambit 'EFG 2 D' float format is rejected; use 'EFG 2 R'")
    if tokens[2] != "R":
        raise GambitParseError(f"unsupported EFG numeric type {tokens[2]!r}; expected 'R'")
    title = _unquote(tokens[3])
    raw_players, pos = _read_brace_list(tokens, 4)
    player_names = [_unquote(p) for p in raw_players]
    n_players = len(player_names)
    if n_players < 1:
        raise GambitParseError("EFG must declare at least one player")
    if pos < len(tokens) and tokens[pos].startswith('"'):
        pos += 1

    chance: dict[int, list[Fraction]] = {}
    chance_ids: dict[int, int] = {}
    chance_menus: dict[int, tuple[list[str], list[Fraction]]] = {}
    seen_infosets: set[tuple[int, int]] = set()
    player_infosets: list[list[tuple[int, list[str]]]] = [[] for _ in range(n_players)]

    def parse_node(idx: int) -> tuple[_EfgTerminal | _EfgDecision, int]:
        if idx >= len(tokens):
            raise GambitParseError("unexpected EOF while parsing EFG tree")
        kind = tokens[idx]
        idx += 1
        if kind == "c" and extended:
            chance_id = int(tokens[idx + 1])
            labels, idx = _read_brace_list(tokens, idx + 3)
            if len(labels) % 2 or tokens[idx] != "0":
                raise GambitParseError("expected chance pairs and zero outcome")
            weights = [_parse_exact_payoff_token(x) for x in labels[1::2]]
            if sum(weights) != 1 or min(weights) < 0:
                raise GambitParseError("invalid chance simplex")
            key = len(chance)
            labels_only = [_unquote(x) for x in labels[::2]]
            if chance_menus.setdefault(chance_id, (labels_only, weights)) != (labels_only, weights):
                raise GambitParseError("inconsistent chance information set")
            chance_ids[key] = chance_id
            chance[key] = weights
            idx += 1
            branches: list[_EfgTerminal | _EfgDecision] = []
            for _ in weights:
                branch, idx = parse_node(idx)
                branches.append(branch)
            return _EfgDecision(-1, key, [_unquote(x) for x in labels[::2]], branches), idx
        if kind == "c":
            raise UnsupportedGambitFeatureError(
                "EFG chance nodes ('c') are outside the minimal perfect-information EFG subset"
            )
        if kind == "t":
            _ = _unquote(tokens[idx])  # node label
            idx += 1
            if idx >= len(tokens) or not tokens[idx].isdigit():
                raise GambitParseError("terminal node missing outcome index")
            outcome_id = int(tokens[idx])
            idx += 1
            if outcome_id == 0:
                return _EfgTerminal([Fraction(0)] * n_players), idx
            if idx < len(tokens) and tokens[idx].startswith('"'):
                idx += 1
            if idx >= len(tokens) or tokens[idx] != "{":
                raise UnsupportedGambitFeatureError(
                    "terminal node must provide inline exact rational payoff block '{ ... }'"
                )
            raw_pays, idx = _read_brace_list(tokens, idx)
            if len(raw_pays) != n_players:
                raise GambitParseError(
                    f"terminal payoff count {len(raw_pays)} != player count {n_players}"
                )
            return _EfgTerminal([_parse_exact_payoff_token(t) for t in raw_pays]), idx
        if kind == "p":
            _ = _unquote(tokens[idx])  # node label
            idx += 1
            player_num = int(tokens[idx])
            idx += 1
            if not (1 <= player_num <= n_players):
                raise GambitParseError(f"player index {player_num} out of range 1..{n_players}")
            player_0 = player_num - 1
            infoset_id = int(tokens[idx])
            idx += 1
            if not extended and (player_0, infoset_id) in seen_infosets:
                raise UnsupportedGambitFeatureError(
                    f"imperfect information (reused infoset ({player_num}, {infoset_id})) "
                    "is outside the minimal perfect-information EFG subset"
                )
            seen_infosets.add((player_0, infoset_id))
            _ = _unquote(tokens[idx])  # infoset label
            idx += 1
            raw_acts, idx = _read_brace_list(tokens, idx)
            if not raw_acts:
                raise GambitParseError("decision node has empty action list")
            act_labels = [_unquote(a) for a in raw_acts]
            # Outcome ID on non-terminal node (must be 0 in minimal subset)
            if idx >= len(tokens) or not tokens[idx].isdigit():
                raise GambitParseError("decision node missing outcome id")
            if int(tokens[idx]) != 0:
                raise UnsupportedGambitFeatureError(
                    "non-zero intermediate node outcomes are outside the minimal EFG subset"
                )
            idx += 1
            menu = dict(player_infosets[player_0]).get(infoset_id)
            if menu is None:
                player_infosets[player_0].append((infoset_id, act_labels))
            elif menu != act_labels:
                raise GambitParseError("inconsistent information set")
            children: list[_EfgTerminal | _EfgDecision] = []
            for _ in act_labels:
                child, idx = parse_node(idx)
                children.append(child)
            return _EfgDecision(player_0, infoset_id, act_labels, children), idx
        raise GambitParseError(f"unknown EFG node tag {kind!r}")

    root, end_pos = parse_node(pos)
    if end_pos != len(tokens):
        raise GambitParseError(f"unexpected trailing EFG tokens starting at {tokens[end_pos]!r}")

    # Convert perfect-information tree to exact strategic/normal form
    count = 1
    for menus in player_infosets:
        for _, menu in menus:
            count *= len(menu)
            if count > 100000:
                raise GambitParseError("strategic expansion limit")
    pure_plans: list[list[dict[int, int]]] = []
    actions_str: list[list[str]] = []
    for p in range(n_players):
        iset_list = player_infosets[p]
        if not iset_list:
            pure_plans.append([{}])
            actions_str.append(["noop"])
        else:
            p_plans: list[dict[int, int]] = []
            p_labels: list[str] = []
            for choice_tuple in itertools.product(*(range(len(lbls)) for _, lbls in iset_list)):
                plan: dict[int, int] = {}
                lbl_parts: list[str] = []
                for (iid, lbls), c_idx in zip(iset_list, choice_tuple, strict=True):
                    plan[iid] = c_idx
                    lbl_parts.append(lbls[c_idx])
                p_plans.append(plan)
                p_labels.append("/".join(lbl_parts))
            pure_plans.append(p_plans)
            actions_str.append(p_labels)

    def eval_tree(
        node: _EfgTerminal | _EfgDecision, plans: tuple[dict[int, int], ...]
    ) -> list[Fraction]:
        if isinstance(node, _EfgTerminal):
            return node.payoffs
        if node.player == -1 or (behavior is not None and not plans):
            if node.player == -1:
                probs = chance[node.infoset_id]
            else:
                assert behavior is not None
                probs = behavior[node.player, node.infoset_id]
            if (
                len(probs) != len(node.children)
                or any(not isinstance(p, Fraction) or p < 0 for p in probs)
                or sum(probs) != 1
            ):
                raise GambitParseError("invalid behavioral simplex")
            values = [eval_tree(child, plans) for child in node.children]
            return [
                sum((p * v[i] for p, v in zip(probs, values, strict=True)), Fraction())
                for i in range(n_players)
            ]
        act_idx = plans[node.player][node.infoset_id]
        return eval_tree(node.children[act_idx], plans)

    payoff_tensor: dict[str, list[dict[str, str]]] = {}
    for combo in itertools.product(*(range(len(plans)) for plans in pure_plans)):
        chosen_plans = tuple(pure_plans[p][combo[p]] for p in range(n_players))
        vec = eval_tree(root, chosen_plans)
        payoff_tensor[",".join(str(c) for c in combo)] = [encode_rational(v) for v in vec]

    game_def: dict[str, Any] = {
        "family": "stochastic_normal_form",
        "players": n_players,
        "player_names": player_names,
        "actions": actions_str,
        "payoff_tensor": payoff_tensor,
        "metadata": {
            "source_format": "gambit_efg_v2_R_minimal_pi",
            "title": title,
            "strategic_form_hash": canonical_game_hash(
                {"actions": actions_str, "tensor": payoff_tensor}
            ),
        },
    }
    if extended:

        def encode_tree(node: _EfgTerminal | _EfgDecision) -> dict[str, Any]:
            if isinstance(node, _EfgTerminal):
                return {"payoffs": list(map(str, node.payoffs))}
            item: dict[str, Any] = {
                "actions": node.action_labels,
                "children": [encode_tree(c) for c in node.children],
            }
            if node.player == -1:
                item.update(
                    chance=list(map(str, chance[node.infoset_id])),
                    infoset=chance_ids[node.infoset_id],
                )
            else:
                item.update(player=node.player, infoset=node.infoset_id)
            return item

        game_def["tree"] = encode_tree(root)
        game_def["metadata"].update(source_format="gambit_efg_v2_R", efg=text)
        if behavior is not None:
            if set(behavior) != seen_infosets:
                raise GambitParseError("behavior must cover exactly the player information sets")
            game_def["behavior"] = {
                f"{p},{i}": list(map(str, weights)) for (p, i), weights in behavior.items()
            }
            game_def["behavioral_values"] = [encode_rational(v) for v in eval_tree(root, ())]
    return game_def


def parse_efg(
    text: str, behavior: Mapping[tuple[int, int], list[Fraction]] | None = None
) -> dict[str, Any]:
    return parse_efg_minimal(text, extended=True, behavior=behavior)


def export_efg(game: Mapping[str, Any]) -> str:
    """Write the explicit tree. A strategic payoff tensor cannot determine a tree."""
    import json

    def quote(label: str) -> str:
        if not isinstance(label, str) or any(ord(ch) < 32 for ch in label):
            raise GambitParseError("invalid label")
        return json.dumps(label, ensure_ascii=False)

    metadata = game.get("metadata", {})
    players = game["player_names"]
    source = metadata.get("efg")
    if source:
        original = parse_efg(source)
        if original["tree"] == game["tree"]:
            if any(original[k] != game[k] for k in ("actions", "payoff_tensor", "players")):
                raise GambitParseError("edit the tree, not its strategic projection")
            if (
                original["player_names"] == players
                and original["metadata"]["title"] == metadata["title"]
            ):
                return str(source)
    title = quote(metadata.get("title", "Game"))
    lines = [f"EFG 2 R {title} {{ {' '.join(map(quote, players))} }}"]
    outcomes = itertools.count(1)

    def exact(x: Any) -> str:
        if not isinstance(x, (str, Fraction, int)) or isinstance(x, bool):
            raise GambitParseError("expected exact payoff or probability")
        return str(_parse_exact_payoff_token(str(x)))

    def write(node: Mapping[str, Any]) -> None:
        if "payoffs" in node:
            vector = ", ".join(map(exact, node["payoffs"]))
            lines.append(f't "" {next(outcomes)} "" {{ {vector} }}')
            return
        menu = list(map(quote, node["actions"]))
        info = node["infoset"]
        if type(info) is not int or info < 1 or len(menu) != len(node["children"]):
            raise GambitParseError("invalid information set or tree arity")
        if "chance" in node:
            tag = "c"
            menu = [a + " " + exact(q) for a, q in zip(menu, node["chance"], strict=True)]
        else:
            if type(node["player"]) is not int or not 0 <= node["player"] < len(players):
                raise GambitParseError("invalid player")
            tag = f'p "" {node["player"] + 1}'
        if tag == "c":
            tag = 'c ""'
        lines.append(f'{tag} {info} "" {{ {" ".join(menu)} }} 0')
        for child in node["children"]:
            write(child)

    write(game["tree"])
    text = "\n".join(lines) + "\n"
    parse_efg(text)
    return text


def replay_efg(game: Mapping[str, Any]) -> dict[str, Any]:
    """Recompute strategic form and optional behavioral payoffs after a tree edit."""
    behavior = None
    if "behavior" in game:
        behavior = {}
        for key, weights in game["behavior"].items():
            p, i = map(int, key.split(","))
            behavior[p, i] = [_parse_exact_payoff_token(q) for q in weights]
    return parse_efg(export_efg(game), behavior)


def propose_nash(text: str) -> dict[str, Any]:
    """Request rational mixed equilibria, then recompute every pure deviation."""
    import importlib

    gambit = importlib.import_module("pygambit")
    ir = parse_nfg(text)
    from io import BytesIO

    game = gambit.read_nfg(BytesIO(text.encode()))
    for proposal in gambit.nash.enummixed_solve(game, rational=True).equilibria:
        rows = [[Fraction(str(proposal[s])) for s in p.strategies] for p in game.players]
        if len(rows) != 2 or any(min(row) < 0 or sum(row) != 1 for row in rows):
            continue
        regrets = []
        for i, row in enumerate(rows):
            values = []
            for a in range(len(row)):
                value = Fraction()
                for b, prob in enumerate(rows[1 - i]):
                    key = f"{a},{b}" if i == 0 else f"{b},{a}"
                    value += prob * parse_canonical_rational(ir["payoff_tensor"][key][i])
                values.append(value)
            regrets.append(max(values) - sum(p * v for p, v in zip(row, values, strict=True)))
        if not any(regrets):
            return {
                "status": "ORACLE_VERIFIED",
                "game": ir,
                "profile": [list(map(str, row)) for row in rows],
                "regrets": list(map(str, regrets)),
            }
    raise ValueError("no exact two-player equilibrium verified")
