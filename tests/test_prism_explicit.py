from fractions import Fraction

import pytest

from uniform_lab.prism import import_model, parse_model, read_model

GAME = """smg
player alice [try_a], [wait_a] endplayer
player bob [return_b] endplayer
module Board
  x : [0 .. 1] init 1;
  [try_a] x = 0 -> 1 / 3 : (x'=0) + 2/3 : (x'=1);
  [wait_a] x=0 -> (x'=0); // deterministic
  [return_b] x=1 -> (x'=0);
endmodule
rewards "cost"
  [return_b] x=1 : -7/3;
endrewards
"""


def test_turn_ownership(tmp_path):
    game = parse_model(GAME)
    assert game.owners == {"try_a": "alice", "wait_a": "alice", "return_b": "bob"}
    assert game.transitions[0, "try_a"][1] == Fraction(2, 3)
    assert game.rewards["cost"][1, "return_b"] == Fraction(-7, 3)
    path = tmp_path / "game.smg"
    game.write(path)
    assert read_model(path) == game
    with pytest.raises(ValueError, match="read_model"):
        import_model(path)
    game.initial = 2
    with pytest.raises(ValueError):
        game.write(path)


def test_external_mdp(tmp_path):
    path = tmp_path / "board.nm"
    path.write_text("mdp module Board" + GAME.split("module Board")[1])
    model = read_model(path)
    assert model.initial == 1 and not model.owners
    model.write(path)
    assert read_model(path) == model


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("1 / 3", "0.333"),
        ("1 / 3", "1/0"),
        ("1 / 3", "1/2"),
        ("2/3", "-2/3"),
        ("x'=1", "x'=2"),
        ("0 .. 1", "0..512"),
        ("init 1", "init 2"),
        ("[wait_a] x", "[try_a] x"),
        ("[return_b] x=1 ->", "[return_b] x=0 ->"),
        ("[return_b] x=1 :", "[return_b] x=0 :"),
        ("player bob", "player alice"),
        ("player bob", "player bob [try_a],"),
        ("[wait_a] endplayer", "[other] endplayer"),
        ("endrewards", "endrewards formula p = true;"),
        ("endrewards", 'endrewards rewards "cost" endrewards'),
        ("module Board", "player carol Board endplayer module Board"),
        ("player bob [return_b] endplayer", ""),
        ("[return_b] x=1 -> (x'=0);", ""),
    ],
)
def test_reject_outside_subset(old, new):
    with pytest.raises(ValueError):
        parse_model(GAME.replace(old, new))
