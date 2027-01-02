"""Text LRAT positive-hint RUP subset. Replay each entailment in Lean's kernel."""

import argparse
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reconstruct(dimacs: str, proof: str) -> str:
    lines = [x.strip() for x in dimacs.splitlines() if x.strip() and not x.strip().startswith("c")]
    tag, kind, num, count = lines.pop(0).split()
    n = int(num)
    if (
        (tag, kind) != ("p", "cnf")
        or not 1 <= n <= 10
        or len(lines) != int(count)
        or len(lines) > 256
    ):
        raise ValueError("bounded DIMACS header")

    def clause(xs: list[int]) -> str:
        if any(not 1 <= abs(x) <= n for x in xs):
            raise ValueError("invalid literal")
        return (
            "(" + " ∨ ".join(f"x{abs(x)} = {'true' if x > 0 else 'false'}" for x in xs) + ")"
            if xs
            else "False"
        )

    db: dict[int, list[int]] = {}
    args = " ".join(f"x{i}" for i in range(1, n + 1))
    header = f"theorem refutation ({args} : Bool)"
    for i, line in enumerate(lines, 1):
        *xs, end = map(int, line.split())
        if end != 0:
            raise ValueError("missing terminator")
        db[i] = xs
        header += f" (h{i} : {clause(xs)})"
    body = ["import Std", header + " : False := by"]
    last = len(lines)
    for line in proof.splitlines():
        if not line.strip() or line.startswith("c"):
            continue
        raw = line.split()
        if raw[1] == "d":
            if raw[-1] != "0":
                raise ValueError("deletion")
            for token in raw[2:-1]:
                del db[int(token)]
            continue
        ident, *row = map(int, raw)
        end = row.index(0)
        xs, hints = row[:end], row[end + 1 : -1]
        if ident <= last or row[-1] != 0 or not hints or len(body) > 258:
            raise ValueError("invalid step")
        known = {-x for x in xs}
        conflict = False
        for key in hints:
            if conflict or key not in db or any(x in known for x in db[key]):
                raise ValueError("bad RUP hint or unsupported RAT")
            pending = {x for x in db[key] if -x not in known}
            if len(pending) > 1:
                raise ValueError("non-unit hint")
            conflict = not pending
            known.update(pending)
        if not conflict:
            raise ValueError("missing conflict")
        premise = " → ".join(clause(db[k]) for k in hints)
        refs = " ".join(f"h{k}" for k in hints)
        body.append(
            f"  have h{ident} : {clause(xs)} := "
            f"(show ∀ {args} : Bool, {premise} → {clause(xs)} from by decide +kernel) {args} {refs}"
        )
        db[ident] = xs
        last = ident
    if last <= len(lines) or db[last]:
        raise ValueError("missing final empty clause")
    return "\n".join([*body, f"  exact h{last}", "#print axioms refutation", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    args = parser.parse_args()
    source = reconstruct(args.cnf.read_text("ascii"), args.lrat.read_text("ascii"))
    subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT.joinpath("lean"),
        input=source,
        encoding="utf8",
        check=True,
    )
