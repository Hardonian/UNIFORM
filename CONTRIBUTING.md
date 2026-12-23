# Contributing

Contributions are welcome, especially small exact counterexamples, independently checkable
certificates, regression tests, schema improvements, and maintenance that preserves the
stated trust boundaries.

## Five-minute setup

Requirements: a POSIX shell, `git`, Python 3.11+, `uv`, and for Lean work `elan`/`lake`.

```bash
# 1. Lean toolchain (only needed for Lean gates)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
source "$HOME/.elan/env"

# 2. Python environment (frozen lockfile; includes optional SMT backends)
uv sync --frozen --extra dev --extra solvers

# 3. Run the full local gate
./scripts/verify_all.sh
```

The gate runs `lake build`, `lake lint`, `scripts/check_lean_axioms.py`, `pytest -q`,
`ruff check .`, `mypy`, and `scripts/check_secrets.py` with per-step timings and exits
nonzero on the first failure. From inside `lean/`, `lake build` also provisions the pinned
Lean 4 toolchain through `lean/lean-toolchain`.

### Lean proof-integrity bar

- Compile with `cd lean && lake build` and pass `lake lint`.
- Zero occurrences of `sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `unsafe`,
  `implemented_by`, or custom `axiom` declarations.
- Every public theorem must depend strictly on axioms
  `⊆ {propext, Classical.choice, Quot.sound}`, verified by
  `python3 scripts/check_lean_axioms.py`.
- Repository-maintenance changes must not alter existing public theorem names, types, or
  proof logic. MathEconLib #991 proof work is paused; see `docs/ARCHITECTURE.md`.
- Do not omit or suppress compiler/linter errors to make a gate pass; fix the root cause.

### Python and Rust

- Python: strict `fractions.Fraction` arithmetic for exact claims, no silent floats; strict
  JSON parsing; bounded subprocess calls with explicit argument lists.
- Rust changes (`rust-scanner/`): `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, and `cargo test --release` must pass.

## Scientific and citation hygiene

- State the strategy class, horizon/discount, grid, and solver timeout.
- Call a grid result “complete” only when every enumerated profile was evaluated.
- Do not promote a finite-grid observation to a continuous-domain theorem.
- Treat SAT models as candidates until exact re-evaluation passes; treat UNSAT as scoped to
  the emitted formula unless a proof is independently checked.
- Use verified citations and venue/year/pages; never invent bibliographic details. See
  `docs/SOURCES.md` and `docs/MATHECONLIB_991_ALIGNMENT.md`.
- Add a regression test and, for JSON, a versioned Draft 2020-12 schema.

## Pull requests

Use `.github/PULL_REQUEST_TEMPLATE.md`. Keep unrelated changes separate, update
`CHANGELOG.md` for user-visible behavior, document compatibility effects, and summarize the
exact verification commands and trust assumptions. Security reporting follows `SECURITY.md`;
never commit secrets or open a public issue containing credentials.
