# UNIFORM Formalization Blueprint

This directory contains the `leanblueprint` specification linking the
mathematical theorems of:

1. **Solan & Vieille (2002/2003)** — *Quitting Games -- An Example* (IJGT 31, 365--381) and *Correlated Equilibrium in Stochastic Games* (GEB 38, 362--399),
2. **Cardozo (Dec 2026)** — *Uniform equilibrium in absorbing games with finitely many players* (`arXiv:2612.27766v1`), and
3. **Cardozo (Dec 2026)** — *Subgame perfect equilibria in finite quitting games* (`arXiv:2612.27767v1`)

directly to their machine-checked Lean 4.36.0 declarations in `lean/Uniform/`.

## Local Build & Validation

Validate every `\lean{...}` declaration link and the `\uses{...}` dependency DAG
against the compiled Lean environment (no TeX installation required):

```bash
python scripts/check_blueprint.py
```

Build the interactive HTML blueprint and PDF locally (requires `leanblueprint`,
`graphviz`, and TeX Live):

```bash
cd lean
pip install leanblueprint
leanblueprint web
leanblueprint pdf
```

In CI, `.github/workflows/docs-blueprint.yml` builds both `doc-gen4` API docs
and the `leanblueprint` web/PDF outputs automatically.
