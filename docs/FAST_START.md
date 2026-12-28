# Fast-Start Verification Guide (< 2 Minutes with Mathlib Cache)

Verify UNIFORM's entire Lean 4.36.0 formalization locally—including Cardozo (2026)
absorbing/quitting uniform equilibrium, Cardozo (2026) quitting-game SPE,
Solan–Vieille (2002/2003) proof-carrying rational certificates, and anti-vacuity
witnesses—without compiling Mathlib from scratch.

## Option A: Local CLI (Under 2 Minutes)

Prerequisites: [`elan`](https://github.com/leanprover/elan) (which installs pinned
`leanprover/lean4:v4.36.0` automatically) and Python 3.11+.

```bash
git clone https://github.com/Hardonian/UNIFORM.git
cd UNIFORM/lean

# 1. Fetch prebuilt Mathlib 4.36.0 oleans (~30-60s)
lake exe cache get

# 2. Build the full UNIFORM library + anti-vacuity witnesses
lake build Uniform UniformTest.AntiVacuity

# 3. Run the independent Lean kernel checker (built-in leanchecker)
lake env leanchecker Uniform.Audit.Interface Uniform.Audit.RationalCertificate Uniform.CardozoAbsorbing2026 Uniform.CardozoQuittingSPE2026

# 4. Run full public + private axiom audit, statement-hash lock, and blueprint check
cd ..
python scripts/check_lean_axioms.py --json
python scripts/check_statement_lock.py
python scripts/check_blueprint.py
```

## Option B: GitHub Codespaces / VS Code Dev Container

Open the repository in VS Code Dev Containers or GitHub Codespaces using
[`.devcontainer/devcontainer.json`](../.devcontainer/devcontainer.json). The
container automatically installs `uv`, `elan` pinned to `leanprover/lean4:v4.36.0`,
and runs `cd lean && lake exe cache get` during `postCreateCommand`.

## Quick Inspection Without Proof Internals

To inspect every proved top-level statement without reading the 80+ internal proof
modules:

- Plain-math + exact Lean signatures: [`THEOREMS.md`](../THEOREMS.md)
- Decoupled Lean interface module: [`lean/Uniform/Audit/Interface.lean`](../lean/Uniform/Audit/Interface.lean)
- Proof-carrying rational certificate checker: [`lean/Uniform/Audit/RationalCertificate.lean`](../lean/Uniform/Audit/RationalCertificate.lean)
- Interactive blueprint DAG source: [`lean/blueprint/src/content.tex`](../lean/blueprint/src/content.tex)
