# Changelog

This project follows Semantic Versioning and keeps versioned JSON schema identifiers stable within a major schema version.

## 2026-12-23 — MathEconLib #991 rigor milestones and repository hardening

- Lean theorem milestones landed on `main`:
  - 54 public theorems at `c7442a9ba96b74762e078645f3eabd412de40443` (UG1--UG4 adapter baseline).
  - 98 public theorems at `edd423aeb7017d56603baea2850f349f9162751f` (PR #19, Phase 3 foundations).
  - 129 public theorems at `8e9b16a98a654a5d7ec2d242fe0467bacf4caa54` (PR #20, Phase 3 core reductions and period-2 bridge).
  - 174 public theorems at `a2450fe6105d2af786995974d12983cb5541d82e` (PR #21, Phase 4 detection, degree, and minmax foundations).
- Every public theorem is audited strictly inside `{propext, Classical.choice, Quot.sound}`; zero `sorry`/`admit`/`native_decide`/`Lean.ofReduceBool`/custom axioms.
- Added `scripts/verify_all.sh` one-command gate, grouped conservative Dependabot configuration, workflow concurrency/timeouts/permissions, LF `.gitattributes`, expanded `.gitignore`, `docs/ARCHITECTURE.md`, `CITATION.cff`, `SECURITY.md`, `CONTRIBUTING.md`, and PR template.
- Scope caveat: `Uniform.MathEconLib991Detection` formalizes the one-step finite-tree `Tree.weighted` layer; arbitrary-depth recursion remains out of scope pending MathEconLib #991 upstream work.
- Pinned Python `cvc5` bindings to `>=1.4.2,<1.5` after the 1.5.0 binding round-trip failures; Dependabot ignores `cvc5 >=1.5.0` until compatible.
- Removed tracked generated `audit_certificate.json` (local paths and stale timings) from git; it remains a local, gitignored audit output.

## 1.0.0rc1 — 2026-10-16

- Retained native cvc5 Alethe proofs from both the CLI and Python-binding paths, persisted each proof beside the exact original query bytes, and added an optional Carcara/drat-trim semantic harness (`scripts/check_smt_proofs.py`) with negative-path tests.
- Made external proof checking trust the explicit tool verdict lines: drat-trim's printed `s VERIFIED` is authoritative because upstream exits 1 on trivially-UNSAT inputs despite verifying them.
- Added a CI `proofcheck` job that installs released cvc5, Carcara, and CaDiCaL plus a pinned drat-trim build and runs the semantic proof gate on every push and pull request.
- Fixed `AlgebraicField.refine_interval` to honour `max_width` when the selected root is exactly a rational bisection midpoint.
- Added exact quitting-game, algebraic, stochastic-game, rational-polytope, grid, solver-campaign, Rust scanning, Lean, and local workbench components.
- Optimized stochastic regret evaluation by reusing induced kernels and solving only the deviating player's discounted system.
- Bundled versioned schemas and top-level examples in wheels with a public resource API.
- Hardened the local HTTP service with request limits, same-origin operation, security headers, strict JSON handling, and bounded grid requests.
- Replaced the unsound SMT “proof verification” claim with an explicitly structural trace audit; retained exact independent Farkas checking.
- Strengthened generated Lean certificates to recompute regret identities and bounds while documenting that game semantics remain outside the generated theorem.
- Changed elimination output to distinguish confirmed two-player interior solutions from unconfirmed eliminant roots and unsolved bivariate reductions.
- Added multi-version CI, both optional solver backends, isolated wheel smoke tests, release automation, dependency updates, and a scoped full-stack audit runner.
- Corrected documentation that previously promoted finite-grid observations or text scans as global or machine-checked conclusions.

## 0.3.0

- Added discounted stochastic-game SMT campaigns and exact model checking.
- Added exact rational polytope canonicalization and bounded periodic-grid search.

## 0.2.0

- Added univariate algebraic arithmetic and exact periodic certificates.

## 0.1.0

- Initial exact quitting-game workbench and Rust screening engine.
