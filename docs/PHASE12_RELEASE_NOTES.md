# UNIFORM `v2.0.0-rc4` — Phase 12 Release Notes (Premier Lean 4 Lab Workbench)

This release was tested on Windows only. Rust replay used a subprocess because the
PyO3/Maturin extension was unavailable. All four previously deferred Lean compilation
tests passed, as did the Farkas and Sturm kernel checks. Seven optional external
proof checks were skipped because the cvc5 CLI, Carcara, CaDiCaL and drat-trim
were unavailable. The cvc5 Python binding was installed.

Phase 12 transforms UNIFORM from a research repository into an end-to-end,
multi-language exact-verification workbench spanning Lean 4.36.0, zero-float Rust, Python,
stdio MCP, and a live local web workbench — with **11/11 benchmarks `LEAN_VERIFIED`**
(0 `PROPOSED` remaining).

## Highlights

### 1. Lean 4.36.0 Tactics, Big Match Separation & 11/11 `LEAN_VERIFIED` Benchmarks
- **`lean/Uniform/Phase12/Tactics.lean`**: Reusable finite-game combinators (`boolDist`,
  `isUniformEquilibrium_of_stage_bounds`, `isUniformCorrelatedEquilibrium_of_stage_bounds`,
  `hasUniformValue_of_const_shapleyFixed`) and Lean 4 tactic macros (`uniform_simplex_bool`,
  `decide_sturm_root`, `uniform_bellman_const`).
- **`lean/Uniform/Phase12/BenchmarkReceipts.lean`**:
  - Closed the final two `PROPOSED` benchmark certificates into `LEAN_VERIFIED` receipts:
    `threePlayerAbsorbingGame_isUniformEquilibriumPayoff` and
    `p5Golden3pGame_isUniformEquilibriumPayoff`.
  - Formalized the classic **Blackwell–Ferguson (1968) Big Match** game (`bigMatchGame`),
    proving `bigMatchGame_hasUniformValue_half`, `bigMatchGame_no_optimal_stationary`, and
    `bigMatchGame_no_stationary_guarantees_quarter`.
- **`lean/Uniform/Phase11/GrimTriggerCE.lean`**: Eliminated the last Lean `linarith` info
  diagnostic so `lake build Uniform UniformTest` builds with **0 errors and 0 warnings**.
- **Axiom Audit**: `133` modules, `6,199` kernel-verified theorems (`4,087` public / `2,112`
  private) and 2,799 definitions, strictly inside `{propext, Classical.choice, Quot.sound}`, `0` custom axioms,
  `0` forbidden tokens.

### 2. Independent Zero-Float Rust Oracle (`rust-scanner`)
- Added a `#![forbid(unsafe_code)]` Rust exact-arithmetic oracle:
  - `rust-scanner/src/exact_rat.rs`: arbitrary-precision base-`10^9` `BigInt` and reduced `BigRat`.
  - `rust-scanner/src/sturm.rs`: exact `QPoly`, `poly_gcd`, `is_square_free`, `sturm_chain`,
    `sign_variations`, `sturm_root_count`, `certify_sturm_interval`.
  - `rust-scanner/src/cert.rs`: pure-Rust FIPS 180-4 SHA-256, canonical JSON serializer, and
    strict `uniform-cert-v1` verifier (`uniform_cert_rs verify` / `sturm`).
- Differential parity suite (`tests/test_rust_oracle_parity.py`) verifies bit-for-bit agreement
  between Rust and Python across all 11 repository certificates and Sturm cases.

### 3. Unified `uniform` CLI Bench & Stdio MCP Server
- Added first-class `uniform` subcommands: `cert-verify`, `cert-diff`, `bench`,
  `interop-gambit`, `export-latex`, `export-lean-farkas`, `export-lean-sturm`, `init`,
  `repro`, `doctor --fix --json`, and `mcp-serve`.
- The CLI serves six read-only tools through `src/uniform_lab/mcp.py`. See the
  [command reference](ASTRA_WORKBENCH.md) for input and path restrictions.
  The original seven-tool Python interface remains available in `mcp_server.py`.
- **Upgraded Web Workbench (`src/uniform_lab/server.py`, `web/`)**: Added JSON nesting depth
  guard (`MAX_JSON_DEPTH = 32`), live `/api/benchmarks`, `/api/cert/verify`, `/api/cert/latex`,
  `/api/sturm/isolate`, `/api/export-lean`, and the interactive **Certs & Benchmarks** view.

### 4. Zero-Float AST Auditor, Trust-Boundary Auditor & Semantic Lean 4 Exporters
- `scripts/check_no_float_in_exact.py` checks Python syntax trees and Rust tokens.
  All 48 files in scope passed. The audit excludes the solver, solver worker and
  floating-point candidate scanner. Decimal estimates use exact ties-to-even rounding.
- `scripts/check_trust_boundary.py` compares benchmark and certificate replay,
  checksums and published release claims with the scorecard. Its `--axiom-json`
  option also checks the scorecard against a fresh Lean audit.
- `scripts/check_trust_boundaries.py` checks exact arithmetic, Lean sources,
  checksum integrity, certificate provenance and release versions.
- **`export_farkas_lean` & `export_sturm_lean`**: Semantic Lean 4.36.0 exporters producing
  kernel-verified `¬ ∃ x, A x ≤ b` Farkas infeasibility proofs and `SturmSoundness`-backed
  `∃! x ∈ (lo, hi)` unique-real-root theorems, tested live under `lake env lean`.
