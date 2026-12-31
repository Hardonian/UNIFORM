# UNIFORM `v2.0.0-rc1` Release Notes (Phase 9)

Release candidate turning **`Hardonian/UNIFORM`** into a standalone, fuzz-hardened,
Lean-backed proof-carrying equilibrium certificate, solver-interop, and benchmark platform
for finite multiplayer absorbing, quitting, and stochastic games.

---

## Highlights & Verified Capabilities

### 1. Lean 4.36.0 P5 Sturm-Sequence Certificate Kernel (`Uniform.Cert.Sturm`)
- Added [`lean/Uniform/Cert/Sturm.lean`](../lean/Uniform/Cert/Sturm.lean) bridging the fast
  computable `List ℚ` Sturm-sequence evaluator (`Uniform.Phase8.SturmCert`) to Mathlib
  `Polynomial ℚ` and real-analysis root existence (`SturmCert.exists_real_root` via
  `intermediate_value_Icc` / `intermediate_value_Icc'` on `p.map (algebraMap ℚ ℝ)`).
- Kernel-verified proof-carrying `SturmCert` instances with real uniqueness (`∃!`):
  - `svQuarticCert`: Solan–Vieille period-2 quartic
    $27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0$ on $[1/4, 27/100]$.
  - `goldenPolyCert`: three-player golden-ratio equilibrium $x^2 + x - 1 = 0$ on $[1/2, 2/3]$.
- Automated bit-for-bit cross-check test confirming exact rational coefficients and endpoints
  match `tools/uniform_cert/sturm.py` and exported JSON certificates.

### 2. P2 Subgame `liminf`/`limsup` Helpers & P4 Multi-State Non-Absorbing Expansion
- **P2 Lean Helpers (`Uniform.Phase9.PathwiseSPEHelpers`):** Proves uniform Cesàro subgame
  bounds, `subgame_liminf_ge_of_subgameDelivers`, `subgame_limsup_le_of_subgameDelivers`,
  `subgame_deviation_limsup_le_of_subgameDelivers`, and `at_most_four_subgame_liminf_limsup`
  (zero `sorry`, standard axioms only).
- **P2 Oracle Envelope Guard:** `tools/uniform_cert/verifier.py` rejects incompatible
  `lambda_normalized` conventions on `pathwise_liminf_limsup_spe` certificates and validates
  optional `p2_bounds` (`liminf_lower ≤ value ≤ limsup_upper`, width `≤ 2ε`).
- **P4 Multi-State Expansion:** Added `check_non_absorbing_cycles` and exact `Fraction`
  `verify_discount_scaling_invariance` (`V_norm == (1 - γ) V_unnorm`) in
  `tools/uniform_interop/openspiel_adapter.py`, plus the discounted P4 multi-state benchmark
  (`benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json`).

### 3. Fuzz-Hardened Zero-Dep Standalone Verifier (`tools/uniform_cert/`)
- Runs cleanly on **Python 3.10+ stdlib only** (`fractions`, `hashlib`, `itertools`, `json`,
  `re`) with zero required third-party dependencies for `verify`. Optional Ed25519 signing/verify
  support uses `cryptography` (install via `pip install cryptography` as optional `[signing]`
  extra).
- Hardened against negative-security vectors: `2 MB` max payload cap, `32`-level JSON nesting
  depth limit, `parse_constant` rejection of `NaN`/`Infinity`/`-Infinity`, `parse_float` rejection
  of all IEEE-754 floats, strict `additionalProperties: false` key checks, and regex-validated
  `certificate_id`.
- Deterministic property/fuzz harness (`tools/tests/test_fuzz_cert.py`): 50 random Gambit `.nfg`
  exact rational round-trips, 40 random multi-state OpenSpiel `1/λ` invariance trials, 100%
  tamper-mutation rejection, and prompt-injection/malformed-JSON tests.

### 4. Reproducible Bundle & Release Scorecard
- Added [`scripts/build_cert_bundle.py`](../scripts/build_cert_bundle.py) generating sorted
  [`SHA256SUMS`](../SHA256SUMS) and machine-readable
  [`docs/RELEASE_SCORECARD.json`](RELEASE_SCORECARD.json).

---

## Honest Open Frontiers (Zero `sorry` in Tree)

| Frontier | Closed in `v2.0.0-rc1` | Remaining `OPEN` Subgoal |
| :---: | :--- | :--- |
| **P2** | Absorbing-game pathwise `liminf`/`limsup` (`Uniform.Phase7.PlayLaw`); expected Cesàro subgame `liminf`/`limsup` SPE bounds (`Uniform.Phase9.PathwiseSPEHelpers`) | Pathwise expectation `E[liminf avg_n]` / `E[limsup avg_n]` under subgame conditional play-laws `Law p (shiftPlan σ h) μ` for all histories `h` |
| **P4** | Exact rational multi-state Markov oracle, OpenSpiel `1/λ` scaling guard, non-absorbing cycle checker, 2 oracle-verified benchmarks | Lean 4 formalization of Mertens–Neyman (1981) zero-sum uniform value and Solan–Vieille (2002) multiplayer uniform correlated equilibrium |
| **P5** | `Uniform.Cert.Sturm` (`Polynomial ℚ` `SturmCert`, IVT soundness, `∃!` real roots for SV quartic & golden quadratic) + Python exact `0`-regret algebraic oracle | General-degree Sturm multiplicity counting soundness theorem in Lean and in-kernel `ℚ[z]/(p(z))` zero-regret `Game.Delivers` bridge |

---

## Quick Verification Commands

```bash
# 1. Standalone certificate oracle (Python stdlib only, zero Lean required)
env -u TMPDIR bash -n scripts/verify_oracle.sh
./scripts/verify_oracle.sh certificates/solan_vieille_4p_quitting.cert.json \
  certificates/p5_sturm_3p_irrational.cert.json \
  certificates/p5_sturm_solan_vieille_exact.cert.json

# 2. Benchmarks, bundle checksums & fuzz/security test suite
python3 scripts/run_benchmarks.py --markdown
python3 scripts/build_cert_bundle.py --check
uv run pytest -q

# 3. Full Lean 4.36.0 build, strict lint, expanded axiom audit & statement-hash lock
cd lean && lake build Uniform UniformTest && cd ..
python3 scripts/check_lean_axioms.py --json
python3 scripts/check_statement_lock.py
```
