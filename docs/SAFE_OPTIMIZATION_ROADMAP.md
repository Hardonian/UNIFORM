# UNIFORM Safe Optimization, Precision Tooling, and Lean Robustness Roadmap

Status: active while awaiting upstream MathEconLib #991 interface stabilization.
Scope: additive, non-breaking improvements to Hardonian/UNIFORM only.

## Guardrails

- No `sorry`, `sorryAx`, `admit`, `native_decide`, `Lean.ofReduceBool`, `unsafe`,
  `implemented_by`, or custom axioms in checked-in Lean.
- Every public theorem must pass `python3 scripts/check_lean_axioms.py` with dependencies in
  `{propext, Classical.choice, Quot.sound}`.
- Python rational paths must stay exact `fractions.Fraction`; JSON rejects floats, NaN,
  Infinity, duplicate keys, and malformed documents.
- Keep the `Uniform.MathEconLib991` adapter namespace additive; do not change
  `Uniform.Certificate` or `src/uniform_lab/lean_exporter.py` contracts.
- Writes are atomic (`atomic_write_text` / `atomic_write_bytes`); subprocesses use explicit
  argument lists and bounded timeouts; no `shell=True`.
- CI keeps `permissions: contents: read`, pins actions to commit SHAs, and runs secret scan,
  lint, strict mypy, pytest, `lake build`, and the `#print axioms` gate.

## Completed in the current safe pass

1. **Lean adapter robustness (implemented):**
   - `FinDist.expect_add`, `FinDist.abs_expect_le`, `FinDist.expect_mono`.
   - `Game.abs_stage_le_payoffBound`, `Game.abs_stream_le_payoffBound`.
   - Existing `Game.payoffBound` is derived from `∑ |r_i(s, a)|`; boundedness now propagates
     through finite expectations and the stage recursion without adding an upstream `B` field.
2. **Precision tooling (implemented):**
   - Strict JSON loader (malformed/duplicate/NaN rejection), exact `num`/`den` rational witness
     objects, sorted-key deterministic JSON, atomic artifact writes, bounded subprocess calls.
   - `scripts/check_secrets.py` regex fallback and `scripts/check_lean_axioms.py` repo-wide
     `#print axioms` gate wired into CI.
3. **Lean canary precision (implemented):**
   - Raw Solan--Vieille (2003) bound `4`, `1/4`-rescaled bound `≤ 1`, exact period-2 regrets
     `128/6475` and `32/6475`, scaling-invariance lemmas, absorbing self-loop constructors.
4. **Documentation/citations (implemented):**
   - `docs/MATHECONLIB_991_ALIGNMENT.md`, `docs/READINESS_AUDIT.md`, corrected citation
     years/venues, and `#print axioms` evidence.

## Phase 3 foundations pass (completed)

- [x] `Uniform.MathEconLib991Phase3` boundedness: `average_abs_le`,
  `discounted_abs_le`, `discounted_summable`, `summable_discounted_weights`,
  `Game.abs_average_stream_le_payoffBound`, `Game.abs_discounted_stream_le_payoffBound`.
- [x] Positive scaling equivariance (`c > 0`): `Game.scale`, `stage_scale`, `stream_scale`,
  `average_const_mul`, `discounted_const_mul`, `Game.Delivers.scale`,
  `Game.delivers_scale_average`, `Game.delivers_scale_discounted`,
  `Game.IsUniformEquilibriumPayoff.scale`, plus the `1/4` Solan--Vieille instantiation
  (`solanVieille2002RescaledRegretScale`, `solanVieille2002Scaled`).
- [x] Tolerance monotonicity: `Game.Delivers.mono_eps`.
- [x] Sequence-only Abel/Cesaro bridge: `prefixSum`, `discounted_eq_l_sq_tsum_prefixSum`,
  and `abel_avg_to_disc` with explicit threshold
  `l₀ = min (1/2) (e / (4 * (2 * B * N^2 + 1)))`.
- [x] Uniform payoff bounds: `Game.Cap`, `Game.Floor`, `Game.Floor.le_target`,
  `Game.Cap.ge_target`.
- [x] Continuation and truncation helpers: `Game.stage_succ`, `tail`,
  `abs_average_succ_sub_average_tail_le`, and period-2 parity/phase helpers
  (`periodTwoStrategy_apply`, `periodTwoStrategy_cons_of_even/odd`,
  `periodTwoProfile_cons_of_even/odd`, `stage_zero_periodTwo`, `stage_succ_periodTwo`).
- [x] CI hygiene fixes discovered on `c7442a9`: renamed Lean definitions to satisfy the
  mathlib underscore linter, suppressed the intentional `Game.ofRat` unused-implicit
  lint, and added `pythonpath = ["."]` so `tests/test_exporter_hardening.py` can import
  `scripts.check_secrets` under `uv run pytest`.

## Next safe queue (no upstream dependency)

| Priority | Area | Safe increment | Verification |
| :---: | :--- | :--- | :--- |
| P2 | Python | Property tests asserting `rational_object`/`parse_rational_object` round-trips over every example JSON rational and exact `Fraction` invariance under JSON dump/load | `pytest -q` |
| P2 | Python | Add a deterministic `scripts/check_precision_contract.py` that fails if `src/uniform_lab` rational code introduces float literals or non-atomic output writes | Script + CI |
| P2 | Performance | Profile `periodic_regret_certificate` and grid hot loops; only memoize helper calls when output is byte-identical on existing fixtures | Timing + snapshot tests |
| P3 | CI | Cache Lean `.lake` dependencies safely and optionally run `lake lint` if the pinned toolchain supports the existing linter config | CI run |
| P3 | Docs | Keep `READINESS_AUDIT.md` evidence refreshed whenever theorem counts or timings change | Diff review |

## Explicitly deferred until MathEconLib lands

- Phase 2 `uniform_equilibrium` theorem and final `MathEconLib.GameTheory.Stochastic` upstream
  module sequence (UG1--UG4) — wait for upstream signatures to freeze.
- Phase 3 supermartingale/gluing proofs beyond the sequence-only Abel/Cesàro bridge — keep the
  noted `Tree.weighted` vs `no_max`/`Sound.top` distinction; do not import speculative upstream
  internals.
- Any rewrite of solver, exporter, or game schemas that would change existing JSON contracts.
- New heavyweight dependencies or cloud services.
