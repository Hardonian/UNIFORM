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

## Next safe queue (no upstream dependency)

| Priority | Area | Safe increment | Verification |
| :---: | :--- | :--- | :--- |
| P1 | Lean | `Delivers` monotonicity in `ε` and `IsUniformEquilibriumPayoff` monotonicity (same profile witnesses smaller `ε` from larger `ε`) | Build + axiom gate |
| P1 | Lean | `FinDist` expectation linearity/congruence for constant shifts (`expect_const_add`) and `average`/`discounted` algebra for constant streams where summable | Build + axiom gate |
| P1 | Lean | Generic one-player quitting-game valuation wrapper and deterministic period-2 parity lemmas (`periodTwoProfile` recursion identities) | Build + axiom gate |
| P2 | Python | Property tests asserting `rational_object`/`parse_rational_object` round-trips over every example JSON rational and exact `Fraction` invariance under JSON dump/load | `pytest -q` |
| P2 | Python | Add a deterministic `scripts/check_precision_contract.py` that fails if `src/uniform_lab` rational code introduces float literals or non-atomic output writes | Script + CI |
| P2 | Performance | Profile `periodic_regret_certificate` and grid hot loops; only memoize helper calls when output is byte-identical on existing fixtures | Timing + snapshot tests |
| P3 | CI | Cache Lean `.lake` dependencies safely and optionally run `lake lint` if the pinned toolchain supports the existing linter config | CI run |
| P3 | Docs | Keep `READINESS_AUDIT.md` evidence refreshed whenever theorem counts or timings change | Diff review |

## Explicitly deferred until MathEconLib lands

- Phase 2 `uniform_equilibrium` theorem and final `MathEconLib.GameTheory.Stochastic` upstream
  module sequence (UG1--UG4) — wait for upstream signatures to freeze.
- Phase 3 Abel/Cesàro transfer and supermartingale/gluing proofs — keep the noted
  `Tree.weighted` vs `no_max`/`Sound.top` distinction; do not import speculative upstream
  internals.
- Any rewrite of solver, exporter, or game schemas that would change existing JSON contracts.
- New heavyweight dependencies or cloud services.
