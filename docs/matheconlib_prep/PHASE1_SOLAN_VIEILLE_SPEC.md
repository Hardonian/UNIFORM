# Phase 1 Canary Specification: `MathEconLibExamples/SolanVieille2002.lean`

> **Status:** Local additive design specification for `matheconlib#856` / `#254` (prep only; no external repos cloned, no PR opened).
> **Verified Sources:**
> - Game data: `examples/solan_vieille_2002.json`
> - Verification record: `docs/VERIFICATION_SOLAN_VIEILLE_2026-12-18.md` (landed on `main` via PR #12 at `bc75cb7`; current baseline `0ee1624`; internal pre-squash `feat/additive-rigor-suite` branch commit `c531c5320eded04761e8bbbc4f7d4c31df974a53`; Lean `4.36.0`)
> **Note on Lean Snippets:** Every Lean code block below is a **design skeleton (not a compiled proof)** intended to illustrate API shape and docstring layout prior to upstream `matheconlib` interface stabilization.

---

## 1. Literature Citation & Phase 1 Module Docstring

For MathEconLib's Phase 1 docstring requirement (`docBlame` + bibliographic provenance), `MathEconLibExamples/SolanVieille2002.lean` should cite:

- **Primary source:** Eilon Solan and Nicolas Vieille, *"Quitting games — an example"*, *International Journal of Game Theory* (*IJGT*) 31(3), pp. 365–381, Vol. 31 2002/2003, Fig. 2, p. 370.
- **Preprint / PDF URL:** <https://www.math.tau.ac.il/~eilons/notequitting4.pdf>
- **Transcription convention (from `examples/solan_vieille_2002.json`):**
  - Player 1 = row, Player 2 = column, Player 3 = top/bottom pair, Player 4 = left/right pair; `continue` is top/left.
  - Bitmask encoding for nonempty quitting subsets: bit $i \in \{0, 1, 2, 3\}$ is `1` iff Player $i + 1$ plays `quit`.

---

## 2. Exact Game Data (`examples/solan_vieille_2002.json`)

- **Players:** `Fin 4` (index `0` = Player 1, `1` = Player 2, `2` = Player 3, `3` = Player 4).
- **Stage Actions:** Binary `{continue, quit}` (represented as `Action` or `Fin 2` with `0 = continue`, `1 = quit`).
- **Continuation Payoff (mask `0`, no player quits forever):** `(0, 0, 0, 0)`.
- **Raw Payoff Alphabet & Bound:** `{-1, 0, 1, 4}`, so raw uniform payoff bound is $B = 4$.
- **Rescaled Payoff Alphabet & Bound (Schiffner / `1/4` rescaling):** Multiplying every payoff by `1/4` maps all payoffs cleanly into `{-1/4, 0, 1/4, 1} ⊆ [-1, 1]` ($B_{\text{rescaled}} = 1$).

### All 15 Absorbing Outcomes (Raw vs. `1/4`-Rescaled)

| Mask | Quitters (`Fin 4` indices) | Raw Payoff `(P1, P2, P3, P4)` | Rescaled `1/4` Payoff `(P1, P2, P3, P4)` |
| ---: | :--- | :--- | :--- |
| `0` *(cont.)* | `∅` (never absorbs) | `(0, 0, 0, 0)` | `(0, 0, 0, 0)` |
| `1` | `{0}` (P1) | `(1, 4, 0, 0)` | `(1/4, 1, 0, 0)` |
| `2` | `{1}` (P2) | `(4, 1, 0, 0)` | `(1, 1/4, 0, 0)` |
| `3` | `{0, 1}` (P1, P2) | `(1, 1, 1, 1)` | `(1/4, 1/4, 1/4, 1/4)` |
| `4` | `{2}` (P3) | `(0, 0, 1, 4)` | `(0, 0, 1/4, 1)` |
| `5` | `{0, 2}` (P1, P3) | `(1, 1, 1, 0)` | `(1/4, 1/4, 1/4, 0)` |
| `6` | `{1, 2}` (P2, P3) | `(0, 1, 1, 1)` | `(0, 1/4, 1/4, 1/4)` |
| `7` | `{0, 1, 2}` (P1, P2, P3) | `(1, 0, 0, 0)` | `(1/4, 0, 0, 0)` |
| `8` | `{3}` (P4) | `(0, 0, 4, 1)` | `(0, 0, 1, 1/4)` |
| `9` | `{0, 3}` (P1, P4) | `(1, 0, 1, 1)` | `(1/4, 0, 1/4, 1/4)` |
| `10` | `{1, 3}` (P2, P4) | `(1, 1, 0, 1)` | `(1/4, 1/4, 0, 1/4)` |
| `11` | `{0, 1, 3}` (P1, P2, P4) | `(0, 1, 0, 0)` | `(0, 1/4, 0, 0)` |
| `12` | `{2, 3}` (P3, P4) | `(1, 1, 1, 1)` | `(1/4, 1/4, 1/4, 1/4)` |
| `13` | `{0, 2, 3}` (P1, P3, P4) | `(0, 0, 0, 1)` | `(0, 0, 0, 1/4)` |
| `14` | `{1, 2, 3}` (P2, P3, P4) | `(0, 0, 1, 0)` | `(0, 0, 1/4, 0)` |
| `15` | `{0, 1, 2, 3}` (all) | `(-1, -1, -1, -1)` | `(-1/4, -1/4, -1/4, -1/4)` |

---

## 3. Exact Rational Period-2 Witness: `(x, z) = (1/4, 1/4)`

### Profile & Survival Probabilities

- **Period-2 stationary quitting probabilities:**
  - **Phase 0 (even stages $t = 0, 2, 4, \dots$):** `q_0 = (1/4, 0, 1/4, 0)`
  - **Phase 1 (odd stages $t = 1, 3, 5, \dots$):** `q_1 = (0, 1/4, 0, 1/4)`
- **Stage survival probability (both phases):**
  $$s_0 = s_1 = \left(1 - \frac{1}{4}\right)\left(1 - \frac{1}{4}\right) = \frac{9}{16}$$
- **2-stage cycle survival probability:**
  $$s_{\text{cycle}} = s_0 \cdot s_1 = \left(\frac{9}{16}\right)^2 = \frac{81}{256}$$
- **2-stage cycle absorption probability:**
  $$1 - s_{\text{cycle}} = 1 - \frac{81}{256} = \frac{175}{256}$$
- **One-stage absorbing payoff expectations** $c_\phi = \sum_{S \neq \emptyset} \Pr_\phi(S) r(S)$:
  - Raw: $c_0 = (1/4, 13/16, 1/4, 3/4)$, $c_1 = (13/16, 1/4, 3/4, 1/4)$.
  - Rescaled (`1/4`): $c_0^{(1/4)} = (1/16, 13/64, 1/16, 3/16)$, $c_1^{(1/4)} = (13/64, 1/16, 3/16, 1/16)$.

### Expected Payoffs, Best Pure Period-2 Deviations, and Exact Unilateral Regrets

Solving $v_0 = (c_0 + s_0 c_1) / (1 - s_0 s_1)$ and $v_1 = (c_1 + s_1 c_0) / (1 - s_0 s_1)$ yields the exact rational payoffs and unilateral period-2 regrets (where pure period-2 deviation `(a_0, a_1)` denotes action `a_0` in Phase 0 and `a_1` in Phase 1, with `0 = continue`, `1 = quit`):

#### Phase 0 (Starting at Stage $t = 0$)

| Player | Raw Value $v_{0,i}$ | Best Pure Dev `(a_0, a_1)` | Raw Best Dev Payoff | Raw Regret | Rescaled Value $v_{0,i}/4$ | Rescaled Best Dev | Rescaled Regret |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| P1 (`0`) | `181/175` | `(0, 0)` | `39/37` | **`128/6475`** | `181/700` | `39/148` | **`32/6475`** |
| P2 (`1`) | `244/175` | `(0, 0)` | `52/37` | `72/6475` | `61/175` | `13/37` | `18/6475` |
| P3 (`2`) | `172/175` | `(1, 0)` or `(1, 1)` | `1` | `3/175` | `43/175` | `1/4` | `3/700` |
| P4 (`3`) | `228/175` | `(0, 1)` | `21/16` | `27/2800` | `57/175` | `21/64` | `27/11200` |

#### Phase 1 (Starting at Stage $t = 1$, Symmetric Player-Pair Swap `(1 ↔ 2, 3 ↔ 4)`)

| Player | Raw Value $v_{1,i}$ | Best Pure Dev `(a_0, a_1)` | Raw Best Dev Payoff | Raw Regret | Rescaled Value $v_{1,i}/4$ | Rescaled Best Dev | Rescaled Regret |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| P1 (`0`) | `244/175` | `(0, 0)` | `52/37` | `72/6475` | `61/175` | `13/37` | `18/6475` |
| P2 (`1`) | `181/175` | `(0, 0)` | `39/37` | **`128/6475`** | `181/700` | `39/148` | **`32/6475`** |
| P3 (`2`) | `228/175` | `(1, 0)` | `21/16` | `27/2800` | `57/175` | `21/64` | `27/11200` |
| P4 (`3`) | `172/175` | `(0, 1)` or `(1, 1)` | `1` | `3/175` | `43/175` | `1/4` | `3/700` |

- **Maximum unilateral periodic regret (raw):** `128/6475` ($\approx 0.0197683$), attained by Player 1 in Phase 0 and Player 2 in Phase 1.
- **Maximum unilateral periodic regret (rescaled by `1/4`):** `32/6475` ($\approx 0.0049421$).
- **Exact algebraic period-2 equilibrium root (reference from verification record):**
  - Defining polynomial: $27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0$.
  - Unique real root isolated in $(26547470883022 / 10^{14},\; 26547470883024 / 10^{14})$ via Sturm sequence + 40-step exact `Fraction` bisection.
  - Note: Phase 1 targets the purely rational `(1/4, 1/4)` canary first to avoid algebraic-number overhead in the initial PR; the exact algebraic root is an optional follow-up.

---

## 4. `#254` API Recommendation: Fixed `[-1, 1]` vs. Parameterized `B` Payoff Bounds

Solan & Vieille (2002) Fig. 2 naturally uses integer payoffs in `{-1, 0, 1, 4}` ($B = 4$), whereas many stochastic-game uniform-equilibrium papers (and Schiffner-style normalizations) normalize payoffs into `[-1, 1]` ($B = 1$). Both conventions are mathematically equivalent by positive affine scaling, so `#254` has two clean options:

| Dimension | Option A: Fixed `[-1, 1]` Core (`B = 1`) | Option B: Parameterized Bound `B : ℝ` (`0 ≤ B`) |
| :--- | :--- | :--- |
| **Core definitions & proofs** | Simpler statements (`|r| ≤ 1`, tail error `≤ 2 * ρ^k`, no `B` parameter threading through `UE.Game`, `Anchor`, Abel lemmas). | Every uniform-equilibrium lemma carries `(B : ℝ)` and `0 ≤ B` (or `0 < B`), adding minor boilerplate. |
| **Literature examples (like SV02)** | Requires a `1/4` rescaling wrapper (`solanVieille2002Rescaled`) plus a `scalePayoff` invariance lemma showing `ε`-UE in raw game $\iff$ `(ε/B)`-UE in rescaled game. | Encodes Fig. 2 verbatim with `{-1, 0, 1, 4}` and `B = 4` directly, with `[-1, 1]` as the `B = 1` special case. |
| **Best-fit recommendation** | **Recommended if `#254` core already assumes `[-1, 1]`** (or `Set.Icc (-1) 1`): keep core clean and provide one reusable `QuittingGame.rescale (c : ℝ) (hc : 0 < c)` equivalence lemma so any bounded game with bound `B > 0` reduces to `[-1, 1]` in 10 lines. | **Recommended if `#254` core has not fixed `[-1, 1]` yet**: parameterize `bound : ℝ` (or prove `∃ B ≥ 0, ∀ s i, |r s i| ≤ B` automatically from `Fintype` finiteness) and still offer `rescale` for normalization. |

**Bottom line for Bo / maintainers:** Either option works seamlessly with `SolanVieille2002.lean`. If `#254` keeps fixed `[-1, 1]` payoffs, we ship `solanVieille2002Raw` (for exact transcription fidelity to Fig. 2) alongside `solanVieille2002` (scaled by `1/4` into `[-1, 1]`) plus a `rescale_regret` lemma linking raw `128/6475` to rescaled `32/6475`.

---

## 5. Design Skeleton (Not Compiled Proof)

> **Disclaimer:** The Lean 4 snippet below is a **design skeleton only** (not compiled against `matheconlib`). Names like `MathEconLib.GameTheory.QuittingGame` are placeholders pending `#254` / `#856`.

```lean
/-
Copyright (c) 2026 Contributors to MathEconLib. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ...
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs
-- public import MathEconLib.GameTheory.QuittingGame  -- placeholder (#254)

/-!
# Solan–Vieille (2002) Four-Player Quitting Game

This file encodes the four-player quitting game from Figure 2 of:

* E. Solan and N. Vieille, *Quitting games — an example*,
  IJGT 31(3), pp. 365–381, Vol. 31 2002/2003, Fig. 2, p. 370.

It provides both the raw integer-valued payoff table (`{-1, 0, 1, 4}`, bound `B = 4`)
and the `1/4`-rescaled payoff table in `[-1, 1]`, together with the exact rational
period-2 profile `(x, z) = (1/4, 1/4)` achieving maximum unilateral period-2 regret
`128/6475` (raw) and `32/6475` (rescaled).
-/

@[expose] public section

namespace MathEconLibExamples.SolanVieille2002

/-- Binary stage action in a quitting game (`continue` or `quit`). -/
inductive Action : Type
  | cont
  | quit
  deriving DecidableEq, Repr

/-- Bitmask (`0..15`) encoding which subset of `Fin 4` players quit at a stage. -/
def actionMask (a : Fin 4 → Action) : Fin 16 :=
  ⟨(if a 0 = .quit then 1 else 0) +
   (if a 1 = .quit then 2 else 0) +
   (if a 2 = .quit then 4 else 0) +
   (if a 3 = .quit then 8 else 0), by
    repeat' split_ifs <;> omega⟩

/-- Raw absorbing/continuation payoff table from Solan & Vieille (2002), Fig. 2. -/
def rawPayoffByMask : Fin 16 → Fin 4 → ℚ
  | ⟨0, _⟩  => ![0, 0, 0, 0]
  | ⟨1, _⟩  => ![1, 4, 0, 0]
  | ⟨2, _⟩  => ![4, 1, 0, 0]
  | ⟨3, _⟩  => ![1, 1, 1, 1]
  | ⟨4, _⟩  => ![0, 0, 1, 4]
  | ⟨5, _⟩  => ![1, 1, 1, 0]
  | ⟨6, _⟩  => ![0, 1, 1, 1]
  | ⟨7, _⟩  => ![1, 0, 0, 0]
  | ⟨8, _⟩  => ![0, 0, 4, 1]
  | ⟨9, _⟩  => ![1, 0, 1, 1]
  | ⟨10, _⟩ => ![1, 1, 0, 1]
  | ⟨11, _⟩ => ![0, 1, 0, 0]
  | ⟨12, _⟩ => ![1, 1, 1, 1]
  | ⟨13, _⟩ => ![0, 0, 0, 1]
  | ⟨14, _⟩ => ![0, 0, 1, 0]
  | ⟨15, _⟩ => ![-1, -1, -1, -1]

/-- Rescaled payoff table (`1/4` factor) taking values in `[-1, 1]`. -/
def rescaledPayoffByMask (m : Fin 16) (i : Fin 4) : ℚ :=
  rawPayoffByMask m i / 4

/-- Period-2 quitting probabilities for `(x, z) = (1/4, 1/4)`. -/
def period2QuitProb : Fin 2 → Fin 4 → ℚ
  | ⟨0, _⟩ => ![1 / 4, 0, 1 / 4, 0]
  | ⟨1, _⟩ => ![0, 1 / 4, 0, 1 / 4]

/-- Stage survival probability `9/16` in both phases. -/
def stageSurvival : ℚ := 9 / 16

/-- 2-stage cycle survival probability `81/256`. -/
def cycleSurvival : ℚ := 81 / 256

/-- 2-stage cycle absorption probability `175/256`. -/
def cycleAbsorption : ℚ := 175 / 256

/-- Maximum unilateral period-2 regret (raw `B = 4` scale). -/
def maxPeriod2RegretRaw : ℚ := 128 / 6475

/-- Maximum unilateral period-2 regret (rescaled `[-1, 1]` scale). -/
def maxPeriod2RegretRescaled : ℚ := 32 / 6475

end MathEconLibExamples.SolanVieille2002
```

---

## 6. MathEconLib PR Hygiene Checklist

Before opening a Phase 1 PR in `matheconlib` (once `#254` / `#856` interfaces are settled), verify every item below:

- [ ] **5-line Apache 2.0 header** at the top of `MathEconLibExamples/SolanVieille2002.lean` (`Copyright`, `Released under Apache 2.0...`, `Authors`).
- [ ] **LF line endings** (`\n` only, zero `\r\n` CRLF).
- [ ] **`autoImplicit = false`** (no implicit variables introduced without explicit binders).
- [ ] **`longLine ≤ 100`** (every line at most 100 characters).
- [ ] **`docBlame` clean** (module docstring with full Solan & Vieille 2002 Fig. 2 citation + docstrings on every public declaration).
- [ ] **Module system header**: `module`, `public import ...`, and `@[expose] public section` matching `matheconlib` conventions.
- [ ] **Allowed axioms only**: `#print axioms` on every exported theorem depends strictly on `{propext, Classical.choice, Quot.sound}` — zero `sorry`, `sorryAx`, `admit`, `native_decide`, or `Lean.ofReduceBool`.
