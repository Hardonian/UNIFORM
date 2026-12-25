/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991UG2Bridge

/-!
# Asymmetric-Budget 3-Front Discrete Colonel Blotto (`B₁ = 5` vs `B₂ = 3`)

This module formalizes an asymmetric-budget discrete 3-battlefield Colonel Blotto game where the
advantaged commander (`strong`, budget `B₁ = 5`, 21 pure allocations) faces the disadvantaged
commander (`weak`, budget `B₂ = 3`, 10 pure allocations) across `3` battlefields, directly inside
UNIFORM's `StrategicGame`, `EquilibriumProblem`, and `Uniform.MathEconLib991.Game` interfaces.

## Exact Rational Mixed Equilibrium Witness (`v* = 7/6`)

* **Strong commander (`B₁ = 5`) equilibrium mixture (`strongEqDist`):** uniform `1/6` over the 6
  allocations `{(2,2,1), (2,1,2), (1,2,2), (3,1,1), (1,3,1), (1,1,3)}` (front marginal
  `1 ↦ 1/2, 2 ↦ 1/3, 3 ↦ 1/6`).
* **Weak commander (`B₂ = 3`) equilibrium mixture (`weakEqDist`):** uniform `1/6` over the 6
  allocations `{(3,0,0), (0,3,0), (0,0,3), (2,1,0), (1,0,2), (0,2,1)}` (front marginal
  `0 ↦ 1/2, 1 ↦ 1/6, 2 ↦ 1/6, 3 ↦ 1/6`).

## Main Results (Completely Proved)

1. **Advantaged Win-Margin Floor (`strong_guarantee_ge_seven_sixths`):** Against every pure and
   mixed allocation of `weak`, `strongEqDist` guarantees an expected win margin of at least `7/6`
   battlefields (strictly exceeding `+1`).
2. **Optimal Defense Cap (`weak_cap_le_seven_sixths`):** Against every pure allocation of `strong`
   (proved via the linear single-front upper bound `g_weak(k) ≤ k/3 - 1/6`), `weakEqDist` caps
   `strong`'s expected win margin at `7/6`.
3. **Exact Mixed Nash Equilibrium (`blottoAsymMixedGame_isNash`):** `(strongEqDist, weakEqDist)`
   is an exact zero-regret Nash equilibrium with game value `(7/6, -7/6)`.
4. **No Pure Nash Equilibrium (`no_pure_nash_equilibrium`):** Since every pure payoff is an
   integer while any Nash equilibrium of this zero-sum game must attain value `7/6 ∉ ℤ`, no pure
   Nash equilibrium exists.
5. **Repeated Uniform Equilibrium (`blottoAsymRepeatedGame_isUniformEquilibriumPayoff`):** Lifted
   to a 1-state stochastic `Game`, the stationary profile delivers exact uniform equilibrium payoff
   `(7/6, -7/6)` over all arbitrary history-dependent deviations (`deviation_iff`,
   `Function.update`, `Game.hasUniformPayoffs_iff_joint`).
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Examples.BlottoAsymmetric

/-- Two commanders with asymmetric troop budgets (`strong`: 5 units, `weak`: 3 units). -/
inductive Player where
  | strong
  | weak
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.strong, .weak}
  complete i := by cases i <;> simp

/-- Allocation of `5` indivisible troop units across `3` fronts (`strong` commander). -/
abbrev StrongAlloc := {x : Fin 3 → Fin 6 // (x 0).val + (x 1).val + (x 2).val = 5}

/-- Allocation of `3` indivisible troop units across `3` fronts (`weak` commander). -/
abbrev WeakAlloc := {y : Fin 3 → Fin 4 // (y 0).val + (y 1).val + (y 2).val = 3}

/-- Player-indexed pure allocation space. -/
abbrev Action : Player → Type
  | .strong => StrongAlloc
  | .weak => WeakAlloc

instance (i : Player) : Fintype (Action i) := by
  cases i <;> dsimp [Action] <;> infer_instance

instance (i : Player) : DecidableEq (Action i) := by
  cases i <;> dsimp [Action] <;> infer_instance

/-- Helper constructor for `StrongAlloc`. -/
def mkStrong (a b c : Fin 6) (h : a.val + b.val + c.val = 5) : StrongAlloc :=
  ⟨fun f => match f with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c, h⟩

/-- Helper constructor for `WeakAlloc`. -/
def mkWeak (a b c : Fin 4) (h : a.val + b.val + c.val = 3) : WeakAlloc :=
  ⟨fun f => match f with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c, h⟩

/-- Support point `(2, 2, 1)` for `strong`. -/
def s221 : StrongAlloc := mkStrong 2 2 1 (by decide)

/-- Support point `(2, 1, 2)` for `strong`. -/
def s212 : StrongAlloc := mkStrong 2 1 2 (by decide)

/-- Support point `(1, 2, 2)` for `strong`. -/
def s122 : StrongAlloc := mkStrong 1 2 2 (by decide)

/-- Support point `(3, 1, 1)` for `strong`. -/
def s311 : StrongAlloc := mkStrong 3 1 1 (by decide)

/-- Support point `(1, 3, 1)` for `strong`. -/
def s131 : StrongAlloc := mkStrong 1 3 1 (by decide)

/-- Support point `(1, 1, 3)` for `strong`. -/
def s113 : StrongAlloc := mkStrong 1 1 3 (by decide)

/-- Support point `(3, 0, 0)` for `weak`. -/
def w300 : WeakAlloc := mkWeak 3 0 0 (by decide)

/-- Support point `(0, 3, 0)` for `weak`. -/
def w030 : WeakAlloc := mkWeak 0 3 0 (by decide)

/-- Support point `(0, 0, 3)` for `weak`. -/
def w003 : WeakAlloc := mkWeak 0 0 3 (by decide)

/-- Support point `(2, 1, 0)` for `weak`. -/
def w210 : WeakAlloc := mkWeak 2 1 0 (by decide)

/-- Support point `(1, 0, 2)` for `weak`. -/
def w102 : WeakAlloc := mkWeak 1 0 2 (by decide)

/-- Support point `(0, 2, 1)` for `weak`. -/
def w021 : WeakAlloc := mkWeak 0 2 1 (by decide)

instance : Nonempty StrongAlloc := ⟨s221⟩
instance : Nonempty WeakAlloc := ⟨w300⟩
instance (i : Player) : Nonempty (Action i) := by cases i <;> dsimp [Action] <;> infer_instance

/-- Integer single-front battle score (`+1` win, `0` tie, `-1` loss). -/
def frontScoreInt (a b : ℕ) : ℤ :=
  if b < a then 1 else if a < b then -1 else 0

/-- Rational single-front battle score. -/
def frontScore (a b : ℕ) : ℚ := (frontScoreInt a b : ℚ)

/-- Integer sum-of-fronts payoff to `strong`. -/
def asymPayoffInt (x : StrongAlloc) (y : WeakAlloc) : ℤ :=
  frontScoreInt (x.1 0).val (y.1 0).val +
    frontScoreInt (x.1 1).val (y.1 1).val +
    frontScoreInt (x.1 2).val (y.1 2).val

/-- Rational sum-of-fronts payoff to `strong`. -/
def asymPayoff (x : StrongAlloc) (y : WeakAlloc) : ℚ :=
  frontScore (x.1 0).val (y.1 0).val +
    frontScore (x.1 1).val (y.1 1).val +
    frontScore (x.1 2).val (y.1 2).val

lemma asymPayoff_eq_intCast (x : StrongAlloc) (y : WeakAlloc) :
    asymPayoff x y = (asymPayoffInt x y : ℚ) := by
  unfold asymPayoff asymPayoffInt frontScore
  push_cast
  rfl

/-- Zero-sum stage payoff vector (`strong` receives `+asymPayoff`, `weak` receives `-asymPayoff`).
-/
def stagePayoff (i : Player) (a : ∀ j, Action j) : ℚ :=
  match i with
  | .strong => asymPayoff (a .strong) (a .weak)
  | .weak => -asymPayoff (a .strong) (a .weak)

/-- Pure strategic game of asymmetric 3-front Colonel Blotto (`5` vs `3`). -/
def blottoAsymPureGame : StrategicGame Player Action ℝ where
  payoff i a := (stagePayoff i a : ℝ)

/-- Mixed-extension strategic game of asymmetric 3-front Colonel Blotto (`5` vs `3`). -/
def blottoAsymMixedGame : StrategicGame Player (fun i => FinDist (Action i)) ℝ where
  payoff i d := (FinDist.productD d).expect fun a => (stagePayoff i a : ℝ)

/-! ## Equilibrium Mixtures (`strongEqDist` and `weakEqDist`, 6 Support Points Each) -/

/-- Support list of the 6 `strong` equilibrium allocations. -/
def strongSupport : Finset StrongAlloc := {s221, s212, s122, s311, s131, s113}

/-- Support list of the 6 `weak` equilibrium allocations. -/
def weakSupport : Finset WeakAlloc := {w300, w030, w003, w210, w102, w021}

lemma strongSupport_card : strongSupport.card = 6 := by decide

lemma weakSupport_card : weakSupport.card = 6 := by decide

/-- Exact rational equilibrium distribution for `strong`: uniform `1/6` on `strongSupport`. -/
def strongEqDist : FinDist StrongAlloc where
  pmf x := if x ∈ strongSupport then (1 / 6 : ℝ) else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by
    have hsub : ∑ x : StrongAlloc, (if x ∈ strongSupport then (1 / 6 : ℝ) else 0) =
        ∑ x ∈ strongSupport, (1 / 6 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ strongSupport)]
      · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    rw [hsub, Finset.sum_const, strongSupport_card]
    norm_num

/-- Exact rational equilibrium distribution for `weak`: uniform `1/6` on `weakSupport`. -/
def weakEqDist : FinDist WeakAlloc where
  pmf y := if y ∈ weakSupport then (1 / 6 : ℝ) else 0
  nonneg y := by split_ifs <;> norm_num
  sum_one := by
    have hsub : ∑ y : WeakAlloc, (if y ∈ weakSupport then (1 / 6 : ℝ) else 0) =
        ∑ y ∈ weakSupport, (1 / 6 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ weakSupport)]
      · refine Finset.sum_congr rfl fun y hy => by simp [hy]
      · intro y _ hy; simp [hy]
    rw [hsub, Finset.sum_const, weakSupport_card]
    norm_num

/-- Exact 6-point expansion of expectation under `strongEqDist`. -/
theorem expect_strongEqDist (f : StrongAlloc → ℝ) :
    strongEqDist.expect f =
      (1 / 6 : ℝ) * (f s221 + f s212 + f s122 + f s311 + f s131 + f s113) := by
  unfold FinDist.expect strongEqDist
  dsimp only
  have hsub : (∑ x : StrongAlloc, (if x ∈ strongSupport then (1 / 6 : ℝ) else 0) * f x) =
      ∑ x ∈ strongSupport, (1 / 6 : ℝ) * f x := by
    rw [← Finset.sum_subset (Finset.subset_univ strongSupport)]
    · refine Finset.sum_congr rfl fun x hx => by simp [hx]
    · intro x _ hx; simp [hx]
  rw [hsub]
  unfold strongSupport
  have h1 : s221 ∉ ({s212, s122, s311, s131, s113} : Finset StrongAlloc) := by decide
  have h2 : s212 ∉ ({s122, s311, s131, s113} : Finset StrongAlloc) := by decide
  have h3 : s122 ∉ ({s311, s131, s113} : Finset StrongAlloc) := by decide
  have h4 : s311 ∉ ({s131, s113} : Finset StrongAlloc) := by decide
  have h5 : s131 ∉ ({s113} : Finset StrongAlloc) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  ring

/-- Exact 6-point expansion of expectation under `weakEqDist`. -/
theorem expect_weakEqDist (f : WeakAlloc → ℝ) :
    weakEqDist.expect f =
      (1 / 6 : ℝ) * (f w300 + f w030 + f w003 + f w210 + f w102 + f w021) := by
  unfold FinDist.expect weakEqDist
  dsimp only
  have hsub : (∑ y : WeakAlloc, (if y ∈ weakSupport then (1 / 6 : ℝ) else 0) * f y) =
      ∑ y ∈ weakSupport, (1 / 6 : ℝ) * f y := by
    rw [← Finset.sum_subset (Finset.subset_univ weakSupport)]
    · refine Finset.sum_congr rfl fun y hy => by simp [hy]
    · intro y _ hy; simp [hy]
  rw [hsub]
  unfold weakSupport
  have h1 : w300 ∉ ({w030, w003, w210, w102, w021} : Finset WeakAlloc) := by decide
  have h2 : w030 ∉ ({w003, w210, w102, w021} : Finset WeakAlloc) := by decide
  have h3 : w003 ∉ ({w210, w102, w021} : Finset WeakAlloc) := by decide
  have h4 : w210 ∉ ({w102, w021} : Finset WeakAlloc) := by decide
  have h5 : w102 ∉ ({w021} : Finset WeakAlloc) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  ring

/-! ## Minimax Guarantee (`≥ 7/6`) and Defense Cap (`≤ 7/6`) -/

/-- Single-front expected score of `strong` playing `k : Fin 6` against `weakEqDist`'s marginal
`(0 ↦ 1/2, 1 ↦ 1/6, 2 ↦ 1/6, 3 ↦ 1/6)`. -/
def marginalAgainstWeak (k : Fin 6) : ℚ :=
  (1 / 6 : ℚ) * (frontScore k.val 3 + frontScore k.val 0 + frontScore k.val 0 +
    frontScore k.val 2 + frontScore k.val 1 + frontScore k.val 0)

lemma marginalAgainstWeak_le_linear (k : Fin 6) :
    marginalAgainstWeak k ≤ (k.val : ℚ) / 3 - 1 / 6 := by
  fin_cases k <;> norm_num [marginalAgainstWeak, frontScore, frontScoreInt]

/-- **Optimal Defense Cap (`≤ 7/6`):** Against `weakEqDist`, every pure allocation `x` of `strong`
earns expected payoff at most `7/6`. -/
theorem weak_cap_le_seven_sixths (x : StrongAlloc) :
    (1 / 6 : ℚ) * (asymPayoff x w300 + asymPayoff x w030 + asymPayoff x w003 +
      asymPayoff x w210 + asymPayoff x w102 + asymPayoff x w021) ≤ 7 / 6 := by
  have hdecomp :
      (1 / 6 : ℚ) * (asymPayoff x w300 + asymPayoff x w030 + asymPayoff x w003 +
        asymPayoff x w210 + asymPayoff x w102 + asymPayoff x w021) =
      marginalAgainstWeak (x.1 0) + marginalAgainstWeak (x.1 1) +
        marginalAgainstWeak (x.1 2) := by
    unfold asymPayoff marginalAgainstWeak w300 w030 w003 w210 w102 w021 mkWeak
    dsimp only
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    ring
  rw [hdecomp]
  have h0 := marginalAgainstWeak_le_linear (x.1 0)
  have h1 := marginalAgainstWeak_le_linear (x.1 1)
  have h2 := marginalAgainstWeak_le_linear (x.1 2)
  have hsum : ((x.1 0).val : ℚ) + ((x.1 1).val : ℚ) + ((x.1 2).val : ℚ) = 5 := by
    exact_mod_cast x.2
  linarith

lemma weakAlloc_eq_mkWeak (y : WeakAlloc) : y = mkWeak (y.1 0) (y.1 1) (y.1 2) y.2 := by
  apply Subtype.ext
  funext f
  fin_cases f <;> rfl

lemma strong_guarantee_aux (a b c : Fin 4) (h : a.val + b.val + c.val = 3) :
    7 / 6 ≤ (1 / 6 : ℚ) * (asymPayoff s221 (mkWeak a b c h) + asymPayoff s212 (mkWeak a b c h) +
      asymPayoff s122 (mkWeak a b c h) + asymPayoff s311 (mkWeak a b c h) +
      asymPayoff s131 (mkWeak a b c h) + asymPayoff s113 (mkWeak a b c h)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (dsimp only at h; first
      | omega
      | norm_num [asymPayoff, frontScore, frontScoreInt, s221, s212, s122, s311, s131, s113,
          mkStrong, mkWeak])

/-- **Advantaged Win-Margin Floor (`≥ 7/6`):** Against every pure allocation `y` of `weak`,
`strongEqDist` guarantees an expected win margin of at least `7/6` battlefields. -/
theorem strong_guarantee_ge_seven_sixths (y : WeakAlloc) :
    7 / 6 ≤ (1 / 6 : ℚ) * (asymPayoff s221 y + asymPayoff s212 y + asymPayoff s122 y +
      asymPayoff s311 y + asymPayoff s131 y + asymPayoff s113 y) := by
  rw [weakAlloc_eq_mkWeak y]
  exact strong_guarantee_aux (y.1 0) (y.1 1) (y.1 2) y.2

/-! ## Mixed Nash Equilibrium, No Pure Equilibrium, and Repeated Uniform Equilibrium -/

/-- Exact rational mixed Nash equilibrium profile `(strongEqDist, weakEqDist)`. -/
def blottoAsymEqProfile : ∀ i : Player, FinDist (Action i)
  | .strong => strongEqDist
  | .weak => weakEqDist

/-- Target value vector: `+7/6` for `strong`, `-7/6` for `weak`. -/
def asymValue : Player → ℝ
  | .strong => 7 / 6
  | .weak => -(7 / 6)

lemma expect_productD_asym (d : ∀ i : Player, FinDist (Action i))
    (f : (∀ i : Player, Action i) → ℝ) :
    (FinDist.productD d).expect f =
      (d .strong).expect fun x => (d .weak).expect fun y =>
        f (fun i => match i with | .strong => x | .weak => y) := by
  let e : (∀ i : Player, Action i) ≃ StrongAlloc × WeakAlloc :=
    { toFun := fun g => (g .strong, g .weak)
      invFun := fun p i => match i with | .strong => p.1 | .weak => p.2
      left_inv := fun g => funext fun i => by cases i <;> rfl
      right_inv := fun _ => rfl }
  unfold FinDist.expect FinDist.productD
  dsimp only
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hprod : (∏ i : Player, (d i).pmf (e.symm (x, y) i)) =
      (d .strong).pmf x * (d .weak).pmf y := by
    change (∏ i ∈ ({.strong, .weak} : Finset Player), _) = _
    rw [Finset.prod_pair (by decide : Player.strong ≠ Player.weak)]
    rfl
  rw [hprod]
  exact mul_assoc _ _ _

/-- Any unilateral mixed deviation by `strong` against `weakEqDist` earns at most `7/6`, and any
unilateral mixed deviation by `weak` against `strongEqDist` earns at most `-7/6`. -/
theorem blottoAsymMixedGame_update_le_value (i : Player) (μ : FinDist (Action i)) :
    blottoAsymMixedGame.payoff i (Function.update blottoAsymEqProfile i μ) ≤ asymValue i := by
  unfold blottoAsymMixedGame
  dsimp only
  rw [expect_productD_asym]
  cases i with
  | strong =>
    have h1 : Function.update blottoAsymEqProfile .strong μ .strong = μ :=
      Function.update_self .strong μ blottoAsymEqProfile
    have h2 : Function.update blottoAsymEqProfile .strong μ .weak = weakEqDist := by
      rw [Function.update_of_ne (by decide : Player.weak ≠ Player.strong)]
      rfl
    rw [h1, h2]
    refine μ.expect_le_const fun x => ?_
    simp only [stagePayoff, asymValue]
    rw [expect_weakEqDist]
    have hq := (Rat.cast_le (K := ℝ)).mpr (weak_cap_le_seven_sixths x)
    push_cast at hq
    exact hq
  | weak =>
    have h1 : Function.update blottoAsymEqProfile .weak μ .strong = strongEqDist := by
      rw [Function.update_of_ne (by decide : Player.strong ≠ Player.weak)]
      rfl
    have h2 : Function.update blottoAsymEqProfile .weak μ .weak = μ :=
      Function.update_self .weak μ blottoAsymEqProfile
    rw [h1, h2]
    calc (strongEqDist.expect fun x => μ.expect fun y =>
            (stagePayoff .weak (fun i => match i with | .strong => x | .weak => y) : ℝ))
        = μ.expect fun y => strongEqDist.expect fun x => -(asymPayoff x y : ℝ) := by
          unfold FinDist.expect
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [stagePayoff, Rat.cast_neg]
          ring
      _ ≤ -(7 / 6 : ℝ) := by
          refine μ.expect_le_const fun y => ?_
          rw [expect_strongEqDist]
          have hq := (Rat.cast_le (K := ℝ)).mpr (strong_guarantee_ge_seven_sixths y)
          push_cast at hq
          linarith

/-- Exact mixed-game value under `(strongEqDist, weakEqDist)` is `(7/6, -7/6)`. -/
theorem blottoAsymMixedGame_eq_value (i : Player) :
    blottoAsymMixedGame.payoff i blottoAsymEqProfile = asymValue i := by
  have hupdS : Function.update blottoAsymEqProfile .strong strongEqDist = blottoAsymEqProfile := by
    funext j
    cases j
    · exact Function.update_self .strong strongEqDist blottoAsymEqProfile
    · rw [Function.update_of_ne (by decide : Player.weak ≠ Player.strong)]
  have hupdW : Function.update blottoAsymEqProfile .weak weakEqDist = blottoAsymEqProfile := by
    funext j
    cases j
    · rw [Function.update_of_ne (by decide : Player.strong ≠ Player.weak)]
    · exact Function.update_self .weak weakEqDist blottoAsymEqProfile
  have hS : blottoAsymMixedGame.payoff .strong blottoAsymEqProfile ≤ 7 / 6 := by
    rw [← hupdS]
    exact blottoAsymMixedGame_update_le_value .strong strongEqDist
  have hW : blottoAsymMixedGame.payoff .weak blottoAsymEqProfile ≤ -(7 / 6) := by
    rw [← hupdW]
    exact blottoAsymMixedGame_update_le_value .weak weakEqDist
  have hzero : blottoAsymMixedGame.payoff .strong blottoAsymEqProfile +
      blottoAsymMixedGame.payoff .weak blottoAsymEqProfile = 0 := by
    unfold blottoAsymMixedGame
    dsimp only
    rw [← FinDist.expect_add]
    have h0 : ∀ a : ∀ j, Action j,
        (stagePayoff .strong a : ℝ) + (stagePayoff .weak a : ℝ) = 0 := by
      intro a
      simp [stagePayoff]
    rw [FinDist.expect_congr _ h0, FinDist.expect_const]
  cases i
  · simp only [asymValue]; linarith
  · simp only [asymValue]; linarith

/-- **Headline Asymmetric Blotto Mixed Nash Equilibrium Theorem (`B₁ = 5` vs `B₂ = 3`):**
`(strongEqDist, weakEqDist)` is an exact zero-regret Nash equilibrium in
`blottoAsymMixedGame.nashProblem` with exact game value `(7/6, -7/6)`. -/
theorem blottoAsymMixedGame_isNash :
    blottoAsymMixedGame.nashProblem.IsEquilibriumWith (fun _ x y => x ≤ y) blottoAsymEqProfile := by
  refine ⟨trivial, ?_⟩
  intro i τ hdev
  obtain ⟨μ, rfl⟩ := hdev
  change blottoAsymMixedGame.payoff i (Function.update blottoAsymEqProfile i μ) ≤
    blottoAsymMixedGame.payoff i blottoAsymEqProfile
  rw [blottoAsymMixedGame_eq_value i]
  exact blottoAsymMixedGame_update_le_value i μ

/-- **No Pure Nash Equilibrium Theorem (`5` vs `3`):**
Because every pure profile yields an integer payoff while the zero-sum minimax value is `7/6 ∉ ℤ`,
no pure allocation profile is a Nash equilibrium of `blottoAsymPureGame`. -/
theorem no_pure_nash_equilibrium (a : ∀ i, Action i) :
    ¬ blottoAsymPureGame.nashProblem.IsEquilibriumWith (fun _ x y => x ≤ y) a := by
  intro hEq
  let aS : StrongAlloc := a .strong
  let aW : WeakAlloc := a .weak
  have hA_le : ∀ x : StrongAlloc, (asymPayoff x aW : ℝ) ≤ (asymPayoff aS aW : ℝ) := fun x => by
    have h := hEq.deviation_le .strong (Function.update a .strong x) ⟨x, rfl⟩
    change (asymPayoff (Function.update a .strong x .strong)
        (Function.update a .strong x .weak) : ℝ) ≤ (asymPayoff aS aW : ℝ) at h
    rw [Function.update_self .strong x a,
      Function.update_of_ne (by decide : Player.weak ≠ Player.strong)] at h
    exact h
  have hB_le : ∀ y : WeakAlloc, -(asymPayoff aS y : ℝ) ≤ -(asymPayoff aS aW : ℝ) := fun y => by
    have h := hEq.deviation_le .weak (Function.update a .weak y) ⟨y, rfl⟩
    change ((stagePayoff .weak (Function.update a .weak y) : ℚ) : ℝ) ≤
      ((stagePayoff .weak a : ℚ) : ℝ) at h
    simp only [stagePayoff, Rat.cast_neg] at h
    rw [Function.update_of_ne (by decide : Player.strong ≠ Player.weak),
      Function.update_self .weak y a] at h
    exact h
  have hlow : (7 / 6 : ℝ) ≤ (asymPayoff aS aW : ℝ) := by
    have h1 := strongEqDist.expect_le_const fun x => hA_le x
    rw [expect_strongEqDist] at h1
    have hq := (Rat.cast_le (K := ℝ)).mpr (strong_guarantee_ge_seven_sixths aW)
    push_cast at hq
    linarith
  have hhigh : (asymPayoff aS aW : ℝ) ≤ 7 / 6 := by
    have h1 := weakEqDist.expect_le_const fun y => hB_le y
    rw [expect_weakEqDist] at h1
    have hq := (Rat.cast_le (K := ℝ)).mpr (weak_cap_le_seven_sixths aS)
    push_cast at hq
    linarith
  have heq : (asymPayoff aS aW : ℝ) = 7 / 6 := le_antisymm hhigh hlow
  rw [asymPayoff_eq_intCast] at heq
  have hint : (6 : ℝ) * ((asymPayoffInt aS aW : ℤ) : ℝ) = (7 : ℝ) := by
    push_cast at heq
    linarith
  have hintZ : (6 : ℤ) * asymPayoffInt aS aW = 7 := by
    exact_mod_cast hint
  omega

/-! ## Repeated 1-State Stochastic Game & Uniform Equilibrium (`UG1--UG4`) -/

/-- Repeated asymmetric 3-front Colonel Blotto instantiated as a 1-state `Game`. -/
def blottoAsymRepeatedGame : Game (I := Player) (S := Unit) (fun _ i => Action i) :=
  Game.ofRat (transition := fun _ _ => FinDist.pure ()) (payoff := fun _ i a => stagePayoff i a)

/-- Stationary repeated equilibrium profile playing `(strongEqDist, weakEqDist)`. -/
def blottoAsymRepeatedProfile : Profile (I := Player) (S := Unit) (fun _ i => Action i) :=
  fun i _ _ => blottoAsymEqProfile i

/-- `blottoAsymRepeatedProfile` is invariant across histories with equal `h.length % 2`. -/
theorem blottoAsymRepeatedProfile_phase_invariant (i : Player)
    {h₁ h₂ : History (I := Player) (S := Unit) (fun _ i => Action i)}
    (_hlen : h₁.length % 2 = h₂.length % 2) (s : Unit) :
    blottoAsymRepeatedProfile i h₁ s = blottoAsymRepeatedProfile i h₂ s := rfl

lemma blottoAsymRepeated_stage_eq (i : Player) (t : ℕ)
    (h : History (I := Player) (S := Unit) (fun _ i => Action i)) (s : Unit) :
    blottoAsymRepeatedGame.stage blottoAsymRepeatedProfile i t h s = asymValue i := by
  induction t generalizing h s with
  | zero =>
    cases s
    exact blottoAsymMixedGame_eq_value i
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a, (blottoAsymRepeatedGame.transition s a).expect
        (fun s' => blottoAsymRepeatedGame.stage blottoAsymRepeatedProfile i n
          (⟨s, a⟩ :: h) s') = asymValue i := by
      intro a
      change (FinDist.pure ()).expect _ = _
      rw [FinDist.expect_pure]
      exact ih (⟨s, a⟩ :: h) ()
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

lemma blottoAsymRepeated_stage_update_le (i : Player)
    (ρ : Strategy (I := Player) (S := Unit) (fun _ i => Action i) i) (t : ℕ)
    (h : History (I := Player) (S := Unit) (fun _ i => Action i)) (s : Unit) :
    blottoAsymRepeatedGame.stage (Function.update blottoAsymRepeatedProfile i ρ) i t h s ≤
      asymValue i := by
  induction t generalizing h s with
  | zero =>
    cases s
    unfold Game.stage jointLaw
    have hfun : (fun j => Function.update blottoAsymRepeatedProfile i ρ j h ()) =
        Function.update blottoAsymEqProfile i (ρ h ()) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, blottoAsymRepeatedProfile, blottoAsymEqProfile]
    rw [hfun]
    exact blottoAsymMixedGame_update_le_value i (ρ h ())
  | succ n ih =>
    rw [Game.stage_succ]
    refine (jointLaw (Function.update blottoAsymRepeatedProfile i ρ) h s).expect_le_const
      fun a => ?_
    change (FinDist.pure ()).expect _ ≤ asymValue i
    rw [FinDist.expect_pure]
    exact ih (⟨s, a⟩ :: h) ()

/-- For every horizon `n ≥ 1` and `ε ≥ 0`, `blottoAsymRepeatedProfile` delivers `(7/6, -7/6)`
against *every* arbitrary history-dependent unilateral deviation (`deviation_iff` /
`Function.update`). -/
theorem blottoAsymRepeatedGame_delivers_average {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    blottoAsymRepeatedGame.Delivers (fun x => average x n) (fun _ i => asymValue i) ε
      blottoAsymRepeatedProfile := by
  rw [Game.delivers_iff]
  intro s i
  have hbase : average (blottoAsymRepeatedGame.stream s blottoAsymRepeatedProfile i) n =
      asymValue i := by
    have hfn : blottoAsymRepeatedGame.stream s blottoAsymRepeatedProfile i =
        fun _ => asymValue i := funext fun t => blottoAsymRepeated_stage_eq i t [] s
    rw [hfn]
    exact average_const (asymValue i) hn
  constructor
  · rw [hbase, sub_self, abs_zero]
    exact hε
  · intro ρ
    rw [hbase]
    have havg : average (blottoAsymRepeatedGame.stream s
        (Function.update blottoAsymRepeatedProfile i ρ) i) n ≤ asymValue i := by
      unfold average
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
      have hsum : (∑ t ∈ range n, blottoAsymRepeatedGame.stream s
          (Function.update blottoAsymRepeatedProfile i ρ) i t) ≤ (n : ℝ) * asymValue i := by
        calc (∑ t ∈ range n, blottoAsymRepeatedGame.stream s
              (Function.update blottoAsymRepeatedProfile i ρ) i t)
            ≤ ∑ _t ∈ range n, asymValue i :=
              Finset.sum_le_sum fun t _ => blottoAsymRepeated_stage_update_le i ρ t [] s
          _ = (n : ℝ) * asymValue i := by simp
      rw [div_le_iff₀ hnpos]
      linarith
    linarith

/-- **Headline Repeated Asymmetric Blotto Uniform-Equilibrium Theorem:**
`(7/6, -7/6)` is a genuine `IsUniformEquilibriumPayoff` of `blottoAsymRepeatedGame` (both Cesàro
averages and discounted payoffs over all arbitrary history-dependent deviations). -/
theorem blottoAsymRepeatedGame_isUniformEquilibriumPayoff :
    blottoAsymRepeatedGame.IsUniformEquilibriumPayoff (fun _ i => asymValue i) := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  refine ⟨blottoAsymRepeatedProfile, 1, Nat.zero_lt_one, ?_⟩
  intro n hn
  exact blottoAsymRepeatedGame_delivers_average hn (le_of_lt hε)

end Uniform.Examples.BlottoAsymmetric
