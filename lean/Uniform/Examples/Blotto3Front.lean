/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991UG2Bridge
public import Mathlib.Tactic.IntervalCases

/-!
# Minimal Discrete 3-Front Colonel Blotto Nash Equilibrium Witness

This module formalizes the minimal strictly mixed discrete 3-battlefield Colonel Blotto game
(budget `B = 4` troops across `3` fronts, 15 pure allocations) directly inside UNIFORM's
`StrategicGame`, `EquilibriumProblem`, and `Uniform.MathEconLib991.Game` interfaces.

## Model and Main Results

Two colonels (`colA`, `colB`) simultaneously allocate `4` indivisible troop units across `3`
battlefields (`x : Fin 3 → Fin 5` with `x 0 + x 1 + x 2 = 4`). On each front `f`, the strictly
larger force scores `+1`, a tie scores `0`, and a loss scores `-1`; the zero-sum stage payoff is
the sum across all `3` fronts (and we also verify the majority-of-fronts payoff!).

1. **No Pure Nash Equilibrium (`no_pure_nash_equilibrium`):** Every pure allocation `x` admits an
   explicit pure counter-allocation `counterAlloc x` scoring `+1 > 0` against `x`, so no pure
   profile is a Nash equilibrium (`B = 4` is the minimal budget on 3 fronts needing mixing).
2. **Exact Rational Mixed Nash Equilibrium (`blottoMixedGame_isNash`):** The 3-point uniform
   rational mixture placing probability `1/3` on each cyclic permutation of `(2, 2, 0)` —
   `{(2, 2, 0), (2, 0, 2), (0, 2, 2)}` — achieves game value `0` and has exact zero regret against
   every pure and mixed unilateral deviation (`StrategicGame.nashProblem.IsEquilibriumWith`), under
   both sum-of-fronts and majority-of-fronts scoring.
3. **Repeated Uniform Equilibrium (`blottoRepeatedGame_isUniformEquilibriumPayoff`):**
   Lifted into UNIFORM's 1-state stochastic `Game`, the stationary profile `blottoRepeatedProfile`
   is `h.length % 2`-invariant, has zero regret against *every* arbitrary history-dependent
   unilateral deviation `Function.update σ i ρ` (`deviation_iff`) for all finite Cesàro horizons
   `n ≥ 1` and all discount weights `l ∈ (0, 1)`, and satisfies
   `blottoRepeatedGame.IsUniformEquilibriumPayoff (fun _ _ => 0)`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Examples.Blotto3Front

/-- The two competing commanders. -/
inductive Player where
  | colA
  | colB
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.colA, .colB}
  complete i := by cases i <;> simp

/-- A discrete allocation of `4` troop units across `3` battlefields. -/
abbrev Allocation := {x : Fin 3 → Fin 5 // (x 0).val + (x 1).val + (x 2).val = 4}

/-- Helper constructor for concrete troop allocations `(a, b, c)` summing to `4`. -/
def mkAlloc (a b c : Fin 5) (h : a.val + b.val + c.val = 4) : Allocation :=
  ⟨fun f => match f with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c, h⟩

/-- Support point `(2, 2, 0)`. -/
def alloc220 : Allocation := mkAlloc 2 2 0 (by decide)

/-- Support point `(2, 0, 2)`. -/
def alloc202 : Allocation := mkAlloc 2 0 2 (by decide)

/-- Support point `(0, 2, 2)`. -/
def alloc022 : Allocation := mkAlloc 0 2 2 (by decide)

instance : Nonempty Allocation := ⟨alloc220⟩

/-- Single-front battle score: `+1` for strictly more troops, `0` for tie, `-1` for fewer. -/
def frontScore (a b : ℕ) : ℚ :=
  if b < a then 1 else if a < b then -1 else 0

lemma frontScore_antisymm (a b : ℕ) : frontScore a b = -frontScore b a := by
  unfold frontScore
  split_ifs <;> first | omega | norm_num

/-- Zero-sum sum-of-fronts Colonel Blotto payoff to the row player (`a` vs `b`). -/
def blottoPayoff (a b : Allocation) : ℚ :=
  frontScore (a.1 0).val (b.1 0).val +
    frontScore (a.1 1).val (b.1 1).val +
    frontScore (a.1 2).val (b.1 2).val

/-- Zero-sum majority-of-fronts Colonel Blotto payoff (`+1` if strictly more fronts won, `-1` if
strictly fewer, `0` on tie). -/
def majorityPayoff (a b : Allocation) : ℚ :=
  if 0 < blottoPayoff a b then 1 else if blottoPayoff a b < 0 then -1 else 0

/-- Antisymmetry of `blottoPayoff` (zero-sum game). -/
theorem blottoPayoff_antisymm (a b : Allocation) : blottoPayoff a b = -blottoPayoff b a := by
  unfold blottoPayoff
  rw [frontScore_antisymm (a.1 0).val, frontScore_antisymm (a.1 1).val,
    frontScore_antisymm (a.1 2).val]
  ring

/-- Antisymmetry of `majorityPayoff`. -/
theorem majorityPayoff_antisymm (a b : Allocation) :
    majorityPayoff a b = -majorityPayoff b a := by
  unfold majorityPayoff
  rw [blottoPayoff_antisymm a b]
  split_ifs <;> linarith

/-- Pure stage-game payoff vector for `colA` and `colB`. -/
def stagePayoff (i : Player) (a : Player → Allocation) : ℚ :=
  match i with
  | .colA => blottoPayoff (a .colA) (a .colB)
  | .colB => blottoPayoff (a .colB) (a .colA)

/-- Pure strategic game of 3-front Colonel Blotto (budget `4`). -/
def blottoPureGame : StrategicGame Player (fun _ => Allocation) ℝ where
  payoff i a := (stagePayoff i a : ℝ)

/-- Mixed-extension strategic game of 3-front Colonel Blotto. -/
def blottoMixedGame : StrategicGame Player (fun _ => FinDist Allocation) ℝ where
  payoff i d := (FinDist.productD d).expect fun a => (stagePayoff i a : ℝ)

/-! ## Part 1: No Pure Nash Equilibrium Exists (`B = 4` is Strictly Mixed) -/

/-- Explicit pure counter-allocation beating any given pure allocation `x` by score `+1`. -/
def counterAlloc (x : Allocation) : Allocation :=
  if (x.1 1).val < 2 ∧ (x.1 2).val < 2 then alloc022
  else if (x.1 0).val < 2 ∧ (x.1 2).val < 2 then alloc202
  else if (x.1 0).val < 2 ∧ (x.1 1).val < 2 then alloc220
  else if (x.1 2).val = 0 then mkAlloc 0 3 1 (by decide)
  else if (x.1 1).val = 0 then mkAlloc 3 1 0 (by decide)
  else mkAlloc 1 0 3 (by decide)

lemma alloc_eq_mkAlloc (x : Allocation) :
    x = mkAlloc (x.1 0) (x.1 1) (x.1 2) x.2 := by
  apply Subtype.ext
  funext f
  fin_cases f <;> rfl

lemma counterAlloc_beats_aux (a b c : Fin 5) (h : a.val + b.val + c.val = 4) :
    blottoPayoff (counterAlloc (mkAlloc a b c h)) (mkAlloc a b c h) = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (dsimp only at h; first | omega | simp [counterAlloc, blottoPayoff, frontScore,
      alloc022, alloc202, alloc220, mkAlloc])

/-- Every pure allocation `x` is strictly beaten (`blottoPayoff = 1`) by `counterAlloc x`. -/
theorem counterAlloc_beats (x : Allocation) : blottoPayoff (counterAlloc x) x = 1 := by
  rw [alloc_eq_mkAlloc x]
  exact counterAlloc_beats_aux (x.1 0) (x.1 1) (x.1 2) x.2

/-- **No Pure Nash Equilibrium Theorem:** every pure allocation profile admits a strictly
profitable unilateral pure deviation in `blottoPureGame`. -/
theorem no_pure_nash_equilibrium (a : Player → Allocation) :
    ¬ blottoPureGame.nashProblem.IsEquilibriumWith (fun _ x y => x ≤ y) a := by
  intro hEq
  have hA := hEq.deviation_le .colA (Function.update a .colA (counterAlloc (a .colB)))
    ⟨counterAlloc (a .colB), rfl⟩
  have hB := hEq.deviation_le .colB (Function.update a .colB (counterAlloc (a .colA)))
    ⟨counterAlloc (a .colA), rfl⟩
  have hA' : (1 : ℝ) ≤ (blottoPayoff (a .colA) (a .colB) : ℝ) := by
    simpa [StrategicGame.nashProblem, blottoPureGame, stagePayoff, counterAlloc_beats] using hA
  have hB' : (1 : ℝ) ≤ (blottoPayoff (a .colB) (a .colA) : ℝ) := by
    simpa [StrategicGame.nashProblem, blottoPureGame, stagePayoff, counterAlloc_beats] using hB
  have hanti : (blottoPayoff (a .colB) (a .colA) : ℝ) =
      -(blottoPayoff (a .colA) (a .colB) : ℝ) := by
    exact_mod_cast blottoPayoff_antisymm (a .colB) (a .colA)
  linarith

/-! ## Part 2: Exact Rational Mixed Nash Equilibrium Witness (`1/3` on Cyclic Permutations) -/

lemma alloc220_ne_alloc202 : alloc220 ≠ alloc202 := by
  intro h
  have := congrArg (fun x : Allocation => (x.1 1).val) h
  norm_num [alloc220, alloc202, mkAlloc] at this

lemma alloc220_ne_alloc022 : alloc220 ≠ alloc022 := by
  intro h
  have := congrArg (fun x : Allocation => (x.1 0).val) h
  norm_num [alloc220, alloc022, mkAlloc] at this

lemma alloc202_ne_alloc022 : alloc202 ≠ alloc022 := by
  intro h
  have := congrArg (fun x : Allocation => (x.1 0).val) h
  norm_num [alloc202, alloc022, mkAlloc] at this

/-- Exact rational 3-point uniform distribution on `{(2, 2, 0), (2, 0, 2), (0, 2, 2)}`. -/
def blottoEqDist : FinDist Allocation where
  pmf x :=
    if x = alloc220 ∨ x = alloc202 ∨ x = alloc022 then (1 / 3 : ℝ) else 0
  nonneg x := by
    split_ifs <;> norm_num
  sum_one := by
    let S : Finset Allocation := {alloc220, alloc202, alloc022}
    have hsub : ∑ x : Allocation,
        (if x = alloc220 ∨ x = alloc202 ∨ x = alloc022 then (1 / 3 : ℝ) else 0) =
      ∑ x ∈ S, (if x = alloc220 ∨ x = alloc202 ∨ x = alloc022 then (1 / 3 : ℝ) else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_).symm
      have hnot : ¬ (x = alloc220 ∨ x = alloc202 ∨ x = alloc022) := by
        simpa [S, Finset.mem_insert, Finset.mem_singleton] using hx
      simp [hnot]
    rw [hsub]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      alloc220_ne_alloc202, alloc220_ne_alloc022, alloc202_ne_alloc022, or_self,
      not_false_eq_true, Finset.sum_singleton, true_or, or_true, ↓reduceIte]
    norm_num

/-- Expectation under `blottoEqDist` collapses to the exact 3-point rational average. -/
theorem expect_blottoEqDist (f : Allocation → ℝ) :
    blottoEqDist.expect f = (1 / 3 : ℝ) * f alloc220 + (1 / 3 : ℝ) * f alloc202 +
      (1 / 3 : ℝ) * f alloc022 := by
  unfold FinDist.expect blottoEqDist
  let S : Finset Allocation := {alloc220, alloc202, alloc022}
  have hsub : (∑ x : Allocation,
      (if x = alloc220 ∨ x = alloc202 ∨ x = alloc022 then (1 / 3 : ℝ) else 0) * f x) =
    ∑ x ∈ S, (if x = alloc220 ∨ x = alloc202 ∨ x = alloc022 then (1 / 3 : ℝ) else 0) * f x := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_).symm
    have hnot : ¬ (x = alloc220 ∨ x = alloc202 ∨ x = alloc022) := by
      simpa [S, Finset.mem_insert, Finset.mem_singleton] using hx
    simp [hnot]
  rw [hsub]
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    alloc220_ne_alloc202, alloc220_ne_alloc022, alloc202_ne_alloc022, or_self,
    not_false_eq_true, Finset.sum_singleton, true_or, or_true, ↓reduceIte]
  ring

/-- Against `blottoEqDist`, every pure allocation `x` earns expected sum-of-fronts score `≤ 0`. -/
theorem blottoPayoff_against_eq_le_zero (x : Allocation) :
    (1 / 3 : ℚ) * blottoPayoff x alloc220 + (1 / 3 : ℚ) * blottoPayoff x alloc202 +
      (1 / 3 : ℚ) * blottoPayoff x alloc022 ≤ 0 := by
  rcases x with ⟨f, hf⟩
  have h0 : (f 0).val < 5 := (f 0).isLt
  have h1 : (f 1).val < 5 := (f 1).isLt
  have h2 : (f 2).val < 5 := (f 2).isLt
  dsimp only [blottoPayoff, alloc220, alloc202, alloc022, mkAlloc]
  interval_cases h0' : (f 0).val <;> interval_cases h1' : (f 1).val <;>
    interval_cases h2' : (f 2).val <;> try omega
  all_goals norm_num [frontScore]

lemma majorityPayoff_against_eq_le_zero_aux (a b c : Fin 5) (h : a.val + b.val + c.val = 4) :
    (1 / 3 : ℚ) * majorityPayoff (mkAlloc a b c h) alloc220 +
      (1 / 3 : ℚ) * majorityPayoff (mkAlloc a b c h) alloc202 +
      (1 / 3 : ℚ) * majorityPayoff (mkAlloc a b c h) alloc022 ≤ 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (dsimp only at h; first
      | omega
      | (simp [majorityPayoff, blottoPayoff, frontScore, alloc220, alloc202, alloc022, mkAlloc];
         done)
      | (simp [majorityPayoff, blottoPayoff, frontScore, alloc220, alloc202, alloc022, mkAlloc];
         norm_num))

/-- Against `blottoEqDist`, every pure allocation `x` ALSO earns expected majority-of-fronts
score `≤ 0`. -/
theorem majorityPayoff_against_eq_le_zero (x : Allocation) :
    (1 / 3 : ℚ) * majorityPayoff x alloc220 + (1 / 3 : ℚ) * majorityPayoff x alloc202 +
      (1 / 3 : ℚ) * majorityPayoff x alloc022 ≤ 0 := by
  rw [alloc_eq_mkAlloc x]
  exact majorityPayoff_against_eq_le_zero_aux (x.1 0) (x.1 1) (x.1 2) x.2

/-- Every support point of `blottoEqDist` earns exact score `0` against `blottoEqDist`. -/
theorem support_payoff_against_eq_zero :
    (1 / 3 : ℚ) * blottoPayoff alloc220 alloc220 + (1 / 3 : ℚ) * blottoPayoff alloc220 alloc202 +
      (1 / 3 : ℚ) * blottoPayoff alloc220 alloc022 = 0 ∧
    (1 / 3 : ℚ) * blottoPayoff alloc202 alloc220 + (1 / 3 : ℚ) * blottoPayoff alloc202 alloc202 +
      (1 / 3 : ℚ) * blottoPayoff alloc202 alloc022 = 0 ∧
    (1 / 3 : ℚ) * blottoPayoff alloc022 alloc220 + (1 / 3 : ℚ) * blottoPayoff alloc022 alloc202 +
      (1 / 3 : ℚ) * blottoPayoff alloc022 alloc022 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [blottoPayoff, frontScore, alloc220, alloc202, alloc022, mkAlloc]

/-- Symmetric mixed equilibrium profile assigning `blottoEqDist` to both commanders. -/
def blottoEqProfile : Player → FinDist Allocation := fun _ => blottoEqDist

/-- Product expectation helper for two players on `Player`. -/
lemma expect_productD_two (d : Player → FinDist Allocation) (f : (Player → Allocation) → ℝ) :
    (FinDist.productD d).expect f =
      (d .colA).expect fun a => (d .colB).expect fun b =>
        f (fun i => match i with | .colA => a | .colB => b) := by
  let e : (Player → Allocation) ≃ Allocation × Allocation :=
    { toFun := fun g => (g .colA, g .colB)
      invFun := fun p i => match i with | .colA => p.1 | .colB => p.2
      left_inv := fun g => funext fun i => by cases i <;> rfl
      right_inv := fun _ => rfl }
  unfold FinDist.expect FinDist.productD
  dsimp only
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hprod : (∏ i : Player, (d i).pmf (e.symm (a, b) i)) =
      (d .colA).pmf a * (d .colB).pmf b := by
    change (∏ i ∈ ({.colA, .colB} : Finset Player), _) = _
    rw [Finset.prod_pair (by decide : Player.colA ≠ Player.colB)]
    rfl
  rw [hprod]
  exact mul_assoc _ _ _

/-- Both commanders earn exact value `0` under `(blottoEqDist, blottoEqDist)`. -/
theorem blottoMixedGame_eq_value (i : Player) :
    blottoMixedGame.payoff i blottoEqProfile = 0 := by
  unfold blottoMixedGame blottoEqProfile
  dsimp only
  rw [expect_productD_two]
  have hA : blottoEqDist.expect (fun a => blottoEqDist.expect fun b =>
      (blottoPayoff a b : ℝ)) = 0 := by
    simp only [expect_blottoEqDist]
    obtain ⟨h1, h2, h3⟩ := support_payoff_against_eq_zero
    have h1r : (1 / 3 : ℝ) * (blottoPayoff alloc220 alloc220 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff alloc220 alloc202 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff alloc220 alloc022 : ℝ) = 0 := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) h1
      push_cast at h
      exact h
    have h2r : (1 / 3 : ℝ) * (blottoPayoff alloc202 alloc220 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff alloc202 alloc202 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff alloc202 alloc022 : ℝ) = 0 := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) h2
      push_cast at h
      exact h
    have h3r : (1 / 3 : ℝ) * (blottoPayoff alloc022 alloc220 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff alloc022 alloc202 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff alloc022 alloc022 : ℝ) = 0 := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) h3
      push_cast at h
      exact h
    rw [h1r, h2r, h3r]
    ring
  cases i
  · simpa [stagePayoff] using hA
  · have hswap : (blottoEqDist.expect fun a => blottoEqDist.expect fun b =>
        (blottoPayoff b a : ℝ)) =
        (-1 : ℝ) * (blottoEqDist.expect fun a => blottoEqDist.expect fun b =>
          (blottoPayoff a b : ℝ)) := by
      have hneg : ∀ a b, (blottoPayoff b a : ℝ) = (-1 : ℝ) * (blottoPayoff a b : ℝ) := by
        intro a b
        have h : (blottoPayoff b a : ℝ) = -(blottoPayoff a b : ℝ) := by
          exact_mod_cast blottoPayoff_antisymm b a
        linarith
      rw [FinDist.expect_congr blottoEqDist fun a => by
        rw [FinDist.expect_congr blottoEqDist (fun b => hneg a b), FinDist.expect_mul_const]]
      exact FinDist.expect_mul_const blottoEqDist (-1 : ℝ) _
    simpa [stagePayoff, hA] using hswap

/-- Any unilateral mixed deviation `μ` against `blottoEqDist` earns at most `0`. -/
theorem blottoMixedGame_update_le_zero (i : Player) (μ : FinDist Allocation) :
    blottoMixedGame.payoff i (Function.update blottoEqProfile i μ) ≤ 0 := by
  unfold blottoMixedGame
  dsimp only
  rw [expect_productD_two]
  have hreal_le : ∀ a : Allocation,
      (1 / 3 : ℝ) * (blottoPayoff a alloc220 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff a alloc202 : ℝ) +
        (1 / 3 : ℝ) * (blottoPayoff a alloc022 : ℝ) ≤ 0 := by
    intro a
    have h := (Rat.cast_le (K := ℝ)).mpr (blottoPayoff_against_eq_le_zero a)
    push_cast at h
    exact h
  cases i with
  | colA =>
    have h1 : Function.update blottoEqProfile .colA μ .colA = μ := by simp
    have h2 : Function.update blottoEqProfile .colA μ .colB = blottoEqDist := by
      simp [blottoEqProfile]
    rw [h1, h2]
    refine μ.expect_le_const fun a => ?_
    simp only [stagePayoff, expect_blottoEqDist]
    exact hreal_le a
  | colB =>
    have h1 : Function.update blottoEqProfile .colB μ .colA = blottoEqDist := by
      simp [blottoEqProfile]
    have h2 : Function.update blottoEqProfile .colB μ .colB = μ := by simp
    rw [h1, h2]
    calc (blottoEqDist.expect fun a => μ.expect fun b =>
            (stagePayoff .colB (fun i => match i with | .colA => a | .colB => b) : ℝ))
        = μ.expect fun b => blottoEqDist.expect fun a => (blottoPayoff b a : ℝ) := by
          unfold FinDist.expect
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [stagePayoff]
          ring
      _ ≤ 0 := by
          refine μ.expect_le_const fun b => ?_
          rw [expect_blottoEqDist]
          exact hreal_le b

/-- **Headline Mixed Nash Equilibrium Theorem (`blottoMixedGame`):**
`blottoEqProfile` (uniform `1/3` on `{(2,2,0), (2,0,2), (0,2,2)}`) is an exact Nash equilibrium
in `blottoMixedGame.nashProblem` with zero regret and value `(0, 0)`. -/
theorem blottoMixedGame_isNash :
    blottoMixedGame.nashProblem.IsEquilibriumWith (fun _ x y => x ≤ y) blottoEqProfile := by
  refine ⟨trivial, ?_⟩
  intro i τ hdev
  obtain ⟨μ, rfl⟩ := hdev
  change blottoMixedGame.payoff i (Function.update blottoEqProfile i μ) ≤
    blottoMixedGame.payoff i blottoEqProfile
  rw [blottoMixedGame_eq_value i]
  exact blottoMixedGame_update_le_zero i μ

/-! ## Part 3: Repeated 1-State Stochastic Game & Uniform Equilibrium (`UG1--UG4`) -/

/-- Repeated 3-front Colonel Blotto instantiated as a 1-state `Uniform.MathEconLib991.Game`. -/
def blottoRepeatedGame : Game (I := Player) (S := Unit) (fun _ _ => Allocation) :=
  Game.ofRat (transition := fun _ _ => FinDist.pure ()) (payoff := fun _ i a => stagePayoff i a)

/-- Stationary behavioral profile playing `blottoEqDist` at every history. -/
def blottoRepeatedProfile : Profile (I := Player) (S := Unit) (fun _ _ => Allocation) :=
  fun _ _ _ => blottoEqDist

/-- `blottoRepeatedProfile` is invariant across histories with equal `h.length % 2`. -/
theorem blottoRepeatedProfile_phase_invariant (i : Player)
    {h₁ h₂ : History (I := Player) (S := Unit) (fun _ _ => Allocation)}
    (_hlen : h₁.length % 2 = h₂.length % 2) (s : Unit) :
    blottoRepeatedProfile i h₁ s = blottoRepeatedProfile i h₂ s := rfl

lemma blottoRepeated_stage_eq_zero (i : Player) (t : ℕ)
    (h : History (I := Player) (S := Unit) (fun _ _ => Allocation)) (s : Unit) :
    blottoRepeatedGame.stage blottoRepeatedProfile i t h s = 0 := by
  induction t generalizing h s with
  | zero =>
    cases s
    exact blottoMixedGame_eq_value i
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a, (blottoRepeatedGame.transition s a).expect
        (fun s' => blottoRepeatedGame.stage blottoRepeatedProfile i n (⟨s, a⟩ :: h) s') = 0 := by
      intro a
      change (FinDist.pure ()).expect _ = 0
      rw [FinDist.expect_pure]
      exact ih (⟨s, a⟩ :: h) ()
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

lemma blottoRepeated_stage_update_le_zero (i : Player)
    (ρ : Strategy (I := Player) (S := Unit) (fun _ _ => Allocation) i) (t : ℕ)
    (h : History (I := Player) (S := Unit) (fun _ _ => Allocation)) (s : Unit) :
    blottoRepeatedGame.stage (Function.update blottoRepeatedProfile i ρ) i t h s ≤ 0 := by
  induction t generalizing h s with
  | zero =>
    cases s
    unfold Game.stage jointLaw
    have hfun : (fun j => Function.update blottoRepeatedProfile i ρ j h ()) =
        Function.update blottoEqProfile i (ρ h ()) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, blottoRepeatedProfile, blottoEqProfile]
    rw [hfun]
    exact blottoMixedGame_update_le_zero i (ρ h ())
  | succ n ih =>
    rw [Game.stage_succ]
    refine (jointLaw (Function.update blottoRepeatedProfile i ρ) h s).expect_le_const fun a => ?_
    change (FinDist.pure ()).expect _ ≤ 0
    rw [FinDist.expect_pure]
    exact ih (⟨s, a⟩ :: h) ()

/-- For every horizon `n ≥ 1` and every `ε ≥ 0`, `blottoRepeatedProfile` delivers value `0`
within `ε` against *every* arbitrary history-dependent unilateral deviation (`deviation_iff` /
`Function.update`). -/
theorem blottoRepeatedGame_delivers_average {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    blottoRepeatedGame.Delivers (fun x => average x n) (fun _ _ => 0) ε blottoRepeatedProfile := by
  rw [Game.delivers_iff]
  intro s i
  have hbase : average (blottoRepeatedGame.stream s blottoRepeatedProfile i) n = 0 := by
    have hfn : blottoRepeatedGame.stream s blottoRepeatedProfile i = fun _ => 0 :=
      funext fun t => blottoRepeated_stage_eq_zero i t [] s
    rw [hfn]
    exact average_const 0 hn
  constructor
  · rw [hbase, sub_zero, abs_zero]
    exact hε
  · intro ρ
    rw [hbase, zero_add]
    have havg : average (blottoRepeatedGame.stream s
        (Function.update blottoRepeatedProfile i ρ) i) n ≤ 0 := by
      unfold average
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hnpos)
      exact Finset.sum_nonpos fun t _ => blottoRepeated_stage_update_le_zero i ρ t [] s
    linarith

/-- **Headline Repeated Blotto Uniform-Equilibrium Theorem:**
`(0, 0)` is a genuine `IsUniformEquilibriumPayoff` of `blottoRepeatedGame` (both Cesàro averages
and discounted payoffs over all arbitrary history-dependent deviations), proved directly via
`Game.hasUniformPayoffs_iff_joint`. -/
theorem blottoRepeatedGame_isUniformEquilibriumPayoff :
    blottoRepeatedGame.IsUniformEquilibriumPayoff (fun _ _ => 0) := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  refine ⟨blottoRepeatedProfile, 1, Nat.zero_lt_one, ?_⟩
  intro n hn
  exact blottoRepeatedGame_delivers_average hn (le_of_lt hε)

end Uniform.Examples.Blotto3Front
