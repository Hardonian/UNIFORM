/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991PeriodTwo
public import Uniform.MathEconLib991SolanVieille

/-!
# MathEconLib PR #1101 (UG2) alignment bridge

This additive module aligns UNIFORM's Solan--Vieille (2002/2003) period-2 quitting-game
formalization with MathEconLib PR #1101 (UG2 of #991, commit `71fa7ae`, base #1067):

1. **UG2 `FinDist.productD_pure` and `jointLaw` helpers:** mirrors `jointLaw_pure` from
   `MathEconLibTest/GameTheory/Stochastic/Strategies.lean` and lifts `deviation_iff` directly to
   `jointLaw` and `Function.update`.
2. **Total period-2 quitting-game strategy & phase-invariance:** constructs the period-2
   quitting-game strategy as a total function of `(h, s)` factoring exclusively through
   `h.length % 2` (defined on all histories including probability-zero histories), proves
   phase-invariance (`h₁.length % 2 = h₂.length % 2`), cons-order/reversal invariance, and
   explicit absorbing-state / zero-weight transition separation.
3. **Finite-set `{a // a ∈ M.menu s}` adapter & `1 / λ` discount scaling guard:** connects
   `StochasticBellman.Model` (`(M.menu s).Nonempty`) to UG2 strategies and `jointLaw`, and keeps
   the `1 / λ` conversion between unnormalized `r + (1 - λ) * cont` and normalized
   `λ * r + (1 - λ) * cont` explicit at the `Function.update` / `jointLaw` level.
4. **Unilateral deviation correspondence & full pure-period-2 coverage:** verifies the exact
   rational Solan--Vieille witness values (`(181/175, 244/175, 172/175, 228/175)` at phase 0,
   max unilateral regret `128/6475` raw / `32/6475` rescaled), connects `Function.update σ i ρ`
   against `jointLaw` to the 4-bit quitting mask (`weight`, `stageReward`, `survival`), and proves
   that the pure-period-2 deviation bound covers every unilateral deviation `Function.update σ i ρ`
   (both one-step against `jointLaw` and full discounted stream for every `0 < λ ≤ 1`).
5. **UG2 signature pins & regression block:** mirrors
   `MathEconLibTest/GameTheory/Stochastic/Strategies.lean` and `Machine.lean` (`startAt`,
   running/stopped and active/absorbing separation, and cons-order phase invariance).
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

universe u v w p

/-! ## 1. PR #1101 (UG2) `FinDist` and `jointLaw` helpers -/

namespace FinDist

/-- Independent product of point masses is the point mass at the tuple of actions. -/
theorem productD_pure {ι : Type u} [Fintype ι] [DecidableEq ι]
    {β : ι → Type v} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (a : ∀ i, β i) :
    FinDist.productD (fun i => FinDist.pure (a i)) = FinDist.pure a := by
  ext x
  unfold FinDist.productD FinDist.pure
  by_cases h : a = x
  · subst h
    simp
  · have hne : ∃ i, a i ≠ x i := by
      by_contra hall
      exact h (funext fun i => by_contra fun hi => hall ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hne
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Transporting forward then backward along an equivalence is the identity on `FinDist`. -/
@[simp]
lemma mapEquiv_symm_mapEquiv {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist α) (e : α ≃ β) :
    (d.mapEquiv e).mapEquiv e.symm = d := by
  ext a
  simp [mapEquiv]

/-- Transporting backward then forward along an equivalence is the identity on `FinDist`. -/
@[simp]
lemma mapEquiv_mapEquiv_symm {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist β) (e : α ≃ β) :
    (d.mapEquiv e.symm).mapEquiv e = d := by
  ext b
  simp [mapEquiv]

/-- Every probability distribution on `Unit` is the point mass at `()`. -/
theorem eq_pure_unit (d : FinDist Unit) : d = FinDist.pure () := by
  ext u
  cases u
  have hsum : d.pmf () = 1 := by
    simpa using d.sum_one
  simp [FinDist.pure, hsum]

end FinDist

section UG2Helpers

variable {I : Type u} {S : Type v} {A : S → I → Type w}
variable [∀ s i, Fintype (A s i)]

/-- Without randomization, `jointLaw` is the point mass at the chosen joint action
(mirrors `MathEconLibTest.GameTheory.Stochastic.jointLaw_pure`). -/
theorem jointLaw_pure [Fintype I] [DecidableEq I] [∀ s i, DecidableEq (A s i)]
    (f : ∀ i, History A → (s : S) → A s i) (h : History A) (s : S) :
    jointLaw (fun i h s => FinDist.pure (f i h s)) h s =
      FinDist.pure (fun i => f i h s) :=
  FinDist.productD_pure _

/-- If two profiles assign identical per-player distributions at `(h₁, s)` and `(h₂, s)`,
they induce the exact same independent `jointLaw`. -/
theorem jointLaw_congr [Fintype I] [DecidableEq I]
    {σ₁ σ₂ : Profile A} {h₁ h₂ : History A} {s : S}
    (h : ∀ i, σ₁ i h₁ s = σ₂ i h₂ s) :
    jointLaw σ₁ h₁ s = jointLaw σ₂ h₂ s := by
  unfold jointLaw
  congr 1
  funext i
  exact h i

/-- Unilateral deviation correspondence in `Function.eq_update_iff` form (PR #1101). -/
theorem deviation_iff_eq_update [DecidableEq I] (σ τ : Profile A) (i : I) :
    (∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ : Strategy A i, τ = Function.update σ i ρ :=
  ⟨fun h => ⟨τ i, Function.eq_update_iff.mpr ⟨rfl, h⟩⟩,
    fun ⟨_, h⟩ => (Function.eq_update_iff.mp h).2⟩

/-- Any profile agreeing with `σ` on all players `j ≠ i` induces the `jointLaw` of a
single-player `Function.update σ i ρ` at every history and state. -/
theorem jointLaw_of_deviation [Fintype I] [DecidableEq I]
    {σ τ : Profile A} {i : I} (hdev : ∀ j, j ≠ i → τ j = σ j) :
    ∃ ρ : Strategy A i, ∀ (h : History A) (s : S),
      jointLaw τ h s = jointLaw (Function.update σ i ρ) h s := by
  obtain ⟨ρ, rfl⟩ := (deviation_iff σ τ i).mp hdev
  exact ⟨ρ, fun _ _ => rfl⟩

/-- When a unilateral deviator plays a point mass `FinDist.pure a` at `(h, s)`,
`jointLaw (Function.update σ i ρ) h s` agrees with `Game.condJointLaw σ i h s a`. -/
theorem jointLaw_update_pure_eq_condJointLaw [Fintype I] [DecidableEq I]
    (σ : Profile A) (i : I) (ρ : Strategy A i) (h : History A) (s : S)
    (a : A s i) {inst : DecidableEq (A s i)}
    (hρ : ρ h s = @FinDist.pure (A s i) _ inst a) :
    jointLaw (Function.update σ i ρ) h s = Game.condJointLaw σ i h s a := by
  classical
  ext b
  unfold jointLaw Game.condJointLaw FinDist.productD
  dsimp only
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, hρ]
    dsimp only [FinDist.pure]
    by_cases hax : a = b j <;> simp [hax]
  · simp [hj]

end UG2Helpers

/-! ## 2. Total period-2 quitting-game strategy, phase invariance, and zero-probability histories -/

/-- Action distribution for a period-2 quitting strategy indexed exclusively by current state `s`
and phase parity `phaseParity : ℕ` (`h.length % 2`). Total on both active (`none`) and absorbing
(`some b`) states, including after probability-zero histories, with no finiteness requirement on
the player set `I` (matching PR #1101). -/
def quittingPhaseDist {I : Type}
    (q0 q1 : I → ℚ)
    (hq0 : ∀ i, 0 ≤ (q0 i : ℝ) ∧ (q0 i : ℝ) ≤ 1)
    (hq1 : ∀ i, 0 ≤ (q1 i : ℝ) ∧ (q1 i : ℝ) ≤ 1)
    (i : I) (s : QuittingState I) (phaseParity : ℕ) :
    FinDist (quittingAction s i) := by
  classical
  exact match s with
  | none =>
      if phaseParity = 0 then
        boolFinDist (q0 i : ℝ) (hq0 i).1 (hq0 i).2
      else
        boolFinDist (q1 i : ℝ) (hq1 i).1 (hq1 i).2
  | some _ => FinDist.pure ()

/-- Total UG2 behavioral strategy for a period-2 quitting game factoring exclusively through
`h.length % 2`, defined on every history `h` and current state `s` (including unreachable
probability-zero histories), for any player set `I`. -/
def quittingPeriodTwoStrategy {I : Type}
    (q0 q1 : I → ℚ)
    (hq0 : ∀ i, 0 ≤ (q0 i : ℝ) ∧ (q0 i : ℝ) ≤ 1)
    (hq1 : ∀ i, 0 ≤ (q1 i : ℝ) ∧ (q1 i : ℝ) ≤ 1)
    (i : I) : Strategy (@quittingAction I) i :=
  fun h s => quittingPhaseDist q0 q1 hq0 hq1 i s (h.length % 2)

/-- Total UG2 behavioral profile for a period-2 quitting game factoring exclusively through
`h.length % 2`, for any player set `I`. -/
def quittingPeriodTwoProfile {I : Type}
    (q0 q1 : I → ℚ)
    (hq0 : ∀ i, 0 ≤ (q0 i : ℝ) ∧ (q0 i : ℝ) ≤ 1)
    (hq1 : ∀ i, 0 ≤ (q1 i : ℝ) ∧ (q1 i : ℝ) ≤ 1) :
    Profile (@quittingAction I) :=
  fun i => quittingPeriodTwoStrategy q0 q1 hq0 hq1 i

/-- Phase-invariance lemma (strategy level): any two histories with equal `length % 2` yield
identical action distributions under `quittingPeriodTwoStrategy`. -/
theorem quittingPeriodTwoStrategy_phase_invariant {I : Type}
    (q0 q1 : I → ℚ)
    (hq0 : ∀ i, 0 ≤ (q0 i : ℝ) ∧ (q0 i : ℝ) ≤ 1)
    (hq1 : ∀ i, 0 ≤ (q1 i : ℝ) ∧ (q1 i : ℝ) ≤ 1)
    (i : I) {h₁ h₂ : History (@quittingAction I)}
    (hlen : h₁.length % 2 = h₂.length % 2) (s : QuittingState I) :
    quittingPeriodTwoStrategy q0 q1 hq0 hq1 i h₁ s =
      quittingPeriodTwoStrategy q0 q1 hq0 hq1 i h₂ s := by
  unfold quittingPeriodTwoStrategy
  rw [hlen]

/-- Phase-invariance lemma (`jointLaw` level): any two histories with equal `length % 2` yield
identical independent joint-action laws under `quittingPeriodTwoProfile`. -/
theorem quittingPeriodTwoProfile_jointLaw_phase_invariant {I : Type} [Fintype I] [DecidableEq I]
    (q0 q1 : I → ℚ)
    (hq0 : ∀ i, 0 ≤ (q0 i : ℝ) ∧ (q0 i : ℝ) ≤ 1)
    (hq1 : ∀ i, 0 ≤ (q1 i : ℝ) ∧ (q1 i : ℝ) ≤ 1)
    {h₁ h₂ : History (@quittingAction I)}
    (hlen : h₁.length % 2 = h₂.length % 2) (s : QuittingState I) :
    jointLaw (quittingPeriodTwoProfile q0 q1 hq0 hq1) h₁ s =
      jointLaw (quittingPeriodTwoProfile q0 q1 hq0 hq1) h₂ s :=
  jointLaw_congr fun i => quittingPeriodTwoStrategy_phase_invariant q0 q1 hq0 hq1 i hlen s

/-- Phase-parity equality is equivalent to `Game.periodTwoPhase` equality. -/
theorem periodTwoPhase_eq_iff {I : Type u} {S : Type v} {A : S → I → Type w}
    (h₁ h₂ : History A) :
    Game.periodTwoPhase h₁ = Game.periodTwoPhase h₂ ↔
      h₁.length % 2 = h₂.length % 2 := by
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    exact Fin.ext h

/-- Reversing a history preserves `Game.periodTwoPhase`: cons-order (most recent first vs oldest
first) does not affect phase `h.length % 2`. -/
@[simp]
theorem periodTwoPhase_reverse {I : Type u} {S : Type v} {A : S → I → Type w}
    (h : History A) :
    Game.periodTwoPhase h.reverse = Game.periodTwoPhase h := by
  apply Fin.ext
  simp [Game.periodTwoPhase]

/-- Prepending two arbitrary stages preserves `Game.periodTwoPhase`. -/
@[simp]
theorem periodTwoPhase_cons_cons {I : Type u} {S : Type v} {A : S → I → Type w}
    (st₁ st₂ : Σ s, JointAction A s) (h : History A) :
    Game.periodTwoPhase (st₁ :: st₂ :: h) = Game.periodTwoPhase h := by
  apply Fin.ext
  simp only [Game.periodTwoPhase, List.length_cons]
  omega

/-- Swapping the two most recent stages preserves `Game.periodTwoPhase`. -/
theorem periodTwoPhase_cons_swap {I : Type u} {S : Type v} {A : S → I → Type w}
    (st₁ st₂ : Σ s, JointAction A s) (h : History A) :
    Game.periodTwoPhase (st₁ :: st₂ :: h) = Game.periodTwoPhase (st₂ :: st₁ :: h) := by
  simp

/-- Any transition from an absorbing state assigns zero mass to the active state `none`. -/
theorem quittingTransition_absorbing_pmf_none {I : Type u} [Fintype I] [DecidableEq I]
    (b : I → Bool) (a : ∀ i, quittingAction (some b) i) :
    (quittingTransition (some b) a).pmf none = 0 := by
  classical
  simp [quittingTransition, FinDist.pure]

/-- Any transition from an absorbing state `some b` assigns zero mass to `s' ≠ some b`. -/
theorem quittingTransition_absorbing_pmf_ne {I : Type u} [Fintype I] [DecidableEq I]
    (b : I → Bool) (a : ∀ i, quittingAction (some b) i)
    {s' : QuittingState I} (hne : s' ≠ some b) :
    (quittingTransition (some b) a).pmf s' = 0 := by
  classical
  simp [quittingTransition, FinDist.pure, Ne.symm hne]

/-- Any active-state joint action with at least one quitter assigns zero mass to staying active. -/
theorem quittingTransition_active_quit_pmf_none {I : Type u} [Fintype I] [DecidableEq I]
    (a : ∀ i, quittingAction none i) (hQuit : ∃ j : I, a j = true) :
    (quittingTransition none a).pmf none = 0 := by
  classical
  simp [quittingTransition, hQuit, FinDist.pure]

/-- Any active-state joint action where all players continue transitions deterministically to
`none`. -/
theorem quittingTransition_active_allContinue {I : Type u} [Fintype I] [DecidableEq I]
    (a : ∀ i, quittingAction none i) (hCont : ∀ j : I, a j = false) :
    quittingTransition none a = FinDist.pure none := by
  classical
  have hno : ¬ ∃ j : I, a j = true := by
    rintro ⟨j, hj⟩
    rw [hCont j] at hj
    exact Bool.false_ne_true hj
  ext s
  simp [quittingTransition, hno, FinDist.pure]

/-- Every strategy in a quitting game is uniquely forced to play `FinDist.pure ()` at every
absorbing state `some b`, for every history `h` (reachable or probability-zero). -/
theorem quitting_strategy_absorbing_eq_pure {I : Type}
    {i : I} (ρ : Strategy (@quittingAction I) i)
    (h : History (@quittingAction I)) (b : I → Bool) :
    ρ h (some b) = FinDist.pure () :=
  FinDist.eq_pure_unit (ρ h (some b))

/-- At an absorbing state `some b`, the expected stage payoff at any date `t` and any history `h`
is constant and equals `(Q.payoff b i : ℝ)`, independent of `σ` and probability-zero
continuations. -/
theorem quittingGame_stage_absorbing_const {I : Type} [Fintype I] [DecidableEq I]
    (Q : QuittingGame I) (σ : Profile (@quittingAction I)) (i : I)
    (t : ℕ) (h : History (@quittingAction I)) (b : I → Bool) :
    Q.toStochasticGame.stage σ i t h (some b) = (Q.payoff b i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction (@quittingAction I) (some b),
        (Q.toStochasticGame.stageGame (some b)).payoff i a = (Q.payoff b i : ℝ) :=
      fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction (@quittingAction I) (some b),
        (Q.toStochasticGame.transition (some b) a).expect
            (fun s' => Q.toStochasticGame.stage σ i n (⟨some b, a⟩ :: h) s') =
          (Q.payoff b i : ℝ) := by
      intro a
      change (quittingTransition (some b) a).expect
          (fun s' => Q.toStochasticGame.stage σ i n (⟨some b, a⟩ :: h) s') =
        (Q.payoff b i : ℝ)
      rw [quittingTransition_absorbing, FinDist.expect_pure]
      exact ih (⟨some b, a⟩ :: h)
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

/-! ## 3. Finite-set `{a // a ∈ M.menu s}` UG2 adapter and explicit `1 / λ` scaling guard -/

namespace StochasticBellman

variable {S : Type u} {A : Type v} [Fintype S]

/-- For the one-player `Game` induced by `M : StochasticBellman.Model S A`, the UG2 `jointLaw`
over `{a // a ∈ M.menu s}` evaluates expectations identically to the single player's action
distribution `σ () h s`. -/
theorem Model.toOnePlayerGame_jointLaw_expect (M : Model S A)
    (σ : Profile (fun s (_ : Unit) => M.MenuAction s))
    (h : History (fun s (_ : Unit) => M.MenuAction s))
    (s : S) (f : M.MenuAction s → ℝ) :
    (jointLaw σ h s).expect (fun a => f (a ())) = (σ () h s).expect f := by
  let e : (∀ _ : Unit, M.MenuAction s) ≃ M.MenuAction s :=
    { toFun := fun a => a ()
      invFun := fun u _ => u
      left_inv := fun a => funext fun u => by cases u; rfl
      right_inv := fun _ => rfl }
  unfold FinDist.expect jointLaw FinDist.productD
  have hsum := Equiv.sum_comp e (fun u : M.MenuAction s => (σ () h s).pmf u * f u)
  rw [← hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  simp [e]

/-- Transport a one-player UG2 distribution from a plain `Fintype` action family `Act s` to the
legal menu subtype `{a // a ∈ M.menu s}` along `e : ∀ s, M.MenuAction s ≃ Act s`. -/
def Model.liftDistToMenu {Act : S → Type w} [∀ s, Fintype (Act s)]
    (M : Model S A) (e : ∀ s, M.MenuAction s ≃ Act s)
    (s : S) (d : FinDist (Act s)) : FinDist (M.MenuAction s) :=
  d.mapEquiv (e s).symm

/-- Inverse transport from a distribution on `{a // a ∈ M.menu s}` back to `Act s`. -/
def Model.lowerDistFromMenu {Act : S → Type w} [∀ s, Fintype (Act s)]
    (M : Model S A) (e : ∀ s, M.MenuAction s ≃ Act s)
    (s : S) (d : FinDist (M.MenuAction s)) : FinDist (Act s) :=
  d.mapEquiv (e s)

@[simp]
lemma Model.lowerDistFromMenu_liftDistToMenu {Act : S → Type w} [∀ s, Fintype (Act s)]
    (M : Model S A) (e : ∀ s, M.MenuAction s ≃ Act s)
    (s : S) (d : FinDist (Act s)) :
    M.lowerDistFromMenu e s (M.liftDistToMenu e s d) = d :=
  FinDist.mapEquiv_mapEquiv_symm d (e s)

@[simp]
lemma Model.liftDistToMenu_lowerDistFromMenu {Act : S → Type w} [∀ s, Fintype (Act s)]
    (M : Model S A) (e : ∀ s, M.MenuAction s ≃ Act s)
    (s : S) (d : FinDist (M.MenuAction s)) :
    M.liftDistToMenu e s (M.lowerDistFromMenu e s d) = d :=
  FinDist.mapEquiv_symm_mapEquiv d (e s)

/-- Expectation under `liftDistToMenu` equals expectation along `(e s).symm`. -/
@[simp]
lemma Model.expect_liftDistToMenu {Act : S → Type w} [∀ s, Fintype (Act s)]
    (M : Model S A) (e : ∀ s, M.MenuAction s ≃ Act s)
    (s : S) (d : FinDist (Act s)) (f : M.MenuAction s → ℝ) :
    (M.liftDistToMenu e s d).expect f = d.expect fun a => f ((e s).symm a) :=
  FinDist.expect_mapEquiv d (e s).symm f

end StochasticBellman

namespace Game

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]
variable {Φ : Type p} [Fintype Φ]

omit [Fintype Φ] in
/-- Explicit `1 / λ` discount scaling guard at the UG2 `jointLaw` / `Function.update` level:
unnormalized `r + (1 - λ) * ((1 / λ) * cont)` equals `(1 / λ)` times normalized
`λ * r + (1 - λ) * cont` for every unilateral deviation `Function.update σ i ρ` and `0 < λ`. -/
theorem oneStep_unnormalized_eq_inv_lambda_mul_normalized_update (G : Game A)
    (σ : Profile A) (i : I) (ρ : Strategy A i) (phaseOf : History A → Φ)
    {l : ℝ} (hl0 : 0 < l) (v : S × Φ → ℝ) (h : History A) (s : S) :
    G.stage (Function.update σ i ρ) i 0 h s +
      betaOfLambda l * ((1 / l) *
        (jointLaw (Function.update σ i ρ) h s).expect (fun b =>
          (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h)))) =
      (1 / l) * (l * G.stage (Function.update σ i ρ) i 0 h s +
        (1 - l) * (jointLaw (Function.update σ i ρ) h s).expect (fun b =>
          (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h)))) :=
  StochasticBellman.unnormalized_eq_inv_lambda_mul_normalized hl0 _ _

/-- Explicit `1 / λ` discount scaling guard on the full discounted stream of any unilateral
deviation `Function.update σ i ρ`: unnormalized discounting with `β = 1 - λ` equals `(1 / λ)`
times normalized `#991` discounting for `0 < λ`. -/
theorem stream_unnormalizedDiscounted_update_eq_inv_lambda_mul_discounted (G : Game A)
    (s : S) (σ : Profile A) (i : I) (ρ : Strategy A i) {l : ℝ} (hl0 : 0 < l) :
    StochasticBellman.unnormalizedDiscounted
        (G.stream s (Function.update σ i ρ) i) (betaOfLambda l) =
      (1 / l) * discounted (G.stream s (Function.update σ i ρ) i) l :=
  StochasticBellman.unnormalizedDiscounted_eq_inv_lambda_mul_discounted _ hl0

/-- One-step normalized Bellman bound routed directly to `StochasticBellman.normalizedBellman`
via the explicit `1 / λ` scaling bridge for any unilateral deviation `Function.update σ i ρ`. -/
theorem oneStep_normalized_le_normalizedBellman (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (ρ : Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (v : S × Φ → ℝ) (h : History A) (s : S) :
    l * G.stage (Function.update σ i ρ) i 0 h s +
      (1 - l) * (jointLaw (Function.update σ i ρ) h s).expect (fun b =>
        (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) ≤
      StochasticBellman.normalizedBellman (onePlayerMDP G i stepPhase opp) l v
        (s, phaseOf h) := by
  rw [← StochasticBellman.lambda_mul_bellman_eq_normalizedBellman
    (onePlayerMDP G i stepPhase opp) hl0 hl1 v (s, phaseOf h)]
  exact G.oneStep_normalized_le_bellman hStep hOpp ρ hl0 hl1 v h s

end Game

/-! ## 4. Solan--Vieille (2002/2003) UG2 phase-invariance and full unilateral deviation coverage -/

namespace SolanVieille2002

/-- `SolanVieille2002.periodTwoProfile` is equal to the total `h.length % 2`-only
quitting-game profile `quittingPeriodTwoProfile`. -/
theorem periodTwoProfile_eq_quittingPeriodTwoProfile :
    periodTwoProfile =
      quittingPeriodTwoProfile phase0 phase1 phase0_bounds phase1_bounds := by
  funext i h s
  ext a
  unfold periodTwoProfile Game.periodTwoProfile Game.periodTwoStrategy
    phase0Profile phase1Profile quittingPhaseProfile
    quittingPeriodTwoProfile quittingPeriodTwoStrategy quittingPhaseDist
  cases s with
  | none => rfl
  | some _ =>
      by_cases hlen : h.length % 2 = 0 <;> simp [hlen, FinDist.pure]

/-- `SolanVieille2002.periodTwoProfile` factors through `Game.periodTwoPhase` via
`svPhaseProfile.toProfile`. -/
theorem periodTwoProfile_eq_phaseProfile_toProfile :
    periodTwoProfile = svPhaseProfile.toProfile Game.periodTwoPhase := by
  funext i h s
  unfold periodTwoProfile Game.periodTwoProfile Game.periodTwoStrategy
    Game.PhaseProfile.toProfile svPhaseProfile Game.periodTwoPhaseProfile
    Game.periodTwoPhase phase0Profile phase1Profile quittingPhaseProfile
  split_ifs with hlen hEq hEq
  · rfl
  · exact absurd (Fin.ext hlen) hEq
  · exact absurd (congrArg Fin.val hEq) hlen
  · rfl

/-- Solan--Vieille phase-invariance (strategy level): any two histories with identical
`length % 2` yield identical player-`i` action distributions at every state `s`. -/
theorem periodTwoProfile_phase_invariant (i : Player)
    {h₁ h₂ : History (@quittingAction Player)}
    (hlen : h₁.length % 2 = h₂.length % 2) (s : QuittingState Player) :
    periodTwoProfile i h₁ s = periodTwoProfile i h₂ s := by
  rw [periodTwoProfile_eq_quittingPeriodTwoProfile]
  exact quittingPeriodTwoStrategy_phase_invariant phase0 phase1 phase0_bounds phase1_bounds
    i hlen s

/-- Solan--Vieille phase-invariance (`jointLaw` level): any two histories with identical
`length % 2` yield identical independent `jointLaw` distributions at every state `s`. -/
theorem periodTwoProfile_jointLaw_phase_invariant
    {h₁ h₂ : History (@quittingAction Player)}
    (hlen : h₁.length % 2 = h₂.length % 2) (s : QuittingState Player) :
    jointLaw periodTwoProfile h₁ s = jointLaw periodTwoProfile h₂ s :=
  jointLaw_congr fun i => periodTwoProfile_phase_invariant i hlen s

/-- Reversing the history list preserves `periodTwoProfile` (cons-order invariance). -/
theorem periodTwoProfile_reverse_invariant (i : Player)
    (h : History (@quittingAction Player)) (s : QuittingState Player) :
    periodTwoProfile i h.reverse s = periodTwoProfile i h s :=
  periodTwoProfile_phase_invariant i (by simp) s

/-- Totality on probability-zero histories: even after an absorbing stage `⟨some b, a⟩` has
already occurred (making current active state `none` probability-zero), `periodTwoProfile`
remains totally defined and depends solely on `(h.length + 1) % 2`. -/
theorem periodTwoProfile_after_absorbing_active (i : Player)
    (b : Player → Bool) (a : JointAction (@quittingAction Player) (some b))
    (h : History (@quittingAction Player)) :
    periodTwoProfile i (⟨some b, a⟩ :: h) none =
      quittingPhaseDist phase0 phase1 phase0_bounds phase1_bounds i none
        ((h.length + 1) % 2) := by
  rw [periodTwoProfile_eq_quittingPeriodTwoProfile]
  rfl

/-- At every absorbing state `some b`, `solanVieille2002.stage` is constant and equals
`(rawPayoffNat (maskNat b) i : ℝ)` for every profile `σ`, date `t`, and history `h`. -/
theorem stage_absorbing_const (σ : Profile (@quittingAction Player)) (i : Player)
    (t : ℕ) (h : History (@quittingAction Player)) (b : Player → Bool) :
    solanVieille2002.stage σ i t h (some b) = (rawPayoffNat (maskNat b) i : ℝ) :=
  quittingGame_stage_absorbing_const solanVieilleQuittingGame σ i t h b

/-- Every `(s, φ)` menu of `SolanVieille2002.onePlayerMDP i` is nonempty. -/
theorem onePlayerMDP_menu_nonempty (i : Player) (x : QuittingState Player × Fin 2) :
    ((onePlayerMDP i).menu x).Nonempty :=
  (onePlayerMDP i).available x

/-- Typed menu-action equivalence for `SolanVieille2002.onePlayerMDP i`. -/
def onePlayerMDPMenuEquiv (i : Player) (x : QuittingState Player × Fin 2) :
    (onePlayerMDP i).MenuAction x ≃ quittingAction x.1 i :=
  solanVieille2002.onePlayerMDPMenuEquiv i Game.periodTwoStep
    (svPhaseProfile.opponents i) x

/-- Transport a UG2 behavioral strategy `ρ` at `(h, s)` into a distribution over the finite
legal menu subtype `{u // u ∈ (onePlayerMDP i).menu (s, Game.periodTwoPhase h)}`. -/
def strategyToMenuDist (i : Player) (ρ : Strategy (@quittingAction Player) i)
    (h : History (@quittingAction Player)) (s : QuittingState Player) :
    FinDist ((onePlayerMDP i).MenuAction (s, Game.periodTwoPhase h)) :=
  (ρ h s).mapEquiv (onePlayerMDPMenuEquiv i (s, Game.periodTwoPhase h)).symm

/-- Expected MDP reward under `strategyToMenuDist` equals the UG2 stage-0 reward under
`Function.update periodTwoProfile i ρ`. -/
theorem strategyToMenuDist_expect_reward (i : Player)
    (ρ : Strategy (@quittingAction Player) i)
    (h : History (@quittingAction Player)) (s : QuittingState Player) :
    (strategyToMenuDist i ρ h s).expect
        (fun u => (onePlayerMDP i).reward (s, Game.periodTwoPhase h) u.1) =
      solanVieille2002.stage (Function.update periodTwoProfile i ρ) i 0 h s := by
  unfold strategyToMenuDist
  rw [FinDist.expect_mapEquiv]
  change (ρ h s).expect
      (fun a => (onePlayerMDP i).reward (s, Game.periodTwoPhase h) ⟨s, a⟩) =
    solanVieille2002.stage (Function.update periodTwoProfile i ρ) i 0 h s
  exact (periodTwo_stage_zero_update_eq_expect_mdp_reward i ρ h s).symm

/-! ### 4-bit quitting-mask equivalence and exact rational witness values -/

lemma maskNat_lt_16 (b : Player → Bool) : maskNat b < 16 := by
  unfold maskNat
  cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide

/-- Bit `i` of a 4-bit quitting mask `m : Fin 16`. -/
def maskBit (m : Fin 16) (i : Player) : Bool :=
  decide ((m.val / 2 ^ i.val) % 2 = 1)

/-- Exact equivalence between active joint actions `Player → Bool` and 4-bit masks `Fin 16`. -/
def maskEquiv : (Player → Bool) ≃ Fin 16 where
  toFun b := ⟨maskNat b, maskNat_lt_16 b⟩
  invFun m := maskBit m
  left_inv b := by
    funext i
    fin_cases i <;>
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
      simp [maskBit, maskNat, h0, h1, h2, h3]
  right_inv m := by
    apply Fin.ext
    fin_cases m <;> decide

@[simp]
lemma maskEquiv_val (b : Player → Bool) : (maskEquiv b).val = maskNat b := rfl

lemma maskBit_eq_true_iff (m : Fin 16) (i : Player) :
    maskBit m i = true ↔ (m.val / 2 ^ i.val) % 2 = 1 := by
  simp [maskBit]

lemma maskEquiv_eq_zero_iff (b : Player → Bool) :
    maskEquiv b = 0 ↔ ∀ j : Player, b j = false := by
  constructor
  · intro h0 j
    have hv : maskNat b = 0 := congrArg Fin.val h0
    fin_cases j <;>
      cases h0' : b 0 <;> cases h1' : b 1 <;> cases h2' : b 2 <;> cases h3' : b 3 <;>
      simp [maskNat, h0', h1', h2', h3'] at hv ⊢
  · intro hall
    apply Fin.ext
    simp [maskEquiv, maskNat, hall 0, hall 1, hall 2, hall 3]

/-- Pure period-2 unilateral strategy for player `i`: plays `a0 : Bool` on even histories,
`a1 : Bool` on odd histories at the active state `none`, and `()` at absorbing states. -/
def purePeriodTwoStrategy (i : Player) (a0 a1 : Bool) :
    Strategy (@quittingAction Player) i := by
  classical
  exact fun h s =>
    match s with
    | none =>
        if h.length % 2 = 0 then
          FinDist.pure (a0 : quittingAction none i)
        else
          FinDist.pure (a1 : quittingAction none i)
    | some _ => FinDist.pure ()

/-- The conditional active joint-action distribution `mdpJointLaw` matches the rational 4-bit
mask weight `weight (setPlayer q_φ i a) (maskEquiv b)`. -/
theorem mdpJointLaw_active_pmf_eq_weight (i : Player) (φ : Fin 2) (a : Bool)
    (b : JointAction (@quittingAction Player) none) :
    (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ a).pmf b =
      (weight (setPlayer (if φ = 0 then phase0 else phase1) i a)
        (maskEquiv (fun j => b j)) : ℝ) := by
  classical
  let bVec : Player → Bool := fun j => b j
  unfold Game.mdpJointLaw FinDist.productD weight
  dsimp only
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbit : ((maskEquiv bVec).val / 2 ^ j.val) % 2 = 1 ↔ bVec j = true := by
    have hinv : maskBit (maskEquiv bVec) j = bVec j := congrFun (maskEquiv.left_inv bVec) j
    rw [← maskBit_eq_true_iff, hinv]
  by_cases hj : j = i
  · subst hj
    simp only [↓reduceDIte, setPlayer, ↓reduceIte]
    dsimp only [FinDist.pure]
    cases a <;> cases hbj : b j <;> simp [bVec, hbit, hbj] <;> rfl
  · simp only [hj, ↓reduceDIte, setPlayer, ↓reduceIte]
    unfold Game.PhaseProfile.opponents svPhaseProfile Game.periodTwoPhaseProfile
      phase0Profile phase1Profile quittingPhaseProfile boolFinDist
    dsimp only
    by_cases hφ : φ = 0 <;> by_cases hbj : b j = true <;> simp [bVec, hφ, hbj, hbit]

/-- Under `Function.update periodTwoProfile i (purePeriodTwoStrategy i a0 a1)`, the active-state
`jointLaw` pmf equals the rational mask `weight (setPlayer q_phase i a_phase)`. -/
theorem jointLaw_update_purePeriodTwo_active_pmf (i : Player) (a0 a1 : Bool)
    (h : History (@quittingAction Player))
    (b : JointAction (@quittingAction Player) none) :
    (jointLaw (Function.update periodTwoProfile i (purePeriodTwoStrategy i a0 a1)) h none).pmf b =
      (weight
        (setPlayer (if h.length % 2 = 0 then phase0 else phase1) i
          (if h.length % 2 = 0 then a0 else a1))
        (maskEquiv (fun j => b j)) : ℝ) := by
  classical
  let aPhase : Bool := if h.length % 2 = 0 then a0 else a1
  have hρ : purePeriodTwoStrategy i a0 a1 h none =
      @FinDist.pure (quittingAction none i) _ (Classical.decEq _) aPhase := by
    ext x
    unfold purePeriodTwoStrategy
    by_cases hlen : h.length % 2 = 0
    · simp only [hlen, ↓reduceIte, aPhase]
    · simp only [hlen, ↓reduceIte, aPhase]
  rw [jointLaw_update_pure_eq_condJointLaw periodTwoProfile i
        (purePeriodTwoStrategy i a0 a1) h none aPhase hρ]
  have hcond := Game.condJointLaw_update_eq_mdpJointLaw
    (periodTwoProfile_opponentsFactorThroughPhase i)
    (purePeriodTwoStrategy i a0 a1) h none aPhase
  have hcondSelf :
      Game.condJointLaw periodTwoProfile i h none aPhase =
        Game.condJointLaw
          (Function.update periodTwoProfile i (purePeriodTwoStrategy i a0 a1)) i h none aPhase := by
    ext x
    unfold Game.condJointLaw FinDist.productD
    dsimp only
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hcondSelf, hcond]
  change (Game.mdpJointLaw (svPhaseProfile.opponents i) none (Game.periodTwoPhase h) aPhase).pmf b =
    _
  rw [mdpJointLaw_active_pmf_eq_weight]
  have hφ : (Game.periodTwoPhase h = 0) ↔ (h.length % 2 = 0) := by
    constructor
    · intro hEq
      exact congrArg Fin.val hEq
    · intro hlen
      exact Fin.ext hlen
  by_cases hlen : h.length % 2 = 0
  · have hφ0 : Game.periodTwoPhase h = 0 := hφ.mpr hlen
    simp [aPhase, hlen, hφ0]
  · have hφ1 : Game.periodTwoPhase h ≠ 0 := fun h0 => hlen (hφ.mp h0)
    simp [aPhase, hlen, hφ1]

/-! ### Fast kernel-checked expansions for `weight`, `survival`, and `stageReward` -/

lemma weight_eq (q : Player → ℚ) (m : Fin 16) :
    weight q m =
      (if m.val % 2 = 1 then q 0 else 1 - q 0) *
      (if (m.val / 2) % 2 = 1 then q 1 else 1 - q 1) *
      (if (m.val / 4) % 2 = 1 then q 2 else 1 - q 2) *
      (if (m.val / 8) % 2 = 1 then q 3 else 1 - q 3) := by
  unfold weight
  rw [Fin.prod_univ_four]
  norm_num

lemma survival_eq (q : Player → ℚ) :
    survival q = (1 - q 0) * (1 - q 1) * (1 - q 2) * (1 - q 3) := by
  unfold survival
  rw [Fin.prod_univ_four]

lemma stageReward_eq_sum15 (q : Player → ℚ) (i : Player) :
    stageReward rawPayoff q i =
      weight q 1 * rawPayoff 1 i + weight q 2 * rawPayoff 2 i +
      weight q 3 * rawPayoff 3 i + weight q 4 * rawPayoff 4 i +
      weight q 5 * rawPayoff 5 i + weight q 6 * rawPayoff 6 i +
      weight q 7 * rawPayoff 7 i + weight q 8 * rawPayoff 8 i +
      weight q 9 * rawPayoff 9 i + weight q 10 * rawPayoff 10 i +
      weight q 11 * rawPayoff 11 i + weight q 12 * rawPayoff 12 i +
      weight q 13 * rawPayoff 13 i + weight q 14 * rawPayoff 14 i +
      weight q 15 * rawPayoff 15 i := by
  unfold stageReward
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_zero]
  change (if (0 : Fin 16) = 0 then 0 else weight q 0 * rawPayoff 0 i) +
      ((if (1 : Fin 16) = 0 then 0 else weight q 1 * rawPayoff 1 i) +
      ((if (2 : Fin 16) = 0 then 0 else weight q 2 * rawPayoff 2 i) +
      ((if (3 : Fin 16) = 0 then 0 else weight q 3 * rawPayoff 3 i) +
      ((if (4 : Fin 16) = 0 then 0 else weight q 4 * rawPayoff 4 i) +
      ((if (5 : Fin 16) = 0 then 0 else weight q 5 * rawPayoff 5 i) +
      ((if (6 : Fin 16) = 0 then 0 else weight q 6 * rawPayoff 6 i) +
      ((if (7 : Fin 16) = 0 then 0 else weight q 7 * rawPayoff 7 i) +
      ((if (8 : Fin 16) = 0 then 0 else weight q 8 * rawPayoff 8 i) +
      ((if (9 : Fin 16) = 0 then 0 else weight q 9 * rawPayoff 9 i) +
      ((if (10 : Fin 16) = 0 then 0 else weight q 10 * rawPayoff 10 i) +
      ((if (11 : Fin 16) = 0 then 0 else weight q 11 * rawPayoff 11 i) +
      ((if (12 : Fin 16) = 0 then 0 else weight q 12 * rawPayoff 12 i) +
      ((if (13 : Fin 16) = 0 then 0 else weight q 13 * rawPayoff 13 i) +
      ((if (14 : Fin 16) = 0 then 0 else weight q 14 * rawPayoff 14 i) +
       (if (15 : Fin 16) = 0 then 0 else weight q 15 * rawPayoff 15 i))))))))))))))) = _
  norm_num
  ring

lemma survival_phase0 : survival phase0 = 9 / 16 := by
  norm_num [survival_eq, phase0]

lemma survival_phase1 : survival phase1 = 9 / 16 := by
  norm_num [survival_eq, phase1]

lemma stageReward_phase0 (i : Player) :
    stageReward rawPayoff phase0 i = (![1 / 4, 13 / 16, 1 / 4, 3 / 4] : Player → ℚ) i := by
  fin_cases i <;> norm_num [stageReward_eq_sum15, weight_eq, phase0, rawPayoff, rawPayoffNat]

lemma stageReward_phase1 (i : Player) :
    stageReward rawPayoff phase1 i = (![13 / 16, 1 / 4, 3 / 4, 1 / 4] : Player → ℚ) i := by
  fin_cases i <;> norm_num [stageReward_eq_sum15, weight_eq, phase1, rawPayoff, rawPayoffNat]

lemma survival_setPlayer_phase0 (i : Player) (a : Bool) :
    survival (setPlayer phase0 i a) =
      if a then 0 else (![3 / 4, 9 / 16, 3 / 4, 9 / 16] : Player → ℚ) i := by
  fin_cases i <;> cases a <;> norm_num [survival_eq, setPlayer, phase0]

lemma survival_setPlayer_phase1 (i : Player) (a : Bool) :
    survival (setPlayer phase1 i a) =
      if a then 0 else (![9 / 16, 3 / 4, 9 / 16, 3 / 4] : Player → ℚ) i := by
  fin_cases i <;> cases a <;> norm_num [survival_eq, setPlayer, phase1]

lemma stageReward_setPlayer_phase0 (i : Player) (a : Bool) :
    stageReward rawPayoff (setPlayer phase0 i a) i =
      if a then (![1, 15 / 16, 1, 1] : Player → ℚ) i
      else (![0, 13 / 16, 0, 3 / 4] : Player → ℚ) i := by
  fin_cases i <;> cases a <;>
    norm_num [stageReward_eq_sum15, weight_eq, setPlayer, phase0, rawPayoff, rawPayoffNat]

lemma stageReward_setPlayer_phase1 (i : Player) (a : Bool) :
    stageReward rawPayoff (setPlayer phase1 i a) i =
      if a then (![15 / 16, 1, 1, 1] : Player → ℚ) i
      else (![13 / 16, 0, 3 / 4, 0] : Player → ℚ) i := by
  fin_cases i <;> cases a <;>
    norm_num [stageReward_eq_sum15, weight_eq, setPlayer, phase1, rawPayoff, rawPayoffNat]

/-- Exact rational phase-0 witness values `(181/175, 244/175, 172/175, 228/175)`. -/
theorem value0_exact :
    value0 rawPayoff phase0 phase1 0 = 181 / 175 ∧
    value0 rawPayoff phase0 phase1 1 = 244 / 175 ∧
    value0 rawPayoff phase0 phase1 2 = 172 / 175 ∧
    value0 rawPayoff phase0 phase1 3 = 228 / 175 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [value0, stageReward_phase0, stageReward_phase1, survival_phase0, survival_phase1]

/-- Exact rational phase-1 witness values `(244/175, 181/175, 228/175, 172/175)`. -/
theorem value1_exact :
    value1 rawPayoff phase0 phase1 0 = 244 / 175 ∧
    value1 rawPayoff phase0 phase1 1 = 181 / 175 ∧
    value1 rawPayoff phase0 phase1 2 = 228 / 175 ∧
    value1 rawPayoff phase0 phase1 3 = 172 / 175 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [value1, stageReward_phase0, stageReward_phase1, survival_phase0, survival_phase1]

/-- Exact rational phase-0 best pure period-2 deviation values `(39/37, 52/37, 1, 21/16)`. -/
theorem bestDeviationValue0_exact :
    bestDeviationValue0 rawPayoff phase0 phase1 0 = 39 / 37 ∧
    bestDeviationValue0 rawPayoff phase0 phase1 1 = 52 / 37 ∧
    bestDeviationValue0 rawPayoff phase0 phase1 2 = 1 ∧
    bestDeviationValue0 rawPayoff phase0 phase1 3 = 21 / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [bestDeviationValue0, policyValue0, value0,
      stageReward_phase0, stageReward_phase1, survival_phase0, survival_phase1,
      stageReward_setPlayer_phase0, stageReward_setPlayer_phase1,
      survival_setPlayer_phase0, survival_setPlayer_phase1]

/-- Exact rational phase-1 best pure period-2 deviation values `(52/37, 39/37, 21/16, 1)`. -/
theorem bestDeviationValue1_exact :
    bestDeviationValue1 rawPayoff phase0 phase1 0 = 52 / 37 ∧
    bestDeviationValue1 rawPayoff phase0 phase1 1 = 39 / 37 ∧
    bestDeviationValue1 rawPayoff phase0 phase1 2 = 21 / 16 ∧
    bestDeviationValue1 rawPayoff phase0 phase1 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [bestDeviationValue1, policyValue1, value1,
      stageReward_phase0, stageReward_phase1, survival_phase0, survival_phase1,
      stageReward_setPlayer_phase0, stageReward_setPlayer_phase1,
      survival_setPlayer_phase0, survival_setPlayer_phase1]

/-- Every player's phase-0 best pure period-2 deviation value is nonnegative. -/
lemma bestDeviationValue0_nonneg (i : Player) :
    0 ≤ bestDeviationValue0 rawPayoff phase0 phase1 i := by
  obtain ⟨h0, h1, h2, h3⟩ := bestDeviationValue0_exact
  fin_cases i <;> simp [h0, h1, h2, h3] <;> norm_num

/-- Every player's phase-1 best pure period-2 deviation value is nonnegative. -/
lemma bestDeviationValue1_nonneg (i : Player) :
    0 ≤ bestDeviationValue1 rawPayoff phase0 phase1 i := by
  obtain ⟨h0, h1, h2, h3⟩ := bestDeviationValue1_exact
  fin_cases i <;> simp [h0, h1, h2, h3] <;> norm_num

/-- Every player's phase-0 best pure period-2 deviation exceeds `value0` by at most `128 / 6475`. -/
theorem bestDeviationValue0_le_value0_add_maxRegret (i : Player) :
    bestDeviationValue0 rawPayoff phase0 phase1 i ≤
      value0 rawPayoff phase0 phase1 i + 128 / 6475 := by
  obtain ⟨v0, v1, v2, v3⟩ := value0_exact
  obtain ⟨b0, b1, b2, b3⟩ := bestDeviationValue0_exact
  fin_cases i <;> simp [v0, v1, v2, v3, b0, b1, b2, b3] <;> norm_num

/-- Rescaled (`1/4`) version: phase-0 best pure period-2 deviation exceeds `value0` by at most
`32 / 6475`. -/
theorem rescaled_bestDeviationValue0_le_value0_add_maxRegret (i : Player) :
    bestDeviationValue0 rescaledPayoff phase0 phase1 i ≤
      value0 rescaledPayoff phase0 phase1 i + 32 / 6475 := by
  have hscale : rescaledPayoff = fun m j => (1 / 4 : ℚ) * rawPayoff m j := by
    funext m j
    simp only [rescaledPayoff]
    ring
  rw [hscale, bestDeviationValue0_scale (1 / 4) (by norm_num), value0_scale]
  have hraw := bestDeviationValue0_le_value0_add_maxRegret i
  linarith

/-- Concrete rational Bellman one-step superharmonicity at phase 0 for all players and both pure
actions `a : Bool`. -/
lemma rational_bellman_step0 (i : Player) (a : Bool) :
    stageReward rawPayoff (setPlayer phase0 i a) i +
      survival (setPlayer phase0 i a) * bestDeviationValue1 rawPayoff phase0 phase1 i ≤
      bestDeviationValue0 rawPayoff phase0 phase1 i := by
  obtain ⟨b00, b01, b02, b03⟩ := bestDeviationValue0_exact
  obtain ⟨b10, b11, b12, b13⟩ := bestDeviationValue1_exact
  fin_cases i
  · cases a <;> norm_num [stageReward_setPlayer_phase0, survival_setPlayer_phase0, b00, b10]
  · cases a <;> norm_num [stageReward_setPlayer_phase0, survival_setPlayer_phase0, b01, b11]
  · cases a <;> norm_num [stageReward_setPlayer_phase0, survival_setPlayer_phase0, b02, b12]
  · cases a <;> norm_num [stageReward_setPlayer_phase0, survival_setPlayer_phase0, b03, b13]

/-- Concrete rational Bellman one-step superharmonicity at phase 1 for all players and both pure
actions `a : Bool`. -/
lemma rational_bellman_step1 (i : Player) (a : Bool) :
    stageReward rawPayoff (setPlayer phase1 i a) i +
      survival (setPlayer phase1 i a) * bestDeviationValue0 rawPayoff phase0 phase1 i ≤
      bestDeviationValue1 rawPayoff phase0 phase1 i := by
  obtain ⟨b00, b01, b02, b03⟩ := bestDeviationValue0_exact
  obtain ⟨b10, b11, b12, b13⟩ := bestDeviationValue1_exact
  fin_cases i
  · cases a <;> norm_num [stageReward_setPlayer_phase1, survival_setPlayer_phase1, b00, b10]
  · cases a <;> norm_num [stageReward_setPlayer_phase1, survival_setPlayer_phase1, b01, b11]
  · cases a <;> norm_num [stageReward_setPlayer_phase1, survival_setPlayer_phase1, b02, b12]
  · cases a <;> norm_num [stageReward_setPlayer_phase1, survival_setPlayer_phase1, b03, b13]

/-- Stagewise `jointLaw` coverage: for every unilateral deviation `τ` agreeing with
`periodTwoProfile` off player `i` (equivalently `τ = Function.update periodTwoProfile i ρ` via
`deviation_iff`), every history `h`, and every integrand `f`, the active-state `jointLaw`
expectation is bounded by the maximum over the two pure period-2 unilateral actions
(`false` = stay, `true` = quit). -/
theorem deviation_jointLaw_active_expect_le_max_purePeriodTwo
    (i : Player) (τ : Profile (@quittingAction Player))
    (hdev : ∀ j, j ≠ i → τ j = periodTwoProfile j)
    (h : History (@quittingAction Player))
    (f : JointAction (@quittingAction Player) none → ℝ) :
    (jointLaw τ h none).expect f ≤
      max
        ((jointLaw (Function.update periodTwoProfile i (purePeriodTwoStrategy i false false))
            h none).expect f)
        ((jointLaw (Function.update periodTwoProfile i (purePeriodTwoStrategy i true true))
            h none).expect f) := by
  obtain ⟨ρ, rfl⟩ := (deviation_iff periodTwoProfile τ i).mp hdev
  rw [Game.jointLaw_update_expect_eq_cond]
  refine (ρ h none).expect_le_const fun a => ?_
  have hcond_eq : ∀ act : Bool,
      Game.condJointLaw (Function.update periodTwoProfile i ρ) i h none act =
        jointLaw (Function.update periodTwoProfile i (purePeriodTwoStrategy i act act))
          h none := by
    intro act
    have hρact : purePeriodTwoStrategy i act act h none =
        @FinDist.pure (quittingAction none i) _ (Classical.decEq _) act := by
      ext x
      unfold purePeriodTwoStrategy
      simp only [ite_self]
    rw [jointLaw_update_pure_eq_condJointLaw periodTwoProfile i
          (purePeriodTwoStrategy i act act) h none act hρact]
    ext b
    unfold Game.condJointLaw FinDist.productD
    dsimp only
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  cases a
  · rw [hcond_eq false]
    exact le_max_left _ _
  · rw [hcond_eq true]
    exact le_max_right _ _

/-- At an absorbing state `some b`, every unilateral deviation `τ` agreeing with `periodTwoProfile`
off `i` induces the exact same `jointLaw` as `periodTwoProfile`. -/
theorem deviation_jointLaw_absorbing_eq
    (i : Player) (τ : Profile (@quittingAction Player))
    (hdev : ∀ j, j ≠ i → τ j = periodTwoProfile j)
    (h : History (@quittingAction Player)) (b : Player → Bool) :
    jointLaw τ h (some b) = jointLaw periodTwoProfile h (some b) := by
  refine jointLaw_congr fun j => ?_
  by_cases hj : j = i
  · subst hj
    rw [quitting_strategy_absorbing_eq_pure (τ j) h b,
      quitting_strategy_absorbing_eq_pure (periodTwoProfile j) h b]
  · rw [hdev j hj]

/-- Bellman superharmonic upper-bound table on `(QuittingState Player × Fin 2)` built from the
exact rational pure-period-2 deviation values `bestDeviationValue0` and `bestDeviationValue1`. -/
def svBellmanBound (i : Player) : QuittingState Player × Fin 2 → ℝ
  | (none, φ) =>
      if φ = 0 then (bestDeviationValue0 rawPayoff phase0 phase1 i : ℝ)
      else (bestDeviationValue1 rawPayoff phase0 phase1 i : ℝ)
  | (some b, _) => (rawPayoffNat (maskNat b) i : ℝ)

lemma svBellmanBound_active_nonneg (i : Player) (φ : Fin 2) :
    0 ≤ svBellmanBound i (none, φ) := by
  dsimp only [svBellmanBound]
  split_ifs
  · exact_mod_cast bestDeviationValue0_nonneg i
  · exact_mod_cast bestDeviationValue1_nonneg i

lemma weight_zero_eq_survival (q : Player → ℚ) : weight q 0 = survival q := by
  unfold weight survival
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- `svBellmanBound i` is normalized Bellman-superharmonic for `onePlayerMDP i` at every
discount weight `0 < l ≤ 1`. -/
theorem svBellmanBound_superharmonic (i : Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (x : QuittingState Player × Fin 2) :
    l * StochasticBellman.bellman (onePlayerMDP i)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * svBellmanBound i y) x ≤
      svBellmanBound i x := by
  classical
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman
    (onePlayerMDP i) hl0 hl1 (svBellmanBound i) x]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le ((onePlayerMDP i).available x) _ fun act hact => ?_
  rcases x with ⟨s, φ⟩
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore (onePlayerMDP i) l (svBellmanBound i)
      (s, φ) ⟨s, a⟩ ≤ svBellmanBound i (s, φ)
  unfold StochasticBellman.normalizedScore
  cases s with
  | some b =>
      have ha : a = absorbingAction b i := by cases a; rfl
      rw [ha, onePlayerMDP_absorbing_reward, onePlayerMDP_absorbing_row, FinDist.expect_pure]
      dsimp only [svBellmanBound]
      ring_nf
      exact le_rfl
  | none =>
      rw [onePlayerMDP, Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
      unfold Game.mdpReward Game.mdpTransition
      rw [FinDist.expect_bind, ← FinDist.expect_mul_const, ← FinDist.expect_mul_const,
        ← FinDist.expect_add]
      let qφ : Player → ℚ := if φ = 0 then phase0 else phase1
      let nextV : ℝ := svBellmanBound i (none, Game.periodTwoStep φ)
      have hpoint : ∀ b : JointAction (@quittingAction Player) none,
          l * (solanVieille2002.stageGame none).payoff i b +
            (1 - l) * ((solanVieille2002.transition none b).map
              (fun s' => (s', Game.periodTwoStep φ))).expect (svBellmanBound i) ≤
            (if maskEquiv (fun j => b j) = 0 then nextV
              else (rawPayoff (maskEquiv (fun j => b j)) i : ℝ)) := by
        intro b
        let bVec : Player → Bool := fun j => b j
        rw [FinDist.expect_map]
        by_cases hzero : maskEquiv bVec = 0
        · have hall : ∀ j : Player, b j = false := (maskEquiv_eq_zero_iff bVec).mp hzero
          have hno : ¬ ∃ j : Player, b j = true := by
            rintro ⟨j, hj⟩
            rw [hall j] at hj
            exact Bool.false_ne_true hj
          have hpay : (solanVieille2002.stageGame none).payoff i b = 0 := by
            change (quittingPayoff solanVieilleQuittingGame none i b : ℝ) = 0
            simp [quittingPayoff, hno, solanVieilleQuittingGame]
          have htr : solanVieille2002.transition none b = FinDist.pure none :=
            quittingTransition_active_allContinue b hall
          simp only [bVec] at hzero
          simp only [hzero, ↓reduceIte, hpay, htr, FinDist.expect_pure]
          have hnn : 0 ≤ nextV := svBellmanBound_active_nonneg i (Game.periodTwoStep φ)
          nlinarith
        · have hquit : ∃ j : Player, b j = true := by
            by_contra hno
            apply hzero
            rw [maskEquiv_eq_zero_iff]
            intro j
            cases hbj : b j
            · exact hbj
            · exact absurd ⟨j, hbj⟩ hno
          have hpay : (solanVieille2002.stageGame none).payoff i b =
              (rawPayoff (maskEquiv bVec) i : ℝ) := by
            change (quittingPayoff solanVieilleQuittingGame none i b : ℝ) =
              (rawPayoffNat (maskNat bVec) i : ℝ)
            simp [quittingPayoff, hquit, solanVieilleQuittingGame, bVec]
          have htr : solanVieille2002.transition none b = FinDist.pure (some bVec) := by
            ext s'
            change (quittingTransition none b).pmf s' = (FinDist.pure (some bVec)).pmf s'
            unfold quittingTransition
            simp only [hquit, ↓reduceDIte, FinDist.pure]
            rfl
          simp only [bVec] at hzero hpay htr
          simp only [hzero, ↓reduceIte, hpay, htr, FinDist.expect_pure]
          change l * (rawPayoff (maskEquiv (fun j => b j)) i : ℝ) +
              (1 - l) * (rawPayoffNat (maskNat (fun j => b j)) i : ℝ) ≤
            (rawPayoff (maskEquiv (fun j => b j)) i : ℝ)
          have hraw : (rawPayoffNat (maskNat (fun j => b j)) i : ℝ) =
              (rawPayoff (maskEquiv (fun j => b j)) i : ℝ) := rfl
          rw [hraw]
          linarith
      have hmono := FinDist.expect_mono
        (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ a) hpoint
      have hsumEq :
          (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ a).expect
              (fun b => if maskEquiv (fun j => b j) = 0 then nextV
                else (rawPayoff (maskEquiv (fun j => b j)) i : ℝ)) =
            (stageReward rawPayoff (setPlayer qφ i a) i : ℝ) +
              (survival (setPlayer qφ i a) : ℝ) * nextV := by
        unfold FinDist.expect
        have hpmf : ∀ b : JointAction (@quittingAction Player) none,
            (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ a).pmf b *
              (if maskEquiv (fun j => b j) = 0 then nextV
                else (rawPayoff (maskEquiv (fun j => b j)) i : ℝ)) =
            (weight (setPlayer qφ i a) (maskEquiv (fun j => b j)) : ℝ) *
              (if maskEquiv (fun j => b j) = 0 then nextV
                else (rawPayoff (maskEquiv (fun j => b j)) i : ℝ)) := by
          intro b
          rw [mdpJointLaw_active_pmf_eq_weight i φ a b]
        simp_rw [hpmf]
        have hreindex := Equiv.sum_comp maskEquiv
          (fun m : Fin 16 =>
            (weight (setPlayer qφ i a) m : ℝ) *
              (if m = 0 then nextV else (rawPayoff m i : ℝ)))
        change (∑ b : Player → Bool,
            (weight (setPlayer qφ i a) (maskEquiv b) : ℝ) *
              (if maskEquiv b = 0 then nextV else (rawPayoff (maskEquiv b) i : ℝ))) = _
        rw [hreindex]
        have hsplit : ∀ m : Fin 16,
            (weight (setPlayer qφ i a) m : ℝ) *
              (if m = 0 then nextV else (rawPayoff m i : ℝ)) =
            (if m = 0 then (0 : ℝ) else
              (weight (setPlayer qφ i a) m : ℝ) * (rawPayoff m i : ℝ)) +
            (if m = 0 then (weight (setPlayer qφ i a) m : ℝ) * nextV else 0) := by
          intro m
          split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · unfold stageReward
          push_cast
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> simp
        · simp [weight_zero_eq_survival]
      have hrat :
          (stageReward rawPayoff (setPlayer qφ i a) i : ℝ) +
            (survival (setPlayer qφ i a) : ℝ) * nextV ≤ svBellmanBound i (none, φ) := by
        let aBool : Bool := a
        change (stageReward rawPayoff (setPlayer qφ i aBool) i : ℝ) +
            (survival (setPlayer qφ i aBool) : ℝ) * nextV ≤ svBellmanBound i (none, φ)
        by_cases hφ0 : φ = 0
        · subst hφ0
          have hstep : Game.periodTwoStep (0 : Fin 2) = 1 := rfl
          have hq : qφ = phase0 := rfl
          have hnext : nextV = (bestDeviationValue1 rawPayoff phase0 phase1 i : ℝ) := by
            simp [nextV, hstep, svBellmanBound]
          have hcur : svBellmanBound i (none, 0) =
              (bestDeviationValue0 rawPayoff phase0 phase1 i : ℝ) := by
            simp [svBellmanBound]
          rw [hq, hnext, hcur]
          exact_mod_cast rational_bellman_step0 i aBool
        · have hφ1 : φ = 1 := by omega
          subst hφ1
          have hstep : Game.periodTwoStep (1 : Fin 2) = 0 := rfl
          have hq : qφ = phase1 := rfl
          have hnext : nextV = (bestDeviationValue0 rawPayoff phase0 phase1 i : ℝ) := by
            simp [nextV, hstep, svBellmanBound]
          have hcur : svBellmanBound i (none, 1) =
              (bestDeviationValue1 rawPayoff phase0 phase1 i : ℝ) := by
            simp [svBellmanBound]
          rw [hq, hnext, hcur]
          exact_mod_cast rational_bellman_step1 i aBool
      exact le_trans hmono (by rw [hsumEq]; exact hrat)

/-- Full unilateral deviation coverage (`Function.update` form): for every player `i`, every
arbitrary history-dependent behavioral strategy `ρ : Strategy (@quittingAction Player) i`, and
every discount factor `0 < l ≤ 1`, the normalized discounted payoff under
`Function.update periodTwoProfile i ρ` is bounded above by the exact pure-period-2 deviation
value `bestDeviationValue0 rawPayoff phase0 phase1 i`. -/
theorem solanVieille_update_discounted_le_bestPurePeriodTwo
    (i : Player) (ρ : Strategy (@quittingAction Player) i)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    discounted (solanVieille2002.stream none (Function.update periodTwoProfile i ρ) i) l ≤
      (bestDeviationValue0 rawPayoff phase0 phase1 i : ℝ) := by
  have h := periodTwo_discounted_le_of_bellman_superharmonic i ρ hl0 hl1
    (svBellmanBound_superharmonic i hl0 hl1) none
  simpa [svBellmanBound] using h

/-- Full unilateral deviation coverage (`deviation_iff` form): every profile `τ` agreeing with
`periodTwoProfile` for all `j ≠ i` has normalized discounted payoff at most
`bestDeviationValue0 rawPayoff phase0 phase1 i` for every `0 < l ≤ 1`. -/
theorem solanVieille_any_deviation_discounted_le_bestPurePeriodTwo
    (i : Player) (τ : Profile (@quittingAction Player))
    (hdev : ∀ j, j ≠ i → τ j = periodTwoProfile j)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    discounted (solanVieille2002.stream none τ i) l ≤
      (bestDeviationValue0 rawPayoff phase0 phase1 i : ℝ) := by
  obtain ⟨ρ, rfl⟩ := (deviation_iff periodTwoProfile τ i).mp hdev
  exact solanVieille_update_discounted_le_bestPurePeriodTwo i ρ hl0 hl1

/-- Explicit `128 / 6475` raw unilateral discounted deviation bound for every unilateral deviation
`τ` (matching `deviation_iff`) and every `0 < l ≤ 1`. -/
theorem solanVieille_any_deviation_discounted_le_value0_add_regret
    (i : Player) (τ : Profile (@quittingAction Player))
    (hdev : ∀ j, j ≠ i → τ j = periodTwoProfile j)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    discounted (solanVieille2002.stream none τ i) l ≤
      (value0 rawPayoff phase0 phase1 i : ℝ) + (128 / 6475 : ℝ) := by
  have h1 := solanVieille_any_deviation_discounted_le_bestPurePeriodTwo i τ hdev hl0 hl1
  have h2 : (bestDeviationValue0 rawPayoff phase0 phase1 i : ℝ) ≤
      (value0 rawPayoff phase0 phase1 i : ℝ) + (128 / 6475 : ℝ) := by
    have hcast : ((bestDeviationValue0 rawPayoff phase0 phase1 i : ℚ) : ℝ) ≤
        ((value0 rawPayoff phase0 phase1 i + 128 / 6475 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (bestDeviationValue0_le_value0_add_maxRegret i)
    push_cast at hcast
    exact hcast
  exact le_trans h1 h2

/-- Explicit `32 / 6475` `1/4`-rescaled (`[-1, 1]`) unilateral discounted deviation bound for
every unilateral deviation `τ` (matching `deviation_iff`) and every `0 < l ≤ 1`. -/
theorem solanVieilleScaled_any_deviation_discounted_le_value0_add_regret
    (i : Player) (τ : Profile (@quittingAction Player))
    (hdev : ∀ j, j ≠ i → τ j = periodTwoProfile j)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    discounted (solanVieille2002Scaled.stream none τ i) l ≤
      (value0 rescaledPayoff phase0 phase1 i : ℝ) + (32 / 6475 : ℝ) := by
  have hstream : solanVieille2002Scaled.stream none τ i =
      fun t => (1 / 4 : ℝ) * solanVieille2002.stream none τ i t :=
    funext fun t => solanVieille2002Scaled_stream_scale none τ i t
  rw [hstream, discounted_const_mul]
  have hraw := solanVieille_any_deviation_discounted_le_value0_add_regret i τ hdev hl0 hl1
  have hscale : (value0 rescaledPayoff phase0 phase1 i : ℝ) =
      (1 / 4 : ℝ) * (value0 rawPayoff phase0 phase1 i : ℝ) := by
    have hq : rescaledPayoff = fun m j => (1 / 4 : ℚ) * rawPayoff m j := by
      funext m j
      simp only [rescaledPayoff]
      ring
    rw [hq, value0_scale]
    push_cast
    rfl
  rw [hscale]
  linarith

end SolanVieille2002

/-! ## 5. Compact test and signature-pin block (mirroring PR #1101 `Strategies` / `Machine`) -/

namespace UG2Pins

section SignaturePins

variable {I : Type u} {S : Type v} {A : S → I → Type w}

/-- `JointAction` signature pin (allows infinite `I` and `A`). -/
example (s : S) : JointAction A s = ∀ i, A s i := rfl

/-- `Game` constructor pin: requires only `[Fintype S]`, allowing infinite `I` and `A`. -/
example [Fintype S] :
    (∀ s, JointAction A s → FinDist S) → (∀ s, StrategicGame I (A s) ℝ) → Game A :=
  @Game.mk I S _ A

/-- `History` signature pin (unrestricted list of completed stages, newest first). -/
example : History A = List (Σ s, JointAction A s) := rfl

variable [∀ s i, Fintype (A s i)]

/-- `Strategy` signature pin (total over every history and current state). -/
example (i : I) : Strategy A i = (History A → (s : S) → FinDist (A s i)) := rfl

/-- `Profile` signature pin. -/
example : Profile A = ∀ i, Strategy A i := rfl

variable [DecidableEq I]

/-- `jointLaw` signature pin. -/
example [Fintype I] (σ : Profile A) (h : History A) (s : S) :
    jointLaw σ h s = FinDist.productD (fun i => σ i h s) := rfl

/-- `deviation_iff` signature pin. -/
example (σ τ : Profile A) (i : I) :
    (∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ : Strategy A i, τ = Function.update σ i ρ :=
  deviation_iff σ τ i

/-- `jointLaw_pure` signature pin. -/
example [Fintype I] [∀ s i, DecidableEq (A s i)]
    (f : ∀ i, History A → (s : S) → A s i) (h : History A) (s : S) :
    jointLaw (fun i h s => FinDist.pure (f i h s)) h s = FinDist.pure (fun i => f i h s) :=
  jointLaw_pure f h s

end SignaturePins

section MachineMirror

/-- Mirror of PR #1101 `Machine.Actions`: two actions while stopped (`false`), one while running
(`true`). -/
abbrev MachineActions (running : Bool) (_ : Unit) := Fin (bif running then 1 else 2)

/-- Mirror of PR #1101 `Machine.machine`: action `1` starts a stopped machine; a running machine
keeps running and pays `1`. -/
def machine : Game MachineActions where
  transition s a := FinDist.pure (s || decide ((a ()).val = 1))
  stageGame s := ⟨fun _ _ => if s then 1 else 0⟩

/-- Stopped state with action `1` transitions to running (`true`). -/
example : machine.transition false (fun _ => (1 : Fin 2)) = FinDist.pure true := rfl

/-- Stopped state with action `0` stays stopped (`false`). -/
example : machine.transition false (fun _ => (0 : Fin 2)) = FinDist.pure false := rfl

/-- Stopped state pays `0`. -/
example (a : JointAction MachineActions false) :
    (machine.stageGame false).payoff () a = 0 := rfl

/-- Running state keeps running (`true`), mirroring PR #1101's running-state pin. -/
example (a : JointAction MachineActions true) :
    machine.transition true a = FinDist.pure true := rfl

/-- Running state pays `1`, mirroring PR #1101's running-state pin. -/
example (a : JointAction MachineActions true) :
    (machine.stageGame true).payoff () a = 1 := rfl

/-- Action of `startAt k` (mirror of PR #1101 `Strategies.startAct`). -/
def startAct (k : ℕ) (h : History MachineActions) : (s : Bool) → MachineActions s ()
  | false => if k ≤ h.length then (1 : Fin 2) else (0 : Fin 2)
  | true => (0 : Fin 1)

/-- Start the machine after `k` completed stages (mirror of PR #1101 `Strategies.startAt`). -/
def startAt (k : ℕ) : Profile MachineActions := fun _ h s => FinDist.pure (startAct k h s)

/-- `jointLaw` of `startAt k` is the point mass at `startAct k h s`. -/
theorem jointLaw_startAt (k : ℕ) (h : History MachineActions) (s : Bool) :
    jointLaw (startAt k) h s = FinDist.pure (fun _ => startAct k h s) :=
  jointLaw_pure (fun _ => startAct k) h s

/-- After one completed stage of waiting, `startAt 1` starts the stopped machine. -/
example : jointLaw (startAt 1) [⟨false, fun _ => (0 : Fin 2)⟩] false =
    FinDist.pure (fun _ => (1 : Fin 2)) := jointLaw_startAt _ _ _

/-- In the running state (`true`), `startAt 1` has only the unique running action `0 : Fin 1`,
even after a probability-zero or arbitrary history. -/
example (h : History MachineActions) :
    jointLaw (startAt 1) h true = FinDist.pure (fun _ => (0 : Fin 1)) :=
  jointLaw_startAt _ _ _

end MachineMirror

section PeriodTwoAndAbsorbingPins

/-- Cons-order invariance pin: swapping the two most recent stages in a history preserves
`h.length % 2` and yields the exact same `SolanVieille2002.periodTwoProfile` action distribution
and `jointLaw`. -/
theorem cons_order_swap_invariant_pin
    (st₁ st₂ : Σ s, JointAction (@quittingAction SolanVieille2002.Player) s)
    (h : History (@quittingAction SolanVieille2002.Player))
    (s : QuittingState SolanVieille2002.Player) :
    (st₁ :: st₂ :: h).length % 2 = (st₂ :: st₁ :: h).length % 2 ∧
      jointLaw SolanVieille2002.periodTwoProfile (st₁ :: st₂ :: h) s =
        jointLaw SolanVieille2002.periodTwoProfile (st₂ :: st₁ :: h) s := by
  refine ⟨rfl, ?_⟩
  exact SolanVieille2002.periodTwoProfile_jointLaw_phase_invariant rfl s

/-- Cons-order reversal pin: reversing any history preserves `h.length % 2` and `jointLaw`. -/
theorem cons_order_reverse_invariant_pin
    (h : History (@quittingAction SolanVieille2002.Player))
    (s : QuittingState SolanVieille2002.Player) :
    h.reverse.length % 2 = h.length % 2 ∧
      jointLaw SolanVieille2002.periodTwoProfile h.reverse s =
        jointLaw SolanVieille2002.periodTwoProfile h s := by
  have hlen : h.reverse.length % 2 = h.length % 2 := by simp
  exact ⟨hlen, SolanVieille2002.periodTwoProfile_jointLaw_phase_invariant hlen s⟩

/-- Active vs absorbing state separation pin on `solanVieille2002`:
active all-continue remains at `none` with zero immediate reward, while any absorbing state
`some b` self-loops deterministically with constant payoff `rawPayoffNat (maskNat b) i`. -/
theorem active_absorbing_separation_pin
    (i : SolanVieille2002.Player) (b : SolanVieille2002.Player → Bool)
    (aAbs : JointAction (@quittingAction SolanVieille2002.Player) (some b)) :
    SolanVieille2002.solanVieille2002.transition none (fun _ => false) = FinDist.pure none ∧
      (SolanVieille2002.solanVieille2002.stageGame none).payoff i (fun _ => false) = 0 ∧
      SolanVieille2002.solanVieille2002.transition (some b) aAbs = FinDist.pure (some b) ∧
      (SolanVieille2002.solanVieille2002.stageGame (some b)).payoff i aAbs =
        (SolanVieille2002.rawPayoffNat (SolanVieille2002.maskNat b) i : ℝ) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact quittingTransition_active_allContinue (fun _ => false) (fun _ => rfl)
  · change (quittingPayoff SolanVieille2002.solanVieilleQuittingGame none i
      (fun _ => false) : ℝ) = 0
    simp [quittingPayoff, SolanVieille2002.solanVieilleQuittingGame]

end PeriodTwoAndAbsorbingPins

end UG2Pins

end Uniform.MathEconLib991
