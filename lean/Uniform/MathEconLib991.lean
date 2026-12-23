/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# MathEconLib #991 Phase 1 adapter (UG1--UG4)

This module is a self-contained, additive adapter for the finite stochastic-game
interface proposed in MathEconLib design issue #991 (UG1--UG4). It mirrors the
compiled signatures checked by Yannik Ole Schiffner against the MathEconLib Phase 1
definitions, while keeping UNIFORM's existing certificate exporter untouched.

The adapter supplies minimal `FinDist`, `StrategicGame`, and `EquilibriumProblem`
shims with the MathEconLib names, plus:
* UG1: finite state-dependent actions, transition rows, and statewise stage games,
  with no manual payoff bound field (`Game.payoffBound` is derived from
  `∑ |r_i(s, a)|`).
* UG2: unrestricted finite histories (newest stage first), behavioral strategies,
  independent joint-action laws, and the unilateral-deviation update lemma.
* UG3: the finite-expectation reward recursion, empty-history stream, Cesàro
  average, and normalized discounted sum with first-stage weight `l`.
* UG4: the evaluated strategic game, the witness predicate `Delivers`, the
  uniform-equilibrium payoff predicate, and its explicit inequality form.

Discounting bridge conventions follow Bo Cowgill's #991 agreement: the continuation
discount factor is `β = 1 - l`, and the rate convention `γ = l / (1 - l)` inverts
to `l = γ / (1 + γ)`.

## References

* E. Solan and N. Vieille (2001), *Quitting Games*, Mathematics of Operations
  Research 26(2), 265--285.
* E. Solan and N. Vieille (2003), *Quitting Games -- An Example*, International
  Journal of Game Theory 31, 365--381.
* E. Solan and N. Vieille (2002), *Correlated Equilibrium in Stochastic Games*,
  Games and Economic Behavior 38(2), 362--399.
* L. S. Shapley (1953), *Stochastic Games*, Proceedings of the National Academy of
  Sciences 39(10), 1095--1100.
* J.-F. Mertens and A. Neyman (1981), *Stochastic games*, International Journal of
  Game Theory 10, 53--66.
* E. Solan (1999), *Three-Player Absorbing Games*, Mathematics of Operations
  Research 24(3), 669--698.
* A. Neyman (2002), *Stochastic Games: Existence of the MinMax*, Discussion Paper
  Series dp295, Center for the Study of Rationality, Hebrew University of
  Jerusalem; published (2003) in *Stochastic Games and Applications*, NATO Science
  Series C 570, Springer, pp. 173--193.
* N. Alon, B. Gunby, X. He, E. Shmaya, and E. Solan (2024), *Identifying the
  Deviator*, The Annals of Applied Probability 34(5), 4694--4708.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

universe u v w

/-! ## Minimal MathEconLib-compatible primitives -/

/-- A probability distribution over a finite type. -/
structure FinDist (α : Type u) [Fintype α] where
  /-- Probability mass assigned to each outcome. -/
  pmf : α → ℝ
  /-- Every probability mass is nonnegative. -/
  nonneg : ∀ a, 0 ≤ pmf a
  /-- The total probability mass is one. -/
  sum_one : ∑ a, pmf a = 1

namespace FinDist

variable {α : Type u} [Fintype α]

/-- Point mass at a single outcome. -/
def pure [DecidableEq α] (a : α) : FinDist α where
  pmf b := if a = b then 1 else 0
  nonneg b := by split_ifs <;> norm_num
  sum_one := by simp

/-- Expectation of a real-valued function under a finite distribution. -/
def expect (d : FinDist α) (f : α → ℝ) : ℝ := ∑ a, d.pmf a * f a

/-- Expectation under a point mass. -/
@[simp] lemma expect_pure [DecidableEq α] (a : α) (f : α → ℝ) :
    (pure a).expect f = f a := by
  unfold expect pure
  simp

/-- Expectation of a constant is that constant. -/
lemma expect_const (d : FinDist α) (c : ℝ) : d.expect (fun _ => c) = c := by
  unfold expect
  calc ∑ a, d.pmf a * c = (∑ a, d.pmf a) * c := by rw [Finset.sum_mul]
    _ = c := by rw [d.sum_one, one_mul]

/-- Expectation is additive. -/
lemma expect_add (d : FinDist α) (f g : α → ℝ) :
    d.expect (fun a => f a + g a) = d.expect f + d.expect g := by
  unfold expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- Expectation of a bounded function is bounded by the same constant. -/
lemma abs_expect_le (d : FinDist α) {f : α → ℝ} {B : ℝ} (h : ∀ a, |f a| ≤ B) :
    |d.expect f| ≤ B := by
  have hAbs :
      |d.expect f| ≤ ∑ a, d.pmf a * |f a| := by
    unfold expect
    calc |∑ a, d.pmf a * f a|
        ≤ ∑ a, |d.pmf a * f a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, d.pmf a * |f a| := by
        apply Finset.sum_congr rfl
        intro a _
        rw [abs_mul, abs_of_nonneg (d.nonneg a)]
  have hBound : (∑ a, d.pmf a * |f a|) ≤ ∑ a, d.pmf a * B := by
    exact Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (h a) (d.nonneg a)
  have hConst : (∑ a, d.pmf a * B) = B := by
    rw [← Finset.sum_mul, d.sum_one, one_mul]
  exact le_trans hAbs (le_trans hBound (le_of_eq hConst))

/-- Expectation is monotone in the integrand. -/
lemma expect_mono (d : FinDist α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    d.expect f ≤ d.expect g := by
  unfold expect
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (h a) (d.nonneg a)

/-- Independent product of finite distributions over a dependent profile type. -/
def productD {ι : Type u} [Fintype ι] [DecidableEq ι] {β : ι → Type v}
    [∀ i, Fintype (β i)] (d : ∀ i, FinDist (β i)) : FinDist (∀ i, β i) where
  pmf x := ∏ i, (d i).pmf (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (d i).nonneg (x i)
  sum_one := by
    classical
    have h : ∑ x : (∀ i, β i), ∏ i, (d i).pmf (x i)
        = ∏ i, ∑ b : β i, (d i).pmf b := by
      rw [← Fintype.piFinset_univ]
      exact (Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun i b => (d i).pmf b)).symm
    rw [h]
    exact Finset.prod_eq_one fun i _ => (d i).sum_one

end FinDist

/-- A strategic game assigns a payoff to every player at every action profile. -/
structure StrategicGame (I : Type u) (A : I → Type v) (V : Type w) where
  /-- Each player's payoff at each action profile. -/
  payoff : I → (∀ i, A i) → V

/-- An equilibrium problem with admissible deviations, rewards, and validity. -/
structure EquilibriumProblem (I : Type u) (S : Type v) (V : Type w) where
  /-- Admissible deviation relation for each player. -/
  deviation : I → S → S → Prop
  /-- Reward of each player at each candidate. -/
  value : I → S → V
  /-- Candidate validity predicate. -/
  valid : S → Prop

namespace EquilibriumProblem

variable {I : Type u} {S : Type v} {V : Type w}

/-- A deviator's admissible deviations satisfy an explicit comparison `R`. -/
def IsOptimalWith (P : EquilibriumProblem I S V) (R : I → V → V → Prop) (i : I) (s : S) : Prop :=
  ∀ t, P.deviation i s t → R i (P.value i t) (P.value i s)

/-- Every player is deviation-optimal under an explicit comparison. -/
def IsDeviationOptimalWith (P : EquilibriumProblem I S V) (R : I → V → V → Prop) (s : S) : Prop :=
  ∀ i, P.IsOptimalWith R i s

/-- A valid candidate whose deviations all satisfy `R`. -/
structure IsEquilibriumWith (P : EquilibriumProblem I S V) (R : I → V → V → Prop)
    (s : S) : Prop where
  valid : P.valid s
  deviation_le : P.IsDeviationOptimalWith R s

end EquilibriumProblem

namespace StrategicGame

variable {I : Type u} {A : I → Type v} {V : Type w}

/-- The equilibrium problem of unilateral action updates in a strategic game. -/
def nashProblem [DecidableEq I] (G : StrategicGame I A V) :
    EquilibriumProblem I ((i : I) → A i) V where
  deviation i a a' := ∃ s, a' = Function.update a i s
  value i a := G.payoff i a
  valid _ := True

end StrategicGame

/-! ## UG1--UG4 -/

section Stochastic

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable (A : S → I → Type w) [∀ s i, Fintype (A s i)]

/-- A joint action at state `s` is one action for every player. -/
abbrev JointAction (s : S) := ∀ i, A s i

/-- A finite stochastic game with public states, state-dependent actions, and arbitrary real
stage rewards. No payoff bound is stored; `Game.payoffBound` derives one from finiteness. -/
structure Game where
  /-- Transition law from state and joint action to the next state. -/
  transition : ∀ s, JointAction A s → FinDist S
  /-- Statewise stage game of one-stage payoffs. -/
  stageGame : ∀ s, StrategicGame I (A s) ℝ

/-- A finite public history of completed stages, with the newest stage prepended. -/
abbrev History := List (Σ s, JointAction A s)

/-- A behavioral strategy maps every history and current state to a finite distribution. -/
abbrev Strategy (i : I) := History A → (s : S) → FinDist (A s i)

/-- A behavioral strategy profile. -/
abbrev Profile := ∀ i, Strategy A i

variable {A}

/-- Independent joint-action law induced by a behavioral profile at history `h` and state `s`. -/
def jointLaw (σ : Profile A) (h : History A) (s : S) : FinDist (JointAction A s) :=
  FinDist.productD fun i => σ i h s

omit [Fintype I] [Fintype S] in
/-- Agreement with `σ` on all players other than `i` is exactly a single-player update. -/
theorem deviation_iff (σ τ : Profile A) (i : I) :
    (∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ : Strategy A i, τ = Function.update σ i ρ := by
  constructor
  · intro h
    refine ⟨τ i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact h j hj
  · rintro ⟨ρ, rfl⟩ j hj
    rw [Function.update_of_ne hj]

/-- Cesàro average of the first `n` entries of a real payoff stream. -/
def average (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ t ∈ range n, x t) / n

/-- Normalized discounted payoff with first-stage weight `l`. -/
def discounted (x : ℕ → ℝ) (l : ℝ) : ℝ := ∑' t : ℕ, l * (1 - l) ^ t * x t

/-- Continuation discount factor `β = 1 - l` in the first-stage-weight convention. -/
def betaOfLambda (l : ℝ) : ℝ := 1 - l

/-- Rate `γ = l / (1 - l)` associated with first-stage weight `l`. -/
def rateOfLambda (l : ℝ) : ℝ := l / (1 - l)

/-- First-stage weight `l = γ / (1 + γ)` associated with rate `γ`. -/
def lambdaOfRate (γ : ℝ) : ℝ := γ / (1 + γ)

/-- Discounting bridge: the continuation factor is `β = 1 - l`. -/
theorem beta_eq_one_sub_lambda (l : ℝ) : betaOfLambda l = 1 - l := rfl

/-- Discounting bridge: the first-stage weight is `l = γ / (1 + γ)`. -/
theorem lambda_eq_gamma_div_one_add_gamma (γ : ℝ) : lambdaOfRate γ = γ / (1 + γ) := rfl

/-- Converting a first-stage weight to rate `γ` and back recovers `l`. -/
theorem lambda_of_rate_of_lambda {l : ℝ} (h : l ≠ 1) :
    lambdaOfRate (rateOfLambda l) = l := by
  unfold lambdaOfRate rateOfLambda
  have h1 : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp [h1]
  ring

/-- If `β = 1 - l` and `l ≠ 1`, then `l = γ / (1 + γ)` with `γ = (1 - β) / β`. -/
theorem lambda_eq_gamma_div_one_add_gamma_of_beta (β : ℝ) (hβ : β ≠ 0) :
    lambdaOfRate ((1 - β) / β) = 1 - β := by
  unfold lambdaOfRate
  field_simp [hβ]
  ring

namespace Game

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]

variable (G : Game A)

/-- Finite payoff bound derived from the stage payoff table: `∑ |r_i(s, a)|`. -/
def payoffBound : ℝ :=
  ∑ i : I, ∑ s : S, ∑ a : JointAction A s, |(G.stageGame s).payoff i a|

/-- The derived payoff bound is nonnegative. -/
theorem payoffBound_nonneg : 0 ≤ G.payoffBound := by
  unfold payoffBound
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun a _ => abs_nonneg _

/-- Every stage payoff is bounded in absolute value by the derived payoff bound. -/
theorem abs_payoff_le_payoffBound (i : I) (s : S) (a : JointAction A s) :
    |(G.stageGame s).payoff i a| ≤ G.payoffBound := by
  have hAction :
      |(G.stageGame s).payoff i a|
        ≤ ∑ a' : JointAction A s, |(G.stageGame s).payoff i a'| := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun a' : JointAction A s => |(G.stageGame s).payoff i a'|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ a)
  have hState :
      (∑ a' : JointAction A s, |(G.stageGame s).payoff i a'|)
        ≤ ∑ s' : S, ∑ a' : JointAction A s', |(G.stageGame s').payoff i a'| := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun s' : S => ∑ a' : JointAction A s', |(G.stageGame s').payoff i a'|)
      (fun s' _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ s)
  have hPlayer :
      (∑ s' : S, ∑ a' : JointAction A s', |(G.stageGame s').payoff i a'|)
        ≤ ∑ i' : I, ∑ s' : S, ∑ a' : JointAction A s',
            |(G.stageGame s').payoff i' a'| := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun i' : I => ∑ s' : S, ∑ a' : JointAction A s',
        |(G.stageGame s').payoff i' a'|)
      (fun i' _ => Finset.sum_nonneg fun s' _ =>
        Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
  exact le_trans hAction (le_trans hState hPlayer)

/-- Expected reward at date `t` after history `h` in state `s`. -/
def stage (σ : Profile A) (i : I) : ℕ → History A → S → ℝ
  | 0, h, s => (jointLaw σ h s).expect ((G.stageGame s).payoff i)
  | t + 1, h, s => (jointLaw σ h s).expect fun a =>
      (G.transition s a).expect fun s' => stage σ i t (⟨s, a⟩ :: h) s'

/-- Initial-state payoff stream at empty history. -/
def stream (s : S) (σ : Profile A) (i : I) (t : ℕ) : ℝ := G.stage σ i t [] s

/-- Every expected stage reward is bounded in absolute value by `G.payoffBound`. -/
theorem abs_stage_le_payoffBound (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S) :
    |G.stage σ i t h s| ≤ G.payoffBound := by
  induction t generalizing h s with
  | zero =>
    unfold stage
    exact (jointLaw σ h s).abs_expect_le fun a =>
      G.abs_payoff_le_payoffBound i s a
  | succ n ih =>
    unfold stage
    exact (jointLaw σ h s).abs_expect_le fun a =>
      (G.transition s a).abs_expect_le fun s' => ih (⟨s, a⟩ :: h) s'

/-- Every payoff-stream entry is bounded in absolute value by `G.payoffBound`. -/
theorem abs_stream_le_payoffBound (s : S) (σ : Profile A) (i : I) (t : ℕ) :
    |G.stream s σ i t| ≤ G.payoffBound := G.abs_stage_le_payoffBound σ i t [] s

/-- Strategic game of complete behavioral strategies induced by evaluation `E` at state `s`. -/
def evaluated (E : (ℕ → ℝ) → ℝ) (s : S) : StrategicGame I (Strategy A) ℝ where
  payoff i σ := E (G.stream s σ i)

/-- From every initial state, `σ` is within `ε` of `v` and no unilateral whole-strategy
deviation can gain more than `ε`. -/
def Delivers (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ) (σ : Profile A) : Prop :=
  ∀ s, (∀ i, |E (G.stream s σ i) - v s i| ≤ ε) ∧
    (G.evaluated E s).nashProblem.IsEquilibriumWith (fun _ x y => x ≤ y + ε) σ

/-- One profile works for all long horizons and all small rates; `v` is fixed before `ε`. -/
def IsUniformEquilibriumPayoff (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ) (l₀ : ℝ), 0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
    (∀ n ≥ N, G.Delivers (fun x => average x n) v ε σ) ∧
    (∀ l : ℝ, 0 < l → l ≤ l₀ → G.Delivers (fun x => discounted x l) v ε σ)

/-- Explicit inequality form of `Delivers`, matching the Theorem 1.1 conditions. -/
theorem delivers_iff (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ) (σ : Profile A) :
    G.Delivers E v ε σ ↔ ∀ s i, |E (G.stream s σ i) - v s i| ≤ ε ∧
      ∀ τ : Strategy A i,
        E (G.stream s (Function.update σ i τ) i) ≤ E (G.stream s σ i) + ε := by
  constructor
  · intro h s i
    refine ⟨(h s).1 i, ?_⟩
    intro τ
    exact (h s).2.deviation_le i (Function.update σ i τ) ⟨τ, rfl⟩
  · intro h s
    refine ⟨fun i => (h s i).1, ?_⟩
    refine ⟨trivial, ?_⟩
    intro i τ hdev
    obtain ⟨ρ, rfl⟩ := hdev
    exact (h s i).2 ρ

/-- Period-2 behavioral strategy selecting phase `0` on even histories and phase `1` on odd
histories using `h.length % 2 = 0` directly, without dependent type casts. -/
def periodTwoStrategy (σ₀ σ₁ : Profile A) (i : I) : Strategy A i :=
  fun h s => if h.length % 2 = 0 then σ₀ i h s else σ₁ i h s

/-- Period-2 behavioral profile built from two candidate profiles. -/
def periodTwoProfile (σ₀ σ₁ : Profile A) : Profile A :=
  fun i => periodTwoStrategy σ₀ σ₁ i

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- Prepending a completed stage flips the length parity by one. -/
theorem periodTwoProfile_cons_length (σ₀ σ₁ : Profile A) (i : I) (h : History A)
    (stage : Σ s, JointAction A s) (s : S) :
    (periodTwoProfile σ₀ σ₁ i (stage :: h) s) =
      if (h.length + 1) % 2 = 0 then
        σ₀ i (stage :: h) s
      else
        σ₁ i (stage :: h) s := by
  simp [periodTwoProfile, periodTwoStrategy]

end Game

/-- Thin rational-to-real constructor for a game, with no mandatory `[-1, 1]` rescaling. -/
@[nolint unusedArguments]
def Game.ofRat {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type w} [∀ s i, Fintype (A s i)]
    (transition : ∀ s, JointAction A s → FinDist S)
    (payoff : ∀ s, I → JointAction A s → ℚ) : Game A where
  transition := transition
  stageGame s :=
    { payoff i a := ((payoff s i a : ℚ) : ℝ) }

/-! ## Quitting games as stochastic games -/

/-- A finite quitting game in exact rational payoffs. -/
structure QuittingGame (I : Type u) [Fintype I] [DecidableEq I] where
  /-- Payoff if every player continues forever. -/
  continuation : I → ℚ
  /-- Absorbing payoff when the joint action (true = quit) occurs. -/
  payoff : (I → Bool) → I → ℚ

/-- State space of a quitting game: `none` is the non-absorbed stage, `some a` is an
absorbing outcome indexed by the quitting action profile. -/
abbrev QuittingState (I : Type u) := Option (I → Bool)

/-- State-dependent actions: binary continue/quit while active, a single stay action in an
absorbing state. -/
def quittingAction {I : Type u} (s : QuittingState I) (_i : I) : Type :=
  match s with
  | none => Bool
  | some _ => Unit

instance {I : Type u} (s : QuittingState I) (i : I) : Fintype (quittingAction s i) := by
  cases s with
  | none => exact (inferInstance : Fintype Bool)
  | some _ => exact (inferInstance : Fintype Unit)

/-- Transition of the quitting-game stochastic encoding: a quitting action absorbs into the
corresponding constant self-loop; all-continue stays active. -/
def quittingTransition {I : Type u} [Fintype I] [DecidableEq I]
    (s : QuittingState I) (a : ∀ i, quittingAction s i) : FinDist (QuittingState I) := by
  classical
  exact match s with
  | none =>
      if hQuit : ∃ i : I, a i = true then
        FinDist.pure (some (fun i : I => a i))
      else
        FinDist.pure none
  | some b =>
      FinDist.pure (some b)

/-- Rational stage payoff of the quitting-game stochastic encoding. -/
def quittingPayoff {I : Type u} [Fintype I] [DecidableEq I] (Q : QuittingGame I)
    (s : QuittingState I) (i : I) (a : ∀ j, quittingAction s j) : ℚ := by
  classical
  exact match s with
  | none =>
      if hQuit : ∃ j : I, a j = true then
        Q.payoff (fun j : I => a j) i
      else
        Q.continuation i
  | some b =>
      Q.payoff b i

/-- Absorbing transitions are constant self-loops. -/
theorem quittingTransition_absorbing {I : Type u} [Fintype I] [DecidableEq I]
    (b : I → Bool) (a : ∀ i, quittingAction (some b) i) :
    quittingTransition (some b) a = FinDist.pure (some b) := rfl

/-- Absorbing stage payoffs are constant across the self-loop action. -/
theorem quittingPayoff_absorbing {I : Type u} [Fintype I] [DecidableEq I]
    (Q : QuittingGame I) (b : I → Bool) (i : I) (a : ∀ j, quittingAction (some b) j) :
    quittingPayoff Q (some b) i a = Q.payoff b i := rfl

/-- Embed a quitting game into the generic finite stochastic-game interface, encoding absorbing
payoffs as constant self-loops. -/
def QuittingGame.toStochasticGame {I : Type u} [Fintype I] [DecidableEq I]
    (Q : QuittingGame I) : Game (@quittingAction I) :=
  Game.ofRat (transition := quittingTransition) (payoff := quittingPayoff Q)

end Stochastic

end Uniform.MathEconLib991
