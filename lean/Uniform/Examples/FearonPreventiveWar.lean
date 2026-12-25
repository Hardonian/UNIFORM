/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991UG2Bridge
public import Mathlib.Data.Fin.VecNotation

/-!
# Fearon (1995) Two-State Shifting-Power Preventive War Example

This module formalizes the canonical two-state shifting-power commitment problem of
James D. Fearon (1995), *Rationalist Explanations for War*, International Organization 49(3),
pp. 379--414 (and the dynamic stochastic-bargaining formulation of Robert Powell, 2006,
*War as a Commitment Problem*, IO 60(1)) directly inside UNIFORM's `Uniform.MathEconLib991.Game`
engine.

## Model and Main Results

Two states (`decliner`, `riser`) divide a unit pie of size `1` per stage across two active
power-balance states (`peace0` with decliner war-win probability `p0`, and `peace1` with shifted
probability `p1 < p0`) plus two absorbing war states (`war0`, `war1`):

* Under any peaceful agreement at `peace0`, power shifts deterministically to `peace1` next stage.
* Either state can unilaterally initiate war, absorbing permanently into `war0` (from `peace0`) or
  `war1` (from `peace1`) with expected flow payoffs `(p - c0, (1 - p) - c1)`.
* Because `c0, c1 > 0`, peaceful divisions strictly Pareto-dominate war at every discount weight
  `l ∈ (0, 1)`.
* Yet in every subgame-perfect discounted equilibrium (SPE) over arbitrary history-dependent
  behavioral strategies (quantified via `deviation_iff` / `Function.update`), the riser's
  unilateral war threat at `peace1` forces `V_riser(peace1) ≥ 1 - p1 - c1`, which caps the
  decliner's continuation payoff at `V_decliner(peace1) ≤ p1 + c1`. Even receiving the entire pie
  `1` in stage `0` yields at most `l + (1 - l) * (p1 + c1)`. Whenever this falls below
  `p0 - c0`, **no peaceful SPE exists**.

## Exact Rational Witness

* `p0 = 4/5`, `p1 = 1/5`, `c0 = 1/10`, `c1 = 1/10`, offer menu `{1/5, 4/5, 1}`.
* Absorbing war payoffs at `peace0`: `(7/10, 1/10)` (sum `4/5 < 1`).
* Feasible peaceful profile `(4/5, 1/5)` strictly Pareto-dominates war for both players at every
  `0 < l < 1` (`7/10 < 4/5` and `1/10 < 1/5`).
* Exact threshold: commitment fails iff `l < 4/7` (equivalently `β = 1 - l > 3/7`).
* Concrete witness `l = 1/5` (`β = 4/5`): decliner's peaceful ceiling is `11/25 < 7/10`
  (strict deviation gap `13/50`), so no peaceful SPE exists.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Examples.FearonPreventiveWar

/-- The two geopolitical states: the declining power and the rising power. -/
inductive Player where
  | decliner
  | riser
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.decliner, .riser}
  complete i := by cases i <;> simp

/-- Four public states: two active power-balance states (`peace0`, `peace1`) and two absorbing
war states (`war0`, `war1`). -/
inductive State where
  | peace0
  | peace1
  | war0
  | war1
  deriving DecidableEq, Repr

instance : Fintype State where
  elems := {.peace0, .peace1, .war0, .war1}
  complete s := by cases s <;> simp

/-- Exact rational parameters for the two-state shifting-power bargaining game. -/
structure Params where
  /-- Decliner's war-win probability before the power shift (`peace0`). -/
  p0 : ℚ
  /-- Decliner's war-win probability after the power shift (`peace1`). -/
  p1 : ℚ
  /-- Decliner's strictly positive per-period cost of war. -/
  c0 : ℚ
  /-- Riser's strictly positive per-period cost of war. -/
  c1 : ℚ
  /-- Decliner's war cost is positive. -/
  c0_pos : 0 < c0
  /-- Riser's war cost is positive. -/
  c1_pos : 0 < c1
  /-- Initial war-win probability lies in `[0, 1]`. -/
  p0_bounds : 0 ≤ p0 ∧ p0 ≤ 1
  /-- Shifted war-win probability lies in `[0, 1]`. -/
  p1_bounds : 0 ≤ p1 ∧ p1 ≤ 1

/-- State-dependent action type parameterized by a finite menu of `m` peaceful divisions:
in active states the decliner chooses `Bool` (`false` = peace, `true` = attack) and the riser
chooses `Option (Fin m)` (`none` = attack, `some k` = peaceful division `k`); in absorbing war
states both players have the unique stay action `Unit`. -/
def Action (m : ℕ) : State → Player → Type
  | .peace0, .decliner => Bool
  | .peace0, .riser => Option (Fin m)
  | .peace1, .decliner => Bool
  | .peace1, .riser => Option (Fin m)
  | .war0, _ => Unit
  | .war1, _ => Unit

instance (m : ℕ) (s : State) (i : Player) : Fintype (Action m s i) := by
  cases s <;> cases i <;> dsimp [Action] <;> infer_instance

instance (m : ℕ) (s : State) (i : Player) : DecidableEq (Action m s i) := by
  cases s <;> cases i <;> dsimp [Action] <;> infer_instance

instance (m : ℕ) (s : State) (i : Player) : Nonempty (Action m s i) := by
  cases s <;> cases i
  · exact ⟨false⟩
  · exact ⟨none⟩
  · exact ⟨false⟩
  · exact ⟨none⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩

/-- Extracts the agreed peaceful offer index `some k` when both players choose peace at an active
state, and returns `none` whenever either player attacks or the state is already absorbing war. -/
def agreedOffer {m : ℕ} : (s : State) → JointAction (Action m) s → Option (Fin m)
  | .peace0, a => match a .decliner with | false => a .riser | true => none
  | .peace1, a => match a .decliner with | false => a .riser | true => none
  | .war0, _ => none
  | .war1, _ => none

/-- Expected war payoff at `peace0`/`war0` for each player. -/
def warPayoff0 (P : Params) : Player → ℚ
  | .decliner => P.p0 - P.c0
  | .riser => (1 - P.p0) - P.c1

/-- Expected war payoff at `peace1`/`war1` for each player. -/
def warPayoff1 (P : Params) : Player → ℚ
  | .decliner => P.p1 - P.c0
  | .riser => (1 - P.p1) - P.c1

/-- Transition kernel of the two-state Fearon shifting-power stochastic game:
peace at `peace0` shifts power deterministically to `peace1`; war absorbs permanently. -/
def fearonTransition (m : ℕ) (s : State) (a : JointAction (Action m) s) : FinDist State :=
  match s with
  | .peace0 =>
      match agreedOffer .peace0 a with
      | some _ => FinDist.pure .peace1
      | none => FinDist.pure .war0
  | .peace1 =>
      match agreedOffer .peace1 a with
      | some _ => FinDist.pure .peace1
      | none => FinDist.pure .war1
  | .war0 => FinDist.pure .war0
  | .war1 => FinDist.pure .war1

/-- Exact rational stage payoffs of the Fearon shifting-power game for offer menu `offers`. -/
def fearonPayoff (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (s : State) (i : Player) (a : JointAction (Action m) s) : ℚ :=
  match s with
  | .peace0 =>
      match agreedOffer .peace0 a with
      | some k => match i with | .decliner => offers k | .riser => 1 - offers k
      | none => warPayoff0 P i
  | .peace1 =>
      match agreedOffer .peace1 a with
      | some k => match i with | .decliner => offers k | .riser => 1 - offers k
      | none => warPayoff1 P i
  | .war0 => warPayoff0 P i
  | .war1 => warPayoff1 P i

/-- The Fearon (1995) shifting-power bargaining game as a `Uniform.MathEconLib991.Game`. -/
def fearonGame (P : Params) {m : ℕ} (offers : Fin m → ℚ) : Game (Action m) :=
  Game.ofRat (transition := fearonTransition m) (payoff := fearonPayoff P offers)

/-- Normalized discounted subgame payoff starting from public history `h` and state `s` under
first-stage weight `l` (`β = betaOfLambda l = 1 - l`). -/
def subgamePayoff {m : ℕ} (G : Game (Action m)) (σ : Profile (Action m)) (i : Player)
    (l : ℝ) (h : History (Action m)) (s : State) : ℝ :=
  discounted (fun t => G.stage σ i t h s) l

/-- Subgame-perfect discounted equilibrium (SPE) at first-stage weight `l`: at every public
history `h` and state `s`, no unilateral deviation `τ` agreeing with `σ` off player `i`
(equivalently `τ = Function.update σ i ρ` by `deviation_iff`) can strictly improve player `i`'s
normalized discounted subgame payoff. -/
def IsSPE {m : ℕ} (G : Game (Action m)) (l : ℝ) (σ : Profile (Action m)) : Prop :=
  ∀ (h : History (Action m)) (s : State) (i : Player) (τ : Profile (Action m)),
    (∀ j, j ≠ i → τ j = σ j) →
    subgamePayoff G τ i l h s ≤ subgamePayoff G σ i l h s

/-- Equivalence between `IsSPE` and explicit `Function.update σ i ρ` quantification via
UNIFORM's UG2 `deviation_iff` bridge. -/
theorem isSPE_iff_update {m : ℕ} (G : Game (Action m)) (l : ℝ) (σ : Profile (Action m)) :
    IsSPE G l σ ↔
      ∀ (h : History (Action m)) (s : State) (i : Player) (ρ : Strategy (Action m) i),
        subgamePayoff G (Function.update σ i ρ) i l h s ≤ subgamePayoff G σ i l h s := by
  constructor
  · intro hSPE h s i ρ
    exact hSPE h s i (Function.update σ i ρ)
      ((deviation_iff σ (Function.update σ i ρ) i).mpr ⟨ρ, rfl⟩)
  · intro hUpd h s i τ hdev
    obtain ⟨ρ, rfl⟩ := (deviation_iff σ τ i).mp hdev
    exact hUpd h s i ρ

/-- A profile is peaceful at the initial state `([], peace0)` if neither player assigns positive
probability to attacking at `([], peace0)`. -/
def IsPeacefulAtZero {m : ℕ} (σ : Profile (Action m)) : Prop :=
  (σ .decliner [] .peace0).pmf true = 0 ∧ (σ .riser [] .peace0).pmf none = 0

/-- Unilateral attack strategy for the decliner: always attacks in active states. -/
def attackDecliner (m : ℕ) : Strategy (Action m) .decliner :=
  fun _ s =>
    match s with
    | .peace0 => FinDist.pure true
    | .peace1 => FinDist.pure true
    | .war0 => FinDist.pure ()
    | .war1 => FinDist.pure ()

/-- Unilateral attack strategy for the riser: always attacks in active states. -/
def attackRiser (m : ℕ) : Strategy (Action m) .riser :=
  fun _ s =>
    match s with
    | .peace0 => FinDist.pure none
    | .peace1 => FinDist.pure none
    | .war0 => FinDist.pure ()
    | .war1 => FinDist.pure ()

/-- Stationary peaceful profile where both players always choose peace with offer index `k0` at
`peace0` and offer index `k1` at `peace1`. -/
def peacefulProfile {m : ℕ} (k0 k1 : Fin m) : Profile (Action m)
  | .decliner => fun _ s =>
      match s with
      | .peace0 => FinDist.pure false
      | .peace1 => FinDist.pure false
      | .war0 => FinDist.pure ()
      | .war1 => FinDist.pure ()
  | .riser => fun _ s =>
      match s with
      | .peace0 => FinDist.pure (some k0)
      | .peace1 => FinDist.pure (some k1)
      | .war0 => FinDist.pure ()
      | .war1 => FinDist.pure ()

/-- `peacefulProfile` is invariant across histories with equal `h.length % 2` (in fact stationary),
matching UNIFORM's phase-invariance interface. -/
theorem peacefulProfile_phase_invariant {m : ℕ} (k0 k1 : Fin m) (i : Player)
    {h₁ h₂ : History (Action m)} (_hlen : h₁.length % 2 = h₂.length % 2) (s : State) :
    peacefulProfile k0 k1 i h₁ s = peacefulProfile k0 k1 i h₂ s := by
  cases i <;> cases s <;> rfl

/-! ## General stage, absorption, and subgame-payoff lemmas -/

/-- At absorbing state `war0`, expected stage payoff is constantly `warPayoff0 P i`. -/
theorem stage_war0 (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) (i : Player) (t : ℕ) (h : History (Action m)) :
    (fearonGame P offers).stage σ i t h .war0 = (warPayoff0 P i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction (Action m) .war0,
        ((fearonGame P offers).stageGame .war0).payoff i a = (warPayoff0 P i : ℝ) :=
      fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction (Action m) .war0,
        ((fearonGame P offers).transition .war0 a).expect
            (fun s' => (fearonGame P offers).stage σ i n (⟨.war0, a⟩ :: h) s') =
          (warPayoff0 P i : ℝ) := by
      intro a
      change (FinDist.pure State.war0).expect _ = _
      rw [FinDist.expect_pure]
      exact ih (⟨.war0, a⟩ :: h)
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

/-- At absorbing state `war1`, expected stage payoff is constantly `warPayoff1 P i`. -/
theorem stage_war1 (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) (i : Player) (t : ℕ) (h : History (Action m)) :
    (fearonGame P offers).stage σ i t h .war1 = (warPayoff1 P i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction (Action m) .war1,
        ((fearonGame P offers).stageGame .war1).payoff i a = (warPayoff1 P i : ℝ) :=
      fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction (Action m) .war1,
        ((fearonGame P offers).transition .war1 a).expect
            (fun s' => (fearonGame P offers).stage σ i n (⟨.war1, a⟩ :: h) s') =
          (warPayoff1 P i : ℝ) := by
      intro a
      change (FinDist.pure State.war1).expect _ = _
      rw [FinDist.expect_pure]
      exact ih (⟨.war1, a⟩ :: h)
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

/-- Sum of stage payoffs across both players is at most `1` at every state and joint action. -/
lemma stageGame_payoff_sum_le_one (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (s : State) (a : JointAction (Action m) s) :
    ((fearonGame P offers).stageGame s).payoff .decliner a +
      ((fearonGame P offers).stageGame s).payoff .riser a ≤ 1 := by
  have hc0 : (0 : ℝ) < (P.c0 : ℝ) := by exact_mod_cast P.c0_pos
  have hc1 : (0 : ℝ) < (P.c1 : ℝ) := by exact_mod_cast P.c1_pos
  cases s with
  | peace0 =>
    change (fearonPayoff P offers .peace0 .decliner a : ℝ) +
        (fearonPayoff P offers .peace0 .riser a : ℝ) ≤ 1
    unfold fearonPayoff
    rcases hopt : agreedOffer .peace0 a with _ | k
    · simp only [hopt, warPayoff0]
      push_cast
      linarith
    · simp only [hopt]
      push_cast
      linarith
  | peace1 =>
    change (fearonPayoff P offers .peace1 .decliner a : ℝ) +
        (fearonPayoff P offers .peace1 .riser a : ℝ) ≤ 1
    unfold fearonPayoff
    rcases hopt : agreedOffer .peace1 a with _ | k
    · simp only [hopt, warPayoff1]
      push_cast
      linarith
    · simp only [hopt]
      push_cast
      linarith
  | war0 =>
    change (warPayoff0 P .decliner : ℝ) + (warPayoff0 P .riser : ℝ) ≤ 1
    simp only [warPayoff0]
    push_cast
    linarith
  | war1 =>
    change (warPayoff1 P .decliner : ℝ) + (warPayoff1 P .riser : ℝ) ≤ 1
    simp only [warPayoff1]
    push_cast
    linarith

/-- Expected stage payoffs of both players sum to at most `1` at every date `t`, history `h`,
and state `s`. -/
lemma stage_sum_le_one (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) (t : ℕ) (h : History (Action m)) (s : State) :
    (fearonGame P offers).stage σ .decliner t h s +
      (fearonGame P offers).stage σ .riser t h s ≤ 1 := by
  induction t generalizing h s with
  | zero =>
    unfold Game.stage
    rw [← FinDist.expect_add]
    exact (jointLaw σ h s).expect_le_const fun a =>
      stageGame_payoff_sum_le_one P offers s a
  | succ n ih =>
    rw [Game.stage_succ, Game.stage_succ, ← FinDist.expect_add]
    refine (jointLaw σ h s).expect_le_const fun a => ?_
    rw [← FinDist.expect_add]
    exact ((fearonGame P offers).transition s a).expect_le_const fun s' =>
      ih (⟨s, a⟩ :: h) s'

/-- Discounted subgame payoffs of both players sum to at most `1` for every `0 < l < 1`. -/
theorem subgamePayoff_sum_le_one (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : History (Action m)) (s : State) :
    subgamePayoff (fearonGame P offers) σ .decliner l h s +
      subgamePayoff (fearonGame P offers) σ .riser l h s ≤ 1 := by
  let G := fearonGame P offers
  have hsd : Summable fun t : ℕ => l * (1 - l) ^ t * G.stage σ .decliner t h s :=
    discounted_summable (fun t => G.abs_stage_le_payoffBound σ .decliner t h s) hl0 hl1
  have hsr : Summable fun t : ℕ => l * (1 - l) ^ t * G.stage σ .riser t h s :=
    discounted_summable (fun t => G.abs_stage_le_payoffBound σ .riser t h s) hl0 hl1
  have hs1 : Summable fun t : ℕ => l * (1 - l) ^ t * (1 : ℝ) :=
    discounted_summable (B := 1) (fun _ => by norm_num) hl0 hl1
  unfold subgamePayoff discounted
  rw [← hsd.tsum_add hsr]
  have hle : (∑' t : ℕ, (l * (1 - l) ^ t * G.stage σ .decliner t h s +
      l * (1 - l) ^ t * G.stage σ .riser t h s)) ≤ ∑' t : ℕ, l * (1 - l) ^ t * (1 : ℝ) := by
    refine Summable.tsum_le_tsum ?_ (hsd.add hsr) hs1
    intro t
    have hw : 0 ≤ l * (1 - l) ^ t := mul_nonneg (le_of_lt hl0) (pow_nonneg (by linarith) t)
    have hsum := stage_sum_le_one P offers σ t h s
    nlinarith
  have hconst : (∑' t : ℕ, l * (1 - l) ^ t * (1 : ℝ)) = 1 :=
    discounted_const 1 l hl0 hl1
  exact le_trans hle (le_of_eq hconst)

/-- One-step Bellman unfolding of `subgamePayoff` for any `0 < l < 1`. -/
theorem subgamePayoff_eq_one_step {m : ℕ} (G : Game (Action m))
    (σ : Profile (Action m)) (i : Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : History (Action m)) (s : State) :
    subgamePayoff G σ i l h s =
      l * G.stage σ i 0 h s +
        (1 - l) * (jointLaw σ h s).expect (fun a =>
          (G.transition s a).expect (fun s' =>
            subgamePayoff G σ i l (⟨s, a⟩ :: h) s')) := by
  unfold subgamePayoff
  rw [StochasticBellman.discounted_eq_one_step
    (B := G.payoffBound) (fun t => G.abs_stage_le_payoffBound σ i t h s) hl0 (le_of_lt hl1)]
  congr 2
  unfold discounted tail FinDist.expect
  have hterm : ∀ t : ℕ,
      l * (1 - l) ^ t * G.stage σ i (t + 1) h s =
        ∑ a : JointAction (Action m) s, ∑ s' : State,
          (jointLaw σ h s).pmf a * (G.transition s a).pmf s' *
            (l * (1 - l) ^ t * G.stage σ i t (⟨s, a⟩ :: h) s') := by
    intro t
    rw [Game.stage_succ]
    unfold FinDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => by ring
  simp_rw [hterm]
  have hsum_inner : ∀ (a : JointAction (Action m) s) (s' : State),
      Summable fun t : ℕ =>
        (jointLaw σ h s).pmf a * (G.transition s a).pmf s' *
          (l * (1 - l) ^ t * G.stage σ i t (⟨s, a⟩ :: h) s') := by
    intro a s'
    exact (discounted_summable
      (fun t => G.abs_stage_le_payoffBound σ i t (⟨s, a⟩ :: h) s') hl0 hl1).mul_left _
  have hsum_a : ∀ a : JointAction (Action m) s,
      Summable fun t : ℕ => ∑ s' : State,
        (jointLaw σ h s).pmf a * (G.transition s a).pmf s' *
          (l * (1 - l) ^ t * G.stage σ i t (⟨s, a⟩ :: h) s') := by
    intro a
    exact summable_sum fun s' _ => hsum_inner a s'
  rw [Summable.tsum_finsetSum (fun a _ => hsum_a a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum (fun s' _ => hsum_inner a s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [tsum_mul_left]
  ring

/-- If the decliner unilaterally deviates to `attackDecliner`, its stage payoff from `(h, peace0)`
is constantly `warPayoff0 P .decliner`. -/
lemma stage_attackDecliner_peace0 (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) (t : ℕ) (h : History (Action m)) :
    (fearonGame P offers).stage (Function.update σ .decliner (attackDecliner m))
        .decliner t h .peace0 =
      (warPayoff0 P .decliner : ℝ) := by
  let τ := Function.update σ .decliner (attackDecliner m)
  have hlaw : ∀ f : JointAction (Action m) .peace0 → ℝ,
      (∀ a, a .decliner = true → f a = (warPayoff0 P .decliner : ℝ)) →
      (jointLaw τ h .peace0).expect f = (warPayoff0 P .decliner : ℝ) := by
    intro f hf
    have hconst : ∀ a, (jointLaw τ h .peace0).pmf a * f a =
        (jointLaw τ h .peace0).pmf a * (warPayoff0 P .decliner : ℝ) := by
      intro a
      by_cases ha : a .decliner = true
      · rw [hf a ha]
      · have hpmf : (jointLaw τ h .peace0).pmf a = 0 := by
          unfold jointLaw FinDist.productD
          dsimp only
          refine Finset.prod_eq_zero (Finset.mem_univ Player.decliner) ?_
          change (attackDecliner m h .peace0).pmf (a .decliner) = 0
          unfold attackDecliner FinDist.pure
          simp [Ne.symm ha]
        rw [hpmf, zero_mul, zero_mul]
    unfold FinDist.expect
    simp_rw [hconst]
    rw [← Finset.sum_mul, (jointLaw τ h .peace0).sum_one, one_mul]
  cases t with
  | zero =>
    unfold Game.stage
    refine hlaw _ fun a ha => ?_
    change (fearonPayoff P offers .peace0 .decliner a : ℝ) = _
    simp [fearonPayoff, agreedOffer, ha]
  | succ n =>
    rw [Game.stage_succ]
    refine hlaw _ fun a ha => ?_
    have htr : (fearonGame P offers).transition .peace0 a = FinDist.pure .war0 := by
      change fearonTransition m .peace0 a = FinDist.pure .war0
      simp [fearonTransition, agreedOffer, ha]
    rw [htr, FinDist.expect_pure]
    exact stage_war0 P offers τ .decliner n (⟨.peace0, a⟩ :: h)

/-- Unilateral attack at `(h, peace0)` guarantees the decliner `warPayoff0 P .decliner`. -/
theorem subgamePayoff_attackDecliner_peace0 (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : History (Action m)) :
    subgamePayoff (fearonGame P offers)
        (Function.update σ .decliner (attackDecliner m)) .decliner l h .peace0 =
      (warPayoff0 P .decliner : ℝ) := by
  unfold subgamePayoff
  have hconst : (fun t => (fearonGame P offers).stage
      (Function.update σ .decliner (attackDecliner m)) .decliner t h .peace0) =
      fun _ => (warPayoff0 P .decliner : ℝ) :=
    funext fun t => stage_attackDecliner_peace0 P offers σ t h
  rw [hconst]
  exact discounted_const _ l hl0 hl1

/-- If the riser unilaterally deviates to `attackRiser`, its stage payoff from `(h, peace1)` is
constantly `warPayoff1 P .riser`. -/
lemma stage_attackRiser_peace1 (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) (t : ℕ) (h : History (Action m)) :
    (fearonGame P offers).stage (Function.update σ .riser (attackRiser m))
        .riser t h .peace1 =
      (warPayoff1 P .riser : ℝ) := by
  let τ := Function.update σ .riser (attackRiser m)
  have hlaw : ∀ f : JointAction (Action m) .peace1 → ℝ,
      (∀ a, a .riser = none → f a = (warPayoff1 P .riser : ℝ)) →
      (jointLaw τ h .peace1).expect f = (warPayoff1 P .riser : ℝ) := by
    intro f hf
    have hconst : ∀ a, (jointLaw τ h .peace1).pmf a * f a =
        (jointLaw τ h .peace1).pmf a * (warPayoff1 P .riser : ℝ) := by
      intro a
      by_cases ha : a .riser = none
      · rw [hf a ha]
      · have hpmf : (jointLaw τ h .peace1).pmf a = 0 := by
          unfold jointLaw FinDist.productD
          dsimp only
          refine Finset.prod_eq_zero (Finset.mem_univ Player.riser) ?_
          change (attackRiser m h .peace1).pmf (a .riser) = 0
          unfold attackRiser FinDist.pure
          simp [Ne.symm ha]
        rw [hpmf, zero_mul, zero_mul]
    unfold FinDist.expect
    simp_rw [hconst]
    rw [← Finset.sum_mul, (jointLaw τ h .peace1).sum_one, one_mul]
  cases t with
  | zero =>
    unfold Game.stage
    refine hlaw _ fun a ha => ?_
    change (fearonPayoff P offers .peace1 .riser a : ℝ) = _
    have hnone : agreedOffer .peace1 a = none := by
      unfold agreedOffer
      cases hd : a .decliner <;> simp [hd, ha]
    simp [fearonPayoff, hnone]
  | succ n =>
    rw [Game.stage_succ]
    refine hlaw _ fun a ha => ?_
    have hnone : agreedOffer .peace1 a = none := by
      unfold agreedOffer
      cases hd : a .decliner <;> simp [hd, ha]
    have htr : (fearonGame P offers).transition .peace1 a = FinDist.pure .war1 := by
      change fearonTransition m .peace1 a = FinDist.pure .war1
      simp [fearonTransition, hnone]
    rw [htr, FinDist.expect_pure]
    exact stage_war1 P offers τ .riser n (⟨.peace1, a⟩ :: h)

/-- Unilateral attack at `(h, peace1)` guarantees the riser `warPayoff1 P .riser`. -/
theorem subgamePayoff_attackRiser_peace1 (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (σ : Profile (Action m)) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : History (Action m)) :
    subgamePayoff (fearonGame P offers)
        (Function.update σ .riser (attackRiser m)) .riser l h .peace1 =
      (warPayoff1 P .riser : ℝ) := by
  unfold subgamePayoff
  have hconst : (fun t => (fearonGame P offers).stage
      (Function.update σ .riser (attackRiser m)) .riser t h .peace1) =
      fun _ => (warPayoff1 P .riser : ℝ) :=
    funext fun t => stage_attackRiser_peace1 P offers σ t h
  rw [hconst]
  exact discounted_const _ l hl0 hl1

/-! ## General Fearon (1995) Commitment-Problem Impossibility Theorem -/

/-- In any SPE at `0 < l < 1`, the decliner's continuation payoff in the shifted-power state
`peace1` is bounded above by `p1 + c1` at every history `h`. -/
theorem decliner_peace1_ceiling_of_SPE (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {σ : Profile (Action m)}
    (hSPE : IsSPE (fearonGame P offers) l σ) (h : History (Action m)) :
    subgamePayoff (fearonGame P offers) σ .decliner l h .peace1 ≤ (P.p1 + P.c1 : ℝ) := by
  have hriser : (warPayoff1 P .riser : ℝ) ≤
      subgamePayoff (fearonGame P offers) σ .riser l h .peace1 := by
    rw [← subgamePayoff_attackRiser_peace1 P offers σ hl0 hl1 h]
    exact (isSPE_iff_update _ _ _).mp hSPE h .peace1 .riser (attackRiser m)
  have hsum := subgamePayoff_sum_le_one P offers σ hl0 hl1 h .peace1
  have hwar : (warPayoff1 P .riser : ℝ) = 1 - (P.p1 : ℝ) - (P.c1 : ℝ) := by
    simp only [warPayoff1]
    push_cast
    ring
  rw [hwar] at hriser
  linarith

/-- **General Fearon (1995) Preventive-War Theorem.**
For any parameters `P`, any finite offer menu `offers : Fin m → ℚ` in `[0, 1]`, and any
discount weight `l ∈ (0, 1)` where the commitment bound `l + (1 - l) * (p1 + c1) < p0 - c0`
holds, **no peaceful subgame-perfect equilibrium exists**. -/
theorem no_peaceful_SPE (P : Params) {m : ℕ} (offers : Fin m → ℚ)
    (hoffers : ∀ k, 0 ≤ offers k ∧ offers k ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hCommit : l + (1 - l) * ((P.p1 : ℝ) + (P.c1 : ℝ)) < (P.p0 : ℝ) - (P.c0 : ℝ))
    (σ : Profile (Action m)) (hSPE : IsSPE (fearonGame P offers) l σ) :
    ¬ IsPeacefulAtZero σ := by
  intro hPeace
  have hdecl_attack : (warPayoff0 P .decliner : ℝ) ≤
      subgamePayoff (fearonGame P offers) σ .decliner l [] .peace0 := by
    rw [← subgamePayoff_attackDecliner_peace0 P offers σ hl0 hl1 []]
    exact (isSPE_iff_update _ _ _).mp hSPE [] .peace0 .decliner (attackDecliner m)
  have hone := subgamePayoff_eq_one_step (fearonGame P offers) σ .decliner hl0 hl1 [] .peace0
  have hpeace_pmf : ∀ a : JointAction (Action m) .peace0,
      agreedOffer .peace0 a = none → (jointLaw σ [] .peace0).pmf a = 0 := by
    intro a hnone
    unfold agreedOffer at hnone
    cases hd : a .decliner with
    | false =>
      simp only [hd] at hnone
      unfold jointLaw FinDist.productD
      dsimp only
      refine Finset.prod_eq_zero (Finset.mem_univ Player.riser) ?_
      change (σ .riser [] .peace0).pmf (a .riser) = 0
      rw [hnone]
      exact hPeace.2
    | true =>
      unfold jointLaw FinDist.productD
      dsimp only
      refine Finset.prod_eq_zero (Finset.mem_univ Player.decliner) ?_
      change (σ .decliner [] .peace0).pmf (a .decliner) = 0
      rw [hd]
      exact hPeace.1
  have hstage0 : (fearonGame P offers).stage σ .decliner 0 [] .peace0 ≤ 1 := by
    unfold Game.stage FinDist.expect
    calc ∑ a, (jointLaw σ [] .peace0).pmf a *
            ((fearonGame P offers).stageGame .peace0).payoff .decliner a
        ≤ ∑ a, (jointLaw σ [] .peace0).pmf a * 1 := by
          refine Finset.sum_le_sum fun a _ => ?_
          cases hopt : agreedOffer .peace0 a with
          | none =>
            rw [hpeace_pmf a hopt, zero_mul, zero_mul]
          | some k =>
            have hk : (offers k : ℝ) ≤ 1 := by exact_mod_cast (hoffers k).2
            have hpay : ((fearonGame P offers).stageGame .peace0).payoff .decliner a =
                (offers k : ℝ) := by
              change (fearonPayoff P offers .peace0 .decliner a : ℝ) = _
              simp [fearonPayoff, hopt]
            rw [hpay]
            exact mul_le_mul_of_nonneg_left hk ((jointLaw σ [] .peace0).nonneg a)
      _ = 1 := by rw [← Finset.sum_mul, (jointLaw σ [] .peace0).sum_one, one_mul]
  have hcont : (jointLaw σ [] .peace0).expect (fun a =>
      ((fearonGame P offers).transition .peace0 a).expect (fun s' =>
        subgamePayoff (fearonGame P offers) σ .decliner l (⟨.peace0, a⟩ :: []) s')) ≤
      (P.p1 : ℝ) + (P.c1 : ℝ) := by
    unfold FinDist.expect
    calc ∑ a, (jointLaw σ [] .peace0).pmf a *
            ((fearonGame P offers).transition .peace0 a).expect (fun s' =>
              subgamePayoff (fearonGame P offers) σ .decliner l (⟨.peace0, a⟩ :: []) s')
        ≤ ∑ a, (jointLaw σ [] .peace0).pmf a * ((P.p1 : ℝ) + (P.c1 : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          cases hopt : agreedOffer .peace0 a with
          | none =>
            rw [hpeace_pmf a hopt, zero_mul, zero_mul]
          | some k =>
            have htr : (fearonGame P offers).transition .peace0 a = FinDist.pure .peace1 := by
              change fearonTransition m .peace0 a = FinDist.pure .peace1
              simp [fearonTransition, hopt]
            rw [htr, FinDist.expect_pure]
            have hceil := decliner_peace1_ceiling_of_SPE P offers hl0 hl1 hSPE (⟨.peace0, a⟩ :: [])
            exact mul_le_mul_of_nonneg_left hceil ((jointLaw σ [] .peace0).nonneg a)
      _ = (P.p1 : ℝ) + (P.c1 : ℝ) := by
          rw [← Finset.sum_mul, (jointLaw σ [] .peace0).sum_one, one_mul]
  have hwar0 : (warPayoff0 P .decliner : ℝ) = (P.p0 : ℝ) - (P.c0 : ℝ) := by
    simp [warPayoff0]
  rw [hwar0] at hdecl_attack
  have h1l : 0 ≤ 1 - l := by linarith
  have hupper : subgamePayoff (fearonGame P offers) σ .decliner l [] .peace0 ≤
      l + (1 - l) * ((P.p1 : ℝ) + (P.c1 : ℝ)) := by
    rw [hone]
    nlinarith
  linarith

/-! ## Exact Rational Witness (`p0 = 4/5`, `p1 = 1/5`, `c0 = c1 = 1/10`, `l = 1/5`) -/

/-- Exact rational parameters witnessing Fearon's preventive-war commitment failure:
`p0 = 4/5`, `p1 = 1/5`, `c0 = 1/10`, `c1 = 1/10`. -/
def witnessParams : Params where
  p0 := 4 / 5
  p1 := 1 / 5
  c0 := 1 / 10
  c1 := 1 / 10
  c0_pos := by norm_num
  c1_pos := by norm_num
  p0_bounds := by norm_num
  p1_bounds := by norm_num

/-- Concrete finite offer menu `{1/5, 4/5, 1}` containing peaceful Pareto-improving splits as well
as full-pie concession `1`. -/
def witnessOffers : Fin 3 → ℚ := ![1 / 5, 4 / 5, 1]

lemma witnessOffers_bounds (k : Fin 3) : 0 ≤ witnessOffers k ∧ witnessOffers k ≤ 1 := by
  fin_cases k <;> norm_num [witnessOffers]

/-- Concrete witness game instantiated on `witnessParams` and `witnessOffers`. -/
def witnessGame : Game (Action 3) :=
  fearonGame witnessParams witnessOffers

/-- Concrete peaceful profile offering `4/5` to the decliner and `1/5` to the riser forever. -/
def witnessPeaceProfile : Profile (Action 3) :=
  peacefulProfile 1 1

/-- Exact rational absorbing war payoffs for `witnessParams`:
`(7/10, 1/10)` at `peace0`/`war0` and `(1/10, 7/10)` at `peace1`/`war1`. -/
theorem witness_warPayoff_exact :
    warPayoff0 witnessParams .decliner = 7 / 10 ∧
    warPayoff0 witnessParams .riser = 1 / 10 ∧
    warPayoff1 witnessParams .decliner = 1 / 10 ∧
    warPayoff1 witnessParams .riser = 7 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [warPayoff0, warPayoff1, witnessParams]

/-- Under `witnessPeaceProfile`, every stage from `peace1` pays `(4/5, 1/5)`. -/
lemma witnessPeace_stage_peace1 (i : Player) (t : ℕ) (h : History (Action 3)) :
    witnessGame.stage witnessPeaceProfile i t h .peace1 =
      (match i with | .decliner => (4 / 5 : ℝ) | .riser => (1 / 5 : ℝ)) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hlaw : jointLaw witnessPeaceProfile h .peace1 =
        FinDist.pure (fun j : Player =>
          match j with | .decliner => (false : Action 3 .peace1 .decliner)
                       | .riser => (some 1 : Action 3 .peace1 .riser)) := by
      have hp : witnessPeaceProfile =
          fun j h' s' => FinDist.pure (match s', j with
            | .peace0, .decliner => false
            | .peace0, .riser => some 1
            | .peace1, .decliner => false
            | .peace1, .riser => some 1
            | .war0, _ => ()
            | .war1, _ => ()) := by
        funext j h' s'
        cases s' <;> cases j <;> rfl
      rw [hp, jointLaw_pure]
      congr 1
      funext j
      cases j <;> rfl
    rw [hlaw, FinDist.expect_pure]
    cases i
    · simp [witnessGame, fearonGame, Game.ofRat, fearonPayoff, agreedOffer, witnessOffers]
    · simp [witnessGame, fearonGame, Game.ofRat, fearonPayoff, agreedOffer, witnessOffers]
      norm_num
  | succ n ih =>
    rw [Game.stage_succ]
    have hlaw : jointLaw witnessPeaceProfile h .peace1 =
        FinDist.pure (fun j : Player =>
          match j with | .decliner => (false : Action 3 .peace1 .decliner)
                       | .riser => (some 1 : Action 3 .peace1 .riser)) := by
      have hp : witnessPeaceProfile =
          fun j h' s' => FinDist.pure (match s', j with
            | .peace0, .decliner => false
            | .peace0, .riser => some 1
            | .peace1, .decliner => false
            | .peace1, .riser => some 1
            | .war0, _ => ()
            | .war1, _ => ()) := by
        funext j h' s'
        cases s' <;> cases j <;> rfl
      rw [hp, jointLaw_pure]
      congr 1
      funext j
      cases j <;> rfl
    rw [hlaw, FinDist.expect_pure]
    have htr : witnessGame.transition .peace1
        (fun j : Player => match j with
          | .decliner => (false : Action 3 .peace1 .decliner)
          | .riser => (some 1 : Action 3 .peace1 .riser)) = FinDist.pure .peace1 := by
      simp [witnessGame, fearonGame, Game.ofRat, fearonTransition, agreedOffer]
    rw [htr, FinDist.expect_pure]
    exact ih _

/-- Under `witnessPeaceProfile`, every stage from `peace0` pays `(4/5, 1/5)`. -/
lemma witnessPeace_stream_peace0 (i : Player) (t : ℕ) :
    witnessGame.stream .peace0 witnessPeaceProfile i t =
      (match i with | .decliner => (4 / 5 : ℝ) | .riser => (1 / 5 : ℝ)) := by
  have hlaw : jointLaw witnessPeaceProfile [] .peace0 =
      FinDist.pure (fun j : Player =>
        match j with | .decliner => (false : Action 3 .peace0 .decliner)
                     | .riser => (some 1 : Action 3 .peace0 .riser)) := by
    have hp : witnessPeaceProfile =
        fun j h' s' => FinDist.pure (match s', j with
          | .peace0, .decliner => false
          | .peace0, .riser => some 1
          | .peace1, .decliner => false
          | .peace1, .riser => some 1
          | .war0, _ => ()
          | .war1, _ => ()) := by
      funext j h' s'
      cases s' <;> cases j <;> rfl
    rw [hp, jointLaw_pure]
    congr 1
    funext j
    cases j <;> rfl
  cases t with
  | zero =>
    unfold Game.stream Game.stage
    rw [hlaw, FinDist.expect_pure]
    cases i
    · simp [witnessGame, fearonGame, Game.ofRat, fearonPayoff, agreedOffer, witnessOffers]
    · simp [witnessGame, fearonGame, Game.ofRat, fearonPayoff, agreedOffer, witnessOffers]
      norm_num
  | succ n =>
    unfold Game.stream
    rw [Game.stage_succ, hlaw, FinDist.expect_pure]
    have htr : witnessGame.transition .peace0
        (fun j : Player => match j with
          | .decliner => (false : Action 3 .peace0 .decliner)
          | .riser => (some 1 : Action 3 .peace0 .riser)) = FinDist.pure .peace1 := by
      simp [witnessGame, fearonGame, Game.ofRat, fearonTransition, agreedOffer]
    rw [htr, FinDist.expect_pure]
    exact witnessPeace_stage_peace1 i n _

/-- Exact discounted payoffs under `witnessPeaceProfile` from `peace0`: `(4/5, 1/5)` for every
`0 < l < 1`, strictly Pareto-dominating the absorbing `war0` payoffs `(7/10, 1/10)`. -/
theorem witness_peace_pareto_dominates_war {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (witnessGame.stream .peace0 witnessPeaceProfile .decliner) l = 4 / 5 ∧
    discounted (witnessGame.stream .peace0 witnessPeaceProfile .riser) l = 1 / 5 ∧
    (warPayoff0 witnessParams .decliner : ℝ) <
      discounted (witnessGame.stream .peace0 witnessPeaceProfile .decliner) l ∧
    (warPayoff0 witnessParams .riser : ℝ) <
      discounted (witnessGame.stream .peace0 witnessPeaceProfile .riser) l := by
  have hd : discounted (witnessGame.stream .peace0 witnessPeaceProfile .decliner) l = 4 / 5 := by
    have hfn : witnessGame.stream .peace0 witnessPeaceProfile .decliner = fun _ => (4 / 5 : ℝ) :=
      funext fun t => witnessPeace_stream_peace0 .decliner t
    rw [hfn]
    exact discounted_const (4 / 5) l hl0 hl1
  have hr : discounted (witnessGame.stream .peace0 witnessPeaceProfile .riser) l = 1 / 5 := by
    have hfn : witnessGame.stream .peace0 witnessPeaceProfile .riser = fun _ => (1 / 5 : ℝ) :=
      funext fun t => witnessPeace_stream_peace0 .riser t
    rw [hfn]
    exact discounted_const (1 / 5) l hl0 hl1
  refine ⟨hd, hr, ?_, ?_⟩
  · rw [hd]
    norm_num [warPayoff0, witnessParams]
  · rw [hr]
    norm_num [warPayoff0, witnessParams]

/-- Exact discount-weight threshold for `witnessParams`: commitment fails iff `l < 4/7`
(equivalently continuation factor `β = 1 - l > 3/7`). -/
theorem witness_threshold_iff (l : ℝ) :
    l + (1 - l) * ((witnessParams.p1 : ℝ) + (witnessParams.c1 : ℝ)) <
      (witnessParams.p0 : ℝ) - (witnessParams.c0 : ℝ) ↔ l < 4 / 7 := by
  norm_num [witnessParams]
  constructor <;> intro h <;> linarith

/-- For every discount weight `0 < l < 4/7` (and every finite offer menu in `[0, 1]`),
no peaceful SPE exists under `witnessParams`. -/
theorem witness_no_peaceful_SPE_of_lt_four_sevenths {m : ℕ} (offers : Fin m → ℚ)
    (hoffers : ∀ k, 0 ≤ offers k ∧ offers k ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl47 : l < 4 / 7)
    (σ : Profile (Action m)) (hSPE : IsSPE (fearonGame witnessParams offers) l σ) :
    ¬ IsPeacefulAtZero σ :=
  no_peaceful_SPE witnessParams offers hoffers hl0 (by linarith)
    ((witness_threshold_iff l).mpr hl47) σ hSPE

/-- **Headline Fearon (1995) Exact Rational Witness Theorem (`l = 1/5`, `β = 4/5`).**
At `p0 = 4/5`, `p1 = 1/5`, `c0 = c1 = 1/10`, and `l = 1/5` (`betaOfLambda (1/5) = 4/5`):
1. The feasible peaceful profile `witnessPeaceProfile` delivers `(4/5, 1/5)`, strictly
   Pareto-dominating war `(7/10, 1/10)` for both players.
2. Yet no peaceful SPE exists in `witnessGame` (the decliner's peaceful ceiling is `11/25 < 7/10`,
   leaving a strict unilateral attack gain of at least `13/50`). -/
theorem witness_fearon_paradox :
    betaOfLambda (1 / 5 : ℝ) = 4 / 5 ∧
    (1 / 5 : ℝ) + (1 - 1 / 5) * ((witnessParams.p1 : ℝ) + (witnessParams.c1 : ℝ)) = 11 / 25 ∧
    (11 / 25 : ℝ) + 13 / 50 = (warPayoff0 witnessParams .decliner : ℝ) ∧
    (discounted (witnessGame.stream .peace0 witnessPeaceProfile .decliner) (1 / 5) = 4 / 5 ∧
      discounted (witnessGame.stream .peace0 witnessPeaceProfile .riser) (1 / 5) = 1 / 5 ∧
      (warPayoff0 witnessParams .decliner : ℝ) <
        discounted (witnessGame.stream .peace0 witnessPeaceProfile .decliner) (1 / 5) ∧
      (warPayoff0 witnessParams .riser : ℝ) <
        discounted (witnessGame.stream .peace0 witnessPeaceProfile .riser) (1 / 5)) ∧
    ∀ σ : Profile (Action 3), IsSPE witnessGame (1 / 5) σ → ¬ IsPeacefulAtZero σ := by
  refine ⟨by norm_num [betaOfLambda], by norm_num [witnessParams],
    by norm_num [warPayoff0, witnessParams],
    witness_peace_pareto_dominates_war (by norm_num) (by norm_num), ?_⟩
  intro σ hSPE
  exact witness_no_peaceful_SPE_of_lt_four_sevenths witnessOffers witnessOffers_bounds
    (by norm_num) (by norm_num) σ hSPE

end Uniform.Examples.FearonPreventiveWar
