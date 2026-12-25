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
# Repeated Tariff / Trade War with Imperfect Public Monitoring (`TariffWarMonitoring`)

This module formalizes a repeated trade/tariff war with imperfect public monitoring, modeled on
Green & Porter (1984), *Noncooperative Collusion under Imperfect Price Information*, Econometrica
52(1), pp. 87--100, and Bagwell & Staiger (1990/1999), *An Economic Theory of GATT*, directly
inside UNIFORM's `Uniform.MathEconLib991.Game` and `StochasticBellman.Model` engine.

## Model and Main Results

Two trading nations (`countryA`, `countryB`) interact across two public monitoring regimes
(`coop`, `tariffWar`), choosing `false` (Low Tariff / Cooperate) or `true` (High Tariff / Defect):

* Stage payoffs form a symmetric trade prisoner's dilemma:
  `(Low, Low) ↦ (3, 3)`, `(High, Low) ↦ (4, 0)`, `(Low, High) ↦ (0, 4)`, `(High, High) ↦ (1, 1)`.
* Imperfect public monitoring in `coop`:
  - Under mutual low tariffs `(false, false)`, an exogenous macro shock triggers `tariffWar` with
    false-alarm probability `α ∈ [0, 1)` (remaining in `coop` with probability `1 - α`).
  - Under any tariff defection (`true`), the bad public signal triggers `tariffWar` with detection
    probability `π ∈ [0, 1]` (remaining in `coop` with probability `1 - π`).
* `tariffWar` is an absorbing grim-trigger Nash-reversion regime (`FinDist.pure .tariffWar`).

Under first-stage weight `l ∈ (0, 1)` (continuation patience `β = betaOfLambda l = 1 - l`):
1. **Exact Cooperative Value (`grimTrigger_discounted_coop`):**
   `V_coop(α, l) = 1 + 2 * l / (l + (1 - l) * α)`.
2. **Exact Patience Threshold (`grimTrigger_equilibrium_iff`):** Over *all* arbitrary
   history-dependent behavioral strategies (via `Game.discounted_le_of_bellman_superharmonic`,
   `deviation_iff`, and `Function.update`), `grimTriggerProfile` is a discounted Nash equilibrium
   at `coop` **if and only if** `l ≤ (1 - l) * (2 * π - 3 * α)`.
3. **Exact Rational Witness (`α = 1/10`, `π = 9/10`):**
   * Exact threshold (`witness_patience_threshold_iff`): cooperation is supported **iff**
     `l ≤ 3/5` (equivalently `β = betaOfLambda l ≥ 2/5`).
   * **Cooperative witness (`l = 1/2`, `β = 1/2`):** full discounted equilibrium with exact
     cooperative payoff `31/11` (strictly exceeding tariff-war payoff `1`).
   * **Breakdown witness (`l = 3/4`, `β = 1/4`):** cooperation fails — `oneShotDefect` yields
     `409/124 > 91/31 = V_coop` (strict unilateral gain `+45/124`).
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Examples.TariffWarMonitoring

/-- Two symmetric trading nations. -/
inductive Player where
  | countryA
  | countryB
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.countryA, .countryB}
  complete i := by cases i <;> simp

/-- Two public monitoring states: `coop` (low-tariff agreement active) and `tariffWar`
(absorbing Nash-reversion punishment regime). -/
inductive State where
  | coop
  | tariffWar
  deriving DecidableEq, Repr

instance : Fintype State where
  elems := {.coop, .tariffWar}
  complete s := by cases s <;> simp

/-- Action type: `false` = Low Tariff (cooperate), `true` = High Tariff (defect). -/
abbrev Action (_ : State) (_ : Player) : Type := Bool

/-- Public monitoring transition distribution: triggers `tariffWar` with probability `p` and
maintains `coop` with probability `1 - p`. -/
def monitorDist (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist State where
  pmf s :=
    match s with
    | .coop => 1 - (p : ℝ)
    | .tariffWar => (p : ℝ)
  nonneg s := by
    cases s <;> dsimp only
    · have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
      linarith
    · exact_mod_cast hp0
  sum_one := by
    change (∑ s ∈ ({.coop, .tariffWar} : Finset State),
      (match s with | .coop => 1 - (p : ℝ) | .tariffWar => (p : ℝ))) = 1
    simp [Finset.sum_insert, Finset.sum_singleton]

@[simp]
lemma expect_monitorDist (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : State → ℝ) :
    (monitorDist p hp0 hp1).expect f =
      (1 - (p : ℝ)) * f .coop + (p : ℝ) * f .tariffWar := by
  unfold FinDist.expect monitorDist
  dsimp only
  change (∑ s ∈ ({.coop, .tariffWar} : Finset State),
    (match s with | .coop => 1 - (p : ℝ) | .tariffWar => (p : ℝ)) * f s) = _
  simp [Finset.sum_insert, Finset.sum_singleton]

/-- Transition kernel with imperfect public monitoring (`α` = false-alarm rate under cooperation,
`π` = detection rate under defection). -/
def tariffTransition (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (s : State) (a : JointAction Action s) : FinDist State :=
  match s with
  | .coop =>
      if a .countryA || a .countryB then monitorDist π hπ0 hπ1
      else monitorDist α hα0 hα1
  | .tariffWar => FinDist.pure .tariffWar

/-- Symmetric trade-war prisoner's dilemma stage payoffs:
`(false, false) ↦ (3, 3)`, `(true, false) ↦ (4, 0)`, `(false, true) ↦ (0, 4)`,
`(true, true) ↦ (1, 1)`. -/
def pdPayoff (own opp : Bool) : ℚ :=
  match own, opp with
  | false, false => 3
  | true, false => 4
  | false, true => 0
  | true, true => 1

/-- Stage payoff of player `i` in the tariff-war game. -/
def tariffPayoff (_s : State) (i : Player) (a : JointAction Action _s) : ℚ :=
  match i with
  | .countryA => pdPayoff (a .countryA) (a .countryB)
  | .countryB => pdPayoff (a .countryB) (a .countryA)

/-- Repeated tariff war with imperfect public monitoring as a `Uniform.MathEconLib991.Game`. -/
def tariffGame (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    Game Action :=
  Game.ofRat (transition := tariffTransition α π hα0 hα1 hπ0 hπ1) (payoff := tariffPayoff)

/-- Concrete benchmark instance with false-alarm rate `α = 1/10` and detection rate `π = 9/10`. -/
def witnessTariffGame : Game Action :=
  tariffGame (1 / 10) (9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discounted Nash equilibrium at initial state `s` and first-stage weight `l` via
UNIFORM's unilateral-deviation relation (`deviation_iff`). -/
def IsDiscountedNash (G : Game Action) (l : ℝ) (s : State) (σ : Profile Action) : Prop :=
  ∀ (i : Player) (τ : Profile Action),
    (∀ j, j ≠ i → τ j = σ j) →
    discounted (G.stream s τ i) l ≤ discounted (G.stream s σ i) l

/-- Equivalence between `IsDiscountedNash` and `Function.update σ i ρ` via `deviation_iff`. -/
theorem isDiscountedNash_iff_update (G : Game Action) (l : ℝ) (s : State) (σ : Profile Action) :
    IsDiscountedNash G l s σ ↔
      ∀ (i : Player) (ρ : Strategy Action i),
        discounted (G.stream s (Function.update σ i ρ) i) l ≤
          discounted (G.stream s σ i) l := by
  constructor
  · intro h i ρ
    exact h i (Function.update σ i ρ) ((deviation_iff σ (Function.update σ i ρ) i).mpr ⟨ρ, rfl⟩)
  · intro h i τ hdev
    obtain ⟨ρ, rfl⟩ := (deviation_iff σ τ i).mp hdev
    exact h i ρ

/-! ## Grim-Trigger Profile, One-Shot Deviation, and Exact Cooperative Value -/

/-- Grim-trigger behavioral profile: low tariff (`false`) in `coop`, high tariff (`true`) in
`tariffWar`. -/
def grimTriggerProfile : Profile Action :=
  fun _ _ s =>
    match s with
    | .coop => FinDist.pure false
    | .tariffWar => FinDist.pure true

/-- `grimTriggerProfile` is invariant across histories with equal `h.length % 2`. -/
theorem grimTriggerProfile_phase_invariant (i : Player) {h₁ h₂ : History Action}
    (_hlen : h₁.length % 2 = h₂.length % 2) (s : State) :
    grimTriggerProfile i h₁ s = grimTriggerProfile i h₂ s := by
  cases s <;> rfl

/-- One-shot tariff-hike deviation for player `i`: plays `true` (high tariff) at `([], coop)`,
then returns to `grimTriggerProfile i` for every nonempty history. -/
def oneShotDefect (i : Player) : Strategy Action i :=
  fun h s =>
    match h, s with
    | [], .coop => FinDist.pure true
    | _, .coop => FinDist.pure false
    | _, .tariffWar => FinDist.pure true

/-- Stationary phase profile wrapper for `grimTriggerProfile`. -/
def grimPhaseProfile : Game.PhaseProfile Action Unit :=
  fun i s _ => grimTriggerProfile i [] s

lemma grimTrigger_opponentsFactor (i : Player) :
    Game.OpponentsFactorThroughPhase grimTriggerProfile i (fun _ => ())
      (grimPhaseProfile.opponents i) := by
  intro j _ h s
  cases s <;> rfl

/-- Closed-form cooperative discounted payoff `V_coop(α, l) = 1 + 2l / (l + (1 - l)α)`. -/
def coopValue (α l : ℝ) : ℝ :=
  1 + 2 * l / (l + (1 - l) * α)

lemma jointLaw_grimTrigger (h : History Action) (s : State) :
    jointLaw grimTriggerProfile h s =
      FinDist.pure (fun _ : Player => match s with | .coop => false | .tariffWar => true) := by
  have hlaw : jointLaw grimTriggerProfile h s =
      FinDist.productD (fun _ : Player =>
        FinDist.pure (match s with | .coop => false | .tariffWar => true)) := by
    unfold jointLaw
    congr 1
    funext j
    cases s <;> rfl
  rw [hlaw, FinDist.productD_pure]
  ext b
  unfold FinDist.pure
  dsimp only
  split_ifs <;> first | rfl | contradiction

lemma grimTrigger_stage_history_indep (G : Game Action) (i : Player) :
    ∀ (t : ℕ) (h₁ h₂ : History Action) (s : State),
      G.stage grimTriggerProfile i t h₁ s = G.stage grimTriggerProfile i t h₂ s := by
  intro t
  induction t with
  | zero =>
    intro h₁ h₂ s
    unfold Game.stage
    rw [jointLaw_grimTrigger h₁ s, jointLaw_grimTrigger h₂ s]
  | succ n ih =>
    intro h₁ h₂ s
    rw [Game.stage_succ, Game.stage_succ, jointLaw_grimTrigger h₁ s, jointLaw_grimTrigger h₂ s,
      FinDist.expect_pure, FinDist.expect_pure]
    refine FinDist.expect_congr _ fun s' => ih _ _ s'

lemma grimTrigger_stage_tariffWar (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (i : Player) (t : ℕ) (h : History Action) :
    (tariffGame α π hα0 hα1 hπ0 hπ1).stage grimTriggerProfile i t h .tariffWar = 1 := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    rw [jointLaw_grimTrigger, FinDist.expect_pure]
    cases i <;> simp [tariffGame, Game.ofRat, tariffPayoff, pdPayoff]
  | succ n ih =>
    rw [Game.stage_succ, jointLaw_grimTrigger, FinDist.expect_pure]
    have htr : (tariffGame α π hα0 hα1 hπ0 hπ1).transition .tariffWar (fun _ => true) =
        FinDist.pure .tariffWar := rfl
    rw [htr, FinDist.expect_pure]
    exact ih _

lemma grimTrigger_stream_coop_succ (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (i : Player) (t : ℕ) :
    (tariffGame α π hα0 hα1 hπ0 hπ1).stream .coop grimTriggerProfile i (t + 1) =
      (1 - (α : ℝ)) * (tariffGame α π hα0 hα1 hπ0 hπ1).stream .coop grimTriggerProfile i t +
        (α : ℝ) * 1 := by
  unfold Game.stream
  rw [Game.stage_succ, jointLaw_grimTrigger, FinDist.expect_pure]
  have htr : (tariffGame α π hα0 hα1 hπ0 hπ1).transition .coop (fun _ => false) =
      monitorDist α hα0 hα1 := by
    simp [tariffGame, Game.ofRat, tariffTransition]
  rw [htr, expect_monitorDist]
  rw [grimTrigger_stage_history_indep _ i t _ [] .coop, grimTrigger_stage_tariffWar]

/-- Helper: `discounted` commutes with affine combination `(1 - p) * x t + p * 1`. -/
lemma discounted_affine_one {x : ℕ → ℝ} {B l p : ℝ}
    (hx : ∀ t, |x t| ≤ B) (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (fun t => (1 - p) * x t + p * 1) l =
      (1 - p) * discounted x l + p := by
  have hsx : Summable fun t : ℕ => l * (1 - l) ^ t * ((1 - p) * x t) := by
    have h1 := (discounted_summable hx hl0 hl1).mul_left (1 - p)
    refine Summable.congr h1 fun t => by ring
  have hsp : Summable fun t : ℕ => l * (1 - l) ^ t * (p * 1) :=
    discounted_summable (B := |p * 1|) (fun _ => le_rfl) hl0 hl1
  unfold discounted
  have hsplit : (fun t : ℕ => l * (1 - l) ^ t * ((1 - p) * x t + p * 1)) =
      fun t : ℕ => l * (1 - l) ^ t * ((1 - p) * x t) + l * (1 - l) ^ t * (p * 1) := by
    funext t; ring
  rw [hsplit, hsx.tsum_add hsp]
  have h1 : (∑' t : ℕ, l * (1 - l) ^ t * ((1 - p) * x t)) =
      (1 - p) * ∑' t : ℕ, l * (1 - l) ^ t * x t := by
    rw [← tsum_mul_left]
    congr 1; funext t; ring
  have h2 : (∑' t : ℕ, l * (1 - l) ^ t * (p * 1)) = p := by
    have hconst := discounted_const (p * 1) l hl0 hl1
    simpa [discounted, mul_one] using hconst
  rw [h1, h2]

/-- **Exact Cooperative Discounted Value Theorem:**
Under `grimTriggerProfile` starting at `coop`, both countries earn exact discounted payoff
`coopValue α l = 1 + 2 * l / (l + (1 - l) * α)`. -/
theorem grimTrigger_discounted_coop (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (i : Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted ((tariffGame α π hα0 hα1 hπ0 hπ1).stream .coop grimTriggerProfile i) l =
      coopValue (α : ℝ) l := by
  let G := tariffGame α π hα0 hα1 hπ0 hπ1
  let V := discounted (G.stream .coop grimTriggerProfile i) l
  have hone := StochasticBellman.discounted_eq_one_step
    (B := G.payoffBound) (fun t => G.abs_stream_le_payoffBound .coop grimTriggerProfile i t)
    hl0 (le_of_lt hl1)
  have h0 : G.stream .coop grimTriggerProfile i 0 = 3 := by
    unfold Game.stream Game.stage
    rw [jointLaw_grimTrigger, FinDist.expect_pure]
    cases i <;> simp [G, tariffGame, Game.ofRat, tariffPayoff, pdPayoff]
  have htail : tail (G.stream .coop grimTriggerProfile i) =
      fun t => (1 - (α : ℝ)) * G.stream .coop grimTriggerProfile i t + (α : ℝ) * 1 :=
    funext fun t => grimTrigger_stream_coop_succ α π hα0 hα1 hπ0 hπ1 i t
  have hdisc_tail : discounted (tail (G.stream .coop grimTriggerProfile i)) l =
      (1 - (α : ℝ)) * V + (α : ℝ) := by
    rw [htail]
    exact discounted_affine_one (fun t => G.abs_stream_le_payoffBound .coop grimTriggerProfile i t)
      hl0 hl1
  have hrec : V = l * 3 + (1 - l) * ((1 - (α : ℝ)) * V + (α : ℝ)) := by
    change V = l * G.stream .coop grimTriggerProfile i 0 +
      (1 - l) * discounted (tail (G.stream .coop grimTriggerProfile i)) l at hone
    rw [h0, hdisc_tail] at hone
    exact hone
  have hden : 0 < l + (1 - l) * (α : ℝ) := by
    have hαr : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα0
    have h1l : 0 ≤ 1 - l := by linarith
    have : 0 ≤ (1 - l) * (α : ℝ) := mul_nonneg h1l hαr
    linarith
  unfold coopValue
  have hlin : (l + (1 - l) * (α : ℝ)) * V = (l + (1 - l) * (α : ℝ)) + 2 * l := by linarith
  have hne : l + (1 - l) * (α : ℝ) ≠ 0 := ne_of_gt hden
  have hV : V = ((l + (1 - l) * (α : ℝ)) + 2 * l) / (l + (1 - l) * (α : ℝ)) :=
    eq_div_of_mul_eq hne (by linarith)
  rw [show discounted (G.stream .coop grimTriggerProfile i) l = V from rfl, hV]
  field_simp [hne]

lemma oneShotDefect_stage_nonempty (G : Game Action) (i : Player) :
    ∀ (t : ℕ) (h : History Action) (_hne : h ≠ []) (s : State),
      G.stage (Function.update grimTriggerProfile i (oneShotDefect i)) i t h s =
        G.stage grimTriggerProfile i t h s := by
  intro t
  induction t with
  | zero =>
    intro h hne s
    unfold Game.stage
    have hlaw : jointLaw (Function.update grimTriggerProfile i (oneShotDefect i)) h s =
        jointLaw grimTriggerProfile h s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        cases h with
        | nil => exact absurd rfl hne
        | cons _ _ => cases s <;> rfl
      · simp [hj]
    rw [hlaw]
  | succ n ih =>
    intro h hne s
    rw [Game.stage_succ, Game.stage_succ]
    have hlaw : jointLaw (Function.update grimTriggerProfile i (oneShotDefect i)) h s =
        jointLaw grimTriggerProfile h s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        cases h with
        | nil => exact absurd rfl hne
        | cons _ _ => cases s <;> rfl
      · simp [hj]
    rw [hlaw]
    refine FinDist.expect_congr _ fun a => ?_
    refine FinDist.expect_congr _ fun s' => ?_
    exact ih (⟨s, a⟩ :: h) (List.cons_ne_nil _ _) s'

/-- Exact discounted payoff of the unilateral one-shot tariff hike `oneShotDefect i`:
`l * 4 + (1 - l) * ((1 - π) * coopValue α l + π)`. -/
theorem oneShotDefect_discounted_coop (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (i : Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted ((tariffGame α π hα0 hα1 hπ0 hπ1).stream .coop
        (Function.update grimTriggerProfile i (oneShotDefect i)) i) l =
      l * 4 + (1 - l) * ((1 - (π : ℝ)) * coopValue (α : ℝ) l + (π : ℝ)) := by
  let G := tariffGame α π hα0 hα1 hπ0 hπ1
  let τ := Function.update grimTriggerProfile i (oneShotDefect i)
  have hlaw0 : jointLaw τ [] .coop =
      FinDist.pure (fun j : Player => decide (j = i)) := by
    have hprod : jointLaw τ [] .coop =
        FinDist.productD (fun j : Player => FinDist.pure (decide (j = i))) := by
      unfold jointLaw
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [τ, oneShotDefect]
      · simp [τ, hj, grimTriggerProfile]
    rw [hprod, FinDist.productD_pure]
  rw [StochasticBellman.discounted_eq_one_step
    (B := G.payoffBound) (fun t => G.abs_stream_le_payoffBound .coop τ i t) hl0 (le_of_lt hl1)]
  have h0 : G.stream .coop τ i 0 = 4 := by
    unfold Game.stream Game.stage
    rw [hlaw0, FinDist.expect_pure]
    cases i <;> simp [G, tariffGame, Game.ofRat, tariffPayoff, pdPayoff]
  have htail : tail (G.stream .coop τ i) =
      fun t => (1 - (π : ℝ)) * G.stream .coop grimTriggerProfile i t + (π : ℝ) * 1 := by
    funext t
    unfold tail Game.stream
    rw [Game.stage_succ, hlaw0, FinDist.expect_pure]
    have htr : G.transition .coop (fun j : Player => decide (j = i)) =
        monitorDist π hπ0 hπ1 := by
      cases i <;> simp [G, tariffGame, Game.ofRat, tariffTransition]
    rw [htr, expect_monitorDist]
    rw [oneShotDefect_stage_nonempty G i t _ (List.cons_ne_nil _ _) .coop,
      oneShotDefect_stage_nonempty G i t _ (List.cons_ne_nil _ _) .tariffWar,
      grimTrigger_stage_history_indep G i t _ [] .coop,
      grimTrigger_stage_tariffWar α π hα0 hα1 hπ0 hπ1 i t _]
  rw [h0, htail,
    discounted_affine_one (fun t => G.abs_stream_le_payoffBound .coop grimTriggerProfile i t)
      hl0 hl1,
    grimTrigger_discounted_coop α π hα0 hα1 hπ0 hπ1 i hl0 hl1]

/-! ## Bellman Verification and Exact Patience Threshold Theorem -/

lemma mdpJointLaw_grim (i : Player) (s : State) (a : Bool) :
    Game.mdpJointLaw (grimPhaseProfile.opponents i) s () a =
      FinDist.pure (fun j : Player =>
        if j = i then a else match s with | .coop => false | .tariffWar => true) := by
  have h : Game.mdpJointLaw (grimPhaseProfile.opponents i) s () a =
      FinDist.productD (fun j : Player =>
        FinDist.pure (if j = i then a
          else match s with | .coop => false | .tariffWar => true)) := by
    unfold Game.mdpJointLaw
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      ext x
      simp [FinDist.pure]
    · cases s <;>
        (ext x; simp [hj, Game.PhaseProfile.opponents, grimPhaseProfile,
          grimTriggerProfile, FinDist.pure])
  rw [h, FinDist.productD_pure]
  ext b
  unfold FinDist.pure
  dsimp only
  split_ifs <;> first | rfl | contradiction

/-- Bellman superharmonic value table: `coopValue α l` at `coop` and `1` at `tariffWar`. -/
def coopBellmanTable (α l : ℝ) : State × Unit → ℝ
  | (.coop, _) => coopValue α l
  | (.tariffWar, _) => 1

/-- Bellman superharmonicity of `coopBellmanTable` whenever `l ≤ (1 - l) * (2π - 3α)`. -/
theorem coopBellmanTable_superharmonic (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (i : Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hPatience : l ≤ (1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ))) (x : State × Unit) :
    l * StochasticBellman.bellman
        ((tariffGame α π hα0 hα1 hπ0 hπ1).onePlayerMDP i id (grimPhaseProfile.opponents i))
        (StochasticBellman.betaNNRealOfLambda l (le_of_lt hl1))
        (fun y => (1 / l) * coopBellmanTable (α : ℝ) l y) x ≤
      coopBellmanTable (α : ℝ) l x := by
  classical
  have hαr : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα0
  have hden : 0 < l + (1 - l) * (α : ℝ) := by
    have : 0 ≤ (1 - l) * (α : ℝ) := mul_nonneg (by linarith) hαr
    linarith
  have hne : l + (1 - l) * (α : ℝ) ≠ 0 := ne_of_gt hden
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman _ hl0 (le_of_lt hl1)]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le (((tariffGame α π hα0 hα1 hπ0 hπ1).onePlayerMDP i id _).available x) _
    fun act hact => ?_
  rcases x with ⟨s, u⟩
  cases u
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore _ l _ (s, ()) (⟨s, a⟩ : Σ s', Action s' i) ≤ _
  unfold StochasticBellman.normalizedScore
  rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
  unfold Game.mdpReward Game.mdpTransition
  rw [mdpJointLaw_grim, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_map]
  cases s with
  | coop =>
    cases a with
    | false =>
      have hpay : ((tariffGame α π hα0 hα1 hπ0 hπ1).stageGame .coop).payoff i
          (fun j : Player => if j = i then false else false) = 3 := by
        cases i <;> simp [tariffGame, Game.ofRat, tariffPayoff, pdPayoff]
      have htr : (tariffGame α π hα0 hα1 hπ0 hπ1).transition .coop
          (fun j : Player => if j = i then false else false) = monitorDist α hα0 hα1 := by
        cases i <;> simp [tariffGame, Game.ofRat, tariffTransition]
      rw [hpay, htr, expect_monitorDist]
      simp only [coopBellmanTable, coopValue]
      have hEq : l * 3 + (1 - l) * ((1 - (α : ℝ)) * (1 + 2 * l / (l + (1 - l) * (α : ℝ))) +
          (α : ℝ) * 1) = 1 + 2 * l / (l + (1 - l) * (α : ℝ)) := by
        field_simp [hne]
        ring
      linarith
    | true =>
      have hpay : ((tariffGame α π hα0 hα1 hπ0 hπ1).stageGame .coop).payoff i
          (fun j : Player => if j = i then true else false) = 4 := by
        cases i <;> simp [tariffGame, Game.ofRat, tariffPayoff, pdPayoff]
      have htr : (tariffGame α π hα0 hα1 hπ0 hπ1).transition .coop
          (fun j : Player => if j = i then true else false) = monitorDist π hπ0 hπ1 := by
        cases i <;> simp [tariffGame, Game.ofRat, tariffTransition]
      rw [hpay, htr, expect_monitorDist]
      simp only [coopBellmanTable, coopValue]
      have hdiff : (1 + 2 * l / (l + (1 - l) * (α : ℝ))) -
          (l * 4 + (1 - l) * ((1 - (π : ℝ)) * (1 + 2 * l / (l + (1 - l) * (α : ℝ))) +
            (π : ℝ) * 1)) =
          l * ((1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ)) - l) / (l + (1 - l) * (α : ℝ)) := by
        field_simp [hne]
        ring
      have hnn : 0 ≤ l * ((1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ)) - l) /
          (l + (1 - l) * (α : ℝ)) :=
        div_nonneg (mul_nonneg (le_of_lt hl0) (by linarith)) (le_of_lt hden)
      linarith
  | tariffWar =>
    cases a with
    | false =>
      have hpay : ((tariffGame α π hα0 hα1 hπ0 hπ1).stageGame .tariffWar).payoff i
          (fun j : Player => if j = i then false else true) = 0 := by
        cases i <;> simp [tariffGame, Game.ofRat, tariffPayoff, pdPayoff]
      have htr : (tariffGame α π hα0 hα1 hπ0 hπ1).transition .tariffWar
          (fun j : Player => if j = i then false else true) = FinDist.pure .tariffWar := rfl
      rw [hpay, htr, FinDist.expect_pure]
      simp only [coopBellmanTable]
      linarith
    | true =>
      have hpay : ((tariffGame α π hα0 hα1 hπ0 hπ1).stageGame .tariffWar).payoff i
          (fun j : Player => if j = i then true else true) = 1 := by
        cases i <;> simp [tariffGame, Game.ofRat, tariffPayoff, pdPayoff]
      have htr : (tariffGame α π hα0 hα1 hπ0 hπ1).transition .tariffWar
          (fun j : Player => if j = i then true else true) = FinDist.pure .tariffWar := rfl
      rw [hpay, htr, FinDist.expect_pure]
      simp only [coopBellmanTable]
      linarith

/-- **General Green--Porter / Bagwell--Staiger Patience Threshold Theorem:**
Under false-alarm probability `α ∈ [0, 1]`, detection probability `π ∈ [0, 1]`, and first-stage
weight `l ∈ (0, 1)`, `grimTriggerProfile` is a discounted Nash equilibrium at `coop` over *all*
arbitrary history-dependent behavioral strategies **if and only if**
`l ≤ (1 - l) * (2 * π - 3 * α)`. -/
theorem grimTrigger_equilibrium_iff (α π : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsDiscountedNash (tariffGame α π hα0 hα1 hπ0 hπ1) l .coop grimTriggerProfile ↔
      l ≤ (1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ)) := by
  have hαr : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα0
  have hden : 0 < l + (1 - l) * (α : ℝ) := by
    have : 0 ≤ (1 - l) * (α : ℝ) := mul_nonneg (by linarith) hαr
    linarith
  have hne : l + (1 - l) * (α : ℝ) ≠ 0 := ne_of_gt hden
  rw [isDiscountedNash_iff_update]
  constructor
  · intro hNash
    have hdev := hNash .countryA (oneShotDefect .countryA)
    rw [oneShotDefect_discounted_coop α π hα0 hα1 hπ0 hπ1 .countryA hl0 hl1,
      grimTrigger_discounted_coop α π hα0 hα1 hπ0 hπ1 .countryA hl0 hl1] at hdev
    have hdiff : coopValue (α : ℝ) l -
        (l * 4 + (1 - l) * ((1 - (π : ℝ)) * coopValue (α : ℝ) l + (π : ℝ))) =
        l * ((1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ)) - l) / (l + (1 - l) * (α : ℝ)) := by
      unfold coopValue
      field_simp [hne]
      ring
    have hnn : 0 ≤ l * ((1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ)) - l) /
        (l + (1 - l) * (α : ℝ)) := by linarith
    have hnum : 0 ≤ l * ((1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ)) - l) :=
      (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => by linarith)
    have hfac : 0 ≤ (1 - l) * (2 * (π : ℝ) - 3 * (α : ℝ)) - l := by nlinarith
    linarith
  · intro hPat i ρ
    rw [grimTrigger_discounted_coop α π hα0 hα1 hπ0 hπ1 i hl0 hl1]
    have hbell := (tariffGame α π hα0 hα1 hπ0 hπ1).discounted_le_of_bellman_superharmonic
      (phaseOf := fun _ => ()) (stepPhase := id) (fun _ _ => rfl)
      (grimTrigger_opponentsFactor i) ρ hl0 (le_of_lt hl1)
      (coopBellmanTable_superharmonic α π hα0 hα1 hπ0 hπ1 i hl0 hl1 hPat) .coop
    simpa [coopBellmanTable] using hbell

/-! ## Concrete Rational Witnesses (`α = 1/10`, `π = 9/10`, `l* = 3/5`, `β* = 2/5`) -/

/-- Exact patience threshold for `witnessTariffGame` (`α = 1/10`, `π = 9/10`):
cooperation is supported iff `l ≤ 3/5` (equivalently `2/5 ≤ betaOfLambda l`). -/
theorem witness_patience_threshold_iff {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsDiscountedNash witnessTariffGame l .coop grimTriggerProfile ↔ l ≤ 3 / 5 := by
  rw [witnessTariffGame, grimTrigger_equilibrium_iff _ _ _ _ _ _ hl0 hl1]
  push_cast
  constructor <;> intro h <;> linarith

/-- Equivalent continuation-discount form: cooperation is supported iff `2/5 ≤ betaOfLambda l`. -/
theorem witness_beta_threshold_iff {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsDiscountedNash witnessTariffGame l .coop grimTriggerProfile ↔
      2 / 5 ≤ betaOfLambda l := by
  rw [witness_patience_threshold_iff hl0 hl1, betaOfLambda]
  constructor <;> intro h <;> linarith

/-- **Headline Tariff-War Monitoring Witness Theorem (`α = 1/10`, `π = 9/10`):**
1. At `l = 1/2 ≤ 3/5` (`β = 1/2 ≥ 2/5`): `grimTriggerProfile` IS a full discounted Nash
   equilibrium delivering cooperative value `31/11` (strictly exceeding tariff-war payoff `1`).
2. At `l = 3/4 > 3/5` (`β = 1/4 < 2/5`): cooperation fails — `grimTriggerProfile` pays `91/31`,
   while `oneShotDefect` achieves `409/124` (strict unilateral gain `+45/124`). -/
theorem witness_tariff_monitoring :
    IsDiscountedNash witnessTariffGame (1 / 2) .coop grimTriggerProfile ∧
    discounted (witnessTariffGame.stream .coop grimTriggerProfile .countryA) (1 / 2) = 31 / 11 ∧
    ¬ IsDiscountedNash witnessTariffGame (3 / 4) .coop grimTriggerProfile ∧
    discounted (witnessTariffGame.stream .coop grimTriggerProfile .countryA) (3 / 4) = 91 / 31 ∧
    discounted (witnessTariffGame.stream .coop
      (Function.update grimTriggerProfile .countryA (oneShotDefect .countryA)) .countryA)
      (3 / 4) = 409 / 124 ∧
    (91 / 31 : ℝ) + 45 / 124 = 409 / 124 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · exact (witness_patience_threshold_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  · rw [witnessTariffGame, grimTrigger_discounted_coop _ _ _ _ _ _ .countryA
      (by norm_num) (by norm_num)]
    norm_num [coopValue]
  · rw [witness_patience_threshold_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [witnessTariffGame, grimTrigger_discounted_coop _ _ _ _ _ _ .countryA
      (by norm_num) (by norm_num)]
    norm_num [coopValue]
  · rw [witnessTariffGame, oneShotDefect_discounted_coop _ _ _ _ _ _ .countryA
      (by norm_num) (by norm_num)]
    norm_num [coopValue]

end Uniform.Examples.TariffWarMonitoring
