/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase11.GrimTriggerCE

/-!
# Phase 11 (Track B.4): Private-Signal Autonomous Correlation Devices & Public-vs-Private Gap

Formalizes the true private-signal autonomous correlation model of Solan--Vieille (2002)
on `Uniform.MathEconLib991.Game` and proves the exact structural separation from Phase 10's
public `CorrelationDevice`:

1. **Private-Signal Correlation Devices (`PrivateCorrelationDevice A`):**
   - Each player `i : I` has a private signal space `M i`, with joint lottery
     `law : FinDist (∀ i, M i)` and private recommendation `recommend i : M i → Strategy A i`.
   - Crucially, a unilateral deviation `δ : D.M i → Strategy A i` observes **only** player `i`'s
     own private signal `m i` (not opponents' private signals `m j` for `j ≠ i`).
   - Exact linearity for Cesàro averages, normalized discounted sums, unnormalized `1 / λ`
     discount scaling guard (`unnormalizedDiscounted_privateStream`), Abel/Cesàro transfer
     (`privateCorrelatedDelivers_average_to_discounted`), and embedding of every Phase 10
     public `CorrelationDevice` (`isUniformPrivateCorrelatedEquilibriumPayoff_of_public`).
2. **Universal `n`-Player Stage-Autonomous Correlated Grim-Trigger Folk Theorem:**
   - For **any** finite `n`-player stochastic game `G` on an arbitrary state graph, once player `i`
     commits the first unilateral deviation from a pure plan `π` (detection lag = 1 stage),
     the opponent coalition `I \ {i}` executes a jointly correlated Mertens--Neyman punishment
     strategy `pun_corr i : Strategy (coalitionGameAct A i) 1` from `CorrelatedMinmax`.
   - `stageAutonomous_nPlayer_grimTrigger_folk` proves that every uniform pure plan `π`
     satisfying one-step individual rationality against the unique correlated minmax `vMinmax`
     (`existsUnique_correlatedMinmax`) is uniformly deliverable and `ε`-incentive-compatible
     under both Cesàro averages and normalized `λ`-discounted payoffs (with explicit `1 / λ`
     scaling).
3. **Kernel-Verified Strict Separation (`1 / 2 < 3 / 4`) Between Public & Private Minmax:**
   - `threePlayerMinmaxGapGame` is a 3-player, 1-state binary-action stochastic game where:
     * `threePlayerMinmaxGapGame_private_holds_half`: a 2-signal `PrivateCorrelationDevice`
       (players `1, 2` secretly coordinate `50% (false, false) + 50% (true, true)` while player
       `0` receives a trivial `Unit` signal) holds player `0` to `≤ 1 / 2` at every stage,
       horizon, and discount factor.
     * `threePlayerMinmaxGapGame_public_allows_three_quarters`: under **every** Phase 10 public
       `CorrelationDevice D`, because player `0` observes `ω : D.Ω` and players `1, 2` act
       independently conditional on `ω`, player `0` has a signal-contingent deviation
       achieving `≥ 3 / 4` at every stage, horizon, and discount factor.
     * `public_vs_private_correlated_minmax_strict_gap`: packages the strict gap `1 / 2 < 3 / 4`,
       proving why Phase 10's public `CorrelationDevice` cannot enforce `n ≥ 3`-player
       correlated minmax punishment (making the general `n ≥ 3` non-absorbing case of
       `SolanVieille2002CorrelatedEqStmt` equivalent to the famous open problem of multiplayer
       public-correlated/Nash uniform equilibrium).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false

open Finset
open scoped Classical
open Uniform.MathEconLib991
open Uniform.Phase10.MertensNeyman1981
open Uniform.Phase10.SolanVieille2002CE
open Uniform.Phase11.MatrixMinmax
open Uniform.Phase11.MertensNeymanProof
open Uniform.Phase11.CorrelatedMinmax
open Uniform.Phase11.CommunicatingComponents
open Uniform.Phase11.GrimTriggerCE

namespace Uniform.Phase11.AutonomousDevice

/-! ## Section 1: Private-Signal Correlation Devices & Exact Linearity -/

section PrivateDevice

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- A finite private-signal correlation device over a finite stochastic game `Game A`:
each player `i` receives a private signal `m i : M i` drawn from a joint distribution
`law : FinDist (∀ i, M i)` and follows `recommend i (m i) : Strategy A i`. -/
structure PrivateCorrelationDevice (A : S → I → Type) [∀ s i, Fintype (A s i)] where
  /-- Private signal space for each player `i`. -/
  M : I → Type
  /-- Finiteness of each player's private signal space. -/
  [fintypeM : ∀ i, Fintype (M i)]
  /-- Joint lottery over private signal profiles. -/
  law : FinDist (∀ i, M i)
  /-- Recommended behavioral strategy of player `i` given private signal `m i`. -/
  recommend : ∀ i, M i → Strategy A i

attribute [instance] PrivateCorrelationDevice.fintypeM

/-- Recommended strategy profile induced by a private signal realization `m`. -/
def PrivateCorrelationDevice.profileOf (D : PrivateCorrelationDevice A)
    (m : ∀ i, D.M i) : Profile A :=
  fun i => D.recommend i (m i)

/-- Expected initial-state payoff stream under a private-signal correlation device `D`. -/
def privateStream (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) (t : ℕ) : ℝ :=
  D.law.expect fun m => G.stream s (D.profileOf m) i t

/-- Expected initial-state payoff stream when player `i` deviates via a private-signal-contingent
strategy map `δ : D.M i → Strategy A i` (seeing only `m i`, not opponents' signals `m j`). -/
def privateDevStream (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) (δ : D.M i → Strategy A i) (t : ℕ) : ℝ :=
  D.law.expect fun m => G.stream s (Function.update (D.profileOf m) i (δ (m i))) i t

lemma abs_privateStream_le_payoffBound (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) (t : ℕ) :
    |privateStream G D s i t| ≤ G.payoffBound :=
  D.law.abs_expect_le fun m => G.abs_stream_le_payoffBound s (D.profileOf m) i t

lemma abs_privateDevStream_le_payoffBound (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) (δ : D.M i → Strategy A i) (t : ℕ) :
    |privateDevStream G D s i δ t| ≤ G.payoffBound :=
  D.law.abs_expect_le fun m =>
    G.abs_stream_le_payoffBound s (Function.update (D.profileOf m) i (δ (m i))) i t

lemma average_privateStream (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) (n : ℕ) :
    average (privateStream G D s i) n =
      D.law.expect fun m => average (G.stream s (D.profileOf m) i) n :=
  average_expect_finDist D.law (fun m => G.stream s (D.profileOf m) i) n

lemma average_privateDevStream (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) (δ : D.M i → Strategy A i) (n : ℕ) :
    average (privateDevStream G D s i δ) n =
      D.law.expect fun m =>
        average (G.stream s (Function.update (D.profileOf m) i (δ (m i))) i) n :=
  average_expect_finDist D.law
    (fun m => G.stream s (Function.update (D.profileOf m) i (δ (m i))) i) n

lemma discounted_privateStream (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (privateStream G D s i) l =
      D.law.expect fun m => discounted (G.stream s (D.profileOf m) i) l :=
  discounted_expect_finDist D.law (fun m => G.stream s (D.profileOf m) i)
    (fun m t => G.abs_stream_le_payoffBound s (D.profileOf m) i t) hl0 hl1

lemma discounted_privateDevStream (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) (δ : D.M i → Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (privateDevStream G D s i δ) l =
      D.law.expect fun m =>
        discounted (G.stream s (Function.update (D.profileOf m) i (δ (m i))) i) l :=
  discounted_expect_finDist D.law
    (fun m => G.stream s (Function.update (D.profileOf m) i (δ (m i))) i)
    (fun m t => G.abs_stream_le_payoffBound s (Function.update (D.profileOf m) i (δ (m i))) i t)
    hl0 hl1

/-- Explicit `1 / λ` discount scaling guard for private-signal correlated streams. -/
theorem unnormalizedDiscounted_privateStream (G : Game A) (D : PrivateCorrelationDevice A)
    (s : S) (i : I) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    StochasticBellman.unnormalizedDiscounted (privateStream G D s i) (betaOfLambda l) =
      (1 / l) * D.law.expect (fun m => discounted (G.stream s (D.profileOf m) i) l) := by
  rw [StochasticBellman.unnormalizedDiscounted_eq_inv_lambda_mul_discounted _ hl0,
    discounted_privateStream G D s i hl0 hl1]

/-- Private-signal correlated delivery & `ε`-IC under evaluator `E`. -/
def PrivateCorrelatedDelivers (G : Game A) (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ)
    (D : PrivateCorrelationDevice A) : Prop :=
  ∀ s i,
    |E (privateStream G D s i) - v s i| ≤ ε ∧
    ∀ δ : D.M i → Strategy A i,
      E (privateDevStream G D s i δ) ≤ E (privateStream G D s i) + ε

/-- Uniform private-signal correlated equilibrium payoff of `G`. -/
def IsUniformPrivateCorrelatedEquilibriumPayoff (G : Game A) (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (D : PrivateCorrelationDevice A) (N : ℕ) (l₀ : ℝ),
      0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
      (∀ n ≥ N, PrivateCorrelatedDelivers G (fun x => average x n) v ε D) ∧
      (∀ l : ℝ, 0 < l → l ≤ l₀ → PrivateCorrelatedDelivers G (fun x => discounted x l) v ε D)

/-- **Abel/Cesàro Transfer for Private-Signal Devices.** -/
theorem privateCorrelatedDelivers_average_to_discounted
    (G : Game A) (D : PrivateCorrelationDevice A)
    {v : S → I → ℝ} {ε : ℝ} {N : ℕ} (hN : 1 ≤ N) (hε : 0 < ε)
    (havg : ∀ n ≥ N, PrivateCorrelatedDelivers G (fun x => average x n) v ε D) :
    let Bv : ℝ := ∑ s : S, ∑ i : I, |v s i|
    let Btot : ℝ := G.payoffBound + Bv
    let l₀ : ℝ := min (1 / 2) (ε / (4 * ((2 * Btot) * (N : ℝ) ^ 2 + 1)))
    0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        PrivateCorrelatedDelivers G (fun x => discounted x l) v (2 * ε) D := by
  intro Bv Btot l₀
  have hBvnonneg : 0 ≤ Bv :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg (v s i)
  have hBtot : 0 ≤ Btot := add_nonneg G.payoffBound_nonneg hBvnonneg
  have hth := abel_avg_to_disc_l0 (B := Btot) (e := ε) (N := N) hBtot hε hN
  refine ⟨hth.1, hth.2.1, ?_⟩
  intro l hl0 hl_le
  have hl1 : l < 1 := lt_of_le_of_lt hl_le hth.2.1
  have hconstB : ∀ s i, |v s i| ≤ Btot := fun s i => by
    have h := Game.abs_target_le_sum v s i
    dsimp [Btot, Bv]
    linarith [h, G.payoffBound_nonneg]
  have hstreamB : ∀ s i t, |privateStream G D s i t| ≤ Btot := fun s i t =>
    le_trans (abs_privateStream_le_payoffBound G D s i t) (by dsimp [Btot]; linarith)
  have hdevB : ∀ s i δ t, |privateDevStream G D s i δ t| ≤ Btot := fun s i δ t =>
    le_trans (abs_privateDevStream_le_payoffBound G D s i δ t) (by dsimp [Btot]; linarith)
  intro s i
  constructor
  · have hupper : discounted (privateStream G D s i) l ≤
        discounted (fun _ => v s i) l + 2 * ε := by
      refine hth.2.2 (hstreamB s i) (fun _ => hconstB s i) ?_ l hl0 hl_le
      intro n hn
      have hn1 : 1 ≤ n := le_trans hN hn
      have hval := abs_le.mp ((havg n hn s i).1)
      simpa [average_const (v s i) hn1] using
        (show average (privateStream G D s i) n ≤ v s i + ε by linarith)
    have hlower : discounted (fun _ => v s i) l ≤
        discounted (privateStream G D s i) l + 2 * ε := by
      refine hth.2.2 (fun _ => hconstB s i) (hstreamB s i) ?_ l hl0 hl_le
      intro n hn
      have hn1 : 1 ≤ n := le_trans hN hn
      have hval := abs_le.mp ((havg n hn s i).1)
      simpa [average_const (v s i) hn1] using
        (show v s i ≤ average (privateStream G D s i) n + ε by linarith)
    rw [discounted_const (v s i) l hl0 hl1] at hupper hlower
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro δ
    exact hth.2.2 (hdevB s i δ) (hstreamB s i)
      (fun n hn => (havg n hn s i).2 δ) l hl0 hl_le

/-- Embed any Phase 10 public `CorrelationDevice` as a `PrivateCorrelationDevice`
whose private signals are all perfectly correlated copies of `ω : D.Ω`. -/
def PrivateCorrelationDevice.ofPublic (D : CorrelationDevice A) : PrivateCorrelationDevice A where
  M _ := D.Ω
  law := D.law.map (fun ω _ => ω)
  recommend i ω := D.recommend ω i

lemma privateStream_ofPublic (G : Game A) (D : CorrelationDevice A) (s : S) (i : I) :
    privateStream G (PrivateCorrelationDevice.ofPublic D) s i = correlatedStream G D s i := by
  funext t
  unfold privateStream correlatedStream PrivateCorrelationDevice.ofPublic
  dsimp only
  rw [FinDist.expect_map]
  refine FinDist.expect_congr _ fun ω => ?_
  rfl

lemma privateDevStream_ofPublic (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) (δ : D.Ω → Strategy A i) :
    privateDevStream G (PrivateCorrelationDevice.ofPublic D) s i δ =
      correlatedDevStream G D s i δ := by
  funext t
  unfold privateDevStream correlatedDevStream PrivateCorrelationDevice.ofPublic
  dsimp only
  rw [FinDist.expect_map]
  refine FinDist.expect_congr _ fun ω => ?_
  rfl

/-- Every Phase 10 public uniform correlated equilibrium payoff is a private-signal
uniform correlated equilibrium payoff. -/
theorem isUniformPrivateCorrelatedEquilibriumPayoff_of_public
    (G : Game A) {v : S → I → ℝ} (hv : IsUniformCorrelatedEquilibriumPayoff G v) :
    IsUniformPrivateCorrelatedEquilibriumPayoff G v := by
  intro ε hε
  obtain ⟨D, N, l₀, hN, hl0, hl1, havg, hdisc⟩ := hv ε hε
  refine ⟨PrivateCorrelationDevice.ofPublic D, N, l₀, hN, hl0, hl1, ?_, ?_⟩
  · intro n hn s i
    rw [privateStream_ofPublic]
    refine ⟨(havg n hn s i).1, fun δ => ?_⟩
    rw [privateDevStream_ofPublic G D s i δ]
    exact (havg n hn s i).2 δ
  · intro l hlpos hlle s i
    rw [privateStream_ofPublic]
    refine ⟨(hdisc l hlpos hlle s i).1, fun δ => ?_⟩
    rw [privateDevStream_ofPublic G D s i δ]
    exact (hdisc l hlpos hlle s i).2 δ

end PrivateDevice

/-! ## Section 2: Universal `n`-Player Stage-Autonomous Correlated Grim-Trigger Folk Theorem -/

section StageAutonomousNPlayer

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Map any `n`-player history of `A` into a 2-player history of `coalitionGameAct A i`. -/
def toCoalHistN (i : I) (h : History A) : History (coalitionGameAct A i) :=
  h.map fun x => ⟨x.1, twoAct (A := coalitionGameAct A i) (x.2 i) (fun j => x.2 j.1)⟩

/-- Map a 2-player history of `coalitionGameAct A i` back to an `n`-player history of `A`. -/
def fromCoalHistN (i : I) (h : History (coalitionGameAct A i)) : History A :=
  h.map fun x => ⟨x.1, combineCoalitionAct i (x.2 0) (x.2 1)⟩

lemma fromCoalHistN_toCoalHistN (i : I) (h : History A) :
    fromCoalHistN i (toCoalHistN i h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp only [toCoalHistN, fromCoalHistN, List.map_cons]
    refine congrArg₂ List.cons (Sigma.ext rfl (heq_of_eq ?_)) ih
    funext j
    dsimp only [combineCoalitionAct]
    split_ifs with hj
    · subst hj; simp [twoAct]
    · simp [twoAct]

lemma toCoalHistN_fromCoalHistN (i : I) (h : History (coalitionGameAct A i)) :
    toCoalHistN i (fromCoalHistN i h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp only [toCoalHistN, fromCoalHistN, List.map_cons]
    refine congrArg₂ List.cons (Sigma.ext rfl (heq_of_eq ?_)) ih
    funext k
    fin_cases k
    · change combineCoalitionAct i (a 0) (a 1) i = a 0
      simp [combineCoalitionAct]
    · funext j
      change combineCoalitionAct i (a 0) (a 1) j.1 = a 1 j
      simp [combineCoalitionAct, j.2]

/-- Extract the post-detection continuation strategy of deviator `i` as a Player `0`
strategy in `coalitionGame G i`. -/
def coalPostDev (i : I) (h_det : History A) (τ : Strategy A i) :
    Strategy (coalitionGameAct A i) 0 :=
  fun u s => τ (fromCoalHistN i u ++ h_det) s

/-- Stage-`t` expected payoff for player `i` under a stage-autonomous correlated grim-trigger
device `(π, pun_corr)` when player `i` plays deviation `τ : Strategy A i`:
- While `firstDeviator π h = none`, opponents `j ≠ i` play the pure plan `π h s j`.
- Once `firstDeviator π h = some i` (explicit detection lag = 1 stage), the opponent
  coalition `I \ {i}` plays the **jointly correlated** punishment distribution
  `pun_corr i (toCoalHistN i (punishSuffix π h)) s : FinDist (CoalitionAct A s i)`
  independently of player `i`'s action `τ h s`. -/
def stageAutoDevStage (G : Game A) (π : PurePlan A)
    (pun_corr : ∀ k : I, Strategy (coalitionGameAct A k) 1)
    (i : I) (τ : Strategy A i) : ℕ → History A → S → ℝ
  | 0, h, s =>
      match firstDeviator π h with
      | some d =>
          if d = i then
            (τ h s).expect fun a_i =>
              (pun_corr i (toCoalHistN i (punishSuffix π h)) s).expect fun a_opp =>
                (G.stageGame s).payoff i (combineCoalitionAct i a_i a_opp)
          else
            (τ h s).expect fun a_i =>
              (G.stageGame s).payoff i (Function.update (π h s) i a_i)
      | none =>
          (τ h s).expect fun a_i =>
            (G.stageGame s).payoff i (Function.update (π h s) i a_i)
  | t + 1, h, s =>
      match firstDeviator π h with
      | some d =>
          if d = i then
            (τ h s).expect fun a_i =>
              (pun_corr i (toCoalHistN i (punishSuffix π h)) s).expect fun a_opp =>
                let a := combineCoalitionAct i a_i a_opp
                (G.transition s a).expect fun s' =>
                  stageAutoDevStage G π pun_corr i τ t (⟨s, a⟩ :: h) s'
          else
            (τ h s).expect fun a_i =>
              let a := Function.update (π h s) i a_i
              (G.transition s a).expect fun s' =>
                stageAutoDevStage G π pun_corr i τ t (⟨s, a⟩ :: h) s'
      | none =>
          (τ h s).expect fun a_i =>
            let a := Function.update (π h s) i a_i
            (G.transition s a).expect fun s' =>
              stageAutoDevStage G π pun_corr i τ t (⟨s, a⟩ :: h) s'

/-- Initial-state payoff stream under the stage-autonomous correlated grim-trigger device. -/
def stageAutoDevStream (G : Game A) (π : PurePlan A)
    (pun_corr : ∀ k : I, Strategy (coalitionGameAct A k) 1)
    (s : S) (i : I) (τ : Strategy A i) (t : ℕ) : ℝ :=
  stageAutoDevStage G π pun_corr i τ t [] s

lemma abs_stageAutoDevStage_le_payoffBound (G : Game A) (π : PurePlan A)
    (pun_corr : ∀ k : I, Strategy (coalitionGameAct A k) 1)
    (i : I) (τ : Strategy A i) :
    ∀ (t : ℕ) (h : History A) (s : S),
      |stageAutoDevStage G π pun_corr i τ t h s| ≤ G.payoffBound
  | 0, h, s => by
    unfold stageAutoDevStage
    cases firstDeviator π h with
    | none =>
      exact (τ h s).abs_expect_le fun a_i => G.abs_payoff_le_payoffBound i s _
    | some d =>
      dsimp only
      split_ifs
      · exact (τ h s).abs_expect_le fun a_i =>
          (pun_corr i _ s).abs_expect_le fun a_opp => G.abs_payoff_le_payoffBound i s _
      · exact (τ h s).abs_expect_le fun a_i => G.abs_payoff_le_payoffBound i s _
  | t + 1, h, s => by
    unfold stageAutoDevStage
    cases firstDeviator π h with
    | none =>
      exact (τ h s).abs_expect_le fun a_i =>
        (G.transition s _).abs_expect_le fun s' =>
          abs_stageAutoDevStage_le_payoffBound G π pun_corr i τ t _ s'
    | some d =>
      dsimp only
      split_ifs
      · exact (τ h s).abs_expect_le fun a_i =>
          (pun_corr i _ s).abs_expect_le fun a_opp =>
            (G.transition s _).abs_expect_le fun s' =>
              abs_stageAutoDevStage_le_payoffBound G π pun_corr i τ t _ s'
      · exact (τ h s).abs_expect_le fun a_i =>
          (G.transition s _).abs_expect_le fun s' =>
            abs_stageAutoDevStage_le_payoffBound G π pun_corr i τ t _ s'

/-- On-path (when player `i` follows `π` and `firstDeviator π h = none`), the stage-autonomous
device executes the exact pure plan `pureProfile π`. -/
lemma stageAutoDevStage_onPath (G : Game A) (π : PurePlan A)
    (pun_corr : ∀ k : I, Strategy (coalitionGameAct A k) 1) (i : I) :
    ∀ (t : ℕ) (h : History A) (s : S),
      firstDeviator π h = none →
      stageAutoDevStage G π pun_corr i (pureProfile π i) t h s =
        G.stage (pureProfile π) i t h s
  | 0, h, s, hh => by
    unfold stageAutoDevStage Game.stage
    rw [hh, jointLaw_pureProfile, FinDist.expect_pure]
    change (FinDist.pure (π h s i)).expect _ = _
    rw [FinDist.expect_pure]
    simp [Function.update_eq_self]
  | t + 1, h, s, hh => by
    unfold stageAutoDevStage Game.stage
    rw [hh, jointLaw_pureProfile, FinDist.expect_pure]
    change (FinDist.pure (π h s i)).expect _ = _
    rw [FinDist.expect_pure]
    simp only [Function.update_eq_self]
    refine FinDist.expect_congr _ fun s' => ?_
    exact stageAutoDevStage_onPath G π pun_corr i t (⟨s, π h s⟩ :: h) s'
      (firstDeviator_cons_onPath π hh s)

/-- Post-detection (after `firstDeviator π h_det = some i` and `punishSuffix π h_det = []`),
the stage-autonomous continuation payoff equals the exact 2-player zero-sum `coalitionGame G i`
payoff against the correlated punishment strategy `pun_corr i`. -/
lemma stageAutoDevStage_postDev (G : Game A) (π : PurePlan A)
    (pun_corr : ∀ k : I, Strategy (coalitionGameAct A k) 1)
    (i : I) (τ : Strategy A i) {h_det : History A}
    (hdet1 : firstDeviator π h_det = some i)
    (hdet2 : punishSuffix π h_det = []) :
    ∀ (t : ℕ) (u : History A) (s : S),
      stageAutoDevStage G π pun_corr i τ t (u ++ h_det) s =
        (coalitionGame G i).stage (twoPlayerProfile (coalPostDev i h_det τ) (pun_corr i))
          0 t (toCoalHistN i u) s
  | 0, u, s => by
    have hfd : firstDeviator π (u ++ h_det) = some i :=
      firstDeviator_append_some π hdet1 u
    have hsuf : punishSuffix π (u ++ h_det) = u :=
      punishSuffix_append_some π hdet1 hdet2 u
    unfold stageAutoDevStage Game.stage
    simp only [hfd, hsuf, ↓reduceIte]
    rw [expect_jointLaw_twoPlayer]
    have htwo : ∀ (a₀ : A s i) (a₁ : CoalitionAct A s i),
        ((coalitionGame G i).stageGame s).payoff 0
          (twoAct (A := coalitionGameAct A i) a₀ a₁) =
        (G.stageGame s).payoff i (combineCoalitionAct i a₀ a₁) := fun _ _ => rfl
    simp_rw [htwo]
    rw [← expect_comm_matrix
      (B := fun (a₀ : A s i) (a₁ : CoalitionAct A s i) =>
        (G.stageGame s).payoff i (combineCoalitionAct i a₀ a₁))
      (coalPostDev i h_det τ (toCoalHistN i u) s) (pun_corr i (toCoalHistN i u) s)]
    simp only [coalPostDev, fromCoalHistN_toCoalHistN]
  | t + 1, u, s => by
    have hfd : firstDeviator π (u ++ h_det) = some i :=
      firstDeviator_append_some π hdet1 u
    have hsuf : punishSuffix π (u ++ h_det) = u :=
      punishSuffix_append_some π hdet1 hdet2 u
    unfold stageAutoDevStage Game.stage
    simp only [hfd, hsuf, ↓reduceIte]
    rw [expect_jointLaw_twoPlayer]
    have htwo : ∀ (a₀ : A s i) (a₁ : CoalitionAct A s i),
        ((coalitionGame G i).transition s (twoAct (A := coalitionGameAct A i) a₀ a₁)).expect
          (fun s' => (coalitionGame G i).stage
            (twoPlayerProfile (coalPostDev i h_det τ) (pun_corr i)) 0 t
            (⟨s, twoAct (A := coalitionGameAct A i) a₀ a₁⟩ :: toCoalHistN i u) s') =
        (G.transition s (combineCoalitionAct i a₀ a₁)).expect
          (fun s' => (coalitionGame G i).stage
            (twoPlayerProfile (coalPostDev i h_det τ) (pun_corr i)) 0 t
            (⟨s, twoAct (A := coalitionGameAct A i) a₀ a₁⟩ :: toCoalHistN i u) s') :=
      fun _ _ => rfl
    simp_rw [htwo]
    rw [← expect_comm_matrix
      (B := fun (a₀ : A s i) (a₁ : CoalitionAct A s i) =>
        (G.transition s (combineCoalitionAct i a₀ a₁)).expect fun s' =>
          (coalitionGame G i).stage
            (twoPlayerProfile (coalPostDev i h_det τ) (pun_corr i)) 0 t
            (⟨s, twoAct (A := coalitionGameAct A i) a₀ a₁⟩ :: toCoalHistN i u) s')
      (coalPostDev i h_det τ (toCoalHistN i u) s) (pun_corr i (toCoalHistN i u) s)]
    simp only [coalPostDev, fromCoalHistN_toCoalHistN]
    refine FinDist.expect_congr _ fun a_i => FinDist.expect_congr _ fun a_opp => ?_
    refine FinDist.expect_congr _ fun s' => ?_
    have hcons : (⟨s, combineCoalitionAct i a_i a_opp⟩ :: (u ++ h_det)) =
        ((⟨s, combineCoalitionAct i a_i a_opp⟩ :: u) ++ h_det) := rfl
    rw [hcons, stageAutoDevStage_postDev G π pun_corr i τ hdet1 hdet2 t
      (⟨s, combineCoalitionAct i a_i a_opp⟩ :: u) s']
    congr 1
    simp only [toCoalHistN, List.map_cons]
    refine congrArg (· :: toCoalHistN i u) (Sigma.ext rfl (heq_of_eq ?_))
    funext k
    fin_cases k
    · change combineCoalitionAct i a_i a_opp i = a_i
      simp [combineCoalitionAct]
    · funext j
      change combineCoalitionAct i a_i a_opp j.1 = a_opp j
      simp [combineCoalitionAct, j.2]

/-- Core inductive Cesàro upper bound for stage-autonomous correlated grim-trigger punishment
with explicit detection lag = 1 stage (for arbitrary `n`-player finite games `G`). -/
lemma sum_stage_stageAuto_dev_le (G : Game A) (π : PurePlan A)
    (pun_corr : ∀ k : I, Strategy (coalitionGameAct A k) 1)
    (v w_pun : S → I → ℝ) (i : I) (τ : Strategy A i)
    {B δ : ℝ} {N_play N_pun : ℕ}
    (hBG : G.payoffBound ≤ B) (hB0 : 0 ≤ B)
    (hBv : ∀ s, |v s i| ≤ B) (hδ : 0 ≤ δ)
    (hPlay : ∀ (h : History A) (s : S), firstDeviator π h = none →
      ∀ n ≥ N_play, |average (fun t => G.stage (pureProfile π) i t h s) n - v s i| ≤ δ)
    (hIR : IsOneStepIR G π v w_pun)
    (hPun : ∀ (s : S) (n : ℕ), N_pun ≤ n → ∀ τ₀ : Strategy (coalitionGameAct A i) 0,
      average ((coalitionGame G i).stream s (twoPlayerProfile τ₀ (pun_corr i)) 0) n ≤
        w_pun s i + δ) :
    ∀ (n : ℕ) (h : History A), firstDeviator π h = none → ∀ (s : S),
      (∑ t ∈ Finset.range n, stageAutoDevStage G π pun_corr i τ t h s) ≤
        (∑ t ∈ Finset.range n, G.stage (pureProfile π) i t h s) +
          2 * (n : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro h _ s
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    positivity
  | succ n ih =>
    intro h hh s
    have hstep : ∀ t : ℕ,
        stageAutoDevStage G π pun_corr i τ (t + 1) h s =
          (τ h s).expect fun b =>
            (G.transition s (Function.update (π h s) i b)).expect fun s' =>
              stageAutoDevStage G π pun_corr i τ t
                (⟨s, Function.update (π h s) i b⟩ :: h) s' := fun t => by
      simp only [stageAutoDevStage, hh]
    rw [Finset.sum_range_succ']
    simp_rw [hstep]
    have h0 : stageAutoDevStage G π pun_corr i τ 0 h s =
        (τ h s).expect fun b =>
          (G.stageGame s).payoff i (Function.update (π h s) i b) := by
      unfold stageAutoDevStage
      rw [hh]
    rw [h0]
    have hsum_comm :
        (∑ t ∈ Finset.range n,
          (τ h s).expect fun b =>
            (G.transition s (Function.update (π h s) i b)).expect fun s' =>
              stageAutoDevStage G π pun_corr i τ t
                (⟨s, Function.update (π h s) i b⟩ :: h) s') =
        (τ h s).expect fun b =>
          (G.transition s (Function.update (π h s) i b)).expect fun s' =>
            ∑ t ∈ Finset.range n,
              stageAutoDevStage G π pun_corr i τ t
                (⟨s, Function.update (π h s) i b⟩ :: h) s' := by
      have h1 : ∀ (d : FinDist (A s i)) (g : ℕ → A s i → ℝ),
          (∑ t ∈ Finset.range n, d.expect (g t)) =
            d.expect (fun b => ∑ t ∈ Finset.range n, g t b) := by
        intro d g
        unfold FinDist.expect
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      refine FinDist.expect_congr _ fun b => ?_
      unfold FinDist.expect
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_comm, add_comm, ← FinDist.expect_add]
    have hconst :
        (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) +
          2 * ((n + 1 : ℕ) : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ) =
        (τ h s).expect (fun _ =>
          (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) +
            2 * ((n + 1 : ℕ) : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ)) :=
      ((τ h s).expect_const _).symm
    rw [hconst]
    refine (τ h s).expect_mono fun b => ?_
    by_cases hb : b = π h s i
    · -- Case 1: player `i` obeys `π h s i` at this stage!
      subst hb
      simp only [Function.update_eq_self]
      have hrhs_split :
          (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) =
            (G.stageGame s).payoff i (π h s) +
              (G.transition s (π h s)).expect (fun s' =>
                ∑ t ∈ Finset.range n, G.stage (pureProfile π) i t (⟨s, π h s⟩ :: h) s') := by
        rw [sum_range_succ_stage, jointLaw_pureProfile, FinDist.expect_pure, FinDist.expect_pure]
      rw [hrhs_split]
      have hnext_none : firstDeviator π (⟨s, π h s⟩ :: h) = none :=
        firstDeviator_cons_onPath π hh s
      have htail :
          (G.transition s (π h s)).expect (fun s' =>
            ∑ t ∈ Finset.range n,
              stageAutoDevStage G π pun_corr i τ t (⟨s, π h s⟩ :: h) s') ≤
          (G.transition s (π h s)).expect (fun s' =>
            ∑ t ∈ Finset.range n, G.stage (pureProfile π) i t (⟨s, π h s⟩ :: h) s') +
            (2 * (n : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ)) := by
        have hstep' :
            (G.transition s (π h s)).expect (fun s' =>
              ∑ t ∈ Finset.range n,
                stageAutoDevStage G π pun_corr i τ t (⟨s, π h s⟩ :: h) s') ≤
            (G.transition s (π h s)).expect (fun s' =>
              (∑ t ∈ Finset.range n, G.stage (pureProfile π) i t (⟨s, π h s⟩ :: h) s') +
                (2 * (n : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ))) := by
          refine FinDist.expect_mono _ fun s' => ?_
          have hih := ih (⟨s, π h s⟩ :: h) hnext_none s'
          linarith
        simpa only [FinDist.expect_add, FinDist.expect_const] using hstep'
      push_cast at htail ⊢
      linarith
    · -- Case 2: player `i` deviates (`b ≠ π h s i`), detected in 1 stage and punished!
      let h_det : History A := ⟨s, Function.update (π h s) i b⟩ :: h
      have hdet := firstDeviator_cons_dev π hh s i hb
      have hstage0 : (G.stageGame s).payoff i (Function.update (π h s) i b) ≤ B :=
        le_trans (le_abs_self _) (le_trans (G.abs_payoff_le_payoffBound _ _ _) hBG)
      have hpost_exp :
          (G.transition s (Function.update (π h s) i b)).expect (fun s' =>
            ∑ t ∈ Finset.range n, stageAutoDevStage G π pun_corr i τ t h_det s') ≤
          (n : ℝ) * (v s i + δ) + 2 * B * (N_pun : ℝ) := by
        have hconst' : (G.transition s (Function.update (π h s) i b)).expect
            (fun _ => (n : ℝ) * (v s i + δ) + 2 * B * (N_pun : ℝ)) =
            (n : ℝ) * (v s i + δ) + 2 * B * (N_pun : ℝ) :=
          FinDist.expect_const _ _
        rw [← hconst']
        unfold FinDist.expect
        refine Finset.sum_le_sum fun s' _ => ?_
        have hnn := (G.transition s (Function.update (π h s) i b)).nonneg s'
        rcases hnn.eq_or_lt with hz | hpos
        · rw [← hz, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          dsimp only
          have hir : w_pun s' i ≤ v s i := hIR h s i hh b s' hpos
          have hsum_eq :
              (∑ t ∈ Finset.range n, stageAutoDevStage G π pun_corr i τ t h_det s') =
              ∑ t ∈ Finset.range n,
                (coalitionGame G i).stream s'
                  (twoPlayerProfile (coalPostDev i h_det τ) (pun_corr i)) 0 t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            unfold Game.stream
            simpa [h_det, toCoalHistN] using
              stageAutoDevStage_postDev G π pun_corr i τ hdet.1 hdet.2 t [] s'
          rw [hsum_eq]
          by_cases hn_ge : N_pun ≤ n
          · by_cases hn0 : n = 0
            · subst hn0
              simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
              positivity
            · have havg := hPun s' n hn_ge (coalPostDev i h_det τ)
              unfold average at havg
              have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
              have hmul := (div_le_iff₀ hnpos).mp havg
              have h1 : (n : ℝ) * (w_pun s' i + δ) ≤ (n : ℝ) * (v s i + δ) :=
                mul_le_mul_of_nonneg_left (by linarith) hnpos.le
              have h2 : 0 ≤ 2 * B * (N_pun : ℝ) := by positivity
              linarith
          · have hlt : n ≤ N_pun := by omega
            have hcrude :
                (∑ t ∈ Finset.range n,
                  (coalitionGame G i).stream s'
                    (twoPlayerProfile (coalPostDev i h_det τ) (pun_corr i)) 0 t) ≤
                  (n : ℝ) * B := by
              calc _ ≤ ∑ _t ∈ Finset.range n, B := Finset.sum_le_sum fun t _ => by
                    have hbd := abs_stageAutoDevStage_le_payoffBound G π pun_corr i τ t h_det s'
                    have heq_t :
                        stageAutoDevStage G π pun_corr i τ t h_det s' =
                        (coalitionGame G i).stream s'
                          (twoPlayerProfile (coalPostDev i h_det τ) (pun_corr i)) 0 t := by
                      unfold Game.stream
                      simpa [h_det, toCoalHistN] using
                        stageAutoDevStage_postDev G π pun_corr i τ hdet.1 hdet.2 t [] s'
                    rw [← heq_t]
                    exact le_trans (le_abs_self _) (le_trans hbd hBG)
                _ = (n : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
            have hv_lo : -B ≤ v s i := (abs_le.mp (hBv s)).1
            have hleR : (n : ℝ) ≤ (N_pun : ℝ) := by exact_mod_cast hlt
            have h1 : (n : ℝ) * (2 * B) ≤ 2 * B * (N_pun : ℝ) := by nlinarith
            have h2 : (n : ℝ) * B ≤ (n : ℝ) * v s i + (n : ℝ) * (2 * B) := by nlinarith
            have h3 : 0 ≤ (n : ℝ) * δ := by positivity
            linarith
      -- Lower-bound the on-path `(n + 1)`-stage sum `∑_{t < n + 1} G.stage (pureProfile π)`!
      have hon_lo :
          ((n + 1 : ℕ) : ℝ) * (v s i - δ) - 2 * B * (N_play : ℝ) ≤
            ∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s := by
        by_cases hm : N_play ≤ n + 1
        · have havg := hPlay h s hh (n + 1) hm
          have hlo := (abs_le.mp havg).1
          unfold average at hlo
          have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hmul : ((n + 1 : ℕ) : ℝ) * (v s i - δ) ≤
              ∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s := by
            have := (le_div_iff₀ hpos).mp (show v s i - δ ≤
              (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) /
                ((n + 1 : ℕ) : ℝ) by linarith)
            linarith
          have hnn : 0 ≤ 2 * B * (N_play : ℝ) := by positivity
          linarith
        · have hlt : n + 1 ≤ N_play := by omega
          have hcrude :
              -((n + 1 : ℕ) : ℝ) * B ≤
                ∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s := by
            have hsum_lo : ∑ _t ∈ Finset.range (n + 1), (-B) ≤
                ∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s :=
              Finset.sum_le_sum fun t _ =>
                (abs_le.mp (le_trans (G.abs_stage_le_payoffBound (pureProfile π) i t h s) hBG)).1
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lo
            linarith
          have hv_hi : v s i ≤ B := (abs_le.mp (hBv s)).2
          have hleR : ((n + 1 : ℕ) : ℝ) ≤ (N_play : ℝ) := by exact_mod_cast hlt
          have h1 : ((n + 1 : ℕ) : ℝ) * (2 * B) ≤ 2 * B * (N_play : ℝ) := by nlinarith
          have h2 : ((n + 1 : ℕ) : ℝ) * (v s i - δ) ≤ ((n + 1 : ℕ) : ℝ) * B := by
            have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          linarith
      have hv_lo : -B ≤ v s i := (abs_le.mp (hBv s)).1
      push_cast at hon_lo ⊢
      nlinarith

/-- **Universal `n`-Player Stage-Autonomous Correlated Grim-Trigger Folk Theorem:**
In **any** finite `n`-player stochastic game `G` on an arbitrary state graph, let `vMinmax`
be the unique correlated minmax vector (`existsUnique_correlatedMinmax G`). If a pure plan
`π : PurePlan A` uniformly delivers `v` from all on-path histories and satisfies one-step
individual rationality `IsOneStepIR G π v vMinmax`, then for every `ε > 0` there exists a
correlated opponent-coalition punishment family `pun_corr`, a finite horizon `N > 0`, and a
discount threshold `l₀ ∈ (0, 1)` such that:
1. On-path (`τ = pureProfile π i`), the stage-autonomous device delivers `v` within `ε`
   for both Cesàro averages (`n ≥ N`) and normalized discounted payoffs (`0 < l ≤ l₀`),
   preserving the explicit `1 / λ` unnormalized scaling guard.
2. Against **every** unilateral deviation `τ : Strategy A i` of **every** player `i : I`,
   the deviator gains at most `ε` under both Cesàro averages (`n ≥ N`) and normalized
   discounted payoffs (`0 < l ≤ l₀`). -/
theorem stageAutonomous_nPlayer_grimTrigger_folk
    (G : Game A) (π : PurePlan A) (v vMinmax : S → I → ℝ)
    (hMinmax : IsCorrelatedMinmax G vMinmax)
    (hPlay : IsUniformPurePlan G π v)
    (hIR : IsOneStepIR G π v vMinmax) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (pun_corr : ∀ k : I, Strategy (coalitionGameAct A k) 1) (N : ℕ) (l₀ : ℝ),
        0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
        (∀ n ≥ N, ∀ s i,
          |average (stageAutoDevStream G π pun_corr s i (pureProfile π i)) n - v s i| ≤ ε ∧
          ∀ τ : Strategy A i,
            average (stageAutoDevStream G π pun_corr s i τ) n ≤
              average (stageAutoDevStream G π pun_corr s i (pureProfile π i)) n + ε) ∧
        (∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ s i,
          |discounted (stageAutoDevStream G π pun_corr s i (pureProfile π i)) l - v s i| ≤ ε ∧
          ∀ τ : Strategy A i,
            discounted (stageAutoDevStream G π pun_corr s i τ) l ≤
              discounted (stageAutoDevStream G π pun_corr s i (pureProfile π i)) l + ε) := by
  intro ε hε
  -- Work at half tolerance `ε₁ = ε / 2` for Cesàro averages, then transfer via Abel!
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := half_pos hε
  let δ : ℝ := ε₁ / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- Obtain uniform play horizon `N_play` for `π` at tolerance `δ`.
  obtain ⟨N_play, hN_play_pos, hPlay_δ⟩ := hPlay δ hδ
  -- For each player `i`, obtain correlated coalition punishing strategy `pun_corr i`
  -- holding player `i` to `vMinmax s i + δ` uniformly over `s` and `τ₀`.
  have hPunAll : ∀ i : I, ∃ (σ₁ : Strategy (coalitionGameAct A i) 1) (N_i : ℕ),
      0 < N_i ∧ ∀ s (n : ℕ), N_i ≤ n → ∀ τ₀ : Strategy (coalitionGameAct A i) 0,
        average ((coalitionGame G i).stream s (twoPlayerProfile τ₀ σ₁) 0) n ≤
          vMinmax s i + δ := by
    intro i
    obtain ⟨_σ₀, σ₁, N_i, _l_i, hNi_pos, _, _, havg_i, _⟩ := hMinmax i δ hδ
    exact ⟨σ₁, N_i, hNi_pos, fun s n hn τ₀ => (havg_i n hn).2 s τ₀⟩
  choose pun_corr N_pun_i hN_pun_i_pos hPun_i using hPunAll
  let N_pun : ℕ := Finset.univ.sup N_pun_i
  have hPun_unif : ∀ i s (n : ℕ), N_pun ≤ n → ∀ τ₀ : Strategy (coalitionGameAct A i) 0,
      average ((coalitionGame G i).stream s (twoPlayerProfile τ₀ (pun_corr i)) 0) n ≤
        vMinmax s i + δ := fun i s n hn τ₀ =>
    hPun_i i s n (le_trans (Finset.le_sup (Finset.mem_univ i)) hn) τ₀
  -- Unified payoff bound `B ≥ max(G.payoffBound, max_{s,i} |v s i|)`.
  let Bv : ℝ := ∑ s : S, ∑ i : I, |v s i|
  let B : ℝ := G.payoffBound + Bv
  have hBv0 : 0 ≤ Bv :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg (v s i)
  have hB0 : 0 ≤ B := add_nonneg G.payoffBound_nonneg hBv0
  have hBG : G.payoffBound ≤ B := by dsimp [B]; linarith
  have hBv_le : ∀ s i, |v s i| ≤ B := fun s i => by
    have h := Game.abs_target_le_sum v s i
    dsimp [B, Bv]
    linarith [h, G.payoffBound_nonneg]
  -- Choose horizon `N ≥ max(N_play, 1)` large enough that `2 * B * (N_play + N_pun + 1) / N ≤ δ`.
  let K : ℝ := 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ)
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨N_tail, hN_tail⟩ := exists_nat_gt (K / δ)
  let N : ℕ := max (max N_play 1) N_tail
  have hN_pos : 0 < N := by
    have : 1 ≤ N := le_trans (le_max_right N_play 1) (le_max_left _ _)
    omega
  have hN_ge_play : N_play ≤ N := le_trans (le_max_left N_play 1) (le_max_left _ _)
  have hN_ge_tail : N_tail ≤ N := le_max_right _ _
  -- Verify Cesàro delivery & `ε₁`-IC for all `n ≥ N`.
  have hAvg_eps1 : ∀ n ≥ N, ∀ s i,
      |average (stageAutoDevStream G π pun_corr s i (pureProfile π i)) n - v s i| ≤ ε₁ ∧
      ∀ τ : Strategy A i,
        average (stageAutoDevStream G π pun_corr s i τ) n ≤
          average (stageAutoDevStream G π pun_corr s i (pureProfile π i)) n + ε₁ := by
    intro n hn s i
    have hon : stageAutoDevStream G π pun_corr s i (pureProfile π i) =
        fun t => G.stage (pureProfile π) i t [] s := by
      funext t
      exact stageAutoDevStage_onPath G π pun_corr i t [] s rfl
    rw [hon]
    constructor
    · have h1 := hPlay_δ [] s i rfl n (le_trans hN_ge_play hn)
      have hδle : δ ≤ ε₁ := by change ε₁ / 3 ≤ ε₁; linarith
      linarith
    · intro τ
      have hsum := sum_stage_stageAuto_dev_le G π pun_corr v vMinmax i τ
        hBG hB0 (fun s' => hBv_le s' i) hδ.le
        (fun h' s' hh' m hm => hPlay_δ h' s' i hh' m hm)
        hIR (hPun_unif i) n [] rfl s
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := lt_of_lt_of_le hN_pos hn
        exact_mod_cast this
      have hK_div : K / (n : ℝ) ≤ δ := by
        have hlt : K / δ < (n : ℝ) :=
          lt_of_lt_of_le hN_tail (by exact_mod_cast le_trans hN_ge_tail hn)
        have hmul : K < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hlt
        exact (div_le_iff₀ hn_pos).mpr (by linarith)
      unfold average stageAutoDevStream
      have hdiv := (div_le_div_iff_of_pos_right hn_pos).mpr hsum
      calc (∑ t ∈ Finset.range n, stageAutoDevStage G π pun_corr i τ t [] s) / (n : ℝ)
          ≤ ((∑ t ∈ Finset.range n, G.stage (pureProfile π) i t [] s) +
              2 * (n : ℝ) * δ + K) / (n : ℝ) := hdiv
        _ = (∑ t ∈ Finset.range n, G.stage (pureProfile π) i t [] s) / (n : ℝ) +
              2 * δ + K / (n : ℝ) := by field_simp
        _ ≤ (∑ t ∈ Finset.range n, G.stage (pureProfile π) i t [] s) / (n : ℝ) + ε₁ := by
            dsimp [δ] at hK_div ⊢; linarith
  -- Transfer Cesàro `ε₁`-IC to discounted `2 * ε₁ = ε`-IC via `abel_avg_to_disc_l0`!
  have hN1 : 1 ≤ N := Nat.succ_le_iff.mpr hN_pos
  have hth := abel_avg_to_disc_l0 (B := B) (e := ε₁) (N := N) hB0 hε₁ hN1
  refine ⟨pun_corr, N, _, hN_pos, hth.1, hth.2.1, ?_, ?_⟩
  · intro n hn s i
    have h := hAvg_eps1 n hn s i
    refine ⟨le_trans h.1 (by dsimp [ε₁]; linarith), fun τ => ?_⟩
    have := h.2 τ
    dsimp [ε₁] at this
    linarith
  · intro l hl0 hlle s i
    have hl1 : l < 1 := lt_of_le_of_lt hlle hth.2.1
    have hstreamB : ∀ τ : Strategy A i, ∀ t : ℕ,
        |stageAutoDevStream G π pun_corr s i τ t| ≤ B := fun τ t =>
      le_trans (abs_stageAutoDevStage_le_payoffBound G π pun_corr i τ t [] s) hBG
    have hconstB : ∀ _t : ℕ, |v s i| ≤ B := fun _ => hBv_le s i
    constructor
    · have hupper : discounted (stageAutoDevStream G π pun_corr s i (pureProfile π i)) l ≤
          discounted (fun _ => v s i) l + 2 * ε₁ := by
        refine hth.2.2 (hstreamB (pureProfile π i)) hconstB ?_ l hl0 hlle
        intro n hn
        have hn1 : 1 ≤ n := le_trans hN1 hn
        have hval := abs_le.mp (hAvg_eps1 n hn s i).1
        simpa [average_const (v s i) hn1] using
          (show average (stageAutoDevStream G π pun_corr s i (pureProfile π i)) n ≤ v s i + ε₁ by
            linarith)
      have hlower : discounted (fun _ => v s i) l ≤
          discounted (stageAutoDevStream G π pun_corr s i (pureProfile π i)) l + 2 * ε₁ := by
        refine hth.2.2 hconstB (hstreamB (pureProfile π i)) ?_ l hl0 hlle
        intro n hn
        have hn1 : 1 ≤ n := le_trans hN1 hn
        have hval := abs_le.mp (hAvg_eps1 n hn s i).1
        simpa [average_const (v s i) hn1] using
          (show v s i ≤ average (stageAutoDevStream G π pun_corr s i (pureProfile π i)) n + ε₁ by
            linarith)
      rw [discounted_const (v s i) l hl0 hl1] at hupper hlower
      exact abs_le.mpr ⟨by dsimp [ε₁] at hlower; linarith, by dsimp [ε₁] at hupper; linarith⟩
    · intro τ
      have hdisc := hth.2.2 (hstreamB τ) (hstreamB (pureProfile π i))
        (fun n hn => (hAvg_eps1 n hn s i).2 τ) l hl0 hlle
      dsimp [ε₁] at hdisc
      linarith

end StageAutonomousNPlayer

/-! ## Section 3: Kernel-Verified Strict Public-vs-Private Correlated Minmax Gap (`1/2 < 3/4`) -/

section PublicVsPrivateGap

/-- Concrete 3-player, 1-state binary-action stochastic game witnessing the strict gap
between private-signal correlated minmax (`1 / 2`) and Phase 10 public-device minmax (`3 / 4`):
- Player `0` scores `0` if and only if players `1` and `2` match each other (`a 1 = a 2`)
  AND differ from player `0` (`a 0 ≠ a 1`); otherwise player `0` scores `1`.
- Under private correlation (`50% (false, false) + 50% (true, true)` hidden from player `0`),
  player `0` gets exactly `1 / 2` regardless of their strategy.
- Under ANY Phase 10 public `CorrelationDevice D`, conditional on the observed public signal
  `ω`, players `1` and `2` play independent probabilities `(p, q)` for `true`, so
  `min(p * q, (1 - p) * (1 - q)) ≤ 1 / 4`, allowing player `0` to achieve `≥ 3 / 4` at every
  stage, horizon, and discount factor. -/
def threePlayerMinmaxGapGame : Game (I := Fin 3) (S := Unit) (fun _ _ => Bool) where
  transition _ _ := FinDist.pure ()
  stageGame _ :=
    ⟨fun i a =>
      if i = 0 then
        if a 1 ≠ a 2 then 1 else if a 0 = a 1 then 1 else 0
      else 0⟩

/-- Auxiliary helper: for any `p, q ∈ [0, 1]`, either `p * q ≤ 1 / 4` or
`(1 - p) * (1 - q) ≤ 1 / 4`. -/
lemma min_prod_le_quarter {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    p * q ≤ 1 / 4 ∨ (1 - p) * (1 - q) ≤ 1 / 4 := by
  by_contra h
  push Not at h
  have h1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h2 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hprod_le : (p * (1 - p)) * (q * (1 - q)) ≤ (1 / 4) * (1 / 4) := by
    have hnn1 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    have hnn2 : 0 ≤ q * (1 - q) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
    nlinarith
  have hprod_gt : (1 / 4) * (1 / 4) < (p * q) * ((1 - p) * (1 - q)) := by
    have hpos1 : (0 : ℝ) < p * q := by linarith [h.1]
    nlinarith [h.1, h.2]
  nlinarith

/-- Explicit 2-signal private correlation device holding player `0` to `1 / 2` in
`threePlayerMinmaxGapGame`: player `0` gets trivial signal `Unit`, while players `1` and `2`
receive the secret shared coin flip `b : Bool`. -/
def gapPrivateM : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Bool

instance gapPrivateM_fintype : ∀ i : Fin 3, Fintype (gapPrivateM i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨2, _⟩ => inferInstanceAs (Fintype Bool)

def gapSignalTuple (b : Bool) : ∀ i : Fin 3, gapPrivateM i
  | ⟨0, _⟩ => ()
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => b

/-- Fair Bernoulli coin `1 / 2` on `Bool`. -/
def fairBool : FinDist Bool where
  pmf _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

def gapPrivateDevice : PrivateCorrelationDevice (I := Fin 3) (S := Unit) (fun _ _ => Bool) where
  M := gapPrivateM
  law := fairBool.map gapSignalTuple
  recommend
    | ⟨0, _⟩, _ => fun _ _ => FinDist.pure false
    | ⟨1, _⟩, b => fun _ _ => FinDist.pure b
    | ⟨2, _⟩, b => fun _ _ => FinDist.pure b

/-- Stationary correlated punishment strategy for coalition `{1, 2}` in
`coalitionGame threePlayerMinmaxGapGame 0`: at every stage, players `1` and `2` draw a
fresh secret fair coin `b : Bool` and both play `b`. -/
def gapCoalPunish :
    Strategy (coalitionGameAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0) 1 :=
  fun _ _ => fairBool.map (fun b => fun _ => b)

lemma gapCoalPunish_stage_eq_half
    (τ₀ : Strategy (coalitionGameAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0) 0) :
    ∀ (t : ℕ) (h : History (coalitionGameAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0)),
      (coalitionGame threePlayerMinmaxGapGame 0).stage
          (twoPlayerProfile τ₀ gapCoalPunish) 0 t h () = 1 / 2
  | 0, h => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer]
    have htwo : ∀ (a₀ : Bool)
        (a₁ : CoalitionAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) () 0),
        ((coalitionGame threePlayerMinmaxGapGame 0).stageGame ()).payoff 0
          (twoAct (A := coalitionGameAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0) a₀ a₁) =
        (threePlayerMinmaxGapGame.stageGame ()).payoff 0
          (combineCoalitionAct (I := Fin 3) (S := Unit) (A := fun _ _ => Bool) 0 a₀ a₁) :=
      fun _ _ => rfl
    simp_rw [htwo]
    rw [← expect_comm_matrix
      (B := fun (a₀ : Bool)
        (a₁ : CoalitionAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) () 0) =>
        (threePlayerMinmaxGapGame.stageGame ()).payoff 0
          (combineCoalitionAct (I := Fin 3) (S := Unit) (A := fun _ _ => Bool) 0 a₀ a₁))]
    have hinner : ∀ a₀ : Bool,
        (gapCoalPunish h ()).expect
          (fun a₁ => (threePlayerMinmaxGapGame.stageGame ()).payoff 0
            (combineCoalitionAct (I := Fin 3) (S := Unit)
              (A := fun _ _ => Bool) 0 (s := ()) a₀ a₁)) =
          1 / 2 := by
      intro a₀
      unfold gapCoalPunish
      rw [FinDist.expect_map]
      unfold FinDist.expect fairBool
      rw [Fintype.sum_bool]
      cases a₀ <;>
        simp [threePlayerMinmaxGapGame, combineCoalitionAct]
    simp_rw [hinner]
    exact FinDist.expect_const _ _
  | t + 1, h => by
    unfold Game.stage
    have hconst : ∀ a,
        ((coalitionGame threePlayerMinmaxGapGame 0).transition () a).expect
          (fun s' => (coalitionGame threePlayerMinmaxGapGame 0).stage
            (twoPlayerProfile τ₀ gapCoalPunish) 0 t (⟨(), a⟩ :: h) s') = 1 / 2 := by
      intro a
      change (FinDist.pure ()).expect _ = 1 / 2
      rw [FinDist.expect_pure]
      exact gapCoalPunish_stage_eq_half τ₀ t (⟨(), a⟩ :: h)
    simp_rw [hconst]
    exact FinDist.expect_const _ _

/-- **Correlated Coalition Minmax Upper Bound (`= 1 / 2`):**
In `threePlayerMinmaxGapGame`, the correlated coalition `{1, 2}` holds player `0` to
`1 / 2` identically at every stage `t`, every horizon `n ≥ 1`, and every discount factor
`l ∈ (0, 1)`. -/
theorem threePlayerMinmaxGapGame_correlatedCoalition_holds_half :
    ∀ τ₀ : Strategy (coalitionGameAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0) 0,
      (∀ t : ℕ,
        (coalitionGame threePlayerMinmaxGapGame 0).stream ()
          (twoPlayerProfile τ₀ gapCoalPunish) 0 t = 1 / 2) ∧
      (∀ n : ℕ, 1 ≤ n →
        average ((coalitionGame threePlayerMinmaxGapGame 0).stream ()
          (twoPlayerProfile τ₀ gapCoalPunish) 0) n = 1 / 2) ∧
      (∀ l : ℝ, 0 < l → l < 1 →
        discounted ((coalitionGame threePlayerMinmaxGapGame 0).stream ()
          (twoPlayerProfile τ₀ gapCoalPunish) 0) l = 1 / 2) := by
  intro τ₀
  have hstream : ∀ t : ℕ,
      (coalitionGame threePlayerMinmaxGapGame 0).stream ()
        (twoPlayerProfile τ₀ gapCoalPunish) 0 t = 1 / 2 :=
    fun t => gapCoalPunish_stage_eq_half τ₀ t []
  refine ⟨hstream, ?_, ?_⟩
  · intro n hn
    have hfun : (coalitionGame threePlayerMinmaxGapGame 0).stream ()
        (twoPlayerProfile τ₀ gapCoalPunish) 0 = fun _ => (1 / 2 : ℝ) := funext hstream
    rw [hfun, average_const (1 / 2) hn]
  · intro l hl0 hl1
    have hfun : (coalitionGame threePlayerMinmaxGapGame 0).stream ()
        (twoPlayerProfile τ₀ gapCoalPunish) 0 = fun _ => (1 / 2 : ℝ) := funext hstream
    rw [hfun, discounted_const (1 / 2) l hl0 hl1]

/-- **2-Signal Private Device Stage-0 Bound (`= 1 / 2`):**
Even a static 2-signal `PrivateCorrelationDevice` holds player `0` to `1 / 2` at stage `0`
against every private-signal deviation `δ : Unit → Strategy _ 0`. -/
theorem threePlayerMinmaxGapGame_privateDevice_stage0_half
    (δ : gapPrivateDevice.M 0 → Strategy (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0) :
    privateDevStream threePlayerMinmaxGapGame gapPrivateDevice () 0 δ 0 = 1 / 2 := by
  change (fairBool.map gapSignalTuple).expect
    (fun m => threePlayerMinmaxGapGame.stream ()
      (Function.update (gapPrivateDevice.profileOf m) 0 (δ (m 0))) 0 0) = 1 / 2
  rw [FinDist.expect_map]
  have hstage_b : ∀ b : Bool,
      threePlayerMinmaxGapGame.stream ()
        (Function.update (gapPrivateDevice.profileOf (gapSignalTuple b)) 0 (δ ())) 0 0 =
        (δ () [] ()).pmf b := by
    intro b
    unfold Game.stream Game.stage
    let σb : Profile (I := Fin 3) (S := Unit) (fun _ _ => Bool) :=
      Function.update (gapPrivateDevice.profileOf (gapSignalTuple b)) 0 (δ ())
    have hupd : σb = Function.update (pureProfile (fun _ _ _ => b)) 0 (δ ()) := by
      funext i h' s'
      fin_cases i
      · simp [σb]
      · dsimp only [σb]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        ext x
        simp [PrivateCorrelationDevice.profileOf, gapPrivateDevice, gapSignalTuple,
          pureProfile, FinDist.pure]
      · dsimp only [σb]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        ext x
        simp [PrivateCorrelationDevice.profileOf, gapPrivateDevice, gapSignalTuple,
          pureProfile, FinDist.pure]
    change (jointLaw σb [] ()).expect _ = (δ () [] ()).pmf b
    rw [hupd, expect_jointLaw_update_pure]
    unfold FinDist.expect
    rw [Fintype.sum_bool]
    cases b <;> simp [threePlayerMinmaxGapGame]
  unfold FinDist.expect fairBool
  dsimp only
  rw [Fintype.sum_bool]
  change (1 / 2 : ℝ) *
      threePlayerMinmaxGapGame.stream ()
        (Function.update (gapPrivateDevice.profileOf (gapSignalTuple true)) 0 (δ ())) 0 0 +
    (1 / 2 : ℝ) *
      threePlayerMinmaxGapGame.stream ()
        (Function.update (gapPrivateDevice.profileOf (gapSignalTuple false)) 0 (δ ())) 0 0 = 1 / 2
  rw [hstage_b true, hstage_b false]
  have hsum : (δ () [] ()).pmf true + (δ () [] ()).pmf false = 1 := by
    have h1 := (δ () [] ()).sum_one
    rw [Fintype.sum_bool] at h1
    exact h1
  linarith

/-- Helper: expected stage-0 payoff of player `0` in `threePlayerMinmaxGapGame` when player `0`
plays pure action `b₀ : Bool` against independent opponent probabilities `p, q`. -/
lemma gapGame_stage0_pure_eq
    (σ : Profile (I := Fin 3) (S := Unit) (fun _ _ => Bool))
    (h : History (I := Fin 3) (S := Unit) (fun _ _ => Bool)) (b₀ : Bool) :
    threePlayerMinmaxGapGame.stage
        (Function.update σ 0 (fun _ _ => FinDist.pure b₀)) 0 0 h () =
      1 - (σ 1 h ()).pmf (!b₀) * (σ 2 h ()).pmf (!b₀) := by
  unfold Game.stage
  let σ' : Profile (I := Fin 3) (S := Unit) (fun _ _ => Bool) :=
    Function.update σ 0 (fun _ _ => FinDist.pure b₀)
  let e3 : (Bool × Bool × Bool) ≃ JointAction (I := Fin 3) (S := Unit) (fun _ _ => Bool) () :=
    { toFun := fun ⟨x, y, z⟩ => ![x, y, z]
      invFun := fun a => (a 0, a 1, a 2)
      left_inv := fun ⟨x, y, z⟩ => rfl
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  unfold FinDist.expect jointLaw FinDist.productD
  dsimp only
  have hcomp := Equiv.sum_comp e3 (fun a : JointAction (fun _ _ => Bool) () =>
    (∏ i : Fin 3, (σ' i h ()).pmf (a i)) * (threePlayerMinmaxGapGame.stageGame ()).payoff 0 a)
  rw [← hcomp]
  rw [Fintype.sum_prod_type (f := fun p : Bool × (Bool × Bool) =>
    (∏ i : Fin 3, (σ' i h ()).pmf (e3 p i)) *
      (threePlayerMinmaxGapGame.stageGame ()).payoff 0 (e3 p))]
  simp_rw [Fintype.sum_prod_type]
  have hprod3 : ∀ x y z : Bool,
      (∏ i : Fin 3, (σ' i h ()).pmf (e3 (x, y, z) i)) =
        (FinDist.pure b₀).pmf x * (σ 1 h ()).pmf y * (σ 2 h ()).pmf z := by
    intro x y z
    rw [Fin.prod_univ_three]
    simp [σ', e3, mul_assoc]
  simp_rw [hprod3]
  have hp1 : (σ 1 h ()).pmf true + (σ 1 h ()).pmf false = 1 := by
    have h1 := (σ 1 h ()).sum_one; rw [Fintype.sum_bool] at h1; exact h1
  have hp2 : (σ 2 h ()).pmf true + (σ 2 h ()).pmf false = 1 := by
    have h2 := (σ 2 h ()).sum_one; rw [Fintype.sum_bool] at h2; exact h2
  rw [Fintype.sum_bool]
  simp_rw [Fintype.sum_bool]
  cases b₀ <;>
    simp [e3, threePlayerMinmaxGapGame, FinDist.pure] <;>
    nlinarith

/-- Signal-contingent best-response deviation for player `0` against any Phase 10 public
`CorrelationDevice D` in `threePlayerMinmaxGapGame`. -/
def gapPublicBestResponse
    (D : CorrelationDevice (I := Fin 3) (S := Unit) (fun _ _ => Bool)) :
    D.Ω → Strategy (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0 :=
  fun ω h () =>
    if (D.recommend ω 1 h ()).pmf true * (D.recommend ω 2 h ()).pmf true ≤ 1 / 4 then
      FinDist.pure false
    else
      FinDist.pure true

lemma gapPublicBestResponse_stage_ge
    (D : CorrelationDevice (I := Fin 3) (S := Unit) (fun _ _ => Bool)) (ω : D.Ω) :
    ∀ (t : ℕ) (h : History (I := Fin 3) (S := Unit) (fun _ _ => Bool)),
      (3 / 4 : ℝ) ≤
        threePlayerMinmaxGapGame.stage
          (Function.update (D.recommend ω) 0 (gapPublicBestResponse D ω)) 0 t h ()
  | 0, h => by
    let p : ℝ := (D.recommend ω 1 h ()).pmf true
    let q : ℝ := (D.recommend ω 2 h ()).pmf true
    have hp0 : 0 ≤ p := (D.recommend ω 1 h ()).nonneg true
    have hq0 : 0 ≤ q := (D.recommend ω 2 h ()).nonneg true
    have hp_sum : p + (D.recommend ω 1 h ()).pmf false = 1 := by
      have h1 := (D.recommend ω 1 h ()).sum_one; rw [Fintype.sum_bool] at h1; exact h1
    have hq_sum : q + (D.recommend ω 2 h ()).pmf false = 1 := by
      have h2 := (D.recommend ω 2 h ()).sum_one; rw [Fintype.sum_bool] at h2; exact h2
    have hp1 : p ≤ 1 := by linarith [(D.recommend ω 1 h ()).nonneg false]
    have hq1 : q ≤ 1 := by linarith [(D.recommend ω 2 h ()).nonneg false]
    by_cases hle : p * q ≤ 1 / 4
    · have hact : gapPublicBestResponse D ω h () = FinDist.pure false := by
        change (if p * q ≤ 1 / 4 then FinDist.pure false else FinDist.pure true) =
          FinDist.pure false
        simp only [hle, ↓reduceIte]
      have heq_stage :
          threePlayerMinmaxGapGame.stage
            (Function.update (D.recommend ω) 0 (gapPublicBestResponse D ω)) 0 0 h () =
          threePlayerMinmaxGapGame.stage
            (Function.update (D.recommend ω) 0 (fun _ _ => FinDist.pure false)) 0 0 h () := by
        unfold Game.stage jointLaw
        congr 2
        funext j
        fin_cases j
        · simpa using hact
        · rfl
        · rfl
      rw [heq_stage, gapGame_stage0_pure_eq]
      rw [Bool.not_false]
      change (3 / 4 : ℝ) ≤ 1 - p * q
      linarith
    · have hother : (1 - p) * (1 - q) ≤ 1 / 4 :=
        (min_prod_le_quarter hp0 hp1 hq0 hq1).resolve_left hle
      have hact : gapPublicBestResponse D ω h () = FinDist.pure true := by
        change (if p * q ≤ 1 / 4 then FinDist.pure false else FinDist.pure true) = FinDist.pure true
        simp only [hle, ↓reduceIte]
      have heq_stage :
          threePlayerMinmaxGapGame.stage
            (Function.update (D.recommend ω) 0 (gapPublicBestResponse D ω)) 0 0 h () =
          threePlayerMinmaxGapGame.stage
            (Function.update (D.recommend ω) 0 (fun _ _ => FinDist.pure true)) 0 0 h () := by
        unfold Game.stage jointLaw
        congr 2
        funext j
        fin_cases j
        · simpa using hact
        · rfl
        · rfl
      rw [heq_stage, gapGame_stage0_pure_eq]
      rw [Bool.not_true]
      have hpf : (D.recommend ω 1 h ()).pmf false = 1 - p := by linarith
      have hqf : (D.recommend ω 2 h ()).pmf false = 1 - q := by linarith
      rw [hpf, hqf]
      linarith
  | t + 1, h => by
    unfold Game.stage
    have hconst : (3 / 4 : ℝ) =
        (jointLaw (Function.update (D.recommend ω) 0 (gapPublicBestResponse D ω)) h ()).expect
          (fun _ => (3 / 4 : ℝ)) :=
      (FinDist.expect_const _ _).symm
    rw [hconst]
    refine FinDist.expect_mono _ fun a => ?_
    change (3 / 4 : ℝ) ≤ (FinDist.pure ()).expect _
    rw [FinDist.expect_pure]
    exact gapPublicBestResponse_stage_ge D ω t (⟨(), a⟩ :: h)

/-- **Phase 10 Public-Device Minmax Lower Bound (`≥ 3 / 4`):**
Under **every** Phase 10 public `CorrelationDevice D`, player `0` has a signal-contingent
deviation achieving at least `3 / 4` at every stage `t`, every horizon `n ≥ 1`, and every
discount factor `l ∈ (0, 1)`. -/
theorem threePlayerMinmaxGapGame_public_allows_three_quarters
    (D : CorrelationDevice (I := Fin 3) (S := Unit) (fun _ _ => Bool)) :
    ∃ δ : D.Ω → Strategy (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0,
      (∀ t : ℕ, (3 / 4 : ℝ) ≤ correlatedDevStream threePlayerMinmaxGapGame D () 0 δ t) ∧
      (∀ n : ℕ, 1 ≤ n →
        (3 / 4 : ℝ) ≤ average (correlatedDevStream threePlayerMinmaxGapGame D () 0 δ) n) ∧
      (∀ l : ℝ, 0 < l → l < 1 →
        (3 / 4 : ℝ) ≤ discounted (correlatedDevStream threePlayerMinmaxGapGame D () 0 δ) l) := by
  refine ⟨gapPublicBestResponse D, ?_, ?_, ?_⟩
  · intro t
    unfold correlatedDevStream
    have hconst : (3 / 4 : ℝ) = D.law.expect (fun _ => (3 / 4 : ℝ)) := (D.law.expect_const _).symm
    rw [hconst]
    exact D.law.expect_mono fun ω => gapPublicBestResponse_stage_ge D ω t []
  · intro n hn
    unfold average
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [le_div_iff₀ hnpos]
    calc (3 / 4 : ℝ) * (n : ℝ)
        = ∑ _t ∈ Finset.range n, (3 / 4 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Finset.range n,
            correlatedDevStream threePlayerMinmaxGapGame D () 0 (gapPublicBestResponse D) t :=
          Finset.sum_le_sum fun t _ => by
            unfold correlatedDevStream
            have hconst : (3 / 4 : ℝ) = D.law.expect (fun _ => (3 / 4 : ℝ)) :=
              (D.law.expect_const _).symm
            rw [hconst]
            exact D.law.expect_mono fun ω => gapPublicBestResponse_stage_ge D ω t []
  · intro l hl0 hl1
    have hconst_disc : (3 / 4 : ℝ) = discounted (fun _ => (3 / 4 : ℝ)) l :=
      (discounted_const (3 / 4) l hl0 hl1).symm
    rw [hconst_disc]
    unfold discounted
    refine Summable.tsum_le_tsum ?_
      (discounted_summable (B := 1) (fun _ => by norm_num) hl0 hl1)
      (discounted_summable
        (fun t => abs_correlatedDevStream_le_payoffBound threePlayerMinmaxGapGame D () 0
          (gapPublicBestResponse D) t) hl0 hl1)
    intro t
    have hwt : 0 ≤ l * (1 - l) ^ t := by
      have : 0 ≤ 1 - l := sub_nonneg.mpr hl1.le
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hwt
    unfold correlatedDevStream
    have hconst : (3 / 4 : ℝ) = D.law.expect (fun _ => (3 / 4 : ℝ)) := (D.law.expect_const _).symm
    rw [hconst]
    exact D.law.expect_mono fun ω => gapPublicBestResponse_stage_ge D ω t []

/-- **Kernel-Verified Strict Public-vs-Private Correlated Minmax Separation (`1 / 2 < 3 / 4`):**
On `threePlayerMinmaxGapGame`:
1. Correlated coalition punishment (`gapCoalPunish`) holds player `0` to `1 / 2` at all stages,
   horizons, and discount factors (and even the 2-signal static `gapPrivateDevice` achieves `1 / 2`
   at stage `0`).
2. Under **every** Phase 10 public `CorrelationDevice D`, player `0` can deviate to achieve
   at least `3 / 4` at all stages, horizons, and discount factors.
3. `1 / 2 < 3 / 4`. -/
theorem public_vs_private_correlated_minmax_strict_gap :
    (∀ τ₀ : Strategy (coalitionGameAct (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0) 0,
      ∀ t : ℕ,
        (coalitionGame threePlayerMinmaxGapGame 0).stream ()
          (twoPlayerProfile τ₀ gapCoalPunish) 0 t = 1 / 2) ∧
    (∀ δ : gapPrivateDevice.M 0 → Strategy (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0,
      privateDevStream threePlayerMinmaxGapGame gapPrivateDevice () 0 δ 0 = 1 / 2) ∧
    (∀ D : CorrelationDevice (I := Fin 3) (S := Unit) (fun _ _ => Bool),
      ∃ δ : D.Ω → Strategy (I := Fin 3) (S := Unit) (fun _ _ => Bool) 0,
        ∀ t : ℕ, (3 / 4 : ℝ) ≤ correlatedDevStream threePlayerMinmaxGapGame D () 0 δ t) ∧
    ((1 / 2 : ℝ) < 3 / 4) :=
  ⟨fun τ₀ => (threePlayerMinmaxGapGame_correlatedCoalition_holds_half τ₀).1,
    threePlayerMinmaxGapGame_privateDevice_stage0_half,
    fun D =>
      let ⟨δ, hstage, _, _⟩ := threePlayerMinmaxGapGame_public_allows_three_quarters D
      ⟨δ, hstage⟩,
    by norm_num⟩

end PublicVsPrivateGap

end Uniform.Phase11.AutonomousDevice
