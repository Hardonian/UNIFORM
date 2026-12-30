/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991
public import Uniform.Cardozo.AbsorbingModel
public import Uniform.CardozoSPE.Model
public import Uniform.CardozoSPE.Five
public import Uniform.MathEconLib991SolanVieille
public import Uniform.MathEconLib991PeriodTwo
public import Uniform.Phase7.Draws
public import Uniform.Phase7.TreeIdentification
public import Uniform.Phase7.PeriodicCertificate
public import Uniform.Phase7.ConstructiveBounds

import Uniform.CardozoAbsorbing2026
import Uniform.CardozoQuittingSPE2026
import Uniform.Cardozo.TwoAndThreePlayer
import Uniform.Phase7.PlayLaw

/-!
# Decoupled Audit & Statement Interface for UNIFORM

This module provides a single, lightweight inspection surface for external
researchers and downstream verification tools. It publicly imports only the
model and specification modules (`MathEconLib991`, `AbsorbingModel`,
`CardozoSPE.Model`, `CardozoSPE.Five`, `MathEconLib991SolanVieille`,
`MathEconLib991PeriodTwo`) while keeping the heavy proof-implementation modules
(`CardozoAbsorbing2026`, `CardozoQuittingSPE2026`, `TwoAndThreePlayer`, and all
supporting degree/circuit/monitoring engines) as private imports.

Every top-level theorem below re-exports the exact formal statement proved in
UNIFORM without exposing proof internals.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991
open Uniform.MathEconLib991.SolanVieille2002
open Uniform.CardozoAbsorbing2026
open Uniform.CardozoQuittingSPE2026

namespace Uniform.Audit.Interface

/-! ## Core Model & Specification Re-Exports -/

/-- Finite stochastic game with state-dependent action types `A`. -/
abbrev StochasticGame {I S : Type} [Fintype S] (A : S → I → Type) := Game A

/-- Finite quitting game with exact rational continuation and exit payoffs. -/
abbrev FiniteQuittingGame (I : Type) [Fintype I] [DecidableEq I] := QuittingGame I

/-- Absorbing stochastic game predicate with unique live state `s₀`. -/
abbrev IsAbsorbing {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] (G : Game A) (s₀ : S) : Prop :=
  IsAbsorbingGame G s₀

/-- Uniform equilibrium payoff predicate (joint Cesàro and discounted delivery). -/
abbrev IsUniformEquilibrium {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] (G : Game A) (v : S → I → ℝ) : Prop :=
  G.IsUniformEquilibriumPayoff v

/-- Undiscounted subgame-perfect `ε`-equilibrium predicate across all histories and states. -/
abbrev IsUndiscountedSPE {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] (G : Game A) (ε : ℝ) (σ : Profile A) : Prop :=
  IsUndiscountedSubgamePerfectEpsEq G ε σ

/-- Period-`p` history-length behavioral profile predicate. -/
abbrev IsPeriodic {I S : Type} {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (p : ℕ) (σ : Profile A) : Prop :=
  IsPeriodicProfile p σ

/-- Main `|I| ≤ 4` quitting-game periodic SPE existence statement (`arXiv:2612.27767v1`). -/
abbrev AtMostFourQuittingSPE (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  CardozoQuittingSPEAtMostFourStmt I

/-- Unanimous solo-quitting preference periodic SPE statement (`arXiv:2612.27767v1`). -/
abbrev SoloQuitPreferenceSPE (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  CardozoQuittingSPESoloQuitPreferenceStmt I

/-- Original stationary five-player counterexample formulation (refuted). -/
abbrev StationaryFiveCounterexample : Prop :=
  CardozoQuittingSPEFivePlayerCounterexampleStmt

/-- Contingent five-player separation statement (`arXiv:2612.27767v1`, §5). -/
abbrev ContingentFiveSeparation : Prop :=
  ContingentFiveStmt

/-- Four-player Solan--Vieille (2002/2003) quitting game. -/
abbrev SolanVieilleGame : QuittingGame (Fin 4) := solanVieilleQuittingGame

/-- Four-player Solan--Vieille (2002/2003) stochastic game embedding. -/
abbrev SolanVieilleStochasticGame : Game (@quittingAction (Fin 4)) := solanVieille2002

/-! ## Phase 5: Uniform Equilibrium in Finite Absorbing & Quitting Games (`arXiv:2612.27766v1`) -/

/-- Cardozo (2026), Theorem 1: every finite `n`-player absorbing game has a uniform
equilibrium payoff. -/
theorem absorbing_uniform_equilibrium
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v :=
  Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite G s₀ hAbs

/-- Cardozo (2026), Corollary 1: every finite `n`-player quitting game has a uniform
equilibrium payoff. -/
theorem quitting_uniform_equilibrium
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v :=
  Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite Q

/-- Every finite absorbing game with at most one player admits a uniform equilibrium payoff. -/
theorem absorbing_uniform_equilibrium_card_le_one
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) (hCard : Fintype.card I ≤ 1) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v :=
  Uniform.Cardozo.exists_uniform_equilibrium_absorbing_card_le_one G s₀ hAbs hCard

/-- Every finite quitting game with at most two players admits a uniform equilibrium payoff. -/
theorem quitting_uniform_equilibrium_card_le_two
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) (hCard : Fintype.card I ≤ 2) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v :=
  Uniform.Cardozo.exists_uniform_equilibrium_quitting_card_le_two Q hCard

/-! ## Phase 6: Subgame-Perfect Equilibria in Finite Quitting Games (`arXiv:2612.27767v1`) -/

/-- Cardozo (2026, SPE), Main Theorem: every finite quitting game with at most four players
admits a periodic undiscounted subgame-perfect `ε`-equilibrium for every `ε > 0`. -/
theorem quitting_spe_at_most_four (I : Type) [Fintype I] [DecidableEq I] :
    CardozoQuittingSPEAtMostFourStmt I :=
  Uniform.CardozoQuittingSPE2026.at_most_four

/-- Cardozo (2026, SPE), Solo-Quitting Preference Theorem: for any finite player set `I`,
unanimous weak preference for solo quitting over continuation implies periodic SPE existence. -/
theorem quitting_spe_solo_preference (I : Type) [Fintype I] [DecidableEq I] :
    CardozoQuittingSPESoloQuitPreferenceStmt I :=
  Uniform.CardozoQuittingSPE2026.solo_preference

/-- Cardozo (2026, SPE), Behavioral Exclusion: the concrete five-player game `fiveGame` admits
no undiscounted subgame-perfect `ε`-equilibrium at `ε = 1 / (6 * 10 ^ 30)`. -/
theorem quitting_spe_five_behavioral_exclusion :
    ¬ ∃ σ : Profile (@quittingAction (Fin 5)),
      IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame (1 / (6 * 10 ^ 30)) σ :=
  Uniform.CardozoQuittingSPE2026.five_behavioral

/-- Existential form of the five-player behavioral SPE exclusion. -/
theorem quitting_spe_five_exclusion_exists :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ ∃ σ : Profile (@quittingAction (Fin 5)),
        IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame ε σ :=
  Uniform.CardozoQuittingSPE2026.open_five_exclusion

/-- Refutation of the stationary five-player counterexample formulation. -/
theorem quitting_spe_not_five_stationary :
    ¬ CardozoQuittingSPEFivePlayerCounterexampleStmt :=
  Uniform.CardozoQuittingSPE2026.not_five_player_stationary

/-- Contingent five-player separation combining pure initial schedule with behavioral exclusion. -/
theorem quitting_spe_contingent_five :
    ContingentFiveStmt :=
  Uniform.CardozoQuittingSPE2026.contingent_five

/-! ## Solan--Vieille (2002/2003) Four-Player Quitting Witness -/

/-- The Solan--Vieille (2002/2003) stochastic game is an absorbing game at live state `none`. -/
theorem solan_vieille_is_absorbing :
    IsAbsorbingGame solanVieille2002 none :=
  Uniform.Cardozo.solanVieille2002_isAbsorbingGame

/-- Exact raw period-2 maximum regret for the `(1/4, 1/4)` witness is `128 / 6475`. -/
theorem solan_vieille_raw_regret_eq :
    maxRegret rawPayoff = 128 / 6475 :=
  solanVieille2002RegretMax

/-- Exact `1/4`-rescaled period-2 maximum regret for the `(1/4, 1/4)` witness is `32 / 6475`. -/
theorem solan_vieille_rescaled_regret_eq :
    maxRegret rescaledPayoff = 32 / 6475 :=
  solanVieille2002RegretMaxRescaled

/-- For every `ε > 128 / 6475`, the Solan--Vieille `(1/4, 1/4)` period-2 profile delivers
discounted `ε`-equilibrium across all 17 states and all arbitrary history-dependent deviations. -/
theorem solan_vieille_delivers_discounted {ε : ℝ} (hε : (128 / 6475 : ℝ) < ε) :
    ∃ (v : QuittingState Player → Player → ℝ) (l₀ : ℝ), 0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        solanVieille2002.Delivers (fun x => discounted x l) v ε periodTwoProfile := by
  obtain ⟨l₀, hl0, hl1, hdel⟩ :=
    Uniform.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret hε
  exact ⟨Uniform.Cardozo.svTargetPayoff, l₀, hl0, hl1, hdel⟩

/-! ## Phase 7: Pathwise Play-Law Equilibrium, True Corollary 1 (`TwoForms`), & `Tree.Pure` -/

/-- Canonical live-state stage payoff `g(a, i)` extracted from a stochastic game at `s₀`. -/
def absorbingLivePayoff
    {I S : Type} [Fintype S] {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (s₀ : S) (a : Uniform.Phase7.Action (A s₀)) (i : I) : ℝ :=
  (G.stageGame s₀).payoff i a

/-- Canonical live-state absorption probability `p(a)` extracted from a stochastic game at `s₀`. -/
def absorbingExitProb
    {I S : Type} [Fintype S] [DecidableEq S] {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (s₀ : S) (a : Uniform.Phase7.Action (A s₀)) : ℝ :=
  Uniform.Cardozo.exitProb G s₀ a

/-- Canonical conditional post-absorption payoff `r(a, i)` extracted from a stochastic game. -/
def absorbingExitPayoff
    {I S : Type} [Fintype S] [DecidableEq S] {A : S → I → Type}
    [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (a : Uniform.Phase7.Action (A s₀)) (i : I) : ℝ :=
  if Uniform.Cardozo.exitProb G s₀ a = 0 then 0
  else Uniform.Cardozo.exitReward G s₀ i a / Uniform.Cardozo.exitProb G s₀ a

/-- Cardozo (2026) True Paper Corollary 1 (`TwoForms`): embeds unique public path-law existence
`∀ σ, ∃! μ, Law p σ μ` directly and fixes `(ℓ, w)` and the alternative (`AbsorbingPlay ∨ SafePlay`,
including the safe product `x`) before `∀ ε > 0`. -/
theorem phase7_cardozo_corollary_one : Uniform.Phase7.CorollaryOne :=
  Uniform.Phase7.cardozo_corollary_one

/-- Cardozo (2026) Pathwise Theorem 1 (`PathwiseUniform`): embeds unique public path-law existence
`∀ σ, ∃! μ, Law p σ μ` and proves both finite-horizon expected Cesàro and expected pathwise
`liminf` / `limsup` uniform equilibrium bounds for every finite absorbing game. -/
theorem phase7_cardozo_theorem_one : Uniform.Phase7.TheoremOne :=
  Uniform.Phase7.cardozo_theorem_one

/-- True Paper Corollary 1 (`TwoForms`) projected onto any finite absorbing stochastic game
`(G : Game A, s₀ : S, hAbs : IsAbsorbingGame G s₀)`. -/
theorem phase7_absorbing_two_forms
    {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    Uniform.Phase7.TwoForms
      (absorbingLivePayoff G s₀) (absorbingExitProb G s₀) (absorbingExitPayoff G s₀) :=
  Uniform.Phase7.exists_twoForms_of_isAbsorbingGame G s₀ hAbs

/-- Semantic bridge: any live-state payoff `w` satisfying the Phase 7 pathwise play-law `Achieves`
criterion on `(G, s₀)` automatically satisfies UNIFORM's joint finite-horizon Cesàro and
normalized discounted `Game.IsUniformEquilibriumPayoff` across all states `s : S`. -/
theorem phase7_pathwise_implies_uniform_equilibrium
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀) {w : I → ℝ}
    (hw : ∀ ε : ℝ, 0 < ε →
      ∃ σ : Uniform.Phase7.Plan (A s₀),
        Uniform.Phase7.Achieves
          (absorbingLivePayoff G s₀) (absorbingExitProb G s₀) (absorbingExitPayoff G s₀)
          w ε σ) :
    G.IsUniformEquilibriumPayoff (Uniform.Cardozo.extendPayoff G s₀ w) :=
  Uniform.Phase7.isUniformEquilibriumPayoff_of_pathwiseAchieves hAbs hw

/-- Full finite-tree deviator identification via `Tree.Pure` backward induction, closing the
one-step caveat across arbitrary finite contingent public trees `T : Tree A s₀` and arbitrary
history-dependent behavioral deviations `τ`. -/
theorem phase7_tree_pure_identify
    {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (ℓ : I → ℝ) (T : Uniform.Phase7.Tree A s₀) (U : I → Profile A) :
    ∃ b : T.Ends → I, ∀ (i : I) (τ : Profile A),
      (∀ j : I, j ≠ i → τ j = (T.run s₀ U b) j) →
      T.leafLoss G s₀ b τ i ≤
        2 * Real.sqrt (Uniform.Phase7.Detection.rate I * (T.evaluate G s₀ ℓ).2.2) :=
  Uniform.Phase7.Tree.pure_identify G s₀ ℓ T U

/-- Arbitrary-depth Alon--Gunby--He--Shmaya--Solan weighted supermartingale detection bound
for arbitrary finite decision trees `T : WeightedTree N A` and arbitrary history-dependent
behavioral deviations `dev`. -/
theorem phase7_weighted_tree_detection_bound
    {N : ℕ} {A : Type} [Fintype A]
    (T : Uniform.Phase7.WeightedTree N A) (hN : 0 < N) (i : Fin N)
    (dev : Uniform.Phase7.WeightedTree.DevStrategy A) :
    T.expectedGood hN i dev ≤ Real.sqrt (((N : ℝ) - 1) * T.baselineMarkProb) :=
  Uniform.Phase7.WeightedTree.detection_bound T hN i dev

/-- General period-`p` proof-carrying certificate semantic bridge (Cesàro): any verified
`PeriodicReceipt` delivers finite-horizon Cesàro `ε`-equilibrium across all states and
arbitrary history-dependent deviations for every `T ≥ 1` with `C ≤ T * (ε - eps)`. -/
theorem phase7_periodic_receipt_delivers_average
    {n p : ℕ} {G : Uniform.Audit.RationalCertificate.QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : Uniform.Phase7.PeriodicReceipt G hp q U eps) {ε C : ℝ} (hε : (eps : ℝ) < ε)
    (hC : (Uniform.Phase7.totalTailConst G hp q U : ℝ) ≤ C) {T : ℕ} (hT : 1 ≤ T)
    (hTbound : C ≤ (T : ℝ) * (ε - (eps : ℝ))) :
    (Uniform.Phase7.tableToStochasticGame G).Delivers (fun x => average x T)
      (Uniform.Phase7.periodicTargetPayoff G hp q) ε r.profile :=
  r.delivers_average hε hC hT hTbound

/-- General period-`p` proof-carrying certificate semantic bridge (discounted): any verified
`PeriodicReceipt` delivers normalized discounted `ε`-equilibrium across all states and
arbitrary history-dependent deviations for every `0 < l < 1` with `l * C ≤ ε - eps`. -/
theorem phase7_periodic_receipt_delivers_discounted
    {n p : ℕ} {G : Uniform.Audit.RationalCertificate.QuittingTable n} {hp : 0 < p}
    {q : Fin p → Fin n → ℚ} {U : Fin n → Fin p → ℚ} {eps : ℚ}
    (r : Uniform.Phase7.PeriodicReceipt G hp q U eps) {ε C : ℝ} (hε : (eps : ℝ) < ε)
    (hC : (Uniform.Phase7.totalTailConst G hp q U : ℝ) ≤ C) {l : ℝ} (hl0 : 0 < l)
    (hl1 : l < 1) (hlbound : l * C ≤ ε - (eps : ℝ)) :
    (Uniform.Phase7.tableToStochasticGame G).Delivers (fun x => discounted x l)
      (Uniform.Phase7.periodicTargetPayoff G hp q) ε r.profile :=
  r.delivers_discounted hε hC hl0 hl1 hlbound

/-- Constructive P0 convergence bounds for `1/4`-rescaled Solan--Vieille `(1/4, 1/4)` at
`C_cycle = 82688 / 6475`: explicit `T₀(ε)` and `l₀(ε)` deliver both Cesàro and discounted
`ε`-equilibrium across all 17 states and arbitrary history-dependent deviations. -/
theorem phase7_solan_vieille_delivers_at_C_cycle {ε : ℝ} (hε : (32 / 6475 : ℝ) < ε) :
    (∀ T : ℕ, Uniform.Phase7.cesaroHorizonN (82688 / 6475) (32 / 6475) ε ≤ T →
      solanVieille2002Scaled.Delivers (fun x => average x T)
        Uniform.Phase7.svScaledTargetPayoff ε periodTwoProfile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ (ε - 32 / 6475) / (82688 / 6475) →
      solanVieille2002Scaled.Delivers (fun x => discounted x l)
        Uniform.Phase7.svScaledTargetPayoff ε periodTwoProfile) :=
  Uniform.Phase7.solanVieille2002Scaled_delivers_at_C_cycle hε

/-- Constructive P0 convergence bounds for `1/4`-rescaled Solan--Vieille `(1/4, 1/4)` at
`C_stage_g0 = 34400 / 6475`: explicit `T₀(ε)` and `l₀(ε)` deliver both Cesàro and discounted
`ε`-equilibrium across all 17 states and arbitrary history-dependent deviations. -/
theorem phase7_solan_vieille_delivers_at_C_stage_g0 {ε : ℝ} (hε : (32 / 6475 : ℝ) < ε) :
    (∀ T : ℕ, Uniform.Phase7.cesaroHorizonN (34400 / 6475) (32 / 6475) ε ≤ T →
      solanVieille2002Scaled.Delivers (fun x => average x T)
        Uniform.Phase7.svScaledTargetPayoff ε periodTwoProfile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ (ε - 32 / 6475) / (34400 / 6475) →
      solanVieille2002Scaled.Delivers (fun x => discounted x l)
        Uniform.Phase7.svScaledTargetPayoff ε periodTwoProfile) :=
  Uniform.Phase7.solanVieille2002Scaled_delivers_at_C_stage_g0 hε

/-- Constructive P1 refined Solan--Vieille `(1/4, 4/15)` delivery on `solanVieille2002` at
every `ε > 1 / 93` (explicit Cesàro and discounted thresholds). -/
theorem phase7_solan_vieille_refined_delivers_explicit {ε : ℝ} (hε : (1 / 93 : ℝ) < ε) :
    (∀ T : ℕ, Uniform.Phase7.cesaroHorizonN 2 (1 / 93) ε ≤ T →
      solanVieille2002.Delivers (fun x => average x T)
        (Uniform.Phase7.periodicTargetPayoff
          Uniform.Audit.RationalCertificate.svRawTable (by decide : 0 < 2)
          Uniform.Phase7.svRefinedProfile)
        ε Uniform.Phase7.svRefinedRawPeriodicReceipt.profile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ (ε - 1 / 93) / 2 →
      solanVieille2002.Delivers (fun x => discounted x l)
        (Uniform.Phase7.periodicTargetPayoff
          Uniform.Audit.RationalCertificate.svRawTable (by decide : 0 < 2)
          Uniform.Phase7.svRefinedProfile)
        ε Uniform.Phase7.svRefinedRawPeriodicReceipt.profile) :=
  Uniform.Phase7.solanVieille2002_refined_delivers_explicit hε

/-- Constructive P1 cyclic 3-player period-3 (`p = 3`) quitting-game delivery at every
`ε > 0` with exact `0` regret, explicit horizon `T ≥ max 1 ⌈2 / ε⌉`, and `0 < l ≤ ε / 2`. -/
theorem phase7_cyclic_period3_delivers_explicit {ε : ℝ} (hε : 0 < ε) :
    (∀ T : ℕ, Uniform.Phase7.cesaroHorizonN 2 0 ε ≤ T →
      (Uniform.Phase7.tableToStochasticGame Uniform.Phase7.cyclicThreePlayerTable).Delivers
        (fun x => average x T)
        (Uniform.Phase7.periodicTargetPayoff Uniform.Phase7.cyclicThreePlayerTable
          (by decide : 0 < 3) Uniform.Phase7.cyclicThreePlayerProfile)
        ε Uniform.Phase7.cyclicThreePlayerReceipt.profile) ∧
    (∀ l : ℝ, 0 < l → l < 1 → l ≤ ε / 2 →
      (Uniform.Phase7.tableToStochasticGame Uniform.Phase7.cyclicThreePlayerTable).Delivers
        (fun x => discounted x l)
        (Uniform.Phase7.periodicTargetPayoff Uniform.Phase7.cyclicThreePlayerTable
          (by decide : 0 < 3) Uniform.Phase7.cyclicThreePlayerProfile)
        ε Uniform.Phase7.cyclicThreePlayerReceipt.profile) :=
  Uniform.Phase7.cyclicThreePlayer_delivers_explicit hε

end Uniform.Audit.Interface
