/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Two

/-! # Residual cases for periodic existence -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A game left over after the stationary constructions. Only players who
accept their solo exit must hurt a rival. -/
structure Residual (Q : QuittingGame I) : Prop where
  three : 3 ≤ Fintype.card I
  noRow : ¬ ∃ b, PureRowNash Q b
  wantsExit : ∃ i, Q.continuation i < Q.payoff (singleQuitAct i) i
  hurts : ∀ m, Q.continuation m ≤ Q.payoff (singleQuitAct m) m →
    ∃ i, Q.payoff (singleQuitAct m) i < Q.payoff (singleQuitAct i) i

theorem periodic_or_residual (Q : QuittingGame I) : PeriodicExistence Q ∨ Residual Q := by
  by_cases hn : Fintype.card I ≤ 2
  · exact .inl (periodic_of_card_le_two Q hn)
  by_cases hp : ∃ b, PureRowNash Q b
  · exact .inl (periodic_of_pure_row hp.choose_spec)
  by_cases hw : ∀ i, Q.payoff (singleQuitAct i) i ≤ Q.continuation i
  · exact .inl (periodic_of_wait hw)
  push Not at hw
  by_cases hh : ∃ m, Q.continuation m ≤ Q.payoff (singleQuitAct m) m ∧ Harmless Q m
  · obtain ⟨m, hm, hr⟩ := hh
    exact .inl (periodic_of_harmless m hm hr)
  refine .inr ⟨by omega, hp, hw, fun m hm => ?_⟩
  by_contra! h
  exact hh ⟨m, hm, h⟩

/-- The remaining solo-preference case has no harmless solo exit. -/
def SoloResidual (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  ∀ Q : QuittingGame I, Residual Q →
    (∀ i, Q.continuation i ≤ Q.payoff (singleQuitAct i) i) → PeriodicExistence Q

/-- In the remaining small games there is a strict preference in each direction. -/
def MixedResidual (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  Fintype.card I ≤ 4 → ∀ Q : QuittingGame I, Residual Q →
    (∃ i, Q.payoff (singleQuitAct i) i < Q.continuation i) → PeriodicExistence Q

theorem solo_iff_residual : CardozoQuittingSPESoloQuitPreferenceStmt I ↔ SoloResidual I := by
  constructor
  · exact fun h Q _ hs => h Q hs
  · intro h Q hs
    exact (periodic_or_residual Q).elim id fun hr => h Q hr hs

theorem four_iff_residual (hc : Fintype.card I ≤ 4) :
    CardozoQuittingSPEAtMostFourStmt I ↔ SoloResidual I ∧ MixedResidual I := by
  constructor
  · exact fun h => ⟨fun Q _ _ => h hc Q, fun _ Q _ _ => h hc Q⟩
  · rintro ⟨hs, hm⟩ _ Q
    rcases periodic_or_residual Q with h | hr
    · exact h
    by_cases hp : ∀ i, Q.continuation i ≤ Q.payoff (singleQuitAct i) i
    · exact hs Q hr hp
    push Not at hp
    exact hm hc Q hr hp

theorem atMostFour_of_card_le_two (hc : Fintype.card I ≤ 2) :
    CardozoQuittingSPEAtMostFourStmt I :=
  fun _ Q => periodic_of_card_le_two Q hc

end Uniform.Frontier.CardozoQuittingSPE2026
