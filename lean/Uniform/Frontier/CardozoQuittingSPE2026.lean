/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Mixed
public import Uniform.Frontier.CardozoSPE.Exclusion

/-! # Subgame-perfect equilibria in finite quitting games

UNPROVED count is zero. The equilibrium results are `solo_preference` and
`at_most_four`. The original stationary five-player formulation is refuted by
`not_five_player_stationary`. The contingent formulation is proved by
`contingent_five`, using `five_behavioral` at tolerance 1 / (6 × 10³⁰).
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

/-- The former harmful-exit obligation, now proved via the finite-list lemma. -/
theorem open_harmful_solo (I : Type) [Fintype I] [DecidableEq I] : SoloResidual I :=
  solo_residual

/-- The former opposing-preferences obligation, including the two-rate case. -/
theorem open_mixed_three_four (I : Type) [Fintype I] [DecidableEq I] : MixedResidual I :=
  mixed_residual

/-- Exclusion for all behavioral profiles, including nonperiodic play. -/
theorem open_five_exclusion :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ ∃ σ, IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame ε σ :=
  ⟨1 / (6 * 10 ^ 30), by norm_num, five_behavioral⟩

end Uniform.Frontier.CardozoQuittingSPE2026
