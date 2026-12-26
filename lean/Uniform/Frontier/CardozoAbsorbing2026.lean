/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.TwoAndThreePlayer
public import Uniform.Frontier.Cardozo.LimitingMinmax
public import Uniform.Frontier.Cardozo.SafeLabels
public import Uniform.Frontier.Cardozo.LabelTransport

/-!
# UNPROVED — uniform equilibrium in finite absorbing games

The limiting minmax vector is constructed in `LimitingMinmax`. The finite-tree
test, monitoring and punishment arguments live in `GeneralNPlayer`. `TreePrice`
gives the price descent estimate and a safe-equilibrium restriction at a minimum.
The cube degree now supplies auxiliary Nash existence. The finite list of
protected representatives and the induction over price components are proved
separately. The local degree comparison for these representatives in the
positive-error, positive-exit case remains open (Cardozo 2612.27766v1).
The default library does not import this file.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Frontier.Cardozo

namespace Uniform.Frontier.CardozoAbsorbing2026

/-- Preserve the original interface using the semialgebraic projection proof. -/
theorem exists_limiting_minmax
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ ℓ : I → ℝ, HasLimitingMinmax G s₀ ℓ :=
  Uniform.Frontier.Cardozo.exists_limiting_minmax G s₀ hAbs

/-- UNPROVED. Local index comparison for the fixed Section 5 list. At the
global minimum there is no cheaper output, so the unit degree must contribute
a strict label. At a first loss one needs the residual-degree comparison (11)
on a lower component meeting the loss set. The cube normalization alone does
not identify these local groups. -/
theorem local_label_degree_comparison
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (h W : ℝ) (D : I → ℝ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hf : FirstFloor G s₀ ℓ h)
    (hexit : ∃ b, 0 < exitProb G s₀ b)
    (hsafe : ∃ x, IsSafeProduct G s₀ x ∧ ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j) :
    0 < (strictLabels G s₀ (safeLabels G s₀ ℓ) D).card ∧
      FirstLossComparison (priceBox G ℓ h) (fun E => treePrice G s₀ ℓ E h W)
        (strictLabels G s₀ (safeLabels G s₀ ℓ)) := by
  sorry

/-- The no-exit and multiple-controller witness cases are direct. In the
remaining case apply the local count and transport strictness to the floor. -/
theorem exists_strict_floor_of_priceMinimum
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (h W : ℝ) (D : I → ℝ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hf : FirstFloor G s₀ ℓ h) :
    ∃ x : MixedRow A s₀, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
      ∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2) := by
  by_cases hexit : ∃ b, 0 < exitProb G s₀ b
  · by_cases hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j
    · obtain ⟨hn, hc⟩ := local_label_degree_comparison G s₀ hAbs ℓ hl h W D hh hsmall
        gap hm hf hexit hm.exists_safe hsingle
      exact strict_floor_of_local_count hm hl hh
        (fun _ hx => ⟨(safeLabels_protected hl hx hh).1,
          fun i _ => (safeLabels_protected hl hx hh).2 i⟩) hn hc
    · push Not at hsingle
      obtain ⟨x, hx, hv, -⟩ := hsingle
      exact ⟨x, hx, hv⟩
  · exact strict_floor_no_exit hl hh fun b =>
      le_antisymm (not_lt.mp fun hb => hexit ⟨b, hb⟩) (exitProb_nonneg G s₀ b)

/-- The fixed-scale selection statement suffices for the entire family in (S).
Use the gap at twice the requested scale to leave slack in the error bound. -/
theorem safeProductProposition_of_floor_selection
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} {ℓ : I → ℝ} (hl : HasLimitingMinmax G s₀ ℓ)
    (hp : ¬ HasVanishingTreeError G s₀ ℓ)
    (select : ∀ (h W : ℝ) (D : I → ℝ), 0 < h → h < 1 / 8 →
      TreeGap G s₀ ℓ (2 * h) → PriceMinimum G s₀ ℓ h W D → FirstFloor G s₀ ℓ h →
      ∃ x : MixedRow A s₀, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
        ∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) :
    SafeProductProposition G s₀ ℓ := by
  obtain ⟨δ, hd, hmin⟩ := priceMinimum_of_not_vanishing hl hp
  refine ⟨min (δ / 2) (1 / 8), by positivity, fun h hh hlt => ?_⟩
  obtain ⟨hδ, hsmall⟩ := lt_min_iff.mp hlt
  obtain ⟨_, W, D, hm⟩ := hmin h hh (by linarith)
  exact select h W D hh hsmall (hmin (2 * h) (by positivity) (by linarith)).1 hm
    (firstFloor_of_minmax hl hh)

/-- UNPROVED. This implication uses the open fixed-scale selection statement. -/
theorem exists_safeProductProposition_of_not_vanishingTreeError
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (hp : ¬ HasVanishingTreeError G s₀ ℓ) :
    SafeProductProposition G s₀ ℓ :=
  safeProductProposition_of_floor_selection hl hp
    (exists_strict_floor_of_priceMinimum G s₀ hAbs ℓ hl)

/-- UNPROVED for general finite absorbing games. The subsingleton case is independent
of the open selection step. -/
theorem exists_uniform_equilibrium_absorbing_finite
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  by_cases hc : Fintype.card I ≤ 1
  · exact exists_uniform_equilibrium_absorbing_card_le_one G s₀ hAbs hc
  obtain ⟨ℓ, hl⟩ := exists_limiting_minmax G s₀ hAbs
  exact exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy hAbs ℓ hl
    (exists_safeProductProposition_of_not_vanishingTreeError G s₀ hAbs ℓ hl)

/-- UNPROVED for general quitting games. The at-most-two-player case is unconditional. -/
theorem exists_uniform_equilibrium_quitting_finite
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v := by
  by_cases hc : Fintype.card I ≤ 2
  · exact exists_uniform_equilibrium_quitting_card_le_two Q hc
  exact exists_uniform_equilibrium_absorbing_finite Q.toStochasticGame none
    (quittingGame_isAbsorbingGame Q)

end Uniform.Frontier.CardozoAbsorbing2026
