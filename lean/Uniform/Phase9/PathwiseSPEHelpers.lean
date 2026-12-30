/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Order.LiminfLimsup
public import Uniform.CardozoQuittingSPE2026

/-!
# P2 Subgame `liminf`/`limsup` Helpers for Quitting-Game SPE (`Uniform.Phase9.PathwiseSPEHelpers`)

Connects UNIFORM's finite-history subgame delivery predicates (`SubgameDelivers`,
`IsUndiscountedSubgamePerfectEpsEq`) and `CardozoQuittingSPE2026.at_most_four` to asymptotic
`Filter.liminf` / `Filter.limsup` bounds on expected Cesàro subgame payoffs for every finite
public history `h`, state `s`, player `i`, and arbitrary history-dependent unilateral deviation `τ`.

## Closed Results (Complete Kernel Proofs)

* `abs_average_subgameStream_le_payoffBound`: uniform bound `|average (subgameStream G h s σ i) n|
  ≤ G.payoffBound` for every `n ≥ 1`.
* `subgame_liminf_ge_of_subgameDelivers`: `v h s i - ε ≤ Filter.liminf (average ...) atTop`.
* `subgame_limsup_le_of_subgameDelivers`: `Filter.limsup (average ...) atTop ≤ v h s i + ε`.
* `subgame_deviation_limsup_le_of_subgameDelivers`: for every unilateral deviation `τ`,
  `Filter.limsup (average (subgameStream G h s τ i)) atTop ≤
    Filter.limsup (average (subgameStream G h s σ i)) atTop + ε` and `≤ v h s i + 2 * ε`.
* `at_most_four_subgame_liminf_limsup`: instantiates `CardozoQuittingSPE2026.at_most_four` for
  every finite quitting game with `|I| ≤ 4` to obtain periodic profiles with uniform subgame
  `liminf`/`limsup` bounds across all histories and deviations.

## Remaining Open P2 Subgoal (Documented Honestly, Zero Proof Escapes)

Upgrading from expected Cesàro subgame `liminf`/`limsup` (`liminf_n E[avg_n]`, `limsup_n E[avg_n]`)
to *pathwise* expectation of `liminf`/`limsup` (`E[liminf_n avg_n]`, `E[limsup_n avg_n]`) under the
subgame conditional play-law `Law p (shiftPlan σ h) μ` for arbitrary finite public histories `h`
remains `OPEN` (absorbing-game initial-history pathwise `liminf`/`limsup` is closed in
`Uniform.Phase7.PlayLaw`).
-/

@[expose] public noncomputable section

open Filter Finset
open Uniform.MathEconLib991
open Uniform.CardozoQuittingSPE2026

namespace Uniform.Phase9.PathwiseSPEHelpers

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Uniform absolute bound on finite-horizon Cesàro averages of `subgameStream`. -/
theorem abs_average_subgameStream_le_payoffBound
    (G : Game A) (h : History A) (s : S) (σ : Profile A) (i : I) (n : ℕ) :
    |average (subgameStream G h s σ i) n| ≤ G.payoffBound := by
  by_cases hn : n = 0
  · subst hn
    simp [average, G.payoffBound_nonneg]
  · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold average subgameStream
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      |∑ t ∈ range n, G.stage σ i t h s|
          ≤ ∑ t ∈ range n, |G.stage σ i t h s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range n, G.payoffBound :=
          Finset.sum_le_sum fun t _ => G.abs_stage_le_payoffBound σ i t h s
      _ = G.payoffBound * (n : ℝ) := by simp [mul_comm]

/-- `average (subgameStream G h s σ i)` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_average_subgameStream
    (G : Game A) (h : History A) (s : S) (σ : Profile A) (i : I) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => average (subgameStream G h s σ i) n) := by
  refine ⟨G.payoffBound, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => ?_)⟩
  exact (abs_le.mp (abs_average_subgameStream_le_payoffBound G h s σ i n)).2

/-- `average (subgameStream G h s σ i)` is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_average_subgameStream
    (G : Game A) (h : History A) (s : S) (σ : Profile A) (i : I) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => average (subgameStream G h s σ i) n) := by
  refine ⟨-G.payoffBound, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => ?_)⟩
  exact (abs_le.mp (abs_average_subgameStream_le_payoffBound G h s σ i n)).1

/-- Eventual `SubgameDelivers` implies the asymptotic lower bound `v h s i - ε ≤ liminf`. -/
theorem subgame_liminf_ge_of_subgameDelivers
    (G : Game A) (v : History A → S → I → ℝ) (ε : ℝ) (σ : Profile A) (N : ℕ)
    (hAvg : ∀ n ≥ N, SubgameDelivers G (fun x => average x n) v ε σ)
    (h : History A) (s : S) (i : I) :
    v h s i - ε ≤ Filter.liminf (fun n => average (subgameStream G h s σ i) n) Filter.atTop := by
  refine Filter.le_liminf_of_le
    (isBoundedUnder_le_average_subgameStream G h s σ i).isCoboundedUnder_ge ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hval := (hAvg n hn h s i).1
  linarith [(abs_le.mp hval).1]

/-- Eventual `SubgameDelivers` implies the asymptotic upper bound `limsup ≤ v h s i + ε`. -/
theorem subgame_limsup_le_of_subgameDelivers
    (G : Game A) (v : History A → S → I → ℝ) (ε : ℝ) (σ : Profile A) (N : ℕ)
    (hAvg : ∀ n ≥ N, SubgameDelivers G (fun x => average x n) v ε σ)
    (h : History A) (s : S) (i : I) :
    Filter.limsup (fun n => average (subgameStream G h s σ i) n) Filter.atTop ≤ v h s i + ε := by
  refine Filter.limsup_le_of_le
    (isBoundedUnder_ge_average_subgameStream G h s σ i).isCoboundedUnder_le ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hval := (hAvg n hn h s i).1
  linarith [(abs_le.mp hval).2]

/-- Eventual `SubgameDelivers` implies every unilateral deviation `τ` has asymptotic
`limsup` bounded by `v h s i + 2 * ε` and by `limsup(σ) + ε` across every subgame `(h, s)`. -/
theorem subgame_deviation_limsup_le_of_subgameDelivers
    (G : Game A) (v : History A → S → I → ℝ) (ε : ℝ) (σ : Profile A) (N : ℕ)
    (hAvg : ∀ n ≥ N, SubgameDelivers G (fun x => average x n) v ε σ)
    (h : History A) (s : S) (i : I) (τ : Profile A) (hdev : ∀ j, j ≠ i → τ j = σ j) :
    Filter.limsup (fun n => average (subgameStream G h s τ i) n) Filter.atTop ≤ v h s i + 2 * ε ∧
    Filter.limsup (fun n => average (subgameStream G h s τ i) n) Filter.atTop ≤
      Filter.limsup (fun n => average (subgameStream G h s σ i) n) Filter.atTop + ε := by
  have hcob_τ := (isBoundedUnder_ge_average_subgameStream G h s τ i).isCoboundedUnder_le
  have hbdd_σ := isBoundedUnder_le_average_subgameStream G h s σ i
  constructor
  · refine Filter.limsup_le_of_le hcob_τ ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hval := (hAvg n hn h s i).1
    have hno := (hAvg n hn h s i).2 τ hdev
    linarith [(abs_le.mp hval).2, hno]
  · have hmono :
        Filter.limsup (fun n => average (subgameStream G h s τ i) n) Filter.atTop ≤
          Filter.limsup (fun n => average (subgameStream G h s σ i) n + ε) Filter.atTop := by
      refine Filter.limsup_le_limsup ?_ hcob_τ ?_
      · filter_upwards [Filter.eventually_ge_atTop N] with n hn
        exact (hAvg n hn h s i).2 τ hdev
      · obtain ⟨M, hM⟩ := hbdd_σ
        refine ⟨M + ε, Filter.eventually_map.mpr ?_⟩
        filter_upwards [Filter.eventually_map.mp hM] with n hn
        linarith
    have hshift :
        Filter.limsup (fun n => average (subgameStream G h s σ i) n + ε) Filter.atTop ≤
          Filter.limsup (fun n => average (subgameStream G h s σ i) n) Filter.atTop + ε := by
      have hcob_add :
          Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
            (fun n => average (subgameStream G h s σ i) n + ε) := by
        obtain ⟨m, hm⟩ := isBoundedUnder_ge_average_subgameStream G h s σ i
        have hge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
            (fun n => average (subgameStream G h s σ i) n + ε) := by
          refine ⟨m + ε, Filter.eventually_map.mpr ?_⟩
          filter_upwards [Filter.eventually_map.mp hm] with n hn
          linarith
        exact hge.isCoboundedUnder_le
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      refine Filter.limsup_le_of_le hcob_add ?_
      have hev := Filter.eventually_lt_of_limsup_lt
        (lt_add_of_pos_right _ hδ) hbdd_σ
      filter_upwards [hev] with n hn
      linarith
    exact le_trans hmono hshift

/-- Direct `liminf`/`limsup` subgame bounds for any undiscounted subgame-perfect `ε`-equilibrium. -/
theorem subgame_liminf_limsup_of_isUndiscountedSPE
    (G : Game A) (ε : ℝ) (σ : Profile A)
    (hSPE : IsUndiscountedSubgamePerfectEpsEq G ε σ) :
    ∃ v : History A → S → I → ℝ,
      ∀ (h : History A) (s : S) (i : I),
        v h s i - ε ≤ Filter.liminf (fun n => average (subgameStream G h s σ i) n) Filter.atTop ∧
        Filter.limsup (fun n => average (subgameStream G h s σ i) n) Filter.atTop ≤ v h s i + ε ∧
        ∀ τ : Profile A, (∀ j, j ≠ i → τ j = σ j) →
          Filter.limsup (fun n => average (subgameStream G h s τ i) n) Filter.atTop ≤
            v h s i + 2 * ε := by
  obtain ⟨v, N, _, _, _, _, hAvg, _⟩ := hSPE
  refine ⟨v, fun h s i => ⟨?_, ?_, ?_⟩⟩
  · exact subgame_liminf_ge_of_subgameDelivers G v ε σ N hAvg h s i
  · exact subgame_limsup_le_of_subgameDelivers G v ε σ N hAvg h s i
  · intro τ hdev
    exact (subgame_deviation_limsup_le_of_subgameDelivers G v ε σ N hAvg h s i τ hdev).1

/-- Instantiation of `CardozoQuittingSPE2026.at_most_four` yielding periodic profiles with
uniform subgame `liminf`/`limsup` expected Cesàro bounds across all public histories and
unilateral deviations for every finite quitting game with `|I| ≤ 4`. -/
theorem at_most_four_subgame_liminf_limsup
    {I : Type} [Fintype I] [DecidableEq I] (hCard : Fintype.card I ≤ 4)
    (Q : QuittingGame I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (σ : Profile (@quittingAction I))
      (v : History (@quittingAction I) → QuittingState I → I → ℝ),
      IsPeriodicProfile p σ ∧
      ∀ (h : History (@quittingAction I)) (s : QuittingState I) (i : I),
        v h s i - ε ≤
          Filter.liminf (fun n => average (subgameStream Q.toStochasticGame h s σ i) n)
            Filter.atTop ∧
        Filter.limsup (fun n => average (subgameStream Q.toStochasticGame h s σ i) n)
            Filter.atTop ≤ v h s i + ε ∧
        ∀ τ : Profile (@quittingAction I), (∀ j, j ≠ i → τ j = σ j) →
          Filter.limsup (fun n => average (subgameStream Q.toStochasticGame h s τ i) n)
            Filter.atTop ≤ v h s i + 2 * ε := by
  obtain ⟨p, σ, hPer, hSPE⟩ := Uniform.CardozoQuittingSPE2026.at_most_four hCard Q ε hε
  obtain ⟨v, hv⟩ := subgame_liminf_limsup_of_isUndiscountedSPE Q.toStochasticGame ε σ hSPE
  exact ⟨p, σ, v, hPer, hv⟩

end Uniform.Phase9.PathwiseSPEHelpers
