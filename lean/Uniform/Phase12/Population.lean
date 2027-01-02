/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Signal

/-! # Influence of one agent on empirical observables and mean-field stability -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

/-- Any unit-interval test of the empirical distribution changes by at most 1/N. -/
theorem empiricalInfluence {X : Type} {N : ℕ} (x : Fin N → X) (i : Fin N) (y : X)
    (f : X → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ j, f (Function.update x i y j)) / N - (∑ j, f (x j)) / N| ≤ 1 / (N : ℝ) := by
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨by linarith [(hf y).2, (hf (x i)).1],
      by linarith [(hf y).1, (hf (x i)).2]⟩
  · intro j _ hj
    simp [hj]
  · simp

/-! ## Section 1: Bounded Observables, Hamming-Distance Lipschitzness & Mean-Field ε-Stability -/

section PopulationMeanField

/-- Empirical average of an observable `f : X → ℝ` over a population profile `x : Fin N → X`. -/
def empiricalMean {X : Type} {N : ℕ} (x : Fin N → X) (f : X → ℝ) : ℝ :=
  (∑ j : Fin N, f (x j)) / (N : ℝ)

/-- Generalized single-agent influence bound for any bounded observable `f : X → [m, M]`:
replacing one agent perturbs the empirical mean by at most `(M - m) / N`. -/
theorem empiricalInfluence_bounded {X : Type} {N : ℕ} (x : Fin N → X) (i : Fin N) (y : X)
    (f : X → ℝ) {m M : ℝ} (hf : ∀ a, f a ∈ Set.Icc m M) :
    |empiricalMean (Function.update x i y) f - empiricalMean x f| ≤ (M - m) / (N : ℝ) := by
  unfold empiricalMean
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨by linarith [(hf y).2, (hf (x i)).1],
      by linarith [(hf y).1, (hf (x i)).2]⟩
  · intro j _ hj
    simp [hj]
  · simp

/-- **Multi-Agent Hamming-Distance Empirical Stability:**
For any two population profiles `x, y : Fin N → X` and bounded observable `f : X → [m, M]`,
`|empiricalMean x f - empiricalMean y f| ≤ hamming(x, y) * (M - m) / N`. -/
theorem empiricalInfluence_hamming {X : Type} [DecidableEq X] {N : ℕ}
    (x y : Fin N → X) (f : X → ℝ) {m M : ℝ} (hf : ∀ a, f a ∈ Set.Icc m M) :
    |empiricalMean x f - empiricalMean y f| ≤
      ((Finset.univ.filter (fun j : Fin N => x j ≠ y j)).card : ℝ) * (M - m) / (N : ℝ) := by
  unfold empiricalMean
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hzero : ∀ j ∈ Finset.univ, j ∉ Finset.univ.filter (fun j : Fin N => x j ≠ y j) →
      f (x j) - f (y j) = 0 := by
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    rw [hj, sub_self]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  calc
    |∑ j ∈ Finset.univ.filter (fun j : Fin N => x j ≠ y j), (f (x j) - f (y j))|
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => x j ≠ y j), |f (x j) - f (y j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => x j ≠ y j), (M - m) :=
        Finset.sum_le_sum fun j _ =>
          abs_sub_le_iff.mpr ⟨by linarith [(hf (x j)).2, (hf (y j)).1],
            by linarith [(hf (x j)).1, (hf (y j)).2]⟩
    _ = ((Finset.univ.filter (fun j : Fin N => x j ≠ y j)).card : ℝ) * (M - m) := by
        simp only [Finset.sum_const, nsmul_eq_mul]

/-- **Mean-Field Approximate Equilibrium Transfer (`O(L / N)` Stability):**
If an `N`-player anonymous game payoff `u a (empiricalMean x f)` is `L`-Lipschitz in the
empirical mean of a `[0, 1]`-valued observable `f`, and `x` is a mean-field best-response
profile against the frozen empirical mean `μ = empiricalMean x f` (within `η`), then `x` is an
`(η + L / N)`-Nash equilibrium of the finite `N`-player game! -/
theorem meanField_nash_of_lipschitz {X : Type} {N : ℕ} (x : Fin N → X)
    (f : X → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (u : X → ℝ → ℝ) {L η : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a m₁ m₂, |u a m₁ - u a m₂| ≤ L * |m₁ - m₂|)
    (hmf : ∀ (i : Fin N) (y : X), u y (empiricalMean x f) ≤ u (x i) (empiricalMean x f) + η)
    (i : Fin N) (y : X) :
    u y (empiricalMean (Function.update x i y) f) ≤
      u (x i) (empiricalMean x f) + (η + L / (N : ℝ)) := by
  have h1 := hlip y (empiricalMean (Function.update x i y) f) (empiricalMean x f)
  have h2 : |empiricalMean (Function.update x i y) f - empiricalMean x f| ≤ 1 / (N : ℝ) :=
    empiricalInfluence x i y f hf
  have h3 : L * |empiricalMean (Function.update x i y) f - empiricalMean x f| ≤ L / (N : ℝ) := by
    calc
      L * |empiricalMean (Function.update x i y) f - empiricalMean x f|
          ≤ L * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left h2 hL
      _ = L / (N : ℝ) := by ring
  have h4 := (abs_le.mp (le_trans h1 h3)).2
  linarith [hmf i y]

/-- Explicit population size threshold: for any `ε > 0` and Lipschitz constant `L ≥ 0`, there
exists `N₀ : ℕ` such that for all `N ≥ N₀`, every mean-field exact best-response profile is an
`ε`-Nash equilibrium of the `N`-player game. -/
theorem exists_population_threshold_for_meanField_nash {L ε : ℝ} (_hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → L / (N : ℝ) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (L / ε)
  refine ⟨max M 1, le_max_right M 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_trans (le_max_right M 1) hN)
  have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left M 1) hN)
  have h1 : L / ε < (N : ℝ) := lt_of_lt_of_le hM hMN
  have h2 : L < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
  exact (div_le_iff₀ hN_pos).mpr (by linarith)

end PopulationMeanField

/-! ## Section 2: Multistate Empirical Distributions & Mean-Field Equilibrium Convergence (`#8`) -/

section MultistatePopulationConvergence

variable {S A : Type} [Fintype S] [DecidableEq S]

/-- Exact empirical state distribution `empiricalDist hN x : FinDist S` of an `N`-agent
multistate population configuration `x : Fin N → S` (`N > 0`). -/
def empiricalDist {N : ℕ} (hN : 0 < N) (x : Fin N → S) : FinDist S where
  pmf s := ((Finset.univ.filter (fun j : Fin N => x j = s)).card : ℝ) / (N : ℝ)
  nonneg s := by positivity
  sum_one := by
    rw [← Finset.sum_div]
    have hcard :
        (∑ s : S, (Finset.univ.filter (fun j : Fin N => x j = s)).card) = N := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset S))
        (f := x) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hfib
      exact hfib.symm
    have hsum :
        (∑ s : S, ((Finset.univ.filter (fun j : Fin N => x j = s)).card : ℝ)) = (N : ℝ) := by
      exact_mod_cast hcard
    rw [hsum]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    exact div_self hNne

/-- `L¹` (twice total variation) distance between finite distributions on `S`. -/
def l1Dist (μ ν : FinDist S) : ℝ :=
  ∑ s : S, |μ.pmf s - ν.pmf s|

omit [DecidableEq S] in
lemma l1Dist_nonneg (μ ν : FinDist S) : 0 ≤ l1Dist μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq S] in
lemma l1Dist_self (μ : FinDist S) : l1Dist μ μ = 0 := by
  simp [l1Dist]

omit [DecidableEq S] in
lemma l1Dist_comm (μ ν : FinDist S) : l1Dist μ ν = l1Dist ν μ := by
  unfold l1Dist
  refine Finset.sum_congr rfl fun s _ => abs_sub_comm _ _

omit [DecidableEq S] in
lemma l1Dist_triangle (μ ν ξ : FinDist S) : l1Dist μ ξ ≤ l1Dist μ ν + l1Dist ν ξ := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => abs_sub_le (μ.pmf s) (ν.pmf s) (ξ.pmf s)

omit [DecidableEq S] in
lemma l1Dist_le_two (μ ν : FinDist S) : l1Dist μ ν ≤ 2 := by
  unfold l1Dist
  calc
    ∑ s : S, |μ.pmf s - ν.pmf s| ≤ ∑ s : S, (μ.pmf s + ν.pmf s) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 := abs_sub (μ.pmf s) (ν.pmf s)
      rw [abs_of_nonneg (μ.nonneg s), abs_of_nonneg (ν.nonneg s)] at h1
      exact h1
    _ = (∑ s : S, μ.pmf s) + ∑ s : S, ν.pmf s := Finset.sum_add_distrib
    _ = 2 := by rw [μ.sum_one, ν.sum_one]; norm_num

private lemma empiricalDist_pmf_eq_mean {N : ℕ} (hN : 0 < N) (x : Fin N → S) (s : S) :
    (empiricalDist hN x).pmf s = empiricalMean x (fun a => if a = s then (1 : ℝ) else 0) := by
  unfold empiricalDist empiricalMean
  dsimp only
  congr 1
  rw [Finset.sum_boole]

/-- **Multistate Single-Agent `L¹` Influence Bound:**
Replacing a single agent `i`'s state in an `N`-agent multistate configuration shifts the
empirical state distribution `empiricalDist hN x` by at most `2 / N` in `L¹`. -/
theorem empiricalDist_l1_update_le {N : ℕ} (hN : 0 < N) (x : Fin N → S) (i : Fin N) (y : S) :
    l1Dist (empiricalDist hN (Function.update x i y)) (empiricalDist hN x) ≤ 2 / (N : ℝ) := by
  unfold l1Dist
  have hzero : ∀ s : S, s ∉ ({x i, y} : Finset S) →
      |(empiricalDist hN (Function.update x i y)).pmf s - (empiricalDist hN x).pmf s| = 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have heq :
        Finset.univ.filter (fun j : Fin N => Function.update x i y j = s) =
          Finset.univ.filter (fun j : Fin N => x j = s) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact ⟨fun h => absurd h.symm hs.2, fun h => absurd h.symm hs.1⟩
      · rw [Function.update_of_ne hj]
    unfold empiricalDist
    dsimp only
    rw [heq, sub_self, abs_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({x i, y} : Finset S)) (fun s _ hs => hzero s hs)]
  have hbound : ∀ s : S,
      |(empiricalDist hN (Function.update x i y)).pmf s - (empiricalDist hN x).pmf s| ≤
        1 / (N : ℝ) := by
    intro s
    rw [empiricalDist_pmf_eq_mean, empiricalDist_pmf_eq_mean]
    exact empiricalInfluence x i y (fun a => if a = s then (1 : ℝ) else 0) (fun a => by
      split_ifs <;> simp)
  calc
    ∑ s ∈ ({x i, y} : Finset S),
        |(empiricalDist hN (Function.update x i y)).pmf s - (empiricalDist hN x).pmf s|
        ≤ ∑ _s ∈ ({x i, y} : Finset S), (1 / (N : ℝ)) := Finset.sum_le_sum fun s _ => hbound s
    _ = (({x i, y} : Finset S).card : ℝ) * (1 / (N : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (1 / (N : ℝ)) := by
        have hcard : ({x i, y} : Finset S).card ≤ 2 := Finset.card_le_two
        have hcardR : (({x i, y} : Finset S).card : ℝ) ≤ 2 := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = 2 / (N : ℝ) := by ring

/-- One-step multistate mean-field population pushforward (McKean–Vlasov forward step):
given state-and-distribution transition kernel `K : FinDist S → S → FinDist S`, pushes forward
population distribution `μ` via `μ.bind (K μ)`. -/
def mfStep (K : FinDist S → S → FinDist S) (μ : FinDist S) : FinDist S :=
  μ.bind (K μ)

/-- A multistate Mean-Field Equilibrium (MFE) `(π, μStar)` consists of a stationary population
distribution `mfStep K μStar = μStar` and a policy `π : S → A` that is a best response in every
state `s : S` against the equilibrium population distribution `μStar`. -/
def IsMultistateMFE (K : FinDist S → S → FinDist S)
    (u : S → A → FinDist S → ℝ) (π : S → A) (μStar : FinDist S) : Prop :=
  mfStep K μStar = μStar ∧ ∀ (s : S) (a : A), u s a μStar ≤ u s (π s) μStar

omit [DecidableEq S] in
/-- **Geometric Contraction of Multistate Mean-Field Flow:**
If `mfStep K` is an `L¹` contraction with factor `ρ ≥ 0` and fixed point `μStar`, then
`l1Dist ((mfStep K)^[t] μ₀) μStar ≤ ρ ^ t * l1Dist μ₀ μStar` for all `t : ℕ`. -/
theorem mfIter_l1_le_pow (K : FinDist S → S → FinDist S) (μStar : FinDist S) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hfix : mfStep K μStar = μStar)
    (hcon : ∀ μ ν, l1Dist (mfStep K μ) (mfStep K ν) ≤ ρ * l1Dist μ ν)
    (μ₀ : FinDist S) :
    ∀ t : ℕ, l1Dist ((mfStep K)^[t] μ₀) μStar ≤ ρ ^ t * l1Dist μ₀ μStar
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    calc
      l1Dist (mfStep K ((mfStep K)^[t] μ₀)) μStar
          = l1Dist (mfStep K ((mfStep K)^[t] μ₀)) (mfStep K μStar) := by rw [hfix]
      _ ≤ ρ * l1Dist ((mfStep K)^[t] μ₀) μStar := hcon _ _
      _ ≤ ρ * (ρ ^ t * l1Dist μ₀ μStar) :=
          mul_le_mul_of_nonneg_left (mfIter_l1_le_pow K μStar hρ hfix hcon μ₀ t) hρ
      _ = ρ ^ (t + 1) * l1Dist μ₀ μStar := by rw [pow_succ']; ring

omit [DecidableEq S] in
/-- **Global Asymptotic Convergence of Multistate Mean-Field Flow to `μStar`:**
Under strict `L¹` contraction `0 ≤ ρ < 1`, `(mfStep K)^[t] μ₀` converges to `μStar` in `L¹` as
`t → ∞`. -/
theorem mfIter_tendsto_mfe (K : FinDist S → S → FinDist S) (μStar : FinDist S) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hfix : mfStep K μStar = μStar)
    (hcon : ∀ μ ν, l1Dist (mfStep K μ) (mfStep K ν) ≤ ρ * l1Dist μ ν)
    (μ₀ : FinDist S) :
    Filter.Tendsto (fun t => l1Dist ((mfStep K)^[t] μ₀) μStar) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun t => l1Dist_nonneg _ _)
    (fun t => mfIter_l1_le_pow K μStar hρ0 hfix hcon μ₀ t) ?_
  have hpow : Filter.Tendsto (fun t : ℕ => ρ ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  simpa using hpow.mul_const (l1Dist μ₀ μStar)

omit [DecidableEq S] in
/-- **Finite-Population Multistate Shadowing Bound (`#8` Core Theorem):**
Let `μN : ℕ → FinDist S` be any finite-population multistate empirical trajectory whose one-step
propagation-of-chaos error against the mean-field flow satisfies
`l1Dist (μN (t + 1)) (mfStep K (μN t)) ≤ δ`. Under `L¹` contraction `0 ≤ ρ < 1` around a
stationary MFE `μStar`, the empirical distribution satisfies
`l1Dist (μN t) μStar ≤ ρ ^ t * l1Dist (μN 0) μStar + δ / (1 - ρ)` for every `t : ℕ`. -/
theorem finitePopulation_shadowing_l1_le (K : FinDist S → S → FinDist S) (μStar : FinDist S)
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 ≤ δ) (hfix : mfStep K μStar = μStar)
    (hcon : ∀ μ ν, l1Dist (mfStep K μ) (mfStep K ν) ≤ ρ * l1Dist μ ν)
    (μN : ℕ → FinDist S)
    (hstep : ∀ t : ℕ, l1Dist (μN (t + 1)) (mfStep K (μN t)) ≤ δ) :
    ∀ t : ℕ, l1Dist (μN t) μStar ≤ ρ ^ t * l1Dist (μN 0) μStar + δ / (1 - ρ)
  | 0 => by
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hq : 0 ≤ δ / (1 - ρ) := div_nonneg hδ (le_of_lt h1m)
    simp only [pow_zero, one_mul]
    linarith
  | t + 1 => by
    have hih := finitePopulation_shadowing_l1_le K μStar hρ0 hρ1 hδ hfix hcon μN hstep t
    have h1m : (1 - ρ : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hρ1)
    have htri := l1Dist_triangle (μN (t + 1)) (mfStep K (μN t)) μStar
    have hc : l1Dist (mfStep K (μN t)) μStar ≤ ρ * l1Dist (μN t) μStar := by
      calc
        l1Dist (mfStep K (μN t)) μStar
            = l1Dist (mfStep K (μN t)) (mfStep K μStar) := by rw [hfix]
        _ ≤ ρ * l1Dist (μN t) μStar := hcon (μN t) μStar
    calc
      l1Dist (μN (t + 1)) μStar
          ≤ l1Dist (μN (t + 1)) (mfStep K (μN t)) + l1Dist (mfStep K (μN t)) μStar := htri
      _ ≤ δ + ρ * l1Dist (μN t) μStar := add_le_add (hstep t) hc
      _ ≤ δ + ρ * (ρ ^ t * l1Dist (μN 0) μStar + δ / (1 - ρ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hρ0)
      _ = ρ ^ (t + 1) * l1Dist (μN 0) μStar + δ / (1 - ρ) := by
          rw [pow_succ']
          field_simp [h1m]
          ring

/-- **Multistate `ε`-Nash Transfer from Mean-Field Equilibrium:**
If `(π, μStar)` is a multistate MFE, the stage payoff `u s a μ` is `L`-Lipschitz in `l1Dist`,
and a finite `N`-agent configuration `x : Fin N → S` has `l1Dist (empiricalDist hN x) μStar ≤ η`,
then every unilateral deviation `(y, a)` by any player `i : Fin N` improves player `i`'s payoff
by at most `2 * L * (η + 1 / N)`. -/
theorem multistate_meanField_nash_of_mfe (K : FinDist S → S → FinDist S)
    (u : S → A → FinDist S → ℝ) (π : S → A) (μStar : FinDist S)
    {L η : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s a μ ν, |u s a μ - u s a ν| ≤ L * l1Dist μ ν)
    (hmfe : IsMultistateMFE K u π μStar)
    {N : ℕ} (hN : 0 < N) (x : Fin N → S)
    (hdist : l1Dist (empiricalDist hN x) μStar ≤ η)
    (i : Fin N) (y : S) (a : A) :
    u (x i) a (empiricalDist hN (Function.update x i y)) ≤
      u (x i) (π (x i)) (empiricalDist hN x) + 2 * L * (η + 1 / (N : ℝ)) := by
  have h1 :
      |u (x i) a (empiricalDist hN (Function.update x i y)) - u (x i) a μStar| ≤
        L * (2 / (N : ℝ) + η) := by
    calc
      |u (x i) a (empiricalDist hN (Function.update x i y)) - u (x i) a μStar|
          ≤ L * l1Dist (empiricalDist hN (Function.update x i y)) μStar := hlip _ _ _ _
      _ ≤ L * (l1Dist (empiricalDist hN (Function.update x i y)) (empiricalDist hN x) +
            l1Dist (empiricalDist hN x) μStar) :=
          mul_le_mul_of_nonneg_left (l1Dist_triangle _ _ _) hL
      _ ≤ L * (2 / (N : ℝ) + η) :=
          mul_le_mul_of_nonneg_left (add_le_add (empiricalDist_l1_update_le hN x i y) hdist) hL
  have h2 :
      |u (x i) (π (x i)) (empiricalDist hN x) - u (x i) (π (x i)) μStar| ≤ L * η :=
    le_trans (hlip _ _ _ _) (mul_le_mul_of_nonneg_left hdist hL)
  have hbr : u (x i) a μStar ≤ u (x i) (π (x i)) μStar := hmfe.2 (x i) a
  have h1u := (abs_le.mp h1).2
  have h2l := (abs_le.mp h2).1
  have halg : L * (2 / (N : ℝ) + η) + L * η = 2 * L * (η + 1 / (N : ℝ)) := by ring
  linarith

/-- **Finite-Population Multistate Convergence to `ε`-MFE & `ε`-Nash (`#8` Capstone):**
For any contracting multistate MFE `(π, μStar)` (`0 ≤ ρ < 1`), `L`-Lipschitz payoffs, and target
tolerance `ε > 0`, there exist explicit thresholds `(N₀, T₀, δ₀)` with `0 < δ₀` such that for
every population size `N ≥ N₀`, every multistate trajectory `X : ℕ → Fin N → S` with one-step
mean-field error `≤ δ₀`, and every time `t ≥ T₀`:
1. `l1Dist (empiricalDist hN (X t)) μStar ≤ ε`, and
2. `π` is an `ε`-Nash equilibrium of the finite `N`-player multistate game at state `X t`. -/
theorem exists_multistate_population_mfe_convergence (K : FinDist S → S → FinDist S)
    (u : S → A → FinDist S → ℝ) (π : S → A) (μStar : FinDist S)
    {ρ L ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 ≤ L) (hε : 0 < ε)
    (hlip : ∀ s a μ ν, |u s a μ - u s a ν| ≤ L * l1Dist μ ν)
    (hcon : ∀ μ ν, l1Dist (mfStep K μ) (mfStep K ν) ≤ ρ * l1Dist μ ν)
    (hmfe : IsMultistateMFE K u π μStar) :
    ∃ (N₀ T₀ : ℕ) (δ₀ : ℝ), 1 ≤ N₀ ∧ 0 < δ₀ ∧
      ∀ (N : ℕ) (hN : 0 < N), N₀ ≤ N →
        ∀ (X : ℕ → Fin N → S),
          (∀ t, l1Dist (empiricalDist hN (X (t + 1))) (mfStep K (empiricalDist hN (X t))) ≤ δ₀) →
          ∀ t ≥ T₀,
            l1Dist (empiricalDist hN (X t)) μStar ≤ ε ∧
            ∀ (i : Fin N) (y : S) (a : A),
              u (X t i) a (empiricalDist hN (Function.update (X t) i y)) ≤
                u (X t i) (π (X t i)) (empiricalDist hN (X t)) + ε := by
  let η : ℝ := min ε (ε / (4 * (L + 1)))
  have hηpos : 0 < η := lt_min hε (div_pos hε (by positivity))
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have h2Lη : 2 * L * η ≤ ε / 2 := by
    have hη_le : η ≤ ε / (4 * (L + 1)) := min_le_right _ _
    have hLp : (0 : ℝ) < L + 1 := by linarith
    have hLle : L ≤ L + 1 := by linarith
    calc
      2 * L * η ≤ 2 * (L + 1) * (ε / (4 * (L + 1))) := by
        apply mul_le_mul (by linarith) hη_le (le_of_lt hηpos) (by positivity)
      _ = ε / 2 := by field_simp [ne_of_gt hLp]; ring
  obtain ⟨N₀, hN₀_ge, hN₀⟩ :=
    exists_population_threshold_for_meanField_nash (L := 2 * L) (ε := ε / 2) (by linarith)
      (by linarith)
  have hpow : Filter.Tendsto (fun t : ℕ => ρ ^ t * 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (2 : ℝ)
  have hEv := (Metric.tendsto_atTop.mp hpow) (η / 2) (by linarith)
  obtain ⟨T₀, hT₀⟩ := hEv
  let δ₀ : ℝ := (1 - ρ) * (η / 2)
  have hδ₀pos : 0 < δ₀ := mul_pos (sub_pos.mpr hρ1) (by linarith)
  refine ⟨N₀, T₀, δ₀, hN₀_ge, hδ₀pos, fun N hN hNge X hstep t ht => ?_⟩
  have hshad := finitePopulation_shadowing_l1_le K μStar hρ0 hρ1 (le_of_lt hδ₀pos)
    hmfe.1 hcon (fun k => empiricalDist hN (X k)) hstep t
  have hpow_le : ρ ^ t * l1Dist (empiricalDist hN (X 0)) μStar ≤ η / 2 := by
    have htdist := hT₀ t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htdist
    have hle2 := l1Dist_le_two (empiricalDist hN (X 0)) μStar
    have hmul : ρ ^ t * l1Dist (empiricalDist hN (X 0)) μStar ≤ ρ ^ t * 2 :=
      mul_le_mul_of_nonneg_left hle2 (pow_nonneg hρ0 t)
    linarith
  have hdiv : δ₀ / (1 - ρ) = η / 2 := by
    dsimp only [δ₀]
    field_simp [ne_of_gt (sub_pos.mpr hρ1)]
  have hdist_η : l1Dist (empiricalDist hN (X t)) μStar ≤ η := by linarith
  refine ⟨le_trans hdist_η hη_le_ε, fun i y a => ?_⟩
  have hnash := multistate_meanField_nash_of_mfe K u π μStar hL hlip hmfe hN (X t) hdist_η i y a
  have hNbound : 2 * L / (N : ℝ) ≤ ε / 2 := hN₀ N hNge
  have hterm : 2 * L * (η + 1 / (N : ℝ)) = 2 * L * η + 2 * L / (N : ℝ) := by ring
  linarith

end MultistatePopulationConvergence

end Uniform.Phase12
