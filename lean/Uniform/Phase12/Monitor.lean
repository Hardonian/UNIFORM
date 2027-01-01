/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Signal

/-! # Second-moment budgets and fiber-to-uniform lifting for private monitoring -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991 Uniform.Phase11.AutonomousDevice
namespace Uniform.Phase12

/-- Apply on each signal fibre with the score centered under obedience or deviation.
Masses need no normalization. Gains outside the error event must be nonpositive. -/
theorem monitorBudget {M : Type} [Fintype M] (p z g : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    {d B V : ℝ} (hd : 0 < d) (hb : 0 ≤ B) (hg : ∀ m, g m ≤ B)
    (good : ∀ m, z m ^ 2 < d ^ 2 → g m ≤ 0)
    (hv : ∑ m, p m * z m ^ 2 ≤ V) :
    ∑ m, p m * g m ≤ V * B / d ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hb)
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m _
  rw [mul_assoc, mul_assoc (p m) (z m ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (hp m)
  rcases lt_or_ge (z m ^ 2) (d ^ 2) with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (good m h) (sq_nonneg d)).trans (by positivity)
  · rw [mul_comm (z m ^ 2)]
    exact (mul_le_mul_of_nonneg_right (hg m) (sq_nonneg d)).trans
      (mul_le_mul_of_nonneg_left h hb)

/-- Second-moment budget allowing a tolerance margin `η` on the non-alarm event
`z m ^ 2 < d ^ 2`. -/
theorem monitorBudgetWithMargin {M : Type} [Fintype M] (p z g : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    {d B V η : ℝ} (hd : 0 < d) (hb : 0 ≤ B) (hg : ∀ m, g m - η ≤ B)
    (good : ∀ m, z m ^ 2 < d ^ 2 → g m ≤ η)
    (hv : ∑ m, p m * z m ^ 2 ≤ V) :
    ∑ m, p m * g m ≤ (∑ m, p m) * η + V * B / d ^ 2 := by
  have h0 : ∑ m, p m * (g m - η) ≤ V * B / d ^ 2 :=
    monitorBudget p z (fun m => g m - η) hp hd hb hg
      (fun m hm => sub_nonpos.mpr (good m hm)) hv
  have hsplit : ∑ m, p m * (g m - η) = (∑ m, p m * g m) - (∑ m, p m) * η := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  linarith

section ProductVariance

/-- Expectation of a single coordinate under a finite product distribution. -/
theorem productD_expect_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ k, Fintype (β k)] (q : ∀ k, FinDist (β k)) (k : ι) (h : β k → ℝ) :
    (FinDist.productD q).expect (fun ω => h (ω k)) = (q k).expect h := by
  unfold FinDist.expect FinDist.productD
  dsimp only
  let F : (j : ι) → β j → ℝ :=
    fun j a => if hjk : j = k then (q j).pmf a * h (hjk ▸ a) else (q j).pmf a
  have hterm : ∀ ω : ∀ j, β j,
      (∏ j : ι, (q j).pmf (ω j)) * h (ω k) = ∏ j : ι, F j (ω j) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).pmf (ω j)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun j => F j (ω j)) (Finset.mem_univ k)]
    have hrest :
        ∏ j ∈ Finset.univ.erase k, (q j).pmf (ω j) =
          ∏ j ∈ Finset.univ.erase k, F j (ω j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [F, hne]
    rw [hrest]
    simp [F, mul_assoc, mul_comm]
  simp_rw [hterm]
  rw [← Fintype.prod_sum F,
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ a : β j, F j a) (Finset.mem_univ k)]
  have hones : ∏ j ∈ Finset.univ.erase k, ∑ a : β j, F j a = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp only [F, hne, ↓reduceDIte]
    exact (q j).sum_one
  rw [hones, mul_one]
  simp [F]

/-- Expectation of the product of two distinct coordinates under a finite product distribution. -/
theorem productD_expect_mul_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ k, Fintype (β k)] (q : ∀ k, FinDist (β k))
    {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (h₁ : β k₁ → ℝ) (h₂ : β k₂ → ℝ) :
    (FinDist.productD q).expect (fun ω => h₁ (ω k₁) * h₂ (ω k₂)) =
      (q k₁).expect h₁ * (q k₂).expect h₂ := by
  unfold FinDist.expect FinDist.productD
  dsimp only
  let F : (j : ι) → β j → ℝ := fun j a =>
    if h1 : j = k₁ then (q j).pmf a * h₁ (h1 ▸ a)
    else if h2 : j = k₂ then (q j).pmf a * h₂ (h2 ▸ a)
    else (q j).pmf a
  have hk₂_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hterm : ∀ ω : ∀ j, β j,
      (∏ j : ι, (q j).pmf (ω j)) * (h₁ (ω k₁) * h₂ (ω k₂)) = ∏ j : ι, F j (ω j) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).pmf (ω j)) (Finset.mem_univ k₁),
      ← Finset.mul_prod_erase (Finset.univ.erase k₁) (fun j => (q j).pmf (ω j)) hk₂_mem,
      ← Finset.mul_prod_erase Finset.univ (fun j => F j (ω j)) (Finset.mem_univ k₁),
      ← Finset.mul_prod_erase (Finset.univ.erase k₁) (fun j => F j (ω j)) hk₂_mem]
    have hrest :
        ∏ j ∈ (Finset.univ.erase k₁).erase k₂, (q j).pmf (ω j) =
          ∏ j ∈ (Finset.univ.erase k₁).erase k₂, F j (ω j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj2 : j ≠ k₂ := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [F, hj1, hj2]
    rw [hrest]
    simp only [F, ↓reduceDIte, hne.symm]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum F,
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ a : β j, F j a) (Finset.mem_univ k₁),
    ← Finset.mul_prod_erase (Finset.univ.erase k₁) (fun j => ∑ a : β j, F j a) hk₂_mem]
  have hones : ∏ j ∈ (Finset.univ.erase k₁).erase k₂, ∑ a : β j, F j a = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hj2 : j ≠ k₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [F, hj1, hj2, ↓reduceDIte]
    exact (q j).sum_one
  rw [hones, mul_one]
  simp [F, hne.symm]

/-- Exact `1 / K` variance decay for the empirical mean of `K` independent centered scores
drawn from a finite product distribution. -/
theorem productEmpiricalMeanVariance {K : ℕ} (hK : 0 < K) {α : Type*} [Fintype α]
    (q : Fin K → FinDist α) (f : Fin K → α → ℝ) {σ2 : ℝ}
    (hmean : ∀ k, (q k).expect (f k) = 0)
    (hvar : ∀ k, (q k).expect (fun a => (f k a) ^ 2) ≤ σ2) :
    (FinDist.productD q).expect
        (fun ω => ((∑ k : Fin K, f k (ω k)) / (K : ℝ)) ^ 2) ≤ σ2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hexpand : ∀ ω : Fin K → α,
      ((∑ k : Fin K, f k (ω k)) / (K : ℝ)) ^ 2 =
        (∑ k₁ : Fin K, ∑ k₂ : Fin K, f k₁ (ω k₁) * f k₂ (ω k₂)) / (K : ℝ) ^ 2 := by
    intro ω
    rw [div_pow, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexpand, div_eq_mul_inv]
  have hmul : (FinDist.productD q).expect
      (fun ω => (∑ k₁ : Fin K, ∑ k₂ : Fin K, f k₁ (ω k₁) * f k₂ (ω k₂)) * ((K : ℝ) ^ 2)⁻¹) =
      ((FinDist.productD q).expect
        (fun ω => ∑ k₁ : Fin K, ∑ k₂ : Fin K, f k₁ (ω k₁) * f k₂ (ω k₂))) * ((K : ℝ) ^ 2)⁻¹ := by
    unfold FinDist.expect
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hmul]
  have hsum_exp : (FinDist.productD q).expect
      (fun ω => ∑ k₁ : Fin K, ∑ k₂ : Fin K, f k₁ (ω k₁) * f k₂ (ω k₂)) =
      ∑ k₁ : Fin K, ∑ k₂ : Fin K,
        (FinDist.productD q).expect (fun ω => f k₁ (ω k₁) * f k₂ (ω k₂)) := by
    unfold FinDist.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
  rw [hsum_exp]
  have hdiag : ∀ k₁ : Fin K,
      ∑ k₂ : Fin K, (FinDist.productD q).expect (fun ω => f k₁ (ω k₁) * f k₂ (ω k₂)) =
        (q k₁).expect (fun a => (f k₁ a) ^ 2) := by
    intro k₁
    rw [Finset.sum_eq_single k₁]
    · simp_rw [← sq]
      exact productD_expect_coord q k₁ (fun a => (f k₁ a) ^ 2)
    · intro k₂ _ hne
      rw [productD_expect_mul_coords q hne.symm (f k₁) (f k₂), hmean k₁, hmean k₂, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k₁) hnot
  simp_rw [hdiag]
  have hle : ∑ k : Fin K, (q k).expect (fun a => (f k a) ^ 2) ≤ (K : ℝ) * σ2 := by
    calc ∑ k : Fin K, (q k).expect (fun a => (f k a) ^ 2)
        ≤ ∑ _k : Fin K, σ2 := Finset.sum_le_sum fun k _ => hvar k
      _ = (K : ℝ) * σ2 := by simp
  calc (∑ k : Fin K, (q k).expect (fun a => (f k a) ^ 2)) * ((K : ℝ) ^ 2)⁻¹
      ≤ ((K : ℝ) * σ2) * ((K : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = σ2 * (K : ℝ)⁻¹ := by
        field_simp [ne_of_gt hKpos]

/-- Monitoring budget for `K`-sample empirical mean tests over a finite product law. -/
theorem productMeanMonitoringBudget {K : ℕ} (hK : 0 < K) {α : Type} [Fintype α]
    (q : Fin K → FinDist α) (f : Fin K → α → ℝ) (g : (Fin K → α) → ℝ)
    {σ2 d B η : ℝ} (hd : 0 < d) (hb : 0 ≤ B)
    (hmean : ∀ k, (q k).expect (f k) = 0)
    (hvar : ∀ k, (q k).expect (fun a => (f k a) ^ 2) ≤ σ2)
    (hg : ∀ ω, g ω - η ≤ B)
    (good : ∀ ω, ((∑ k : Fin K, f k (ω k)) / (K : ℝ)) ^ 2 < d ^ 2 → g ω ≤ η) :
    (FinDist.productD q).expect g ≤ η + σ2 * B / ((K : ℝ) * d ^ 2) := by
  have hbud := monitorBudgetWithMargin
    (FinDist.productD q).pmf
    (fun ω : Fin K → α => (∑ k : Fin K, f k (ω k)) / (K : ℝ))
    g
    (FinDist.productD q).nonneg
    hd hb hg good
    (productEmpiricalMeanVariance hK q f hmean hvar)
  rw [(FinDist.productD q).sum_one, one_mul] at hbud
  refine hbud.trans_eq ?_
  ring

end ProductVariance

section PrivateLifting

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- On any single private-signal fiber `{m // m i = x}`, a second-moment monitoring score
bounds the unnormalized fiber regret using the game's intrinsic payoff cap `2 * G.payoffBound`. -/
theorem fiberRegretOfScore (G : Game A) (D : PrivateCorrelationDevice A) (s : S) (i : I)
    [DecidableEq (D.M i)] {n : ℕ} (hn : 1 ≤ n) (x : D.M i) (τ : Strategy A i)
    (z : {m : ∀ j, D.M j // m i = x} → ℝ)
    {d V η : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    (good : ∀ m : {m : ∀ j, D.M j // m i = x}, z m ^ 2 < d ^ 2 →
      average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
        average (G.stream s (D.profileOf m.val) i) n ≤ η)
    (hv : ∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val * z m ^ 2 ≤ V) :
    (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val *
        (average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
          average (G.stream s (D.profileOf m.val) i) n)) ≤
      (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) * η +
        V * (2 * G.payoffBound) / d ^ 2 := by
  have hb : 0 ≤ 2 * G.payoffBound := mul_nonneg (by norm_num) G.payoffBound_nonneg
  refine monitorBudgetWithMargin
    (fun m : {m : ∀ j, D.M j // m i = x} => D.law.pmf m.val)
    z
    (fun m : {m : ∀ j, D.M j // m i = x} =>
      average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
        average (G.stream s (D.profileOf m.val) i) n)
    (fun m => D.law.nonneg m.val)
    hd hb ?_ good hv
  intro m
  have h1 := (abs_le.mp (G.abs_average_stream_le_payoffBound s
    (Function.update (D.profileOf m.val) i τ) i hn)).2
  have h2 := (abs_le.mp (G.abs_average_stream_le_payoffBound s (D.profileOf m.val) i hn)).1
  linarith

/-- Summing fiber second-moment monitoring bounds across all private signals `x : D.M i`
controls arbitrary private-signal-contingent deviations `δ : D.M i → Strategy A i`. -/
theorem privateDevRegretOfScores (G : Game A) (D : PrivateCorrelationDevice A) (s : S) (i : I)
    [DecidableEq (D.M i)] {n : ℕ} (hn : 1 ≤ n)
    {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) (V : D.M i → ℝ)
    (hscore : ∀ (x : D.M i) (τ : Strategy A i),
      ∃ z : {m : ∀ j, D.M j // m i = x} → ℝ,
        (∀ m, z m ^ 2 < d ^ 2 →
          average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
            average (G.stream s (D.profileOf m.val) i) n ≤ η) ∧
        (∑ m, D.law.pmf m.val * z m ^ 2 ≤ V x))
    (δ : D.M i → Strategy A i) :
    average (privateDevStream G D s i δ) n ≤
      average (privateStream G D s i) n +
        (η + (∑ x : D.M i, V x) * (2 * G.payoffBound) / d ^ 2) := by
  let b : D.M i → ℝ := fun x =>
    (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) * η +
      V x * (2 * G.payoffBound) / d ^ 2
  have hreg := signalRegret G D s i n b (fun x τ => by
    obtain ⟨z, hgood, hv⟩ := hscore x τ
    exact fiberRegretOfScore G D s i hn x τ z hd hη hgood hv) δ
  have hsum_b : ∑ x : D.M i, b x = η + (∑ x : D.M i, V x) * (2 * G.payoffBound) / d ^ 2 := by
    dsimp only [b]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      Fintype.sum_fiberwise (fun m : ∀ j, D.M j => m i) (fun m => D.law.pmf m),
      D.law.sum_one, one_mul]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [hsum_b] at hreg
  exact hreg

/-- **Fiber-to-Uniform Private Monitoring Theorem:**
If for every tolerance `ε > 0` there is a private correlation device `D` and horizon `N ≥ 1`
delivering `v` within `ε` in Cesàro average and admitting per-signal second-moment statistical
separation with combined budget `η + (∑ x, V x) * (2 * G.payoffBound) / d ^ 2 ≤ ε`, then
`v` is a uniform private-signal correlated equilibrium payoff of `G` (for both Cesàro
averages and normalized discounted evaluations). -/
theorem privateUniformOfFiberScores (G : Game A) (v : S → I → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (D : PrivateCorrelationDevice A) (_ : ∀ i, DecidableEq (D.M i)) (N : ℕ), 1 ≤ N ∧
        ∀ n ≥ N, ∀ s i,
          |average (privateStream G D s i) n - v s i| ≤ ε ∧
          ∃ (d η : ℝ) (V : D.M i → ℝ), 0 < d ∧ 0 ≤ η ∧
            η + (∑ x : D.M i, V x) * (2 * G.payoffBound) / d ^ 2 ≤ ε ∧
            ∀ (x : D.M i) (τ : Strategy A i),
              ∃ z : {m : ∀ j, D.M j // m i = x} → ℝ,
                (∀ m, z m ^ 2 < d ^ 2 →
                  average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
                    average (G.stream s (D.profileOf m.val) i) n ≤ η) ∧
                (∑ m, D.law.pmf m.val * z m ^ 2 ≤ V x)) :
    IsUniformPrivateCorrelatedEquilibriumPayoff G v := by
  refine privateUniformOfAverage G v ?_
  intro ε hε
  obtain ⟨D, hdec, N, hN, hspec⟩ := h ε hε
  refine ⟨D, N, hN, fun n hn s i => ?_⟩
  let _ : DecidableEq (D.M i) := hdec i
  obtain ⟨hval, d, η, V, hd, hη, hbud, hscore⟩ := hspec n hn s i
  refine ⟨hval, fun δ => ?_⟩
  have hdev := privateDevRegretOfScores G D s i (le_trans hN hn) hd hη V hscore δ
  linarith

end PrivateLifting

end Uniform.Phase12
