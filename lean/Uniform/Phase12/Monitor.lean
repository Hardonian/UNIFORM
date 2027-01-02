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

section RecurrentBlockScore

/-- Empirical mean of `K` block-level signal scores `f k (ω k)`. -/
def blockEmpiricalScore {K : ℕ} {α : Type*} (f : Fin K → α → ℝ) (ω : Fin K → α) : ℝ :=
  (∑ k : Fin K, f k (ω k)) / (K : ℝ)

/-- Centered `K`-block empirical signal score relative to expected block means `μ`. -/
def centeredBlockScore {K : ℕ} {α : Type*} (f : Fin K → α → ℝ) (μ : Fin K → ℝ)
    (ω : Fin K → α) : ℝ :=
  blockEmpiricalScore (fun k a => f k a - μ k) ω

lemma centeredBlockScore_sub {K : ℕ} {α : Type*} (f : Fin K → α → ℝ) (μ μ' : Fin K → ℝ)
    (ω : Fin K → α) :
    centeredBlockScore f μ ω - centeredBlockScore f μ' ω =
      (∑ k : Fin K, (μ' k - μ k)) / (K : ℝ) := by
  unfold centeredBlockScore blockEmpiricalScore
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **False-Alarm Concentration Bound:**
Under an obedient `K`-block product law `q` with block means `μ` and variance bound `σ2`, the
probability that the centered `K`-block empirical score triggers an alarm `|Z| ≥ d` is at most
`σ2 / (K * d ^ 2)`. -/
theorem blockScore_falseAlarm_prob_le {K : ℕ} (hK : 0 < K) {α : Type} [Fintype α]
    (q : Fin K → FinDist α) (f : Fin K → α → ℝ) (μ : Fin K → ℝ)
    {σ2 d : ℝ} (hd : 0 < d)
    (hmean : ∀ k, (q k).expect (f k) = μ k)
    (hvar : ∀ k, (q k).expect (fun a => (f k a - μ k) ^ 2) ≤ σ2) :
    (FinDist.productD q).expect
        (fun ω => if d ^ 2 ≤ (centeredBlockScore f μ ω) ^ 2 then (1 : ℝ) else 0) ≤
      σ2 / ((K : ℝ) * d ^ 2) := by
  have hmean0 : ∀ k, (q k).expect (fun a => f k a - μ k) = 0 := by
    intro k
    unfold FinDist.expect
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (q k).sum_one, one_mul]
    have hk := hmean k
    unfold FinDist.expect at hk
    linarith
  have hbud := productMeanMonitoringBudget hK q (fun k a => f k a - μ k)
    (fun ω => if d ^ 2 ≤ (centeredBlockScore f μ ω) ^ 2 then (1 : ℝ) else 0)
    (σ2 := σ2) (d := d) (B := 1) (η := 0) hd zero_le_one hmean0 hvar
    (fun ω => by split_ifs <;> norm_num)
    (fun ω hlt => by
      have hnot : ¬ d ^ 2 ≤ (centeredBlockScore f μ ω) ^ 2 := by
        simpa [centeredBlockScore, blockEmpiricalScore] using not_le_of_gt hlt
      simp [hnot])
  simpa using hbud

/-- **Deviation-Detection / Missed-Detection Concentration Bound:**
Under a deviating `K`-block product law `q'` whose average block mean shifts by at least `Δ > d`
relative to `μ` with variance bound `σ2'`, the missed-detection probability `|Z| < d` is at most
`σ2' / (K * (Δ - d) ^ 2)`. -/
theorem blockScore_missedDetection_prob_le {K : ℕ} (hK : 0 < K) {α : Type} [Fintype α]
    (q' : Fin K → FinDist α) (f : Fin K → α → ℝ) (μ μ' : Fin K → ℝ)
    {σ2' d Δ : ℝ} (hd : 0 < d) (hΔ : d < Δ)
    (hmean' : ∀ k, (q' k).expect (f k) = μ' k)
    (hvar' : ∀ k, (q' k).expect (fun a => (f k a - μ' k) ^ 2) ≤ σ2')
    (hsep : Δ ≤ |(∑ k : Fin K, (μ' k - μ k)) / (K : ℝ)|) :
    (FinDist.productD q').expect
        (fun ω => if (centeredBlockScore f μ ω) ^ 2 < d ^ 2 then (1 : ℝ) else 0) ≤
      σ2' / ((K : ℝ) * (Δ - d) ^ 2) := by
  have hmean0 : ∀ k, (q' k).expect (fun a => f k a - μ' k) = 0 := by
    intro k
    unfold FinDist.expect
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (q' k).sum_one, one_mul]
    have hk := hmean' k
    unfold FinDist.expect at hk
    linarith
  have hgap : 0 < Δ - d := sub_pos.mpr hΔ
  have hbud := productMeanMonitoringBudget hK q' (fun k a => f k a - μ' k)
    (fun ω => if (centeredBlockScore f μ ω) ^ 2 < d ^ 2 then (1 : ℝ) else 0)
    (σ2 := σ2') (d := Δ - d) (B := 1) (η := 0) hgap zero_le_one hmean0 hvar'
    (fun ω => by split_ifs <;> norm_num)
    (fun ω hlt => by
      have hnot : ¬ (centeredBlockScore f μ ω) ^ 2 < d ^ 2 := by
        intro hmiss
        have hz1 : |centeredBlockScore f μ ω| < d := by
          have hsq : |centeredBlockScore f μ ω| ^ 2 < d ^ 2 := by
            simpa [sq_abs] using hmiss
          nlinarith [abs_nonneg (centeredBlockScore f μ ω), hd]
        have hz2 : |centeredBlockScore f μ' ω| < Δ - d := by
          have hsq : |centeredBlockScore f μ' ω| ^ 2 < (Δ - d) ^ 2 := by
            simpa [centeredBlockScore, blockEmpiricalScore, sq_abs] using hlt
          nlinarith [abs_nonneg (centeredBlockScore f μ' ω), hgap]
        have htri : |(∑ k : Fin K, (μ' k - μ k)) / (K : ℝ)| ≤
            |centeredBlockScore f μ ω| + |centeredBlockScore f μ' ω| := by
          rw [← centeredBlockScore_sub f μ μ' ω]
          exact abs_sub (centeredBlockScore f μ ω) (centeredBlockScore f μ' ω)
        linarith
      simp [hnot])
  simpa using hbud

/-- **False-Alarm vs. Deviation-Detection Trade-Off:**
Simultaneously bounds the obedient false-alarm probability (`|Z| ≥ d`) and the `Δ`-shifted
deviating missed-detection probability (`|Z| < d`) for any threshold `0 < d < Δ`. -/
theorem blockScore_falseAlarm_and_missedDetection_tradeoff {K : ℕ} (hK : 0 < K)
    {α : Type} [Fintype α]
    (q q' : Fin K → FinDist α) (f : Fin K → α → ℝ) (μ μ' : Fin K → ℝ)
    {σ2 σ2' d Δ : ℝ} (hd : 0 < d) (hΔ : d < Δ)
    (hmean : ∀ k, (q k).expect (f k) = μ k)
    (hvar : ∀ k, (q k).expect (fun a => (f k a - μ k) ^ 2) ≤ σ2)
    (hmean' : ∀ k, (q' k).expect (f k) = μ' k)
    (hvar' : ∀ k, (q' k).expect (fun a => (f k a - μ' k) ^ 2) ≤ σ2')
    (hsep : Δ ≤ |(∑ k : Fin K, (μ' k - μ k)) / (K : ℝ)|) :
    (FinDist.productD q).expect
        (fun ω => if d ^ 2 ≤ (centeredBlockScore f μ ω) ^ 2 then (1 : ℝ) else 0) ≤
      σ2 / ((K : ℝ) * d ^ 2) ∧
    (FinDist.productD q').expect
        (fun ω => if (centeredBlockScore f μ ω) ^ 2 < d ^ 2 then (1 : ℝ) else 0) ≤
      σ2' / ((K : ℝ) * (Δ - d) ^ 2) :=
  ⟨blockScore_falseAlarm_prob_le hK q f μ hd hmean hvar,
    blockScore_missedDetection_prob_le hK q' f μ μ' hd hΔ hmean' hvar' hsep⟩

/-- Archimedean block-count calibration: for any strict margin `η < ε`, threshold `d > 0`,
variance bound `σ2 ≥ 0`, and payoff cap `B ≥ 0`, there exists a positive block count `K ≥ 1`
bringing the monitoring budget `η + σ2 * B / (K * d ^ 2)` within `ε`. -/
theorem exists_blockCount_for_budget {ε η d σ2 B : ℝ}
    (hη : η < ε) (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ η + σ2 * B / ((K : ℝ) * d ^ 2) ≤ ε := by
  have hgap : 0 < ε - η := sub_pos.mpr hη
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (σ2 * B / ((ε - η) * d ^ 2))
  let K : ℕ := max K₀ 1
  have hKpos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K₀ 1)
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hKgt : σ2 * B / ((ε - η) * d ^ 2) < (K : ℝ) :=
    lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 1)
  refine ⟨K, hKpos, ?_⟩
  have hden : 0 < (ε - η) * d ^ 2 := mul_pos hgap (sq_pos_of_pos hd)
  have hmul : σ2 * B ≤ (K : ℝ) * ((ε - η) * d ^ 2) :=
    le_of_lt ((div_lt_iff₀ hden).mp hKgt)
  have hdiv : σ2 * B / ((K : ℝ) * d ^ 2) ≤ ε - η := by
    rw [div_le_iff₀ (mul_pos hKreal (sq_pos_of_pos hd))]
    linarith
  linarith

section FiberBlockLifting

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

omit [Fintype S] in
/-- Second-moment concentration on a private-signal fiber `{m // m i = x}` whose `K`-block
observation pushforward is dominated by a product law `FinDist.productD q`. -/
theorem fiberBlockScore_secondMoment_le (D : PrivateCorrelationDevice A) (i : I)
    [DecidableEq (D.M i)] (x : D.M i) {K : ℕ} (hK : 0 < K)
    {α : Type} [Fintype α] [DecidableEq α]
    (q : Fin K → FinDist α) (f : Fin K → α → ℝ)
    (obs : {m : ∀ j, D.M j // m i = x} → (Fin K → α))
    {σ2 : ℝ}
    (hmean : ∀ k, (q k).expect (f k) = 0)
    (hvar : ∀ k, (q k).expect (fun a => (f k a) ^ 2) ≤ σ2)
    (hdom : ∀ ω : Fin K → α,
      (∑ m ∈ Finset.univ.filter (fun m : {m : ∀ j, D.M j // m i = x} => obs m = ω),
        D.law.pmf m.val) ≤
      (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) * (FinDist.productD q).pmf ω) :
    (∑ m : {m : ∀ j, D.M j // m i = x},
        D.law.pmf m.val * (blockEmpiricalScore f (obs m)) ^ 2) ≤
      (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) * (σ2 / (K : ℝ)) := by
  let px : ℝ := ∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val
  have hpx_nn : 0 ≤ px := Finset.sum_nonneg fun m _ => D.law.nonneg m.val
  have hfib :
      (∑ m : {m : ∀ j, D.M j // m i = x},
          D.law.pmf m.val * (blockEmpiricalScore f (obs m)) ^ 2) =
        ∑ ω : Fin K → α,
          (∑ m ∈ Finset.univ.filter (fun m : {m : ∀ j, D.M j // m i = x} => obs m = ω),
            D.law.pmf m.val) * (blockEmpiricalScore f ω) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset {m : ∀ j, D.M j // m i = x}))
      (t := (Finset.univ : Finset (Fin K → α)))
      (g := obs)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  rw [hfib]
  calc ∑ ω : Fin K → α,
        (∑ m ∈ Finset.univ.filter (fun m : {m : ∀ j, D.M j // m i = x} => obs m = ω),
          D.law.pmf m.val) * (blockEmpiricalScore f ω) ^ 2
      ≤ ∑ ω : Fin K → α,
          (px * (FinDist.productD q).pmf ω) * (blockEmpiricalScore f ω) ^ 2 := by
        refine Finset.sum_le_sum fun ω _ => ?_
        exact mul_le_mul_of_nonneg_right (hdom ω) (sq_nonneg _)
    _ = px * (FinDist.productD q).expect (fun ω => (blockEmpiricalScore f ω) ^ 2) := by
        unfold FinDist.expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ px * (σ2 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (productEmpiricalMeanVariance hK q f hmean hvar) hpx_nn

/-- Explicit `K`-block private-deviation regret bound aggregating fiber-level empirical block
scores across all private signals `x : D.M i`: the fiber masses sum to `1`, yielding total
regret cap `η + σ2 * (2 * G.payoffBound) / (K * d ^ 2)` independent of `|D.M i|`. -/
theorem privateDevRegretOfBlockScores (G : Game A) (D : PrivateCorrelationDevice A) (s : S) (i : I)
    [DecidableEq (D.M i)] {n K : ℕ} (hn : 1 ≤ n) (hK : 0 < K)
    {d η σ2 : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    (hblock : ∀ (x : D.M i) (τ : Strategy A i),
      ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (q : Fin K → FinDist α) (f : Fin K → α → ℝ)
        (obs : {m : ∀ j, D.M j // m i = x} → (Fin K → α)),
        (∀ k, (q k).expect (f k) = 0) ∧
        (∀ k, (q k).expect (fun a => (f k a) ^ 2) ≤ σ2) ∧
        (∀ ω : Fin K → α,
          (∑ m ∈ Finset.univ.filter (fun m : {m : ∀ j, D.M j // m i = x} => obs m = ω),
            D.law.pmf m.val) ≤
          (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) * (FinDist.productD q).pmf ω) ∧
        (∀ m : {m : ∀ j, D.M j // m i = x}, (blockEmpiricalScore f (obs m)) ^ 2 < d ^ 2 →
          average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
            average (G.stream s (D.profileOf m.val) i) n ≤ η))
    (δ : D.M i → Strategy A i) :
    average (privateDevStream G D s i δ) n ≤
      average (privateStream G D s i) n +
        (η + σ2 * (2 * G.payoffBound) / ((K : ℝ) * d ^ 2)) := by
  let V : D.M i → ℝ := fun x =>
    (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) * (σ2 / (K : ℝ))
  have hreg := privateDevRegretOfScores G D s i hn hd hη V (fun x τ => by
    obtain ⟨α, _, _, q, f, obs, hmean, hvar, hdom, hgood⟩ := hblock x τ
    exact ⟨fun m => blockEmpiricalScore f (obs m), hgood,
      fiberBlockScore_secondMoment_le D i x hK q f obs hmean hvar hdom⟩) δ
  have hsumV : ∑ x : D.M i, V x = σ2 / (K : ℝ) := by
    dsimp only [V]
    rw [← Finset.sum_mul,
      Fintype.sum_fiberwise (fun m : ∀ j, D.M j => m i) (fun m => D.law.pmf m),
      D.law.sum_one, one_mul]
  rw [hsumV] at hreg
  refine hreg.trans_eq ?_
  ring

/-- **Solan–Vieille Recurrent `K`-Block Score to Uniform Private Correlated Equilibrium:**
Connects fiber-level `K`-block empirical signal scores directly into `privateUniformOfFiberScores`
to prove `IsUniformPrivateCorrelatedEquilibriumPayoff G v` (both Cesàro averages and uniform-in-`λ`
discounted evaluations). -/
theorem privateUniformOfBlockScores (G : Game A) (v : S → I → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (D : PrivateCorrelationDevice A) (_ : ∀ i, DecidableEq (D.M i)) (N : ℕ), 1 ≤ N ∧
        ∀ n ≥ N, ∀ s i,
          |average (privateStream G D s i) n - v s i| ≤ ε ∧
          ∃ (K : ℕ) (d η σ2 : ℝ), 0 < K ∧ 0 < d ∧ 0 ≤ η ∧
            η + σ2 * (2 * G.payoffBound) / ((K : ℝ) * d ^ 2) ≤ ε ∧
            ∀ (x : D.M i) (τ : Strategy A i),
              ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
                (q : Fin K → FinDist α) (f : Fin K → α → ℝ)
                (obs : {m : ∀ j, D.M j // m i = x} → (Fin K → α)),
                (∀ k, (q k).expect (f k) = 0) ∧
                (∀ k, (q k).expect (fun a => (f k a) ^ 2) ≤ σ2) ∧
                (∀ ω : Fin K → α,
                  (∑ m ∈ Finset.univ.filter (fun m : {m : ∀ j, D.M j // m i = x} => obs m = ω),
                    D.law.pmf m.val) ≤
                  (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) *
                    (FinDist.productD q).pmf ω) ∧
                (∀ m : {m : ∀ j, D.M j // m i = x},
                  (blockEmpiricalScore f (obs m)) ^ 2 < d ^ 2 →
                  average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
                    average (G.stream s (D.profileOf m.val) i) n ≤ η)) :
    IsUniformPrivateCorrelatedEquilibriumPayoff G v := by
  refine privateUniformOfFiberScores G v fun ε hε => ?_
  obtain ⟨D, hdec, N, hN, hspec⟩ := h ε hε
  refine ⟨D, hdec, N, hN, fun n hn s i => ?_⟩
  let _ : DecidableEq (D.M i) := hdec i
  obtain ⟨hval, K, d, η, σ2, hK, hd, hη, hbud, hblock⟩ := hspec n hn s i
  let V : D.M i → ℝ := fun x =>
    (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) * (σ2 / (K : ℝ))
  have hsumV : ∑ x : D.M i, V x = σ2 / (K : ℝ) := by
    dsimp only [V]
    rw [← Finset.sum_mul,
      Fintype.sum_fiberwise (fun m : ∀ j, D.M j => m i) (fun m => D.law.pmf m),
      D.law.sum_one, one_mul]
  refine ⟨hval, d, η, V, hd, hη, ?_, fun x τ => ?_⟩
  · rw [hsumV]
    refine le_trans (le_of_eq ?_) hbud
    ring
  · obtain ⟨α, _, _, q, f, obs, hmean, hvar, hdom, hgood⟩ := hblock x τ
    exact ⟨fun m => blockEmpiricalScore f (obs m), hgood,
      fiberBlockScore_secondMoment_le D i x hK q f obs hmean hvar hdom⟩

/-- **Uniform-in-Discount-Factor Private-Deviation Regret from `K`-Block Recurrent Scores:**
Directly extracts a threshold `l₀ ∈ (0, 1)` such that for every discount factor `0 < l ≤ l₀`,
every state `s`, every player `i`, and every private-signal-contingent deviation `δ`, the
normalized `l`-discounted deviation regret is uniformly bounded by `ε`. -/
theorem privateUniformDiscountedRegretOfBlockScores (G : Game A) (v : S → I → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (D : PrivateCorrelationDevice A) (_ : ∀ i, DecidableEq (D.M i)) (N : ℕ), 1 ≤ N ∧
        ∀ n ≥ N, ∀ s i,
          |average (privateStream G D s i) n - v s i| ≤ ε ∧
          ∃ (K : ℕ) (d η σ2 : ℝ), 0 < K ∧ 0 < d ∧ 0 ≤ η ∧
            η + σ2 * (2 * G.payoffBound) / ((K : ℝ) * d ^ 2) ≤ ε ∧
            ∀ (x : D.M i) (τ : Strategy A i),
              ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
                (q : Fin K → FinDist α) (f : Fin K → α → ℝ)
                (obs : {m : ∀ j, D.M j // m i = x} → (Fin K → α)),
                (∀ k, (q k).expect (f k) = 0) ∧
                (∀ k, (q k).expect (fun a => (f k a) ^ 2) ≤ σ2) ∧
                (∀ ω : Fin K → α,
                  (∑ m ∈ Finset.univ.filter (fun m : {m : ∀ j, D.M j // m i = x} => obs m = ω),
                    D.law.pmf m.val) ≤
                  (∑ m : {m : ∀ j, D.M j // m i = x}, D.law.pmf m.val) *
                    (FinDist.productD q).pmf ω) ∧
                (∀ m : {m : ∀ j, D.M j // m i = x},
                  (blockEmpiricalScore f (obs m)) ^ 2 < d ^ 2 →
                  average (G.stream s (Function.update (D.profileOf m.val) i τ) i) n -
                    average (G.stream s (D.profileOf m.val) i) n ≤ η)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (D : PrivateCorrelationDevice A) (l₀ : ℝ), 0 < l₀ ∧ l₀ < 1 ∧
        ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ s i,
          |discounted (privateStream G D s i) l - v s i| ≤ ε ∧
          ∀ δ : D.M i → Strategy A i,
            discounted (privateDevStream G D s i δ) l ≤
              discounted (privateStream G D s i) l + ε := by
  have hunif := privateUniformOfBlockScores G v h
  intro ε hε
  obtain ⟨D, _, l₀, _, hl0, hl1, _, hdisc⟩ := hunif ε hε
  exact ⟨D, l₀, hl0, hl1, fun l hlp hll s i => hdisc l hlp hll s i⟩

end FiberBlockLifting

end RecurrentBlockScore

end Uniform.Phase12
