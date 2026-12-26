/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.AbsorbingModel
public import Uniform.MathEconLib991BellmanBridge

/-!
# Absorbing Exit Decomposition and Superharmonic Deviation Bounds (Cardozo 2026)

Decomposes expected stage rewards, cumulative horizons, Cesàro averages, and normalized
discounted payoffs in finite `n`-player absorbing games into non-absorbing live continuation
versus terminal absorbing receipts, and establishes reusable potential/superharmonic bounds
for arbitrary history-dependent unilateral deviations.

## Main Results

* `stage_succ_live_eq`, `stage_succ_live_update_eq`: exact one-step decomposition of `G.stage`
  at the live state `s₀` into `exitReward` plus `stayProb`-weighted live continuation.
* `cumStage`, `centeredCum`, `centeredCum_succ_live`: multi-step cumulative and benchmark-centered
  live recurrences.
* `stream_stationary_safe_eq`, `stream_stationary_pos_hazard_eq`,
  `abs_average_stationary_sub_receipt_le`, `discounted_stationary_live_eq_cardozo_ratio`:
  closed-form stream, `O(1 / (q · n))` Cesàro convergence rate, and exact algebraic identity
  matching UNIFORM's `discounted` stream to Cardozo's Lemma 1 rational objective
  `(u · E_x[g_i] + E_x[p · r_i]) / (u + E_x[p])` at `u = rateOfLambda l`.
* `centeredCum_le_of_step_potential`, `exists_slack_of_bestSoloReceiptLe`: finite-horizon
  superharmonic deviation engine bounding arbitrary history-dependent behavioral strategies.
* `isUniformEquilibrium_of_stationary_safe`, `isUniformEquilibrium_of_stationary_pos_hazard`:
  reusable constructors turning safe or positive-hazard stationary profiles into full statewise
  joint Cesàro-and-discounted `Game.IsUniformEquilibriumPayoff` witnesses.
* `postHistory`, `shiftProfile`, `stage_update_shiftProfile_eq`: exact history-reset shift lemmas
  allowing continuation/punishment plans proved from `[]` to be restarted at any alarm depth `m`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991 Uniform.Frontier.CardozoAbsorbing2026

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

section Decomposition

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-! ## 1. One-Step and Cumulative Exit Decomposition at `s₀` -/

/-- Exact one-step exit decomposition of `G.stage` at the live state `s₀`: expected payoff at
`t + 1` splits into `exitReward` (from absorbing exits `s' ≠ s₀`) plus `stayProb` times the
live continuation at `s₀`. -/
theorem stage_succ_live_eq [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (t : ℕ) (h : History A) :
    G.stage σ i (t + 1) h s₀ =
      (jointLaw σ h s₀).expect (fun a =>
        exitReward G s₀ i a +
          stayProb G s₀ a * G.stage σ i t (⟨s₀, a⟩ :: h) s₀) := by
  rw [Game.stage_succ]
  refine FinDist.expect_congr (jointLaw σ h s₀) fun a => ?_
  unfold FinDist.expect
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  have herase :
      ∑ s' ∈ Finset.univ.erase s₀,
          (G.transition s₀ a).pmf s' * G.stage σ i t (⟨s₀, a⟩ :: h) s' =
        exitReward G s₀ i a := by
    unfold exitReward
    refine Finset.sum_congr rfl fun s' hs' => ?_
    rw [stage_eq_absorbingPayoff_of_ne hAbs σ i t (⟨s₀, a⟩ :: h)
      (Finset.ne_of_mem_erase hs')]
  rw [herase]
  unfold stayProb
  ring

/-- Unilateral deviation disintegration of `G.stage` at `(t + 1, h, s₀)`. -/
theorem stage_succ_live_update_eq [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (τ : Strategy A i) (t : ℕ) (h : History A) :
    G.stage (Function.update σ i τ) i (t + 1) h s₀ =
      (τ h s₀).expect (fun a =>
        (Game.condJointLaw (Function.update σ i τ) i h s₀ a).expect (fun b =>
          exitReward G s₀ i b +
            stayProb G s₀ b *
              G.stage (Function.update σ i τ) i t (⟨s₀, b⟩ :: h) s₀)) := by
  rw [stage_succ_live_eq hAbs, Game.jointLaw_update_expect_eq_cond]

omit [DecidableEq S] in
/-- Expected cumulative `n`-stage payoff starting from `(h, s)`. -/
def cumStage (G : Game A) (σ : Profile A) (i : I) (n : ℕ) (h : History A) (s : S) : ℝ :=
  ∑ t ∈ Finset.range n, G.stage σ i t h s

omit [DecidableEq S] in
@[simp]
theorem cumStage_zero (G : Game A) (σ : Profile A) (i : I) (h : History A) (s : S) :
    cumStage G σ i 0 h s = 0 := by
  simp [cumStage]

omit [DecidableEq S] in
/-- Cesàro average of `G.stream s σ i` equals `cumStage G σ i n [] s / n`. -/
theorem average_stream_eq_cumStage_div (G : Game A) (σ : Profile A) (i : I)
    (s : S) (n : ℕ) :
    average (G.stream s σ i) n = cumStage G σ i n [] s / (n : ℝ) := rfl

/-- At an absorbing state `s ≠ s₀`, `cumStage` is `(n : ℝ) * absorbingPayoff G s i`. -/
theorem cumStage_eq_absorbingPayoff_of_ne [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (n : ℕ) (h : History A) {s : S} (hs : s ≠ s₀) :
    cumStage G σ i n h s = (n : ℝ) * absorbingPayoff G s i := by
  unfold cumStage
  have hcongr : ∀ t ∈ Finset.range n, G.stage σ i t h s = absorbingPayoff G s i :=
    fun t _ => stage_eq_absorbingPayoff_of_ne hAbs σ i t h hs
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact one-step recurrence for `cumStage` at the live state `s₀`. -/
theorem cumStage_succ_live [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (n : ℕ) (h : History A) :
    cumStage G σ i (n + 1) h s₀ =
      (jointLaw σ h s₀).expect (fun a =>
        (G.stageGame s₀).payoff i a + (n : ℝ) * exitReward G s₀ i a +
          stayProb G s₀ a * cumStage G σ i n (⟨s₀, a⟩ :: h) s₀) := by
  unfold cumStage
  rw [Finset.sum_range_succ']
  have hsum :
      (∑ t ∈ Finset.range n, G.stage σ i (t + 1) h s₀) =
        (jointLaw σ h s₀).expect (fun a =>
          (n : ℝ) * exitReward G s₀ i a +
            stayProb G s₀ a * ∑ t ∈ Finset.range n, G.stage σ i t (⟨s₀, a⟩ :: h) s₀) := by
    simp_rw [stage_succ_live_eq hAbs σ i _ h]
    rw [← FinDist.expect_finset_sum]
    refine FinDist.expect_congr (jointLaw σ h s₀) fun a => ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [hsum]
  unfold Game.stage
  rw [← FinDist.expect_add]
  refine FinDist.expect_congr (jointLaw σ h s₀) fun a => by ring

omit [DecidableEq S] in
/-- Benchmark-centered `n`-stage cumulative payoff `cumStage - n · z`. -/
def centeredCum (G : Game A) (σ : Profile A) (i : I) (z : ℝ)
    (n : ℕ) (h : History A) (s : S) : ℝ :=
  cumStage G σ i n h s - (n : ℝ) * z

omit [DecidableEq S] in
@[simp]
theorem centeredCum_zero (G : Game A) (σ : Profile A) (i : I) (z : ℝ)
    (h : History A) (s : S) :
    centeredCum G σ i z 0 h s = 0 := by
  simp [centeredCum]

/-- Exact one-step recurrence for `centeredCum` at the live state `s₀`. -/
theorem centeredCum_succ_live [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (z : ℝ) (n : ℕ) (h : History A) :
    centeredCum G σ i z (n + 1) h s₀ =
      (jointLaw σ h s₀).expect (fun a =>
        ((G.stageGame s₀).payoff i a - z) +
          (n : ℝ) * (exitReward G s₀ i a - exitProb G s₀ a * z) +
          stayProb G s₀ a * centeredCum G σ i z n (⟨s₀, a⟩ :: h) s₀) := by
  unfold centeredCum
  rw [cumStage_succ_live hAbs]
  have hconst : (((n + 1 : ℕ) : ℝ) * z) =
      (jointLaw σ h s₀).expect (fun _ => ((n : ℝ) + 1) * z) := by
    rw [FinDist.expect_const]
    push_cast
    rfl
  rw [hconst]
  have hsub : ∀ d : FinDist (JointAction A s₀), ∀ f g : JointAction A s₀ → ℝ,
      d.expect f - d.expect g = d.expect (fun a => f a - g a) := by
    intro d f g
    unfold FinDist.expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsub]
  refine FinDist.expect_congr (jointLaw σ h s₀) fun a => ?_
  have h1 : stayProb G s₀ a = 1 - exitProb G s₀ a := by
    linarith [stayProb_add_exitProb G s₀ a]
  rw [h1]
  ring

/-! ## 2. Closed-Form Stationary Stream, Cesàro Rate, and Cardozo Discounted Formula -/

/-- `stationaryProfile s₀ x` has history-independent `G.stage` expectations. -/
theorem stage_stationary_history_indep [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (t : ℕ)
    (h₁ h₂ : History A) (s : S) :
    G.stage (stationaryProfile s₀ x) i t h₁ s =
      G.stage (stationaryProfile s₀ x) i t h₂ s := by
  induction t generalizing h₁ h₂ s with
  | zero =>
    unfold Game.stage
    have hlaw : jointLaw (stationaryProfile s₀ x) h₁ s =
        jointLaw (stationaryProfile s₀ x) h₂ s := by
      unfold jointLaw
      rfl
    rw [hlaw]
  | succ n ih =>
    rw [Game.stage_succ, Game.stage_succ]
    have hlaw : jointLaw (stationaryProfile s₀ x) h₁ s =
        jointLaw (stationaryProfile s₀ x) h₂ s := by
      unfold jointLaw
      rfl
    rw [hlaw]
    refine FinDist.expect_congr _ fun a => ?_
    refine FinDist.expect_congr _ fun s' => ?_
    exact ih (⟨s, a⟩ :: h₁) (⟨s, a⟩ :: h₂) s'

/-- One-step affine recurrence for `G.stream` under `stationaryProfile s₀ x` at `s₀`. -/
theorem stream_stationary_succ_live [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (i : I) (t : ℕ) :
    G.stream s₀ (stationaryProfile s₀ x) i (t + 1) =
      expectedExitReward G s₀ x i +
        (1 - hazard G s₀ x) * G.stream s₀ (stationaryProfile s₀ x) i t := by
  unfold Game.stream
  rw [stage_succ_live_eq hAbs, jointLaw_stationaryProfile_live]
  have hcongr : ∀ a : JointAction A s₀,
      exitReward G s₀ i a +
        stayProb G s₀ a * G.stage (stationaryProfile s₀ x) i t [⟨s₀, a⟩] s₀ =
      exitReward G s₀ i a +
        (1 - exitProb G s₀ a) * G.stage (stationaryProfile s₀ x) i t [] s₀ := by
    intro a
    rw [stage_stationary_history_indep G s₀ x i t [⟨s₀, a⟩] [] s₀]
    unfold exitProb
    ring
  rw [FinDist.expect_congr _ hcongr, FinDist.expect_add]
  congr 1
  unfold FinDist.expect hazard
  dsimp only
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, (FinDist.productD x).sum_one]
  rfl

/-- Under a safe product `x` (`hazard = 0`), the live stream is constant at `liveMean`. -/
theorem stream_stationary_safe_eq [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {x : MixedRow A s₀} (hSafe : IsSafeProduct G s₀ x) (i : I) (t : ℕ) :
    G.stream s₀ (stationaryProfile s₀ x) i t = liveMean G s₀ x i := by
  induction t with
  | zero =>
    unfold Game.stream Game.stage liveMean
    rw [jointLaw_stationaryProfile_live]
  | succ n ih =>
    rw [stream_stationary_succ_live hAbs, ih,
      expectedExitReward_eq_zero_of_isSafeProduct hSafe, hSafe]
    ring

/-- Under a positive-hazard stationary product `x` (`0 < hazard G s₀ x`), the live stream
moves geometrically from `liveMean` to `expectedExitReward / hazard`. -/
theorem stream_stationary_pos_hazard_eq [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {x : MixedRow A s₀} (hq : 0 < hazard G s₀ x) (i : I) (t : ℕ) :
    G.stream s₀ (stationaryProfile s₀ x) i t =
      (1 - hazard G s₀ x) ^ t * liveMean G s₀ x i +
        (1 - (1 - hazard G s₀ x) ^ t) *
          (expectedExitReward G s₀ x i / hazard G s₀ x) := by
  induction t with
  | zero =>
    simp only [pow_zero, one_mul, sub_self, zero_mul, add_zero]
    unfold Game.stream Game.stage liveMean
    rw [jointLaw_stationaryProfile_live]
  | succ n ih =>
    rw [stream_stationary_succ_live hAbs, ih]
    have hqne : hazard G s₀ x ≠ 0 := ne_of_gt hq
    rw [pow_succ]
    field_simp [hqne]
    ring

/-- Finite geometric partial sum bound `∑_{t < n} (1 - q)^t ≤ 1 / q` for `0 < q ≤ 1`. -/
lemma sum_one_sub_pow_le_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 - q) ^ t ≤ 1 / q := by
  rw [le_div_iff₀ hq0]
  have htel : (∑ t ∈ Finset.range n, (1 - q) ^ t) * q = 1 - (1 - q) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [htel]
  have hnn : 0 ≤ (1 - q) ^ n := pow_nonneg (sub_nonneg.mpr hq1) n
  linarith

/-- Explicit `2 * B / (q * n)` Cesàro convergence rate for any positive-hazard stationary
profile `stationaryProfile s₀ x`. -/
theorem abs_average_stationary_sub_receipt_le [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    {x : MixedRow A s₀} (hq : 0 < hazard G s₀ x) (i : I) {n : ℕ} (hn : 1 ≤ n) :
    |average (G.stream s₀ (stationaryProfile s₀ x) i) n -
        expectedExitReward G s₀ x i / hazard G s₀ x| ≤
      2 * G.payoffBound / (hazard G s₀ x * (n : ℝ)) := by
  let q := hazard G s₀ x
  let R := expectedExitReward G s₀ x i / q
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have hR_le : |R| ≤ G.payoffBound := by
    dsimp only [R, q]
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    simpa [mul_comm] using abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ x i
  have hg_le : |liveMean G s₀ x i| ≤ G.payoffBound :=
    abs_liveMean_le_payoffBound G s₀ x i
  have hdiff_le : |liveMean G s₀ x i - R| ≤ 2 * G.payoffBound := by
    calc |liveMean G s₀ x i - R|
        ≤ |liveMean G s₀ x i| + |R| := abs_sub _ _
      _ ≤ G.payoffBound + G.payoffBound := add_le_add hg_le hR_le
      _ = 2 * G.payoffBound := by ring
  have havg_sub :
      average (G.stream s₀ (stationaryProfile s₀ x) i) n - R =
        (∑ t ∈ Finset.range n, (1 - q) ^ t * (liveMean G s₀ x i - R)) / (n : ℝ) := by
    unfold average
    have hR : R = (∑ _t ∈ Finset.range n, R) / (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel_left₀ R (ne_of_gt hnpos)]
    conv_lhs => rw [hR]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [stream_stationary_pos_hazard_eq hAbs hq i t]
    dsimp only [q, R]
    ring
  rw [havg_sub, abs_div, abs_of_pos hnpos]
  have hq1 : q ≤ 1 := hazard_le_one G s₀ x
  have hsum_le :
      |∑ t ∈ Finset.range n, (1 - q) ^ t * (liveMean G s₀ x i - R)| ≤
        (2 * G.payoffBound) * (1 / q) := by
    calc |∑ t ∈ Finset.range n, (1 - q) ^ t * (liveMean G s₀ x i - R)|
        ≤ ∑ t ∈ Finset.range n, |(1 - q) ^ t * (liveMean G s₀ x i - R)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (∑ t ∈ Finset.range n, (1 - q) ^ t) * |liveMean G s₀ x i - R| := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hq1) t)]
      _ ≤ (1 / q) * (2 * G.payoffBound) := by
          exact mul_le_mul (sum_one_sub_pow_le_inv hq hq1 n) hdiff_le
            (abs_nonneg _) (by positivity)
      _ = (2 * G.payoffBound) * (1 / q) := mul_comm _ _
  calc |∑ t ∈ Finset.range n, (1 - q) ^ t * (liveMean G s₀ x i - R)| / (n : ℝ)
      ≤ ((2 * G.payoffBound) * (1 / q)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hsum_le (le_of_lt hnpos)
    _ = 2 * G.payoffBound / (q * (n : ℝ)) := by
        have hqne : q ≠ 0 := ne_of_gt hq
        have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
        field_simp [hqne, hnne]

/-- **Cardozo Lemma 1 Discounted Ratio Equivalence:**
For any `0 < l < 1` and rate `u = rateOfLambda l = l / (1 - l) > 0`, UNIFORM's normalized
`discounted` stream under `stationaryProfile s₀ x` equals Cardozo's exact rational objective
`(u · E_x[g_i] + E_x[p · r_i]) / (u + E_x[p])`. -/
theorem discounted_stationary_live_eq_cardozo_ratio [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (i : I) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (G.stream s₀ (stationaryProfile s₀ x) i) l =
      (rateOfLambda l * liveMean G s₀ x i + expectedExitReward G s₀ x i) /
        (rateOfLambda l + hazard G s₀ x) := by
  let str := G.stream s₀ (stationaryProfile s₀ x) i
  have hbound : ∀ t, |str t| ≤ G.payoffBound :=
    fun t => G.abs_stream_le_payoffBound s₀ (stationaryProfile s₀ x) i t
  have hstep := StochasticBellman.discounted_eq_one_step hbound hl0 (le_of_lt hl1)
  have h0 : str 0 = liveMean G s₀ x i := by
    unfold str Game.stream Game.stage liveMean
    rw [jointLaw_stationaryProfile_live]
  have htail :
      discounted (tail str) l =
        expectedExitReward G s₀ x i + (1 - hazard G s₀ x) * discounted str l := by
    have hfn : tail str =
        fun t => expectedExitReward G s₀ x i + (1 - hazard G s₀ x) * str t :=
      funext fun t => stream_stationary_succ_live hAbs x i t
    rw [hfn]
    have hs1 : Summable (fun t : ℕ => l * (1 - l) ^ t * expectedExitReward G s₀ x i) :=
      discounted_summable (B := |expectedExitReward G s₀ x i|)
        (fun _ => le_rfl) hl0 hl1
    have hs2 : Summable (fun t : ℕ => l * (1 - l) ^ t * ((1 - hazard G s₀ x) * str t)) :=
      discounted_summable (B := |1 - hazard G s₀ x| * G.payoffBound)
        (fun t => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound t) (abs_nonneg _)) hl0 hl1
    unfold discounted
    have hsplit :
        (fun t : ℕ => l * (1 - l) ^ t *
            (expectedExitReward G s₀ x i + (1 - hazard G s₀ x) * str t)) =
          fun t : ℕ =>
            l * (1 - l) ^ t * expectedExitReward G s₀ x i +
              l * (1 - l) ^ t * ((1 - hazard G s₀ x) * str t) := by
      funext t
      ring
    rw [hsplit, hs1.tsum_add hs2]
    change discounted (fun _ => expectedExitReward G s₀ x i) l +
        discounted (fun t => (1 - hazard G s₀ x) * str t) l =
      expectedExitReward G s₀ x i + (1 - hazard G s₀ x) * discounted str l
    rw [discounted_const _ l hl0 hl1, discounted_const_mul]
  change discounted str l = _
  have hbell :
      discounted str l =
        l * liveMean G s₀ x i +
          (1 - l) * (expectedExitReward G s₀ x i +
            (1 - hazard G s₀ x) * discounted str l) := by
    simpa [h0, htail] using hstep
  have h1l_pos : 0 < 1 - l := sub_pos.mpr hl1
  have h1l_ne : 1 - l ≠ 0 := ne_of_gt h1l_pos
  have hu_pos : 0 < rateOfLambda l := div_pos hl0 h1l_pos
  have hden_pos : 0 < rateOfLambda l + hazard G s₀ x :=
    add_pos_of_pos_of_nonneg hu_pos (hazard_nonneg G s₀ x)
  have hden_ne : rateOfLambda l + hazard G s₀ x ≠ 0 := ne_of_gt hden_pos
  have hlin : (l + (1 - l) * hazard G s₀ x) * discounted str l =
      l * liveMean G s₀ x i + (1 - l) * expectedExitReward G s₀ x i := by
    linarith [hbell]
  rw [eq_div_iff hden_ne]
  unfold rateOfLambda
  have hmul := congrArg (fun z => z / (1 - l)) hlin
  have hlhs : ((l + (1 - l) * hazard G s₀ x) * discounted str l) / (1 - l) =
      discounted str l * (l / (1 - l) + hazard G s₀ x) := by
    field_simp [h1l_ne]
  have hrhs : (l * liveMean G s₀ x i + (1 - l) * expectedExitReward G s₀ x i) / (1 - l) =
      l / (1 - l) * liveMean G s₀ x i + expectedExitReward G s₀ x i := by
    field_simp [h1l_ne]
  linarith [hmul, hlhs, hrhs]

/-! ## 3. Finite-Horizon Superharmonic Deviation Engine -/

/-- **General Finite-Horizon Absorbing Potential Bound:**
If `Φ : ℕ → History A → ℝ` is nonnegative at horizon `0` and bounds one step of
`centeredCum` against `condJointLaw σ i h s₀ a` for every pure action `a : A s₀ i`,
then for **every** arbitrary history-dependent strategy `τ : Strategy A i`,
`centeredCum G (Function.update σ i τ) i z n h s₀ ≤ Φ n h`. -/
theorem centeredCum_le_of_step_potential [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (σ : Profile A) (i : I) (z : ℝ) (Φ : ℕ → History A → ℝ)
    (hΦ0 : ∀ h, 0 ≤ Φ 0 h)
    (hStep : ∀ (k : ℕ) (h : History A) (a : A s₀ i),
      (Game.condJointLaw σ i h s₀ a).expect (fun b =>
        ((G.stageGame s₀).payoff i b - z) +
          (k : ℝ) * (exitReward G s₀ i b - exitProb G s₀ b * z) +
          stayProb G s₀ b * Φ k (⟨s₀, b⟩ :: h)) ≤ Φ (k + 1) h)
    (τ : Strategy A i) (n : ℕ) (h : History A) :
    centeredCum G (Function.update σ i τ) i z n h s₀ ≤ Φ n h := by
  induction n generalizing h with
  | zero =>
    rw [centeredCum_zero]
    exact hΦ0 h
  | succ k ih =>
    rw [centeredCum_succ_live hAbs, Game.jointLaw_update_expect_eq_cond]
    refine (τ h s₀).expect_le_const fun a => ?_
    have hcond_eq : Game.condJointLaw (Function.update σ i τ) i h s₀ a =
        Game.condJointLaw σ i h s₀ a := by
      ext b
      unfold Game.condJointLaw FinDist.productD
      dsimp only
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hcond_eq]
    refine le_trans (FinDist.expect_mono _ fun b => ?_) (hStep k h a)
    have hih := ih (⟨s₀, b⟩ :: h)
    have hmul := mul_le_mul_of_nonneg_left hih (stayProb_nonneg G s₀ b)
    linarith

/-- Constant-slack Cesàro deviation bound against `stationaryProfile s₀ x`. -/
theorem average_update_stationary_le [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (i : I) (z C : ℝ) (hC : 0 ≤ C)
    (hScore : ∀ a : A s₀ i, soloScore G s₀ x i a z ≤ 0)
    (hLive : ∀ a : A s₀ i, soloLiveMean G s₀ x i a - z ≤ soloHazard G s₀ x i a * C)
    (τ : Strategy A i) {n : ℕ} (hn : 1 ≤ n) :
    average (G.stream s₀ (Function.update (stationaryProfile s₀ x) i τ) i) n ≤
      z + C / (n : ℝ) := by
  have hcond : ∀ (h : History A) (a : A s₀ i),
      Game.condJointLaw (stationaryProfile s₀ x) i h s₀ a =
        FinDist.productD (soloRow x i a) := by
    intro h a
    ext b
    unfold Game.condJointLaw soloRow FinDist.productD
    dsimp only
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, stationaryProfile_live]
  have hpot := centeredCum_le_of_step_potential hAbs (stationaryProfile s₀ x) i z
    (fun _ _ => C) (fun _ => hC)
    (fun k h a => by
      rw [hcond h a]
      have hsplit :
          (FinDist.productD (soloRow x i a)).expect (fun b =>
            ((G.stageGame s₀).payoff i b - z) +
              (k : ℝ) * (exitReward G s₀ i b - exitProb G s₀ b * z) +
              stayProb G s₀ b * C) =
          (soloLiveMean G s₀ x i a - z) +
            (k : ℝ) * soloScore G s₀ x i a z +
            (1 - soloHazard G s₀ x i a) * C := by
        have h1 : (FinDist.productD (soloRow x i a)).expect
            (fun b => (G.stageGame s₀).payoff i b - z) =
            soloLiveMean G s₀ x i a - z := by
          unfold soloLiveMean liveMean
          have hfn : (fun b : JointAction A s₀ => (G.stageGame s₀).payoff i b - z) =
              fun b => (G.stageGame s₀).payoff i b + (-z) := by funext b; ring
          rw [hfn, FinDist.expect_add, FinDist.expect_const]
          ring
        have h2 : (FinDist.productD (soloRow x i a)).expect
            (fun b => (k : ℝ) * (exitReward G s₀ i b - exitProb G s₀ b * z)) =
            (k : ℝ) * soloScore G s₀ x i a z :=
          FinDist.expect_mul_const _ _ _
        have h3 : (FinDist.productD (soloRow x i a)).expect
            (fun b => stayProb G s₀ b * C) =
            (1 - soloHazard G s₀ x i a) * C := by
          unfold soloHazard hazard FinDist.expect
          dsimp only
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          have hst : ∀ b, (FinDist.productD (soloRow x i a)).pmf b * stayProb G s₀ b =
              (FinDist.productD (soloRow x i a)).pmf b -
                (FinDist.productD (soloRow x i a)).pmf b * exitProb G s₀ b := by
            intro b
            have hsb : stayProb G s₀ b = 1 - exitProb G s₀ b := by
              linarith [stayProb_add_exitProb G s₀ b]
            rw [hsb]
            ring
          simp_rw [hst, Finset.sum_sub_distrib, (FinDist.productD (soloRow x i a)).sum_one]
        rw [FinDist.expect_add, FinDist.expect_add, h1, h2, h3]
      rw [hsplit]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkScore : (k : ℝ) * soloScore G s₀ x i a z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hk0 (hScore a)
      linarith [hLive a, hkScore])
    τ n []
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  rw [average_stream_eq_cumStage_div]
  unfold centeredCum at hpot
  rw [div_le_iff₀ hnpos]
  have hcalc : (z + C / (n : ℝ)) * (n : ℝ) = (n : ℝ) * z + C := by
    field_simp [ne_of_gt hnpos]
  linarith [hpot, hcalc]

/-- Automatic finite-slack constructor: if `bestSoloReceiptLe G s₀ x i z` holds (`|z| ≤ B`) and
every zero-hazard unilateral action has `soloLiveMean ≤ z`, then some constant `C ≥ 0` bounds
all arbitrary history-dependent deviations by `z + C / n`. -/
theorem exists_slack_of_bestSoloReceiptLe [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (i : I) {z : ℝ} (hz : |z| ≤ G.payoffBound)
    (hRec : bestSoloReceiptLe G s₀ x i z)
    (hSafeAct : ∀ a : A s₀ i, soloHazard G s₀ x i a = 0 → soloLiveMean G s₀ x i a ≤ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : Strategy A i) {n : ℕ}, 1 ≤ n →
      average (G.stream s₀ (Function.update (stationaryProfile s₀ x) i τ) i) n ≤
        z + C / (n : ℝ) := by
  classical
  let posSet : Finset (A s₀ i) :=
    Finset.univ.filter (fun a => 0 < soloHazard G s₀ x i a)
  by_cases hne : posSet.Nonempty
  · let pMin : ℝ := posSet.inf' hne (soloHazard G s₀ x i)
    have hpMin_pos : 0 < pMin := by
      obtain ⟨a₀, ha₀, heq⟩ := Finset.exists_min_image posSet (soloHazard G s₀ x i) hne
      have hinf : pMin = soloHazard G s₀ x i a₀ :=
        le_antisymm (Finset.inf'_le _ ha₀) (Finset.le_inf' hne _ heq)
      rw [hinf]
      exact (Finset.mem_filter.mp ha₀).2
    let C : ℝ := 2 * G.payoffBound / pMin
    have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) G.payoffBound_nonneg)
      (le_of_lt hpMin_pos)
    refine ⟨C, hC, fun τ {n} hn => ?_⟩
    refine average_update_stationary_le hAbs x i z C hC ?_ ?_ τ hn
    · intro a
      by_cases hpos : 0 < soloHazard G s₀ x i a
      · exact hRec a hpos
      · have h0 : soloHazard G s₀ x i a = 0 :=
          le_antisymm (not_lt.mp hpos) (soloHazard_nonneg G s₀ x i a)
        rw [soloScore_eq_sub, h0, zero_mul, sub_zero]
        have habs := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x i a) i
        change |soloExitReward G s₀ x i a| ≤ soloHazard G s₀ x i a * G.payoffBound at habs
        rw [h0, zero_mul] at habs
        exact (abs_le.mp habs).2
    · intro a
      by_cases hpos : 0 < soloHazard G s₀ x i a
      · have hmem : a ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        have hge : pMin ≤ soloHazard G s₀ x i a := Finset.inf'_le _ hmem
        have hdiff : soloLiveMean G s₀ x i a - z ≤ 2 * G.payoffBound := by
          have hg : |soloLiveMean G s₀ x i a| ≤ G.payoffBound :=
            abs_liveMean_le_payoffBound G s₀ (soloRow x i a) i
          linarith [(abs_le.mp hg).2, (abs_le.mp hz).1]
        have hratio : 1 ≤ soloHazard G s₀ x i a / pMin :=
          (one_le_div hpMin_pos).mpr hge
        calc soloLiveMean G s₀ x i a - z
            ≤ 1 * (2 * G.payoffBound) := by linarith
          _ ≤ (soloHazard G s₀ x i a / pMin) * (2 * G.payoffBound) :=
              mul_le_mul_of_nonneg_right hratio
                (mul_nonneg (by norm_num) G.payoffBound_nonneg)
          _ = soloHazard G s₀ x i a * C := by
              dsimp only [C]
              ring
      · have h0 : soloHazard G s₀ x i a = 0 :=
          le_antisymm (not_lt.mp hpos) (soloHazard_nonneg G s₀ x i a)
        rw [h0, zero_mul]
        linarith [hSafeAct a h0]
  · refine ⟨0, le_rfl, fun τ {n} hn => ?_⟩
    refine average_update_stationary_le hAbs x i z 0 le_rfl ?_ ?_ τ hn
    · intro a
      have hnot : ¬ 0 < soloHazard G s₀ x i a := fun hp =>
        hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩⟩
      have h0 : soloHazard G s₀ x i a = 0 :=
        le_antisymm (not_lt.mp hnot) (soloHazard_nonneg G s₀ x i a)
      rw [soloScore_eq_sub, h0, zero_mul, sub_zero]
      have habs := abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x i a) i
      change |soloExitReward G s₀ x i a| ≤ soloHazard G s₀ x i a * G.payoffBound at habs
      rw [h0, zero_mul] at habs
      exact (abs_le.mp habs).2
    · intro a
      have hnot : ¬ 0 < soloHazard G s₀ x i a := fun hp =>
        hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩⟩
      have h0 : soloHazard G s₀ x i a = 0 :=
        le_antisymm (not_lt.mp hnot) (soloHazard_nonneg G s₀ x i a)
      rw [h0, zero_mul]
      linarith [hSafeAct a h0]

/-! ## 4. Stationary Safe and Positive-Hazard Uniform Equilibrium Constructors -/

/-- Helper bounding a nonnegatively-scaled `1 / n` sequence below `ε > 0` for all `n ≥ N`. -/
lemma exists_nat_threshold_of_const_div (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, C / (n : ℝ) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (C / ε))
  have hKpos : 0 < K := by
    have h1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    have : 1 < K := by exact_mod_cast h1
    omega
  refine ⟨K, hKpos, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le hKpos hn
    exact_mod_cast this
  rw [div_le_iff₀ hnpos]
  have hCe : C / ε < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hK) (by exact_mod_cast hn)
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hCe) (le_of_lt hε)
  have hcancel : (C / ε) * ε = C := by field_simp [ne_of_gt hε]
  linarith

/-- **Stationary Safe Uniform-Equilibrium Constructor:**
If `x` is a safe product (`hazard = 0`) at which no unilateral safe action exceeds `liveMean`
and no unilateral positive-hazard action has conditional receipt above `liveMean`, then
`extendPayoff G s₀ (liveMean G s₀ x)` is a `Game.IsUniformEquilibriumPayoff`. -/
theorem isUniformEquilibrium_of_stationary_safe [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (hSafe : IsSafeProduct G s₀ x)
    (hRec : ∀ i, bestSoloReceiptLe G s₀ x i (liveMean G s₀ x i))
    (hSafeAct : ∀ i (a : A s₀ i),
      soloHazard G s₀ x i a = 0 → soloLiveMean G s₀ x i a ≤ liveMean G s₀ x i) :
    G.IsUniformEquilibriumPayoff (extendPayoff G s₀ (liveMean G s₀ x)) := by
  rw [isUniformEquilibriumPayoff_extend_iff hAbs]
  choose C hC_nn hC_bound using fun i =>
    exists_slack_of_bestSoloReceiptLe hAbs x i (abs_liveMean_le_payoffBound G s₀ x i)
      (hRec i) (hSafeAct i)
  let Ctot : ℝ := ∑ i : I, C i
  intro ε hε
  obtain ⟨N, hNpos, hN⟩ := exists_nat_threshold_of_const_div Ctot hε
  refine ⟨stationaryProfile s₀ x, N, hNpos, fun n hn i => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn1)
  have hbase : average (G.stream s₀ (stationaryProfile s₀ x) i) n = liveMean G s₀ x i := by
    have hfn : G.stream s₀ (stationaryProfile s₀ x) i = fun _ => liveMean G s₀ x i :=
      funext fun t => stream_stationary_safe_eq hAbs hSafe i t
    rw [hfn]
    exact average_const _ hn1
  constructor
  · rw [hbase, sub_self, abs_zero]
    exact le_of_lt hε
  · intro τ
    rw [hbase]
    have hdev := hC_bound i τ hn1
    have hCi : C i ≤ Ctot := Finset.single_le_sum (fun j _ => hC_nn j) (Finset.mem_univ i)
    have hdiv : C i / (n : ℝ) ≤ Ctot / (n : ℝ) :=
      div_le_div_of_nonneg_right hCi (le_of_lt hnpos)
    linarith [hdev, hdiv, hN n hn]

/-- **Stationary Positive-Hazard Uniform-Equilibrium Constructor:**
If `x` has `0 < hazard G s₀ x` with conditional receipt `R i = expectedExitReward / hazard`,
and for each player `i` neither unilateral absorbing actions nor unilateral safe actions exceed
`R i`, then `extendPayoff G s₀ R` is a `Game.IsUniformEquilibriumPayoff`. -/
theorem isUniformEquilibrium_of_stationary_pos_hazard [∀ s i, Nonempty (A s i)]
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀)
    (x : MixedRow A s₀) (hq : 0 < hazard G s₀ x)
    (hRec : ∀ i, bestSoloReceiptLe G s₀ x i
      (expectedExitReward G s₀ x i / hazard G s₀ x))
    (hSafeAct : ∀ i (a : A s₀ i), soloHazard G s₀ x i a = 0 →
      soloLiveMean G s₀ x i a ≤ expectedExitReward G s₀ x i / hazard G s₀ x) :
    G.IsUniformEquilibriumPayoff
      (extendPayoff G s₀ (fun i => expectedExitReward G s₀ x i / hazard G s₀ x)) := by
  let R : I → ℝ := fun i => expectedExitReward G s₀ x i / hazard G s₀ x
  have hR_bound : ∀ i, |R i| ≤ G.payoffBound := by
    intro i
    dsimp only [R]
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    simpa [mul_comm] using abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ x i
  rw [isUniformEquilibriumPayoff_extend_iff hAbs]
  choose C hC_nn hC_bound using fun i =>
    exists_slack_of_bestSoloReceiptLe hAbs x i (hR_bound i) (hRec i) (hSafeAct i)
  let Cconv : ℝ := 2 * G.payoffBound / hazard G s₀ x
  let Ctot : ℝ := Cconv + ∑ i : I, C i
  intro ε hε
  obtain ⟨N, hNpos, hN⟩ := exists_nat_threshold_of_const_div Ctot (half_pos hε)
  refine ⟨stationaryProfile s₀ x, N, hNpos, fun n hn i => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn1)
  have hCsum_nn : 0 ≤ ∑ j : I, C j := Finset.sum_nonneg fun j _ => hC_nn j
  have hCconv_nn : 0 ≤ Cconv :=
    div_nonneg (mul_nonneg (by norm_num) G.payoffBound_nonneg) (le_of_lt hq)
  have hbase_err : |average (G.stream s₀ (stationaryProfile s₀ x) i) n - R i| ≤ ε / 2 := by
    have h1 := abs_average_stationary_sub_receipt_le hAbs hq i hn1
    have h2 : 2 * G.payoffBound / (hazard G s₀ x * (n : ℝ)) = Cconv / (n : ℝ) := by
      dsimp only [Cconv]
      rw [div_div]
    rw [h2] at h1
    have h3 : Cconv / (n : ℝ) ≤ Ctot / (n : ℝ) :=
      div_le_div_of_nonneg_right (by dsimp [Ctot]; linarith) (le_of_lt hnpos)
    exact le_trans h1 (le_trans h3 (hN n hn))
  constructor
  · linarith
  · intro τ
    have hdev := hC_bound i τ hn1
    have hCi : C i ≤ Ctot := by
      have hs : C i ≤ ∑ j : I, C j := Finset.single_le_sum (fun j _ => hC_nn j) (Finset.mem_univ i)
      dsimp [Ctot]
      linarith
    have hdiv : C i / (n : ℝ) ≤ Ctot / (n : ℝ) :=
      div_le_div_of_nonneg_right hCi (le_of_lt hnpos)
    have hdev2 : average (G.stream s₀ (Function.update (stationaryProfile s₀ x) i τ) i) n ≤
        R i + ε / 2 := le_trans hdev (by linarith [hdiv, hN n hn])
    have hbase_low : R i - ε / 2 ≤ average (G.stream s₀ (stationaryProfile s₀ x) i) n := by
      have := (abs_le.mp hbase_err).1
      linarith
    linarith

/-! ## 5. History-Reset Shift Engine (`postHistory`, `shiftProfile`) -/

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [∀ s i, Fintype (A s i)] in
/-- Sub-history of completed stages strictly after the oldest `m` stages (newest-first order). -/
def postHistory (m : ℕ) (h : History A) : History A :=
  (h.reverse.drop m).reverse

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [∀ s i, Fintype (A s i)] in
/-- At exact history length `m`, `postHistory m h` resets to `[]`. -/
@[simp]
theorem postHistory_eq_nil_of_length {m : ℕ} {h : History A} (hlen : h.length = m) :
    postHistory m h = [] := by
  unfold postHistory
  have hr : h.reverse.length = m := by simp [hlen]
  rw [← hr, List.drop_length, List.reverse_nil]

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [∀ s i, Fintype (A s i)] in
/-- Whenever `m ≤ h.length`, prepending a new stage commutes with `postHistory m`. -/
theorem postHistory_cons_of_le {m : ℕ} {h : History A} (st : Σ s, JointAction A s)
    (hle : m ≤ h.length) :
    postHistory m (st :: h) = st :: postHistory m h := by
  unfold postHistory
  rw [List.reverse_cons]
  have hr : m ≤ h.reverse.length := by simpa using hle
  rw [List.drop_append_of_le_length hr, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] in
/-- Shift a behavioral profile `π` so that it restarts from `[]` after the first `m` stages. -/
def shiftProfile (m : ℕ) (π : Profile A) : Profile A :=
  fun j h s => π j (postHistory m h) s

omit [DecidableEq S] in
/-- Exact subgame equivalence for `shiftProfile`: starting from any history `h₀` of length `m`,
every continuation deviation `τ` against `shiftProfile m π` has the exact same `G.stage`
expectations as the shifted deviation `fun h' s => τ (h' ++ h₀) s` against `π` from `[]`. -/
theorem stage_update_shiftProfile_eq (G : Game A) (π : Profile A) (i : I)
    (τ : Strategy A i) {m : ℕ} {h₀ : History A} (hlen : h₀.length = m) :
    ∀ (t : ℕ) (h' : History A) (s : S),
      G.stage (Function.update (shiftProfile m π) i τ) i t (h' ++ h₀) s =
        G.stage (Function.update π i (fun h'' s' => τ (h'' ++ h₀) s')) i t h' s := by
  have hpost : ∀ h' : History A, postHistory m (h' ++ h₀) = h' := by
    intro h'
    induction h' with
    | nil =>
      simp [postHistory_eq_nil_of_length hlen]
    | cons st hs ih =>
      have hle : m ≤ (hs ++ h₀).length := by simp [hlen]
      rw [List.cons_append, postHistory_cons_of_le st hle, ih]
  intro t
  induction t with
  | zero =>
    intro h' s
    unfold Game.stage
    have hlaw : jointLaw (Function.update (shiftProfile m π) i τ) (h' ++ h₀) s =
        jointLaw (Function.update π i (fun h'' s' => τ (h'' ++ h₀) s')) h' s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, shiftProfile, hpost h']
    rw [hlaw]
  | succ k ih =>
    intro h' s
    rw [Game.stage_succ, Game.stage_succ]
    have hlaw : jointLaw (Function.update (shiftProfile m π) i τ) (h' ++ h₀) s =
        jointLaw (Function.update π i (fun h'' s' => τ (h'' ++ h₀) s')) h' s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, shiftProfile, hpost h']
    rw [hlaw]
    refine FinDist.expect_congr _ fun a => ?_
    refine FinDist.expect_congr _ fun s' => ?_
    exact ih (⟨s, a⟩ :: h') s'

end Decomposition

end Uniform.Frontier.Cardozo
