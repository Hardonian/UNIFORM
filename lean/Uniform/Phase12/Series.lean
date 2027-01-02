/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Fractional
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Convergence after ramification and real-analytic implicit branches -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Topology Polynomial
open Uniform.MathEconLib991 Uniform.Phase11.SemialgCurve
namespace Uniform.Phase12

/-- A geometric majorant gives absolute convergence in the ramified coordinate. -/
theorem rootSeries {a : ℕ → ℝ} {C R t : ℝ}
    (ha : ∀ n, |a n| ≤ C * R ^ n) (ht : R * |t| < 1) (hr : 0 ≤ R) :
    Summable (fun n => |a n * t ^ n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((summable_geometric_of_lt_one (mul_nonneg hr (abs_nonneg t)) ht).mul_left C)
  intro n
  rw [abs_mul, abs_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (by positivity)

/-- A geometric coefficient bound `|a n| ≤ C * R ^ n` (`0 ≤ R`) guarantees that the real
power series `t ↦ ∑' n, a n * t ^ n` is real-analytic at `0`. -/
theorem analyticAt_tsum_of_geom_bound {a : ℕ → ℝ} {C R : ℝ}
    (ha : ∀ n, |a n| ≤ C * R ^ n) (hr : 0 ≤ R) :
    AnalyticAt ℝ (fun t : ℝ => ∑' n, a n * t ^ n) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  let r₀ : NNReal := ⟨1 / (2 * (R + 1)), by positivity⟩
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by
    change 0 < 1 / (2 * (R + 1))
    positivity
  have hmul_lt : R * |(r₀ : ℝ)| < 1 := by
    rw [abs_of_pos hr₀_pos]
    change R * (1 / (2 * (R + 1))) < 1
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith
  have hr_le : (r₀ : ENNReal) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
    have hsum := rootSeries ha hmul_lt hr
    refine hsum.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos hr₀_pos]
  have hball : HasFPowerSeriesOnBall (fun t : ℝ => ∑' n, a n * t ^ n) p 0 r₀ :=
    { r_le := hr_le
      r_pos := ENNReal.coe_pos.mpr (by exact_mod_cast hr₀_pos)
      hasSum := fun {y} hy => by
        rw [zero_add]
        have hy_abs : |y| < (r₀ : ℝ) := by
          simpa [Metric.mem_eball, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_lt_coe_iff] using hy
        have hyt : R * |y| < 1 := lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hy_abs.le hr)
          (by simpa [abs_of_pos hr₀_pos] using hmul_lt)
        have hsum : Summable (fun n => a n * y ^ n) :=
          (rootSeries ha hyt hr).of_abs
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
          hsum.hasSum }
  exact hball.analyticAt

/-- Any ramified curve `v (t ^ q)` matching a geometrically bounded power series on `(0, r₀)`
admits an analytic extension `f` at `0` satisfying the frontier ramification target. -/
theorem ramifiedBranch_analyticAt_of_geom_bound (v : ℝ → ℝ) {q : ℕ} {d r₀ C R : ℝ}
    {a : ℕ → ℝ} (hq : 0 < q) (hd : 0 < d) (hr₀ : 0 < r₀) (hr : 0 ≤ R)
    (ha : ∀ n, |a n| ≤ C * R ^ n)
    (heq : ∀ t ∈ Set.Ioo 0 r₀, v (t ^ q) = ∑' n, a n * t ^ n) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t := by
  let r : ℝ := min r₀ (min (d / 2) 1)
  have hr_pos : 0 < r := lt_min hr₀ (lt_min (half_pos hd) one_pos)
  refine ⟨r, fun t => ∑' n, a n * t ^ n, hr_pos, analyticAt_tsum_of_geom_bound ha hr, ?_⟩
  intro t ht
  have ht_r₀ : t < r₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_d2 : t < d / 2 := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_one : t < 1 := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have htq_le : t ^ q ≤ t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    rw [pow_succ']
    have hpow : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht_one.le
    nlinarith [ht.1]
  exact ⟨lt_of_le_of_lt htq_le (by linarith), heq t ⟨ht.1, ht_r₀⟩⟩

/-- Every bivariate polynomial `P ∈ ℝ[λ][Y]` defines a real-analytic function on `ℝ × ℝ`. -/
theorem analyticAt_evalBiv (P : Polynomial (Polynomial ℝ)) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => evalBiv P w.1 w.2) z := by
  have hfun : (fun w : ℝ × ℝ => evalBiv P w.1 w.2) =
      fun w : ℝ × ℝ =>
        ∑ j ∈ Finset.range (P.natDegree + 1),
          (∑ k ∈ Finset.range ((P.coeff j).natDegree + 1),
            (P.coeff j).coeff k * w.1 ^ k) * w.2 ^ j := by
    funext w
    rw [evalBiv_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  refine AnalyticAt.mul ?_ (analyticAt_snd.pow j)
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  exact analyticAt_const.mul (analyticAt_fst.pow k)

/-- Exact Fréchet derivative of `w ↦ evalBiv P w.1 w.2` at `(t₀, y₀)`. -/
theorem hasFDerivAt_evalBiv (P : Polynomial (Polynomial ℝ)) (t₀ y₀ : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => evalBiv P w.1 w.2)
      (evalBiv (derivL P) t₀ y₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        evalBiv (derivY P) t₀ y₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t₀, y₀) := by
  have hfun : (fun w : ℝ × ℝ => evalBiv P w.1 w.2) =
      fun w : ℝ × ℝ =>
        ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval w.1 * w.2 ^ j := by
    funext w
    exact evalBiv_eq_sum P w.1 w.2
  rw [hfun]
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      HasFDerivAt (fun w : ℝ × ℝ => (P.coeff j).eval w.1 * w.2 ^ j)
        (((Polynomial.derivative (P.coeff j)).eval t₀ * y₀ ^ j) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((P.coeff j).eval t₀ * ((j : ℝ) * y₀ ^ (j - 1))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t₀, y₀) := by
    intro j _
    have hf1 : HasFDerivAt (fun w : ℝ × ℝ => (P.coeff j).eval w.1)
        ((Polynomial.derivative (P.coeff j)).eval t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, y₀) := by
      have hd1 : HasDerivAt (fun x : ℝ => (P.coeff j).eval x)
          ((Polynomial.derivative (P.coeff j)).eval t₀) t₀ :=
        Polynomial.hasDerivAt (P.coeff j) t₀
      have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t₀, y₀))
      exact hd1.comp_hasFDerivAt (t₀, y₀) hf
    have hf2 : HasFDerivAt (fun w : ℝ × ℝ => w.2 ^ j)
        (((j : ℝ) * y₀ ^ (j - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, y₀) := by
      have hd2 : HasDerivAt (fun y : ℝ => y ^ j) ((j : ℝ) * y₀ ^ (j - 1)) y₀ :=
        hasDerivAt_pow j y₀
      have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t₀, y₀))
      exact hd2.comp_hasFDerivAt (t₀, y₀) hs
    convert hf1.mul hf2 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp
    ring
  have hsum := HasFDerivAt.fun_sum hterm
  convert hsum using 1
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have hdy : evalBiv (derivY P) t₀ y₀ =
      ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval t₀ * ((j : ℝ) * y₀ ^ (j - 1)) := by
    unfold derivY evalBiv
    have hderiv_map :
        (Polynomial.derivative (P.map (Polynomial.evalRingHom t₀))).eval y₀ =
          ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * ((j : ℝ) * y₀ ^ (j - 1)) := by
      have hhd := Polynomial.hasDerivAt (P.map (Polynomial.evalRingHom t₀)) y₀
      have hsum_d : HasDerivAt
          (fun y : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * y ^ j)
          (∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * ((j : ℝ) * y₀ ^ (j - 1))) y₀ := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        simpa using (hasDerivAt_pow j y₀).const_mul ((P.map (Polynomial.evalRingHom t₀)).coeff j)
      have hfeq : (fun y : ℝ => (P.map (Polynomial.evalRingHom t₀)).eval y) =
          fun y : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.map (Polynomial.evalRingHom t₀)).coeff j) * y ^ j := by
        funext y
        exact Polynomial.eval_eq_sum_range' (p := P.map (Polynomial.evalRingHom t₀))
          (n := P.natDegree + 1)
          (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)) y
      rw [hfeq] at hhd
      exact hhd.unique hsum_d
    rw [← Polynomial.derivative_map]
    simpa [Polynomial.coeff_map] using hderiv_map
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [evalBiv_derivL, hdy, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-- **Real-Analytic Implicit Function Theorem for Simple Bivariate Polynomial Branches:**
If `P(0, y₀) = 0`, `∂_Y P(0, y₀) ≠ 0`, and a curve `u` on `(0, d)` satisfies `u t → y₀` as
`t → 0⁺` and `P(t, u t) = 0`, then there exist `r > 0` and a real-analytic function `f` at `0`
with `f 0 = y₀` such that `u t = f t` on `(0, r)`. -/
theorem analyticBranch_of_simple_root
    (P : Polynomial (Polynomial ℝ)) (u : ℝ → ℝ) {d y₀ : ℝ}
    (hd : 0 < d)
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 y₀))
    (hroot : evalBiv P 0 y₀ = 0)
    (hderiv : evalBiv (derivY P) 0 y₀ ≠ 0)
    (hvan : ∀ t ∈ Set.Ioo 0 d, evalBiv P t (u t) = 0) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧ f 0 = y₀ ∧
      ∀ t ∈ Set.Ioo 0 r, t < d ∧ u t = f t := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, evalBiv P w.1 w.2)
  have hΦ_an : AnalyticAt ℝ Φ (0, y₀) :=
    (analyticAt_fst (𝕜 := ℝ)).prod (analyticAt_evalBiv P (0, y₀))
  obtain ⟨p, hp⟩ := hΦ_an
  let a : ℝ := evalBiv (derivL P) 0 y₀
  let b : ℝ := evalBiv (derivY P) 0 y₀
  have hb : b ≠ 0 := hderiv
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w => (w.1, a * w.1 + b * w.2)
        map_add' := fun x y => by
          ext
          · rfl
          · dsimp; ring
        map_smul' := fun c x => by
          ext
          · rfl
          · dsimp; ring
        invFun := fun w => (w.1, (w.2 - a * w.1) / b)
        left_inv := fun w => by
          ext
          · rfl
          · dsimp; field_simp [hb]; ring
        right_inv := fun w => by
          ext
          · rfl
          · dsimp; field_simp [hb]; ring }
  have hΦ_fderiv : HasFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, y₀) := by
    have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, y₀))
    have h2 := hasFDerivAt_evalBiv P 0 y₀
    convert h1.prodMk h2 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [e, a, b]
  have hp_strict := hp.hasStrictFDerivAt
  have hlin_eq : continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ) (p 1) =
      (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    hp_strict.hasFDerivAt.unique hΦ_fderiv
  have hΦ_strict : HasStrictFDerivAt Φ (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, y₀) := by
    rwa [hlin_eq] at hp_strict
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm e := by
    have := congrArg (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm hlin_eq
    simpa using this
  let φ := hΦ_strict.toOpenPartialHomeomorph Φ
  have hmem_src : (0, y₀) ∈ φ.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have hφ_eq : ∀ w, φ w = Φ w := fun _ => rfl
  have hφ_0 : φ (0, y₀) = (0, 0) := by
    simp [hφ_eq, Φ, hroot]
  have hsymm_ps : HasFPowerSeriesAt φ.symm (p.leftInv e (0, y₀)) (φ (0, y₀)) :=
    φ.hasFPowerSeriesAt_symm hmem_src hp hp1
  have hsymm_an : AnalyticAt ℝ φ.symm (0, 0) := by
    rw [hφ_0] at hsymm_ps
    exact hsymm_ps.analyticAt
  let f : ℝ → ℝ := fun t => (φ.symm (t, 0)).2
  have hf_an : AnalyticAt ℝ f 0 := by
    have hpair : AnalyticAt ℝ (fun t : ℝ => (t, (0 : ℝ))) 0 :=
      (analyticAt_id (𝕜 := ℝ)).prod (analyticAt_const (𝕜 := ℝ))
    have hcomp : AnalyticAt ℝ (fun t : ℝ => φ.symm (t, (0 : ℝ))) 0 :=
      hsymm_an.comp (f := fun t : ℝ => (t, (0 : ℝ))) hpair
    exact (analyticAt_snd (𝕜 := ℝ)).comp (f := fun t : ℝ => φ.symm (t, (0 : ℝ))) hcomp
  have hf_0 : f 0 = y₀ := by
    dsimp only [f]
    rw [← hφ_0, φ.left_inv hmem_src]
  have htend_pair : Tendsto (fun t : ℝ => (t, u t)) (𝓝[>] 0) (𝓝 (0, y₀)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).prodMk_nhds hlim
  have hev_src : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t, u t) ∈ φ.source :=
    htend_pair.eventually (φ.open_source.mem_nhds hmem_src)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_src)
  let r : ℝ := min d δ
  have hr_pos : 0 < r := lt_min hd hδ_pos
  refine ⟨r, f, hr_pos, hf_an, hf_0, fun t ht => ?_⟩
  have ht_d : t < d := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_δ : t < δ := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht_δ
  have hsrc_t : (t, u t) ∈ φ.source := hδ hdist ht.1
  have hval_t : φ (t, u t) = (t, 0) := by
    simp [hφ_eq, Φ, hvan t ⟨ht.1, ht_d⟩]
  have hinv := φ.left_inv hsrc_t
  rw [hval_t] at hinv
  exact ⟨ht_d, by simp [f, hinv]⟩

/-- **Ramified Real-Analytic Implicit Branch Theorem:**
If after ramification `l = t ^ q` (`0 < q`) a curve `v` satisfies a bivariate polynomial
relation `P(t, v (t ^ q)) = 0` with `P(0, y₀) = 0` and simple root `∂_Y P(0, y₀) ≠ 0`, then
there exist `r > 0` and a real-analytic function `f` at `0` such that `t ^ q < d` and
`v (t ^ q) = f t` for all `t ∈ Set.Ioo 0 r`. -/
theorem analyticRamifiedBranch_of_simple_root
    (P : Polynomial (Polynomial ℝ)) (v : ℝ → ℝ) {q : ℕ} {d y₀ : ℝ}
    (hq : 0 < q) (hd : 0 < d)
    (hlim : Tendsto v (𝓝[>] 0) (𝓝 y₀))
    (hroot : evalBiv P 0 y₀ = 0)
    (hderiv : evalBiv (derivY P) 0 y₀ ≠ 0)
    (hvan : ∀ t : ℝ, 0 < t → t ^ q < d → evalBiv P t (v (t ^ q)) = 0) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧ f 0 = y₀ ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t := by
  let d₁ : ℝ := min (d / 2) 1
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hd) one_pos
  have hpow_lt : ∀ {t : ℝ}, 0 < t → t < d₁ → t ^ q < d := by
    intro t ht0 htd₁
    have ht1 : t < 1 := lt_of_lt_of_le htd₁ (min_le_right _ _)
    have htd2 : t < d / 2 := lt_of_lt_of_le htd₁ (min_le_left _ _)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    rw [pow_succ']
    have hm : t ^ m ≤ 1 := pow_le_one₀ ht0.le ht1.le
    nlinarith
  have hpow_tend : Tendsto (fun t : ℝ => t ^ q) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun t : ℝ => t ^ q) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ q)) :=
        (continuous_pow q).continuousAt
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hq)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos ht q
  obtain ⟨r, f, hr_pos, hf_an, hf_0, hmatch⟩ :=
    analyticBranch_of_simple_root P (fun t => v (t ^ q)) hd₁_pos
      (hlim.comp hpow_tend) hroot hderiv
      (fun t ht => hvan t ht.1 (hpow_lt ht.1 ht.2))
  exact ⟨r, f, hr_pos, hf_an, hf_0, fun t ht =>
    ⟨hpow_lt ht.1 (hmatch t ht).1, (hmatch t ht).2⟩⟩

section NewtonPuiseuxBlowUp

/-- Finite support `{(i, j) | coeff_{i,j}(P) ≠ 0}` of a bivariate polynomial `P ∈ ℝ[λ][Y]`. -/
def bivSupport (P : Polynomial (Polynomial ℝ)) : Finset (ℕ × ℕ) :=
  (Finset.range (P.natDegree + 1)).biUnion fun j =>
    (P.coeff j).support.image fun i => (i, j)

lemma mem_bivSupport {P : Polynomial (Polynomial ℝ)} {m : ℕ × ℕ} :
    m ∈ bivSupport P ↔ (P.coeff m.2).coeff m.1 ≠ 0 := by
  rcases m with ⟨i, j⟩
  simp only [bivSupport, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Polynomial.mem_support_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j', _, i', hi', rfl, rfl⟩
    exact hi'
  · intro hne
    have hPj : P.coeff j ≠ 0 := fun h0 => hne (by simp [h0])
    have hj : j < P.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hPj)
    exact ⟨j, hj, i, hne, rfl, rfl⟩

lemma evalBiv_eq_sum_bivSupport (P : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    evalBiv P x y =
      ∑ m ∈ bivSupport P, (P.coeff m.2).coeff m.1 * x ^ m.1 * y ^ m.2 := by
  rw [evalBiv_eq_sum]
  unfold bivSupport
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1),
      Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_image.mp hm₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨i₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).2.symm

/-- Weighted Newton exponent `q * i + p * j` of a monomial `x^i y^j` for slope `p / q`. -/
def newtonWeight (p q : ℕ) (m : ℕ × ℕ) : ℕ := q * m.1 + p * m.2

/-- Edge polynomial `E(u) = ∑_{q*i + p*j = N} c_{i,j} u^j` along the lower Newton face of weight
`N` and slope `p / q`. -/
def newtonEdgePoly (P : Polynomial (Polynomial ℝ)) (p q N : ℕ) : Polynomial ℝ :=
  ∑ m ∈ (bivSupport P).filter (fun m => newtonWeight p q m = N),
    Polynomial.monomial m.2 ((P.coeff m.2).coeff m.1)

lemma coeff_newtonEdgePoly (P : Polynomial (Polynomial ℝ)) (p q N j : ℕ) :
    (newtonEdgePoly P p q N).coeff j =
      ∑ m ∈ (bivSupport P).filter (fun m => newtonWeight p q m = N ∧ m.2 = j),
        (P.coeff m.2).coeff m.1 := by
  unfold newtonEdgePoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hfilter :
      (bivSupport P).filter (fun m => newtonWeight p q m = N ∧ m.2 = j) =
        ((bivSupport P).filter (fun m => newtonWeight p q m = N)).filter (fun m => m.2 = j) := by
    ext m
    simp [and_assoc]
  rw [hfilter]
  rw [Finset.sum_filter (s := (bivSupport P).filter (fun m => newtonWeight p q m = N))
    (p := fun m => m.2 = j)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_monomial]
  by_cases hmj : m.2 = j
  · simp [hmj]
  · simp [hmj]

lemma coeff_newtonEdgePoly_of_mem (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (hq : 0 < q)
    {m : ℕ × ℕ} (hm : m ∈ bivSupport P) (hw : newtonWeight p q m = N) :
    (newtonEdgePoly P p q N).coeff m.2 = (P.coeff m.2).coeff m.1 := by
  rw [coeff_newtonEdgePoly P p q N m.2]
  rw [Finset.sum_eq_single m]
  · intro m' hm' hne
    exfalso
    rcases Finset.mem_filter.mp hm' with ⟨_, hw', hj'⟩
    have h1 : q * m'.1 + p * m.2 = q * m.1 + p * m.2 := by
      have : newtonWeight p q m' = newtonWeight p q m := hw'.trans hw.symm
      simpa [newtonWeight, hj'] using this
    have hi : m'.1 = m.1 := Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h1)
    exact hne (Prod.ext hi hj')
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hm, hw, rfl⟩) hnot

lemma evalBiv_zero_eq_eval_map_zero (P : Polynomial (Polynomial ℝ)) (y : ℝ) :
    evalBiv P 0 y = (P.map (Polynomial.evalRingHom 0)).eval y := rfl

lemma coeff_map_evalZero (P : Polynomial (Polynomial ℝ)) (j : ℕ) :
    (P.map (Polynomial.evalRingHom 0)).coeff j = (P.coeff j).coeff 0 := by
  rw [Polynomial.coeff_map]
  exact (Polynomial.coeff_zero_eq_eval_zero (P.coeff j)).symm

/-- **Newton Polygon Lower-Edge Slope Extraction:**
For any bivariate polynomial `P ∈ ℝ[λ][Y]` vanishing at `(0, 0)` with `P(x, 0) ≠ 0` and
non-trivial `y`-order at `x = 0` (`P(0, Y) ≠ 0`), there exist coprime positive integers `p, q`
and positive `y`-order `j₀` (the minimal `j` with `c_{0,j} ≠ 0`) such that:
1. Every monomial `(i, j)` in `bivSupport P` has Newton weight `q * i + p * j ≥ p * j₀`.
2. Both `(0, j₀)` and some lower-degree point `(i*, j*)` with `j* < j₀` lie on the lower edge
   `q * i + p * j = p * j₀`.
3. The edge polynomial `E = newtonEdgePoly P p q (p * j₀)` is nonzero, has exact degree `j₀`,
   and has at least two nonzero terms. -/
theorem exists_newton_lower_edge_slope (P : Polynomial (Polynomial ℝ))
    (h00 : evalBiv P 0 0 = 0)
    (hx : P.coeff 0 ≠ 0)
    (hy : P.map (Polynomial.evalRingHom 0) ≠ 0) :
    ∃ (p q j₀ : ℕ), 0 < p ∧ 0 < q ∧ 0 < j₀ ∧ Nat.Coprime p q ∧
      (0, j₀) ∈ bivSupport P ∧
      (∀ j < j₀, (P.coeff j).coeff 0 = 0) ∧
      (∀ m ∈ bivSupport P, p * j₀ ≤ newtonWeight p q m) ∧
      (∃ m ∈ bivSupport P, m.2 < j₀ ∧ newtonWeight p q m = p * j₀) ∧
      newtonEdgePoly P p q (p * j₀) ≠ 0 ∧
      (newtonEdgePoly P p q (p * j₀)).natDegree = j₀ ∧
      2 ≤ (newtonEdgePoly P p q (p * j₀)).support.card := by
  let Py : Polynomial ℝ := P.map (Polynomial.evalRingHom 0)
  have hPy_ne : Py.support.Nonempty := Polynomial.support_nonempty.mpr hy
  let j₀ : ℕ := Py.support.min' hPy_ne
  have hj₀_mem : j₀ ∈ Py.support := Finset.min'_mem Py.support hPy_ne
  have hj₀_ne : (P.coeff j₀).coeff 0 ≠ 0 := by
    have := Polynomial.mem_support_iff.mp hj₀_mem
    rwa [coeff_map_evalZero] at this
  have h00_coeff : (P.coeff 0).coeff 0 = 0 := by
    have h1 : evalBiv P 0 0 = (P.coeff 0).coeff 0 := by
      rw [evalBiv_zero_eq_eval_map_zero, ← Polynomial.coeff_zero_eq_eval_zero, coeff_map_evalZero]
    linarith
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have heq : j₀ = 0 := by omega
    rw [heq] at hj₀_ne
    exact hj₀_ne h00_coeff
  have hj₀_min : ∀ j < j₀, (P.coeff j).coeff 0 = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ Py.support := by
      rw [Polynomial.mem_support_iff, coeff_map_evalZero]
      exact hne
    have hle : j₀ ≤ j := Finset.min'_le Py.support j hmem
    omega
  have hx_supp : (P.coeff 0).support.Nonempty := Polynomial.support_nonempty.mpr hx
  obtain ⟨i₀, hi₀⟩ := hx_supp
  let Slow : Finset (ℕ × ℕ) := (bivSupport P).filter (fun m => m.2 < j₀)
  have hSlow_ne : Slow.Nonempty :=
    ⟨(i₀, 0), Finset.mem_filter.mpr
      ⟨mem_bivSupport.mpr (Polynomial.mem_support_iff.mp hi₀), hj₀_pos⟩⟩
  let slope : ℕ × ℕ → ℚ := fun m => (m.1 : ℚ) / ((j₀ - m.2 : ℕ) : ℚ)
  let r : ℚ := (Slow.image slope).min' (hSlow_ne.image slope)
  obtain ⟨mstar, hmstar_mem, hmstar_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (Slow.image slope) (hSlow_ne.image slope))
  have hmstar_supp : mstar ∈ bivSupport P := (Finset.mem_filter.mp hmstar_mem).1
  have hmstar_lt : mstar.2 < j₀ := (Finset.mem_filter.mp hmstar_mem).2
  have hmstar_i_pos : 0 < mstar.1 := by
    by_contra h0
    have hi0 : mstar.1 = 0 := by omega
    have hne := mem_bivSupport.mp hmstar_supp
    rw [hi0] at hne
    exact hne (hj₀_min mstar.2 hmstar_lt)
  have hr_pos : (0 : ℚ) < r := by
    dsimp only [r]
    rw [← hmstar_eq]
    dsimp only [slope]
    exact div_pos (Nat.cast_pos.mpr hmstar_i_pos) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmstar_lt))
  let p : ℕ := r.num.natAbs
  let q : ℕ := r.den
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos
  have hp_pos : 0 < p := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hq_pos : 0 < q := r.den_pos
  have hcop : Nat.Coprime p q := r.reduced
  have hpq_eq : (p : ℚ) / (q : ℚ) = r := by
    have hnum_eq : (p : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    have hqcast : (p : ℚ) = (r.num : ℚ) := by exact_mod_cast hnum_eq
    rw [hqcast]
    exact Rat.num_div_den r
  have hwt_le : ∀ m ∈ bivSupport P, p * j₀ ≤ newtonWeight p q m := by
    intro m hm
    unfold newtonWeight
    by_cases hmj : m.2 < j₀
    · have hmSlow : m ∈ Slow := Finset.mem_filter.mpr ⟨hm, hmj⟩
      have hr_le : r ≤ slope m :=
        Finset.min'_le (Slow.image slope) (slope m) (Finset.mem_image_of_mem slope hmSlow)
      rw [← hpq_eq] at hr_le
      dsimp only [slope] at hr_le
      have hq_rat : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
      have hd_rat : (0 : ℚ) < ((j₀ - m.2 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmj)
      have hmul : (p : ℚ) * ((j₀ - m.2 : ℕ) : ℚ) ≤ (m.1 : ℚ) * (q : ℚ) :=
        (div_le_div_iff₀ hq_rat hd_rat).mp hr_le
      have hnat : p * (j₀ - m.2) ≤ q * m.1 := by
        have h' : p * (j₀ - m.2) ≤ m.1 * q := by exact_mod_cast hmul
        simpa [mul_comm] using h'
      have hsub : p * j₀ = p * (j₀ - m.2) + p * m.2 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hmj)]
      omega
    · have hle : j₀ ≤ m.2 := by omega
      have hpm : p * j₀ ≤ p * m.2 := Nat.mul_le_mul_left p hle
      omega
  have hmstar_wt : newtonWeight p q mstar = p * j₀ := by
    unfold newtonWeight
    have hq_rat : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
    have hd_rat : (0 : ℚ) < ((j₀ - mstar.2 : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmstar_lt)
    have hdiv : (p : ℚ) / (q : ℚ) = (mstar.1 : ℚ) / ((j₀ - mstar.2 : ℕ) : ℚ) :=
      hpq_eq.trans hmstar_eq.symm
    have hmul : (p : ℚ) * ((j₀ - mstar.2 : ℕ) : ℚ) = (mstar.1 : ℚ) * (q : ℚ) :=
      (div_eq_div_iff (ne_of_gt hq_rat) (ne_of_gt hd_rat)).mp hdiv
    have hnat : p * (j₀ - mstar.2) = q * mstar.1 := by
      have h' : p * (j₀ - mstar.2) = mstar.1 * q := by exact_mod_cast hmul
      simpa [mul_comm] using h'
    have hsub : p * j₀ = p * (j₀ - mstar.2) + p * mstar.2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hmstar_lt)]
    omega
  have hj₀_supp : (0, j₀) ∈ bivSupport P := mem_bivSupport.mpr hj₀_ne
  have hj₀_wt : newtonWeight p q (0, j₀) = p * j₀ := by simp [newtonWeight]
  have hE_j₀ : (newtonEdgePoly P p q (p * j₀)).coeff j₀ ≠ 0 := by
    rw [coeff_newtonEdgePoly_of_mem P hq_pos hj₀_supp hj₀_wt]
    exact hj₀_ne
  have hE_mstar : (newtonEdgePoly P p q (p * j₀)).coeff mstar.2 ≠ 0 := by
    rw [coeff_newtonEdgePoly_of_mem P hq_pos hmstar_supp hmstar_wt]
    exact mem_bivSupport.mp hmstar_supp
  have hE_ne : newtonEdgePoly P p q (p * j₀) ≠ 0 := fun h0 => hE_j₀ (by simp [h0])
  have hE_deg_le : (newtonEdgePoly P p q (p * j₀)).natDegree ≤ j₀ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [coeff_newtonEdgePoly P p q (p * j₀) j]
    refine Finset.sum_eq_zero fun m hm => ?_
    exfalso
    rcases Finset.mem_filter.mp hm with ⟨_, hwm, hmj⟩
    unfold newtonWeight at hwm
    rw [hmj] at hwm
    have hgt : p * j₀ < p * j := Nat.mul_lt_mul_of_pos_left hj hp_pos
    omega
  have hE_deg : (newtonEdgePoly P p q (p * j₀)).natDegree = j₀ :=
    le_antisymm hE_deg_le (Polynomial.le_natDegree_of_ne_zero hE_j₀)
  have hE_card : 2 ≤ (newtonEdgePoly P p q (p * j₀)).support.card := by
    have hpair : ({mstar.2, j₀} : Finset ℕ) ⊆ (newtonEdgePoly P p q (p * j₀)).support := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Polynomial.mem_support_iff.mpr hE_mstar
      · rw [Finset.mem_singleton.mp hj']
        exact Polynomial.mem_support_iff.mpr hE_j₀
    have hcard_pair : ({mstar.2, j₀} : Finset ℕ).card = 2 :=
      Finset.card_pair (ne_of_lt hmstar_lt)
    exact hcard_pair ▸ Finset.card_le_card hpair
  exact ⟨p, q, j₀, hp_pos, hq_pos, hj₀_pos, hcop, hj₀_supp, hj₀_min, hwt_le,
    ⟨mstar, hmstar_supp, hmstar_lt, hmstar_wt⟩, hE_ne, hE_deg, hE_card⟩

/-- Strict-transform blow-up polynomial `P̃(t, ỹ) = t^(-N) P(t^q, t^p (a + ỹ))` for a bivariate
polynomial `P ∈ ℝ[λ][Y]` with lower Newton weight `N` and slope `p / q`. -/
def strictTransform (P : Polynomial (Polynomial ℝ)) (p q N : ℕ) (a : ℝ) :
    Polynomial (Polynomial ℝ) :=
  ∑ m ∈ bivSupport P,
    Polynomial.C (Polynomial.monomial (newtonWeight p q m - N) ((P.coeff m.2).coeff m.1)) *
      (Polynomial.C (Polynomial.C a) + Polynomial.X) ^ m.2

/-- Exact algebraic blow-up identity `P(t^q, t^p (a + u)) = t^N * strictTransform(P)(t, u)` valid
for all `t, u ∈ ℝ` whenever `N` is a lower bound on the Newton weights of `P`. -/
theorem evalBiv_strictTransform (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (a t u : ℝ)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m) :
    evalBiv P (t ^ q) (t ^ p * (a + u)) = t ^ N * evalBiv (strictTransform P p q N a) t u := by
  rw [evalBiv_eq_sum_bivSupport]
  have hst : evalBiv (strictTransform P p q N a) t u =
      ∑ m ∈ bivSupport P,
        (P.coeff m.2).coeff m.1 * t ^ (newtonWeight p q m - N) * (a + u) ^ m.2 := by
    unfold strictTransform evalBiv
    rw [Polynomial.map_sum]
    change Polynomial.evalRingHom u _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_monomial]
  rw [hst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hadd : N + (newtonWeight p q m - N) = q * m.1 + p * m.2 := by
    unfold newtonWeight
    have := hN m hm
    unfold newtonWeight at this
    omega
  calc (P.coeff m.2).coeff m.1 * (t ^ q) ^ m.1 * (t ^ p * (a + u)) ^ m.2
      = (P.coeff m.2).coeff m.1 * (t ^ (q * m.1 + p * m.2)) * (a + u) ^ m.2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
        ring
    _ = (P.coeff m.2).coeff m.1 * (t ^ N * t ^ (newtonWeight p q m - N)) * (a + u) ^ m.2 := by
        rw [← pow_add, hadd]
    _ = t ^ N * ((P.coeff m.2).coeff m.1 * t ^ (newtonWeight p q m - N) * (a + u) ^ m.2) := by
        ring

/-- Setting `t = 0` in the strict transform yields the shifted Newton edge polynomial
`E(a + Y)`. -/
theorem strictTransform_map_evalZero (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (a : ℝ)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m) :
    (strictTransform P p q N a).map (Polynomial.evalRingHom 0) =
      (newtonEdgePoly P p q N).comp (Polynomial.C a + Polynomial.X) := by
  unfold strictTransform newtonEdgePoly
  rw [Polynomial.map_sum, Polynomial.sum_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
  by_cases heq : newtonWeight p q m = N
  · simp [heq, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp]
  · have hpos : newtonWeight p q m - N ≠ 0 := by
      have := hN m hm
      omega
    simp [heq, Polynomial.eval_monomial, zero_pow hpos]

lemma evalBiv_strictTransform_zero (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (a u : ℝ)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m) :
    evalBiv (strictTransform P p q N a) 0 u = (newtonEdgePoly P p q N).eval (a + u) := by
  rw [evalBiv_zero_eq_eval_map_zero, strictTransform_map_evalZero P a hN, Polynomial.eval_comp]
  simp

lemma evalBiv_derivY_strictTransform_zero (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (a u : ℝ)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m) :
    evalBiv (derivY (strictTransform P p q N a)) 0 u =
      (Polynomial.derivative (newtonEdgePoly P p q N)).eval (a + u) := by
  unfold evalBiv derivY
  rw [← Polynomial.derivative_map, strictTransform_map_evalZero P a hN,
    Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_add, one_mul, Polynomial.eval_comp]
  simp

/-- **Strict-Transform Multiplicity Identity:**
The `y`-root multiplicity of `strictTransform P p q N a` at `(0, 0)` equals the multiplicity of
`a` as a root of the Newton edge polynomial `newtonEdgePoly P p q N`. -/
theorem rootMultiplicity_strictTransform_zero (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (a : ℝ)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m) :
    ((strictTransform P p q N a).map (Polynomial.evalRingHom 0)).rootMultiplicity 0 =
      (newtonEdgePoly P p q N).rootMultiplicity a := by
  rw [strictTransform_map_evalZero P a hN]
  have hshift :
      (Polynomial.C a + Polynomial.X : Polynomial ℝ) = Polynomial.X + Polynomial.C a := add_comm _ _
  rw [hshift]
  have hcomp_ne : ∀ (E : Polynomial ℝ), E ≠ 0 → E.comp (Polynomial.X + Polynomial.C a) ≠ 0 := by
    intro E hE h0
    have := congrArg (fun Q => Q.comp (Polynomial.X - Polynomial.C a)) h0
    simp only [Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at this
    exact hE this
  by_cases hE : newtonEdgePoly P p q N = 0
  · simp [hE]
  · refine le_antisymm ?_ ?_
    · rw [Polynomial.le_rootMultiplicity_iff hE]
      have hdiv := Polynomial.pow_rootMultiplicity_dvd
        ((newtonEdgePoly P p q N).comp (Polynomial.X + Polynomial.C a)) 0
      obtain ⟨Q, hQ⟩ := hdiv
      refine ⟨Q.comp (Polynomial.X - Polynomial.C a), ?_⟩
      have h := congrArg (fun R => R.comp (Polynomial.X - Polynomial.C a)) hQ
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X, map_zero, sub_zero] at h
      exact h
    · rw [Polynomial.le_rootMultiplicity_iff (hcomp_ne _ hE)]
      have hdiv := Polynomial.pow_rootMultiplicity_dvd (newtonEdgePoly P p q N) a
      obtain ⟨Q, hQ⟩ := hdiv
      refine ⟨Q.comp (Polynomial.X + Polynomial.C a), ?_⟩
      have h := congrArg (fun R => R.comp (Polynomial.X + Polynomial.C a)) hQ
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right] at h
      simpa only [map_zero, sub_zero] using h

/-- **Multiplicity Drop at a Simple Edge Root:**
When `a` is a simple root of the Newton edge polynomial `E = newtonEdgePoly P p q N`, the strict
transform has `y`-root multiplicity exactly `1` at `(0, 0)`, strictly dropping any singular
`y`-order `≥ 2`. -/
theorem multiplicity_drop_of_simple_root (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (a : ℝ)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m)
    (hroot : (newtonEdgePoly P p q N).eval a = 0)
    (hderiv : (Polynomial.derivative (newtonEdgePoly P p q N)).eval a ≠ 0) :
    ((strictTransform P p q N a).map (Polynomial.evalRingHom 0)).rootMultiplicity 0 = 1 := by
  rw [rootMultiplicity_strictTransform_zero P a hN]
  have hE_ne : newtonEdgePoly P p q N ≠ 0 := fun h0 => hderiv (by simp [h0])
  have hge1 : 1 ≤ (newtonEdgePoly P p q N).rootMultiplicity a :=
    (Polynomial.rootMultiplicity_pos hE_ne).mpr hroot
  have hlt2 : ¬ 2 ≤ (newtonEdgePoly P p q N).rootMultiplicity a := by
    intro hge2
    rw [Polynomial.le_rootMultiplicity_iff hE_ne] at hge2
    obtain ⟨Q, hQ⟩ := hge2
    have hd := congrArg Polynomial.derivative hQ
    have hpow : Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ 2) =
        2 * (Polynomial.X - Polynomial.C a) := by
      rw [sq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, mul_one, two_mul]
    rw [Polynomial.derivative_mul, hpow] at hd
    have hev := congrArg (Polynomial.eval a) hd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul,
      zero_pow (by norm_num : 2 ≠ 0), add_zero] at hev
    exact hderiv hev
  omega

/-- Strict drop corollary: if the initial `y`-order at `x = 0` is singular (`≥ 2`), a simple root
of the Newton edge polynomial strictly reduces the `y`-root multiplicity at `(0, 0)`. -/
theorem multiplicity_strict_drop_of_simple_root (P : Polynomial (Polynomial ℝ)) {p q N : ℕ} (a : ℝ)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m)
    (hsing : 2 ≤ (P.map (Polynomial.evalRingHom 0)).rootMultiplicity 0)
    (hroot : (newtonEdgePoly P p q N).eval a = 0)
    (hderiv : (Polynomial.derivative (newtonEdgePoly P p q N)).eval a ≠ 0) :
    ((strictTransform P p q N a).map (Polynomial.evalRingHom 0)).rootMultiplicity 0 <
      (P.map (Polynomial.evalRingHom 0)).rootMultiplicity 0 := by
  rw [multiplicity_drop_of_simple_root P a hN hroot hderiv]
  omega

/-- **Singular Newton–Puiseux Blow-Up to Convergent Ramified Analytic Branch:**
If a curve `v` satisfies `P(l, v l) = 0` on `(0, d)`, the rescaled blow-up quotient
`v(t^q) / t^p` converges to a simple root `a` of the Newton edge polynomial
`newtonEdgePoly P p q N`, then the strict transform `strictTransform P p q N a` feeds directly
into `analyticRamifiedBranch_of_simple_root` to yield a convergent real-analytic Puiseux branch
`f` at `0` with `v(t^q) = f t` on `(0, r)`. -/
theorem analyticRamifiedBranch_of_newton_simple_root
    (P : Polynomial (Polynomial ℝ)) (v : ℝ → ℝ) {p q N : ℕ} {d a : ℝ}
    (hq : 0 < q) (hd : 0 < d)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m)
    (hlim : Tendsto (fun t : ℝ => v (t ^ q) / t ^ p) (𝓝[>] 0) (𝓝 a))
    (hroot : (newtonEdgePoly P p q N).eval a = 0)
    (hderiv : (Polynomial.derivative (newtonEdgePoly P p q N)).eval a ≠ 0)
    (hvan : ∀ l ∈ Set.Ioo 0 d, evalBiv P l (v l) = 0) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t := by
  let Ptilde := strictTransform P p q N a
  let utilde : ℝ → ℝ := fun t => v (t ^ q) / t ^ p - a
  let d₁ : ℝ := min (d / 2) 1
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hd) one_pos
  have hpow_lt : ∀ {t : ℝ}, 0 < t → t < d₁ → t ^ q < d := by
    intro t ht0 htd₁
    have ht1 : t < 1 := lt_of_lt_of_le htd₁ (min_le_right _ _)
    have htd2 : t < d / 2 := lt_of_lt_of_le htd₁ (min_le_left _ _)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    rw [pow_succ']
    have hm : t ^ m ≤ 1 := pow_le_one₀ ht0.le ht1.le
    nlinarith
  have hlim0 : Tendsto utilde (𝓝[>] 0) (𝓝 0) := by
    simpa [utilde, sub_self] using hlim.sub_const a
  have hroot0 : evalBiv Ptilde 0 0 = 0 := by
    dsimp only [Ptilde]
    rw [evalBiv_strictTransform_zero P a 0 hN, add_zero]
    exact hroot
  have hderiv0 : evalBiv (derivY Ptilde) 0 0 ≠ 0 := by
    dsimp only [Ptilde]
    rw [evalBiv_derivY_strictTransform_zero P a 0 hN, add_zero]
    exact hderiv
  have hvan_tilde : ∀ t : ℝ, 0 < t → t ^ 1 < d₁ → evalBiv Ptilde t (utilde (t ^ 1)) = 0 := by
    intro t ht0 htd1
    rw [pow_one] at htd1 ⊢
    have htq_lt : t ^ q < d := hpow_lt ht0 htd1
    have htq_pos : 0 < t ^ q := pow_pos ht0 q
    have htp_ne : t ^ p ≠ 0 := ne_of_gt (pow_pos ht0 p)
    have hmul : t ^ p * (a + utilde t) = v (t ^ q) := by
      dsimp only [utilde]
      field_simp [htp_ne]
      ring
    have hev := evalBiv_strictTransform P a t (utilde t) hN
    rw [hmul, hvan (t ^ q) ⟨htq_pos, htq_lt⟩] at hev
    have htN_ne : t ^ N ≠ 0 := ne_of_gt (pow_pos ht0 N)
    exact (mul_eq_zero.mp hev.symm).resolve_left htN_ne
  obtain ⟨r, g, hr_pos, hg_an, _, hg_match⟩ :=
    analyticRamifiedBranch_of_simple_root Ptilde utilde (q := 1) one_pos hd₁_pos
      hlim0 hroot0 hderiv0 hvan_tilde
  let f : ℝ → ℝ := fun t => t ^ p * (a + g t)
  have hf_an : AnalyticAt ℝ f 0 :=
    ((analyticAt_id (𝕜 := ℝ)).pow p).mul ((analyticAt_const (𝕜 := ℝ)).add hg_an)
  refine ⟨r, f, hr_pos, hf_an, fun t ht => ?_⟩
  obtain ⟨ht1, hge⟩ := hg_match t ht
  rw [pow_one] at ht1 hge
  have htq_lt : t ^ q < d := hpow_lt ht.1 ht1
  have htp_ne : t ^ p ≠ 0 := ne_of_gt (pow_pos ht.1 p)
  have hveq : v (t ^ q) = f t := by
    dsimp only [f]
    rw [← hge]
    dsimp only [utilde]
    field_simp [htp_ne]
    ring
  exact ⟨htq_lt, hveq⟩

/-- **Multiplicity Non-Increase Under Arbitrary (Possibly Repeated) Edge Roots:**
For any root `a` of the Newton edge polynomial `E = newtonEdgePoly P p q N`, the `y`-root
multiplicity of the strict transform at `(0, 0)` never exceeds `E.natDegree` (and is strictly
less whenever `E` is not a pure power `c * (Y - a)^d`). -/
theorem rootMultiplicity_strictTransform_le_natDegree (P : Polynomial (Polynomial ℝ))
    {p q N : ℕ} (a : ℝ) (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m) :
    ((strictTransform P p q N a).map (Polynomial.evalRingHom 0)).rootMultiplicity 0 ≤
      (newtonEdgePoly P p q N).natDegree := by
  rw [rootMultiplicity_strictTransform_zero P a hN]
  by_cases hE : newtonEdgePoly P p q N = 0
  · simp [hE]
  · have hdiv := Polynomial.pow_rootMultiplicity_dvd (newtonEdgePoly P p q N) a
    have hdeg := Polynomial.natDegree_le_of_dvd hdiv hE
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
    exact hdeg

/-- **Non-Triviality of the Strict Transform Fiber at `x = 0`:**
Whenever the Newton edge polynomial is nonzero, the strict transform satisfies
`(strictTransform P p q N a)(0, Y) ≠ 0`, preserving the `P(0, Y) ≠ 0` hypothesis for subsequent
Newton–Puiseux blow-up iterations. -/
theorem strictTransform_map_evalZero_ne_zero (P : Polynomial (Polynomial ℝ))
    {p q N : ℕ} (a : ℝ) (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m)
    (hE : newtonEdgePoly P p q N ≠ 0) :
    (strictTransform P p q N a).map (Polynomial.evalRingHom 0) ≠ 0 := by
  rw [strictTransform_map_evalZero P a hN]
  intro h0
  have hshift : (Polynomial.C a + Polynomial.X : Polynomial ℝ) = Polynomial.X + Polynomial.C a :=
    add_comm _ _
  rw [hshift] at h0
  have hback := congrArg (fun Q => Q.comp (Polynomial.X - Polynomial.C a)) h0
  simp only [Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at hback
  exact hE hback

/-- **Ramified Analytic Branch Composition Under One Newton–Puiseux Blow-Up:**
If a blow-up step `x = t^q₁`, `y = t^p₁ (a + u(t))` reduces `v` to a transformed curve `u` on
`(0, d₁)` and `u` admits a convergent ramified analytic branch `u(s^q₂) = g(s)` at `0`, then
`v` admits a convergent ramified analytic branch of ramification index `q₁ * q₂` at `0`:
`v(s^(q₁ * q₂)) = s^(p₁ * q₂) * (a + g(s))`. -/
theorem analyticRamifiedBranch_compose (v u : ℝ → ℝ) {p₁ q₁ q₂ : ℕ} {d d₁ a : ℝ}
    (hpow : ∀ t ∈ Set.Ioo 0 d₁, t ^ q₁ < d ∧ v (t ^ q₁) = t ^ p₁ * (a + u t))
    (hu : ∃ (r₂ : ℝ) (g : ℝ → ℝ), 0 < r₂ ∧ AnalyticAt ℝ g 0 ∧
      ∀ s ∈ Set.Ioo 0 r₂, s ^ q₂ < d₁ ∧ u (s ^ q₂) = g s) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ s ∈ Set.Ioo 0 r, s ^ (q₁ * q₂) < d ∧ v (s ^ (q₁ * q₂)) = f s := by
  obtain ⟨r₂, g, hr₂, hg_an, hg_match⟩ := hu
  let f : ℝ → ℝ := fun s => s ^ (p₁ * q₂) * (a + g s)
  have hf_an : AnalyticAt ℝ f 0 :=
    ((analyticAt_id (𝕜 := ℝ)).pow (p₁ * q₂)).mul ((analyticAt_const (𝕜 := ℝ)).add hg_an)
  refine ⟨r₂, f, hr₂, hf_an, fun s hs => ?_⟩
  obtain ⟨hsq₂, hgu⟩ := hg_match s hs
  have hsq₂_pos : 0 < s ^ q₂ := pow_pos hs.1 q₂
  obtain ⟨htq₁, hveq⟩ := hpow (s ^ q₂) ⟨hsq₂_pos, hsq₂⟩
  have hqmul : s ^ (q₁ * q₂) = (s ^ q₂) ^ q₁ := by rw [mul_comm, pow_mul]
  have hpmul : s ^ (p₁ * q₂) = (s ^ q₂) ^ p₁ := by rw [mul_comm, pow_mul]
  refine ⟨by rwa [hqmul], ?_⟩
  dsimp only [f]
  rw [hqmul, hveq, hgu, hpmul]

/-- **Inductive Singular Blow-Up Resolution Certificate (`BlowupResolution`):**
Encodes an arbitrary finite chain of Newton–Puiseux blow-ups resolving a singular bivariate curve
`evalBiv P l (v l) = 0` on `(0, d)` down to a simple root `∂_Y P_k(0, 0) ≠ 0`. -/
inductive BlowupResolution : Polynomial (Polynomial ℝ) → (ℝ → ℝ) → ℝ → Prop
  | simple (P : Polynomial (Polynomial ℝ)) (v : ℝ → ℝ) {d y₀ : ℝ}
      (hd : 0 < d)
      (hlim : Tendsto v (𝓝[>] 0) (𝓝 y₀))
      (hroot : evalBiv P 0 y₀ = 0)
      (hderiv : evalBiv (derivY P) 0 y₀ ≠ 0)
      (hvan : ∀ l ∈ Set.Ioo 0 d, evalBiv P l (v l) = 0) :
      BlowupResolution P v d
  | blowup (P : Polynomial (Polynomial ℝ)) (v : ℝ → ℝ) {p q N : ℕ} {d a : ℝ}
      (hq : 0 < q) (hd : 0 < d)
      (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m)
      (hvan : ∀ l ∈ Set.Ioo 0 d, evalBiv P l (v l) = 0)
      (hnext : BlowupResolution (strictTransform P p q N a)
        (fun t => v (t ^ q) / t ^ p - a) (min (d / 2) 1)) :
      BlowupResolution P v d

/-- **Iterated Newton–Puiseux Blow-Up to Convergent Real-Analytic Puiseux Branch:**
Any curve `v` on `(0, d)` admitting a finite `BlowupResolution` chain of arbitrary length
(handling repeated-root singular edges across multiple blow-up levels) satisfies the full `#4`
ramification target: there exist `Q > 0`, `r > 0`, and `AnalyticAt ℝ f 0` with
`∀ s ∈ (0, r), s ^ Q < d ∧ v (s ^ Q) = f s`. -/
theorem analyticRamifiedBranch_of_blowupResolution
    {P : Polynomial (Polynomial ℝ)} {v : ℝ → ℝ} {d : ℝ}
    (hres : BlowupResolution P v d) :
    ∃ (Q : ℕ) (r : ℝ) (f : ℝ → ℝ), 0 < Q ∧ 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ s ∈ Set.Ioo 0 r, s ^ Q < d ∧ v (s ^ Q) = f s := by
  induction hres with
  | @simple P v d y₀ hd hlim hroot hderiv hvan =>
    have hvan1 : ∀ t : ℝ, 0 < t → t ^ 1 < d → evalBiv P t (v (t ^ 1)) = 0 := by
      intro t ht0 htd
      rw [pow_one] at htd ⊢
      exact hvan t ⟨ht0, htd⟩
    obtain ⟨r, f, hr, hfan, _, hmatch⟩ :=
      analyticRamifiedBranch_of_simple_root P v (q := 1) one_pos hd hlim hroot hderiv hvan1
    exact ⟨1, r, f, one_pos, hr, hfan, hmatch⟩
  | @blowup P v p q N d a hq hd _hN _hvan _hnext ih =>
    obtain ⟨Q₂, r₂, g, hQ₂, hr₂, hgan, hgmatch⟩ := ih
    let d₁ : ℝ := min (d / 2) 1
    have hpow : ∀ t ∈ Set.Ioo 0 d₁,
        t ^ q < d ∧ v (t ^ q) = t ^ p * (a + (v (t ^ q) / t ^ p - a)) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 (min_le_right _ _)
      have htd2 : t < d / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have htq : t ^ q < d := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
        rw [pow_succ']
        have hm : t ^ m ≤ 1 := pow_le_one₀ ht0.le ht1.le
        nlinarith
      have htp_ne : t ^ p ≠ 0 := ne_of_gt (pow_pos ht0 p)
      refine ⟨htq, ?_⟩
      field_simp [htp_ne]
      ring
    obtain ⟨r, f, hr, hfan, hmatch⟩ :=
      analyticRamifiedBranch_compose v (fun t => v (t ^ q) / t ^ p - a) hpow
        ⟨r₂, g, hr₂, hgan, hgmatch⟩
    exact ⟨q * Q₂, r, f, Nat.mul_pos hq hQ₂, hr, hfan, hmatch⟩

end NewtonPuiseuxBlowUp

section FullPuiseuxRamification

open Uniform.Cardozo Uniform.Phase10.MertensNeyman1981 Uniform.Phase11.MatrixMinmax

/-! ### Part A: Semialgebraic Pullback & Rescaled-Limit Extraction -/

private lemma isSemialg_pullback_poly (φ : Fin 2 → MvPolynomial (Fin 2) ℝ)
    {B : Set (Fin 2 → ℝ)} (hB : IsSemialg B) :
    IsSemialg {z : Fin 2 → ℝ |
      pairVec (MvPolynomial.eval z (φ 0)) (MvPolynomial.eval z (φ 1)) ∈ B} := by
  induction hB with
  | polyPos p =>
    convert IsSemialg.polyPos (MvPolynomial.bind₁ φ p) using 1
    ext z
    have he : MvPolynomial.eval z (MvPolynomial.bind₁ φ p) =
        MvPolynomial.eval
          (pairVec (MvPolynomial.eval z (φ 0)) (MvPolynomial.eval z (φ 1))) p := by
      change MvPolynomial.eval₂Hom (RingHom.id ℝ) z _ = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      change MvPolynomial.eval (fun i => MvPolynomial.eval z (φ i)) p = _
      congr 2
      funext i
      fin_cases i <;> simp [pairVec]
    simp [he]
  | inter _ _ ih1 ih2 => exact ih1.inter ih2
  | compl _ ih => exact ih.compl

/-- Translating the output of a 1D semialgebraic curve by a constant preserves `IsSemialg`. -/
lemma isSemialg_translate_graph (c : ℝ) {u : ℝ → ℝ} {d : ℝ}
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)}) :
    IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0) - c} := by
  let φ : Fin 2 → MvPolynomial (Fin 2) ℝ :=
    fun i => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C c
  convert isSemialg_pullback_poly φ hGraph using 1
  ext z
  simp [φ, pairVec, eq_sub_iff_add_eq]

/-- Restricting the domain of a 1D semialgebraic curve to `(0, d₁)` (`d₁ ≤ d`) preserves
`IsSemialg`. -/
lemma isSemialg_restrict_graph {u : ℝ → ℝ} {d d₁ : ℝ} (hle : d₁ ≤ d)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)}) :
    IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d₁ ∧ z 1 = u (z 0)} := by
  have hlt : IsSemialg {z : Fin 2 → ℝ |
      0 < MvPolynomial.eval z (MvPolynomial.C d₁ - MvPolynomial.X 0)} :=
    IsSemialg.polyPos _
  convert hGraph.inter hlt using 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X, sub_pos]
  constructor
  · rintro ⟨h0, h1, heq⟩
    exact ⟨⟨h0, lt_of_lt_of_le h1 hle, heq⟩, h1⟩
  · rintro ⟨⟨h0, _, heq⟩, h1⟩
    exact ⟨h0, h1, heq⟩

/-- **Semialgebraicity Under Monomial Newton–Puiseux Blow-Up:**
If `u` has a semialgebraic graph on `(0, d)` and `t ^ q < d` on `(0, d₁)`, then the rescaled
and shifted blow-up curve `t ↦ u (t ^ q) / t ^ p - a` has a semialgebraic graph on `(0, d₁)`. -/
theorem isSemialg_blowup_graph {u : ℝ → ℝ} {d d₁ a : ℝ} {p q : ℕ}
    (hpow : ∀ t ∈ Set.Ioo 0 d₁, t ^ q < d)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)}) :
    IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d₁ ∧ z 1 = u (z 0 ^ q) / z 0 ^ p - a} := by
  let φ : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    if i = 0 then MvPolynomial.X 0 ^ q
    else MvPolynomial.X 0 ^ p * (MvPolynomial.C a + MvPolynomial.X 1)
  have hpull := isSemialg_pullback_poly φ hGraph
  have hpos : IsSemialg {z : Fin 2 → ℝ | 0 < MvPolynomial.eval z (MvPolynomial.X 0)} :=
    IsSemialg.polyPos _
  have hlt : IsSemialg {z : Fin 2 → ℝ |
      0 < MvPolynomial.eval z (MvPolynomial.C d₁ - MvPolynomial.X 0)} :=
    IsSemialg.polyPos _
  convert (hpos.inter hlt).inter hpull using 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, φ, map_pow, map_mul, map_add, map_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_pos, pairVec_zero, pairVec_one,
    ↓reduceIte, one_ne_zero]
  constructor
  · rintro ⟨hz0, hzd1, hzeq⟩
    have htp_ne : z 0 ^ p ≠ 0 := ne_of_gt (pow_pos hz0 p)
    refine ⟨⟨hz0, hzd1⟩, pow_pos hz0 q, hpow (z 0) ⟨hz0, hzd1⟩, ?_⟩
    rw [hzeq]
    field_simp [htp_ne]
    ring
  · rintro ⟨⟨hz0, hzd1⟩, _, _, hmul⟩
    have htp_ne : z 0 ^ p ≠ 0 := ne_of_gt (pow_pos hz0 p)
    refine ⟨hz0, hzd1, ?_⟩
    field_simp [htp_ne]
    linarith

private lemma tendsto_sum_series {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_pow_right_zero {q : ℕ} (hq : 0 < q) :
    Tendsto (fun t : ℝ => t ^ q) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Tendsto (fun t : ℝ => t ^ q) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ q)) :=
      (continuous_pow q).continuousAt
    rw [zero_pow hq.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_pos ht q

/-- **Uniform Boundedness Along the Minimal Lower Newton Edge:**
If `u t → 0` as `t → 0⁺` and `evalBiv P l (u l) = 0` on `(0, d)`, then for any lower-edge
slope `(p, q)` with `(0, j₀) ∈ bivSupport P` and global weight lower bound `p * j₀ ≤ q*i + p*j`,
the rescaled quotient `t ↦ u (t ^ q) / t ^ p` is uniformly bounded on a positive interval
`(0, d₁)`. -/
theorem rescaled_bounded_of_newton_edge
    (P : Polynomial (Polynomial ℝ)) (u : ℝ → ℝ) {p q j₀ : ℕ} {d : ℝ}
    (_hp : 0 < p) (hq : 0 < q) (hj₀ : 0 < j₀) (hd : 0 < d)
    (hj₀_supp : (0, j₀) ∈ bivSupport P)
    (hwt_le : ∀ m ∈ bivSupport P, p * j₀ ≤ newtonWeight p q m)
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hvan : ∀ l ∈ Set.Ioo 0 d, evalBiv P l (u l) = 0) :
    ∃ (d₁ M : ℝ), 0 < d₁ ∧ (∀ t ∈ Set.Ioo 0 d₁, t ^ q < d) ∧
      ∀ t ∈ Set.Ioo 0 d₁, |u (t ^ q) / t ^ p| ≤ M := by
  have hj₀_ne : (P.coeff j₀).coeff 0 ≠ 0 := mem_bivSupport.mp hj₀_supp
  have hj₀_eval : (P.coeff j₀).eval 0 ≠ 0 := by
    rwa [← Polynomial.coeff_zero_eq_eval_zero]
  have hj₀_le : j₀ ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hj₀_ne (by simp [h0])
  have hpow_tend := tendsto_pow_right_zero hq
  have huq_tend : Tendsto (fun t : ℝ => u (t ^ q)) (𝓝[>] 0) (𝓝 0) := hlim.comp hpow_tend
  let tailFactor : ℝ → ℝ := fun t =>
    ∑ j ∈ Finset.Ico j₀ (P.natDegree + 1), (P.coeff j).eval (t ^ q) * u (t ^ q) ^ (j - j₀)
  have htail_tend : Tendsto tailFactor (𝓝[>] 0) (𝓝 ((P.coeff j₀).eval 0)) := by
    have hterm : ∀ j ∈ Finset.Ico j₀ (P.natDegree + 1),
        Tendsto (fun t => (P.coeff j).eval (t ^ q) * u (t ^ q) ^ (j - j₀)) (𝓝[>] 0)
          (𝓝 (if j = j₀ then (P.coeff j₀).eval 0 else 0)) := by
      intro j hj
      have hjge : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
      have h1 : Tendsto (fun t => (P.coeff j).eval (t ^ q)) (𝓝[>] 0)
          (𝓝 ((P.coeff j).eval 0)) :=
        (((P.coeff j).continuous.tendsto 0).mono_left nhdsWithin_le_nhds).comp hpow_tend
      by_cases hjk : j = j₀
      · subst hjk; simpa using h1
      · have hpos : j - j₀ ≠ 0 := by omega
        have h2 : Tendsto (fun t => u (t ^ q) ^ (j - j₀)) (𝓝[>] 0) (𝓝 0) := by
          simpa [zero_pow hpos] using huq_tend.pow (j - j₀)
        simpa [hjk] using h1.mul h2
    have hsum := tendsto_sum_series (Finset.Ico j₀ (P.natDegree + 1)) _ _ hterm
    have hsum_val : (∑ j ∈ Finset.Ico j₀ (P.natDegree + 1),
        if j = j₀ then (P.coeff j₀).eval 0 else 0) = (P.coeff j₀).eval 0 := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hj₀_le⟩) hnot
    rwa [hsum_val] at hsum
  let c₀ : ℝ := |(P.coeff j₀).eval 0| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hj₀_eval)
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htail_tend) c₀ hc₀_pos
  let d₁ : ℝ := min δ (min (d / 2) 1)
  have hd₁_pos : 0 < d₁ := lt_min hδ_pos (lt_min (half_pos hd) one_pos)
  have hpow_lt : ∀ t ∈ Set.Ioo 0 d₁, t ^ q < d := by
    intro t ht
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have htd2 : t < d / 2 := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
    rw [pow_succ']
    have hm : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht1.le
    nlinarith [ht.1]
  let B : ℕ → ℝ := fun j => ∑ i ∈ (P.coeff j).support, |(P.coeff j).coeff i|
  let Bsum : ℝ := ∑ j ∈ Finset.range j₀, B j
  let M : ℝ := max 1 (Bsum / c₀)
  refine ⟨d₁, M, hd₁_pos, hpow_lt, fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := (lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))).le
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_lt_of_le ht.2 (min_le_left _ _)
  have htail_ge : c₀ ≤ |tailFactor t| := by
    have h1 := hδ_spec ht0 htδ
    rw [Real.dist_eq] at h1
    have htri := abs_sub_abs_le_abs_sub ((P.coeff j₀).eval 0) (tailFactor t)
    rw [abs_sub_comm] at htri
    dsimp only [c₀] at h1 ⊢
    linarith
  have hhead_j : ∀ j < j₀, |(P.coeff j).eval (t ^ q)| ≤ B j * (t ^ p) ^ (j₀ - j) := by
    intro j hj
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc |∑ i ∈ (P.coeff j).support, (P.coeff j).coeff i * (t ^ q) ^ i|
        ≤ ∑ i ∈ (P.coeff j).support, |(P.coeff j).coeff i * (t ^ q) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ (P.coeff j).support, |(P.coeff j).coeff i| * (t ^ p) ^ (j₀ - j) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hmem : (i, j) ∈ bivSupport P :=
            mem_bivSupport.mpr (Polynomial.mem_support_iff.mp hi)
          have hwt := hwt_le (i, j) hmem
          unfold newtonWeight at hwt
          dsimp only at hwt
          have hexp : p * (j₀ - j) ≤ q * i := by
            have hsub : p * j₀ = p * (j₀ - j) + p * j := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hj)]
            omega
          have hpow_le : (t ^ q) ^ i ≤ (t ^ p) ^ (j₀ - j) := by
            rw [← pow_mul, ← pow_mul]
            exact pow_le_pow_of_le_one ht0.le ht1 hexp
          rw [abs_mul, abs_of_nonneg (pow_nonneg (pow_nonneg ht0.le q) i)]
          exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = B j * (t ^ p) ^ (j₀ - j) := by rw [← Finset.sum_mul]
  have h0 := hvan (t ^ q) ⟨pow_pos ht0 q, hpow_lt t ht⟩
  have hsplit : (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j) =
      (∑ j ∈ Finset.range j₀, (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j) +
      u (t ^ q) ^ j₀ * tailFactor t := by
    rw [← Finset.sum_range_add_sum_Ico
      (f := fun j => (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j) (Nat.le_succ_of_le hj₀_le)]
    congr 1
    dsimp only [tailFactor]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjge : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow_eq : u (t ^ q) ^ j₀ * u (t ^ q) ^ (j - j₀) = u (t ^ q) ^ j := by
      rw [← pow_add, Nat.add_sub_of_le hjge]
    calc (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j
        = (P.coeff j).eval (t ^ q) * (u (t ^ q) ^ j₀ * u (t ^ q) ^ (j - j₀)) := by rw [hpow_eq]
      _ = u (t ^ q) ^ j₀ * ((P.coeff j).eval (t ^ q) * u (t ^ q) ^ (j - j₀)) := by ring
  rw [evalBiv_eq_sum, hsplit] at h0
  have habs_eq : |u (t ^ q)| ^ j₀ * |tailFactor t| =
      |∑ j ∈ Finset.range j₀, (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j| := by
    have hneg : u (t ^ q) ^ j₀ * tailFactor t =
        -(∑ j ∈ Finset.range j₀, (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j) := by linarith
    calc |u (t ^ q)| ^ j₀ * |tailFactor t|
        = |u (t ^ q) ^ j₀ * tailFactor t| := by rw [abs_mul, abs_pow]
      _ = |-(∑ j ∈ Finset.range j₀, (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j)| := by rw [hneg]
      _ = |∑ j ∈ Finset.range j₀, (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j| := abs_neg _
  let W : ℝ := |u (t ^ q) / t ^ p|
  have htp_pos : 0 < t ^ p := pow_pos ht0 p
  have hW_eq : W = |u (t ^ q)| / t ^ p := by
    dsimp only [W]
    rw [abs_div, abs_of_pos htp_pos]
  have hW_nn : 0 ≤ W := abs_nonneg _
  have hmain : c₀ * W ^ j₀ ≤ ∑ j ∈ Finset.range j₀, B j * W ^ j := by
    have htp_j₀ : 0 < (t ^ p) ^ j₀ := pow_pos htp_pos j₀
    have hnum : c₀ * |u (t ^ q)| ^ j₀ ≤
        ∑ j ∈ Finset.range j₀, B j * (t ^ p) ^ (j₀ - j) * |u (t ^ q)| ^ j := by
      calc c₀ * |u (t ^ q)| ^ j₀
          ≤ |tailFactor t| * |u (t ^ q)| ^ j₀ :=
            mul_le_mul_of_nonneg_right htail_ge (pow_nonneg (abs_nonneg _) _)
        _ = |u (t ^ q)| ^ j₀ * |tailFactor t| := mul_comm _ _
        _ = |∑ j ∈ Finset.range j₀, (P.coeff j).eval (t ^ q) * u (t ^ q) ^ j| := habs_eq
        _ ≤ ∑ j ∈ Finset.range j₀, |(P.coeff j).eval (t ^ q) * u (t ^ q) ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range j₀, B j * (t ^ p) ^ (j₀ - j) * |u (t ^ q)| ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_right (hhead_j j (Finset.mem_range.mp hj))
              (pow_nonneg (abs_nonneg _) _)
    have hdiv := div_le_div_of_nonneg_right hnum htp_j₀.le
    have hlhs : c₀ * |u (t ^ q)| ^ j₀ / (t ^ p) ^ j₀ = c₀ * W ^ j₀ := by
      rw [hW_eq, div_pow, mul_div_assoc]
    have hrhs : (∑ j ∈ Finset.range j₀, B j * (t ^ p) ^ (j₀ - j) * |u (t ^ q)| ^ j) /
          (t ^ p) ^ j₀ = ∑ j ∈ Finset.range j₀, B j * W ^ j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < j₀ := Finset.mem_range.mp hj
      have hpow_split : (t ^ p) ^ j₀ = (t ^ p) ^ (j₀ - j) * (t ^ p) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjlt)]
      have h1 : (t ^ p) ^ (j₀ - j) ≠ 0 := ne_of_gt (pow_pos htp_pos _)
      have h2 : (t ^ p) ^ j ≠ 0 := ne_of_gt (pow_pos htp_pos _)
      rw [hpow_split, hW_eq, div_pow]
      field_simp [h1, h2]
    rwa [hlhs, hrhs] at hdiv
  by_cases hW1 : W ≤ 1
  · exact le_trans hW1 (le_max_left 1 _)
  · push Not at hW1
    have hsum_le : (∑ j ∈ Finset.range j₀, B j * W ^ j) ≤ Bsum * W ^ (j₀ - 1) := by
      dsimp only [Bsum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjle : j ≤ j₀ - 1 := by
        have := Finset.mem_range.mp hj; omega
      have hBnn : 0 ≤ B j := Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1.le hjle) hBnn
    have hW_pow : W ^ j₀ = W * W ^ (j₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj₀]
      rw [pow_add, pow_one, mul_comm]
    have hWpow_pos : 0 < W ^ (j₀ - 1) := pow_pos (lt_trans zero_lt_one hW1) _
    have hmul_le : c₀ * W * W ^ (j₀ - 1) ≤ Bsum * W ^ (j₀ - 1) := by
      calc c₀ * W * W ^ (j₀ - 1) = c₀ * W ^ j₀ := by rw [hW_pow]; ring
        _ ≤ ∑ j ∈ Finset.range j₀, B j * W ^ j := hmain
        _ ≤ Bsum * W ^ (j₀ - 1) := hsum_le
    have hcW : c₀ * W ≤ Bsum := le_of_mul_le_mul_right hmul_le hWpow_pos
    have hW_div : W ≤ Bsum / c₀ := (le_div_iff₀ hc₀_pos).mpr (by linarith)
    exact le_trans hW_div (le_max_right 1 _)

/-- **Semialgebraic Rescaled-Limit Extraction Along a Newton Edge:**
For any vanishing semialgebraic curve `u` (`u t → 0`) satisfying `evalBiv P l (u l) = 0`,
the rescaled quotient `t ↦ u (t ^ q) / t ^ p` along the lower Newton slope `(p, q)` converges
to a finite limit `a ∈ ℝ` which is a root of the Newton edge polynomial
`newtonEdgePoly P p q (p * j₀)`. -/
theorem exists_newton_rescaled_limit
    (P : Polynomial (Polynomial ℝ)) (u : ℝ → ℝ) {p q j₀ : ℕ} {d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hj₀ : 0 < j₀) (hd : 0 < d)
    (hj₀_supp : (0, j₀) ∈ bivSupport P)
    (hwt_le : ∀ m ∈ bivSupport P, p * j₀ ≤ newtonWeight p q m)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)})
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hvan : ∀ l ∈ Set.Ioo 0 d, evalBiv P l (u l) = 0) :
    ∃ (d₁ a : ℝ), 0 < d₁ ∧ (∀ t ∈ Set.Ioo 0 d₁, t ^ q < d) ∧
      Tendsto (fun t => u (t ^ q) / t ^ p) (𝓝[>] 0) (𝓝 a) ∧
      (newtonEdgePoly P p q (p * j₀)).eval a = 0 := by
  obtain ⟨d₁, M, hd₁_pos, hpow_lt, hBdd⟩ :=
    rescaled_bounded_of_newton_edge P u hp hq hj₀ hd hj₀_supp hwt_le hlim hvan
  have hGraph_w : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d₁ ∧
      z 1 = u (z 0 ^ q) / z 0 ^ p} := by
    simpa [sub_zero] using isSemialg_blowup_graph (p := p) (q := q) (a := 0) hpow_lt hGraph
  obtain ⟨a, _, ha_tend⟩ := semialg_curve_tendsto hd₁_pos hGraph_w hBdd
  refine ⟨d₁, a, hd₁_pos, hpow_lt, ha_tend, ?_⟩
  let Ptilde := strictTransform P p q (p * j₀) a
  let utilde : ℝ → ℝ := fun t => u (t ^ q) / t ^ p - a
  have hutilde_tend : Tendsto utilde (𝓝[>] 0) (𝓝 0) := by
    simpa [utilde, sub_self] using ha_tend.sub_const a
  have hvan_tilde : ∀ t ∈ Set.Ioo 0 d₁, evalBiv Ptilde t (utilde t) = 0 := by
    intro t ht
    have htp_ne : t ^ p ≠ 0 := ne_of_gt (pow_pos ht.1 p)
    have hmul : t ^ p * (a + utilde t) = u (t ^ q) := by
      dsimp only [utilde]
      field_simp [htp_ne]
      ring
    have hev := evalBiv_strictTransform P a t (utilde t) hwt_le
    rw [hmul, hvan (t ^ q) ⟨pow_pos ht.1 q, hpow_lt t ht⟩] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (ne_of_gt (pow_pos ht.1 (p * j₀)))
  have hpair_tend : Tendsto (fun t : ℝ => (t, utilde t)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).prodMk_nhds hutilde_tend
  have hev_tend : Tendsto (fun t : ℝ => evalBiv Ptilde t (utilde t)) (𝓝[>] 0)
      (𝓝 (evalBiv Ptilde 0 0)) :=
    (analyticAt_evalBiv Ptilde (0, 0)).continuousAt.tendsto.comp hpair_tend
  have hzero_tend : Tendsto (fun t : ℝ => evalBiv Ptilde t (utilde t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hd₁_pos] with t ht
      exact (hvan_tilde t ht).symm)
  have h00 : evalBiv Ptilde 0 0 = 0 := tendsto_nhds_unique hev_tend hzero_tend
  rwa [evalBiv_strictTransform_zero P a 0 hwt_le, add_zero] at h00

/-- A lower edge meeting the horizontal axis gives a nonzero leading coefficient. -/
theorem exists_newton_rescaled_limit_ne_zero
    (P : Polynomial (Polynomial ℝ)) (u : ℝ → ℝ) {p q j₀ : ℕ} {d : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hj₀ : 0 < j₀) (hd : 0 < d)
    (hj₀_supp : (0, j₀) ∈ bivSupport P)
    (hwt_le : ∀ m ∈ bivSupport P, p * j₀ ≤ newtonWeight p q m)
    (haxis : ∃ i, (i, 0) ∈ bivSupport P ∧ q * i = p * j₀)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)})
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hvan : ∀ l ∈ Set.Ioo 0 d, evalBiv P l (u l) = 0) :
    ∃ (d₁ a : ℝ), 0 < d₁ ∧ (∀ t ∈ Set.Ioo 0 d₁, t ^ q < d) ∧
      Tendsto (fun t => u (t ^ q) / t ^ p) (𝓝[>] 0) (𝓝 a) ∧
      (newtonEdgePoly P p q (p * j₀)).eval a = 0 ∧ a ≠ 0 := by
  obtain ⟨d₁, a, hd₁, hpow, ht, ha⟩ :=
    exists_newton_rescaled_limit P u hp hq hj₀ hd hj₀_supp hwt_le hGraph hlim hvan
  refine ⟨d₁, a, hd₁, hpow, ht, ha, ?_⟩
  obtain ⟨i, hi, hw⟩ := haxis
  have hw' : newtonWeight p q (i, 0) = p * j₀ := by simpa [newtonWeight] using hw
  intro he
  rw [he, ← Polynomial.coeff_zero_eq_eval_zero, coeff_newtonEdgePoly_of_mem P hq hi hw'] at ha
  exact mem_bivSupport.mp hi ha

/-! ### Part B: Pseudo-Bézout Identity, Blow-Up Descent & Binomial-Edge Termination -/

private lemma poly_pseudo_div_step (F G : Polynomial (Polynomial ℝ))
    (_hF : F ≠ 0) (_hG : G ≠ 0) (hdeg : G.natDegree ≤ F.natDegree) :
    let F₁ := Polynomial.C G.leadingCoeff * F -
      Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - G.natDegree) * G
    F₁ = 0 ∨ F₁.natDegree < F.natDegree := by
  intro F₁
  by_cases h0 : F₁ = 0
  · exact Or.inl h0
  · right
    have hle : F₁.natDegree ≤ F.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      dsimp only [F₁]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hn, mul_zero, zero_sub, neg_eq_zero,
        mul_assoc, Polynomial.coeff_C_mul]
      have hX : (Polynomial.X ^ (F.natDegree - G.natDegree) * G).coeff n = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hsub
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      rw [hX, mul_zero]
    have htop : F₁.coeff F.natDegree = 0 := by
      dsimp only [F₁]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
      simp only [Nat.sub_le, ↓reduceIte]
      have hsub : F.natDegree - (F.natDegree - G.natDegree) = G.natDegree :=
        Nat.sub_sub_self hdeg
      rw [hsub]
      change G.leadingCoeff * F.leadingCoeff - F.leadingCoeff * G.leadingCoeff = 0
      ring
    have hne : F₁.natDegree ≠ F.natDegree := fun heq => by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [Polynomial.leadingCoeff, heq] at hlc
      exact hlc htop
    omega

private lemma poly_pseudo_div (F G : Polynomial (Polynomial ℝ)) (hG : G ≠ 0) :
    ∃ (c : Polynomial ℝ) (Q Rem : Polynomial (Polynomial ℝ)),
      c ≠ 0 ∧ Polynomial.C c * F = Q * G + Rem ∧
      (Rem = 0 ∨ Rem.natDegree < G.natDegree) := by
  suffices h : ∀ (n : ℕ) (F : Polynomial (Polynomial ℝ)), F.natDegree ≤ n →
      ∃ (c : Polynomial ℝ) (Q Rem : Polynomial (Polynomial ℝ)),
        c ≠ 0 ∧ Polynomial.C c * F = Q * G + Rem ∧
        (Rem = 0 ∨ Rem.natDegree < G.natDegree) from
    h F.natDegree F le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hFn
    by_cases hlt : F = 0 ∨ F.natDegree < G.natDegree
    · exact ⟨1, 0, F, one_ne_zero, by simp, hlt⟩
    · push Not at hlt
      obtain ⟨hF, hdeg⟩ := hlt
      let F₁ := Polynomial.C G.leadingCoeff * F -
        Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - G.natDegree) * G
      have hstep := poly_pseudo_div_step F G hF hG hdeg
      rcases hstep with hF₁0 | hF₁deg
      · refine ⟨G.leadingCoeff,
          Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - G.natDegree), 0,
          Polynomial.leadingCoeff_ne_zero.mpr hG, ?_, Or.inl rfl⟩
        rw [add_zero]
        exact sub_eq_zero.mp hF₁0
      · obtain ⟨c₁, Q₁, Rem, hc₁, hEq₁, hRem⟩ :=
          ih F₁.natDegree (lt_of_lt_of_le hF₁deg hFn) F₁ le_rfl
        refine ⟨c₁ * G.leadingCoeff,
          Q₁ + Polynomial.C (c₁ * F.leadingCoeff) * Polynomial.X ^ (F.natDegree - G.natDegree),
          Rem, mul_ne_zero hc₁ (Polynomial.leadingCoeff_ne_zero.mpr hG), ?_, hRem⟩
        have hmul : Polynomial.C c₁ * F₁ =
            Polynomial.C (c₁ * G.leadingCoeff) * F -
              Polynomial.C (c₁ * F.leadingCoeff) *
                Polynomial.X ^ (F.natDegree - G.natDegree) * G := by
          dsimp only [F₁]
          rw [mul_sub, ← mul_assoc, ← map_mul, ← mul_assoc, ← mul_assoc, ← map_mul]
        rw [hmul] at hEq₁
        calc Polynomial.C (c₁ * G.leadingCoeff) * F
            = (Polynomial.C (c₁ * G.leadingCoeff) * F -
                Polynomial.C (c₁ * F.leadingCoeff) *
                  Polynomial.X ^ (F.natDegree - G.natDegree) * G) +
                Polynomial.C (c₁ * F.leadingCoeff) *
                  Polynomial.X ^ (F.natDegree - G.natDegree) * G := by ring
          _ = (Q₁ * G + Rem) + Polynomial.C (c₁ * F.leadingCoeff) *
                Polynomial.X ^ (F.natDegree - G.natDegree) * G := by rw [hEq₁]
          _ = (Q₁ + Polynomial.C (c₁ * F.leadingCoeff) *
                Polynomial.X ^ (F.natDegree - G.natDegree)) * G + Rem := by ring

private lemma poly_pseudo_bezout :
    ∀ (n : ℕ) (F G : Polynomial (Polynomial ℝ)),
      F ≠ 0 → G ≠ 0 → G.natDegree ≤ n →
      ∃ (A B D : Polynomial (Polynomial ℝ)) (cF cG : Polynomial ℝ)
        (QF QG : Polynomial (Polynomial ℝ)),
        D ≠ 0 ∧ cF ≠ 0 ∧ cG ≠ 0 ∧
        D.natDegree ≤ G.natDegree ∧
        A * F + B * G = D ∧
        Polynomial.C cF * F = D * QF ∧
        Polynomial.C cG * G = D * QG := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F G hF hG hGn
    obtain ⟨c, Q, Rem, hc, hdiv, hRem⟩ := poly_pseudo_div F G hG
    rcases hRem with rfl | hRem_lt
    · rw [add_zero] at hdiv
      exact ⟨0, 1, G, c, 1, Q, 1, hG, hc, one_ne_zero, le_rfl, by simp,
        by rw [hdiv, mul_comm], by simp⟩
    · by_cases hRem0 : Rem = 0
      · rw [hRem0, add_zero] at hdiv
        exact ⟨0, 1, G, c, 1, Q, 1, hG, hc, one_ne_zero, le_rfl, by simp,
          by rw [hdiv, mul_comm], by simp⟩
      · obtain ⟨A₁, B₁, D, cG, cR, QG, QR, hD, hcG, hcR, hDdeg, hBez, hdivG, hdivR⟩ :=
          ih Rem.natDegree (lt_of_lt_of_le hRem_lt hGn) G Rem hG hRem0 le_rfl
        refine ⟨B₁ * Polynomial.C c, A₁ - B₁ * Q, D, cG * cR * c, cG,
          Q * Polynomial.C cR * QG + Polynomial.C cG * QR, QG,
          hD, mul_ne_zero (mul_ne_zero hcG hcR) hc, hcG,
          le_trans hDdeg hRem_lt.le, ?_, ?_, hdivG⟩
        · have hRem_eq : Rem = Polynomial.C c * F - Q * G := by
            exact eq_sub_of_add_eq' hdiv.symm
          rw [hRem_eq] at hBez
          calc B₁ * Polynomial.C c * F + (A₁ - B₁ * Q) * G
              = A₁ * G + B₁ * (Polynomial.C c * F - Q * G) := by ring
            _ = D := hBez
        · calc Polynomial.C (cG * cR * c) * F
              = Polynomial.C cG * Polynomial.C cR * (Polynomial.C c * F) := by
                simp only [map_mul]; ring
            _ = Polynomial.C cG * Polynomial.C cR * (Q * G + Rem) := by rw [hdiv]
            _ = Q * Polynomial.C cR * (Polynomial.C cG * G) +
                  Polynomial.C cG * (Polynomial.C cR * Rem) := by ring
            _ = Q * Polynomial.C cR * (D * QG) + Polynomial.C cG * (D * QR) := by
                rw [hdivG, hdivR]
            _ = D * (Q * Polynomial.C cR * QG + Polynomial.C cG * QR) := by ring

private lemma derivY_ne_zero_of_pos_natDegree {P : Polynomial (Polynomial ℝ)}
    (hdeg : 1 ≤ P.natDegree) : derivY P ≠ 0 := by
  intro h0
  have hPne : P ≠ 0 := fun hp => by rw [hp, Polynomial.natDegree_zero] at hdeg; omega
  have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hc := congrArg (fun Q => Q.coeff (P.natDegree - 1)) h0
  rw [derivY, Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
  have hsub : P.natDegree - 1 + 1 = P.natDegree := by omega
  rw [hsub] at hc
  rcases mul_eq_zero.mp hc with h1 | h2
  · exact hlc h1
  · have hev := congrArg (Polynomial.eval (0 : ℝ)) h2
    simp only [Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
      Polynomial.eval_zero] at hev
    have hpos : (0 : ℝ) < ((P.natDegree - 1 : ℕ) : ℝ) + 1 := by positivity
    linarith

private lemma derivY_natDegree_eq {P : Polynomial (Polynomial ℝ)} (hdeg : 1 ≤ P.natDegree) :
    (derivY P).natDegree = P.natDegree - 1 := by
  refine le_antisymm (le_trans (Polynomial.natDegree_derivative_le P) le_rfl) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  have hPne : P ≠ 0 := fun hp => by rw [hp, Polynomial.natDegree_zero] at hdeg; omega
  have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  rw [derivY, Polynomial.coeff_derivative]
  have hsub : P.natDegree - 1 + 1 = P.natDegree := by omega
  rw [hsub]
  intro h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hlc h1
  · have hev := congrArg (Polynomial.eval (0 : ℝ)) h2
    simp only [Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
      Polynomial.eval_zero] at hev
    have hpos : (0 : ℝ) < ((P.natDegree - 1 : ℕ) : ℝ) + 1 := by positivity
    linarith

private lemma strip_lambda_bezout :
    ∀ (N : ℕ) (P A B : Polynomial (Polynomial ℝ)) (R : Polynomial ℝ) (u : ℝ → ℝ) (d : ℝ),
      0 < d → P ≠ 0 → R ≠ 0 →
      (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natDegree) ≤ N →
      (∀ l ∈ Set.Ioo 0 d, evalBiv P l (u l) = 0) →
      A * P + B * derivY P = Polynomial.C R →
      ∃ (P' : Polynomial (Polynomial ℝ)) (R' : Polynomial ℝ),
        P'.map (Polynomial.evalRingHom 0) ≠ 0 ∧ R' ≠ 0 ∧
        (∀ l ∈ Set.Ioo 0 d, evalBiv P' l (u l) = 0) ∧
        A * P' + B * derivY P' = Polynomial.C R' := by
  intro N
  induction N with
  | zero =>
    intro P A B R u d _ hPne hRne hdegSum hvan hBez
    refine ⟨P, R, ?_, hRne, hvan, hBez⟩
    intro h0
    have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hdeg0 : (P.coeff P.natDegree).natDegree = 0 := by
      have hle : (P.coeff P.natDegree).natDegree ≤
          ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natDegree :=
        Finset.single_le_sum (f := fun j => (P.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree))
      exact Nat.eq_zero_of_le_zero (le_trans hle hdegSum)
    have hev0 : (P.coeff P.natDegree).eval 0 = 0 := by
      have := congrArg (fun q => q.coeff P.natDegree) h0
      simpa [Polynomial.coeff_map] using this
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hC, Polynomial.eval_C] at hev0
    rw [hC, hev0, map_zero] at hlc
    exact hlc rfl
  | succ N ih =>
    intro P A B R u d hd hPne hRne hdegSum hvan hBez
    by_cases hy : P.map (Polynomial.evalRingHom 0) ≠ 0
    · exact ⟨P, R, hy, hRne, hvan, hBez⟩
    · push Not at hy
      have hex : ∀ j : ℕ, (P.coeff j).eval 0 = 0 := fun j => by
        have := congrArg (fun q => q.coeff j) hy
        simpa [Polynomial.coeff_map] using this
      let P₁ : Polynomial (Polynomial ℝ) :=
        ∑ j ∈ Finset.range (P.natDegree + 1),
          Polynomial.C ((P.coeff j).divX) * Polynomial.X ^ j
      have hcoeff_P₁ : ∀ j : ℕ, P₁.coeff j = (P.coeff j).divX := by
        intro j
        unfold P₁
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        by_cases hj : j < P.natDegree + 1
        · rw [Finset.sum_eq_single j]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro b _ hbj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbj]
          · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
        · have hz : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hz, Polynomial.divX_zero]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : j ≠ b := by intro h; subst h; exact hj (Finset.mem_range.mp hb)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      have hX_mul : ∀ j : ℕ, Polynomial.X * (P.coeff j).divX = P.coeff j := by
        intro j
        have hdiv := Polynomial.divX_mul_X_add (P.coeff j)
        have hcoeff0 : (P.coeff j).coeff 0 = 0 :=
          (Polynomial.coeff_zero_eq_eval_zero (P.coeff j)).trans (hex j)
        rw [hcoeff0, map_zero, add_zero, mul_comm] at hdiv
        exact hdiv
      have hP_eq : P = Polynomial.C Polynomial.X * P₁ := by
        ext j
        rw [Polynomial.coeff_C_mul, hcoeff_P₁, hX_mul]
      have hP₁_ne : P₁ ≠ 0 := fun h0 => hPne (by rw [hP_eq, h0, mul_zero])
      have hP₁_deg_le : P₁.natDegree ≤ P.natDegree := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rw [hcoeff_P₁, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.divX_zero]
      have hP₁_degSum : (∑ j ∈ Finset.range (P₁.natDegree + 1), (P₁.coeff j).natDegree) ≤ N := by
        have hle1 : (∑ j ∈ Finset.range (P₁.natDegree + 1), (P₁.coeff j).natDegree) ≤
            ∑ j ∈ Finset.range (P.natDegree + 1), (P₁.coeff j).natDegree :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hP₁_deg_le))
        have hlt_each : ∀ j ∈ Finset.range (P.natDegree + 1),
            (P₁.coeff j).natDegree ≤ (P.coeff j).natDegree := fun j _ => by
          rw [hcoeff_P₁]; exact Polynomial.natDegree_divX_le
        have hlc_strict : (P₁.coeff P.natDegree).natDegree < (P.coeff P.natDegree).natDegree := by
          rw [hcoeff_P₁]
          have h1 := hX_mul P.natDegree
          have hdiv_ne : (P.coeff P.natDegree).divX ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at h1
            exact Polynomial.leadingCoeff_ne_zero.mpr hPne h1.symm
          have hnd := Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ℝ)) hdiv_ne
          rw [h1, Polynomial.natDegree_X] at hnd
          omega
        have hstrict := Finset.sum_lt_sum hlt_each
          ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), hlc_strict⟩
        omega
      have hP₁_van : ∀ l ∈ Set.Ioo 0 d, evalBiv P₁ l (u l) = 0 := by
        intro l hl
        have h0 := hvan l hl
        rw [hP_eq, evalBiv_mul, evalBiv_C, Polynomial.eval_X] at h0
        exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hl.1)
      have hdP : derivY P = Polynomial.C Polynomial.X * derivY P₁ := by
        rw [hP_eq, derivY, Polynomial.derivative_C_mul]
        rfl
      have hBez₁ : Polynomial.C Polynomial.X * (A * P₁ + B * derivY P₁) = Polynomial.C R := by
        calc Polynomial.C Polynomial.X * (A * P₁ + B * derivY P₁)
            = A * (Polynomial.C Polynomial.X * P₁) +
                B * (Polynomial.C Polynomial.X * derivY P₁) := by ring
          _ = A * P + B * derivY P := by rw [← hP_eq, ← hdP]
          _ = Polynomial.C R := hBez
      let R₁ : Polynomial ℝ := (A * P₁ + B * derivY P₁).coeff 0
      have hR_eq : R = Polynomial.X * R₁ := by
        have hc0 := congrArg (fun Q => Q.coeff 0) hBez₁
        simpa [R₁, Polynomial.coeff_C_mul, Polynomial.coeff_C] using hc0.symm
      have hR₁_ne : R₁ ≠ 0 := fun h0 => hRne (by rw [hR_eq, h0, mul_zero])
      have hBez_div : A * P₁ + B * derivY P₁ = Polynomial.C R₁ := by
        have hCX_ne : (Polynomial.C Polynomial.X : Polynomial (Polynomial ℝ)) ≠ 0 := by
          intro h0
          have := congrArg (fun Q => Q.coeff 0) h0
          simp at this
        have hmul_eq : Polynomial.C Polynomial.X * (A * P₁ + B * derivY P₁) =
            Polynomial.C Polynomial.X * Polynomial.C R₁ := by
          rw [hBez₁, hR_eq, map_mul]
        exact mul_left_cancel₀ hCX_ne hmul_eq
      exact ih P₁ A B R₁ u d hd hP₁_ne hR₁_ne hP₁_degSum hP₁_van hBez_div

/-- **Minimal-Degree Square-Free Polynomial and Bézout Identity for Semialgebraic Branches:**
Every 1D curve `u` on `(0, d)` with semialgebraic graph satisfies `evalBiv P l (u l) = 0` on
some `(0, l₁)` (`0 < l₁ ≤ d`) for a bivariate polynomial `P ∈ ℝ[λ][Y]` with `P(0, Y) ≠ 0` and
an explicit Bézout identity `A * P + B * derivY P = C R` with nonzero `R ∈ ℝ[λ]`. -/
theorem exists_bezout_vanishing_poly {u : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)}) :
    ∃ (P A B : Polynomial (Polynomial ℝ)) (R : Polynomial ℝ) (l₁ : ℝ),
      0 < l₁ ∧ l₁ ≤ d ∧
      (∀ l ∈ Set.Ioo 0 l₁, evalBiv P l (u l) = 0) ∧
      P.map (Polynomial.evalRingHom 0) ≠ 0 ∧
      R ≠ 0 ∧
      A * P + B * derivY P = Polynomial.C R := by
  classical
  have hex_deg : ∃ k : ℕ, 1 ≤ k ∧ ∃ (P : Polynomial (Polynomial ℝ)) (l₁ : ℝ),
      0 < l₁ ∧ l₁ ≤ d ∧ P.natDegree = k ∧ ∀ l ∈ Set.Ioo 0 l₁, evalBiv P l (u l) = 0 := by
    obtain ⟨P, l₁, hl₁0, hl₁d, hdeg, hvan⟩ := semialg_curve_exists_poly hd hGraph
    exact ⟨P.natDegree, hdeg, P, l₁, hl₁0, hl₁d, rfl, hvan⟩
  let k : ℕ := Nat.find hex_deg
  have hk_spec := Nat.find_spec hex_deg
  have hk_ge1 : 1 ≤ k := hk_spec.1
  obtain ⟨P, l₁, hl₁0, hl₁d, hPdeg, hPvan⟩ := hk_spec.2
  have hPne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hPdeg; omega
  have hdP_ne : derivY P ≠ 0 := derivY_ne_zero_of_pos_natDegree (by omega)
  obtain ⟨A, B, D, cP, _, QP, _, hDne, hcPne, _, hDdeg_le, hBezD, hdivP, _⟩ :=
    poly_pseudo_bezout (derivY P).natDegree P (derivY P) hPne hdP_ne le_rfl
  have hDdeg_lt : D.natDegree < k := by
    have := derivY_natDegree_eq (P := P) (by omega)
    omega
  have hDdeg0 : D.natDegree = 0 := by
    by_contra hne0
    have hD_ge1 : 1 ≤ D.natDegree := Nat.one_le_iff_ne_zero.mpr hne0
    have hQP_ne : QP ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hdivP
      have hCc_ne : (Polynomial.C cP : Polynomial (Polynomial ℝ)) ≠ 0 := by
        intro hc0; exact hcPne (by simpa using congrArg (fun Q => Q.coeff 0) hc0)
      exact mul_ne_zero hCc_ne hPne hdivP
    have hdeg_mul : (Polynomial.C cP * P).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_C_mul hcPne]
    have hdeg_DQP : D.natDegree + QP.natDegree = k := by
      dsimp only [k]
      rw [← hPdeg, ← hdeg_mul, hdivP, Polynomial.natDegree_mul hDne hQP_ne]
    have hQP_ge1 : 1 ≤ QP.natDegree := by omega
    have hQP_lt : QP.natDegree < k := by omega
    have hD_sa : IsSemialg {w : Fin 1 → ℝ | 0 < w 0 ∧ w 0 < d ∧
        evalBiv D (w 0) (u (w 0)) = 0} := by
      have hSet := IsSemialg.inter hGraph (isSemialg_polyZero (bivToMv D))
      have hProj := isSemialg_proj_snd hSet
      convert hProj using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pairVec_zero, pairVec_one, eval_bivToMv]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨u (w 0), ⟨h1, h2, rfl⟩, h3⟩
      · rintro ⟨y, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
    obtain ⟨δ₁, hδ₁0, hδ₁_const⟩ := isSemialg_one_eventually_const hD_sa
    obtain ⟨δ₂, hδ₂0, hδ₂_noroot⟩ := exists_pos_no_roots_finset ({cP} : Finset (Polynomial ℝ))
    let l₂ : ℝ := min l₁ (min δ₁ δ₂)
    have hl₂0 : 0 < l₂ := lt_min hl₁0 (lt_min hδ₁0 hδ₂0)
    have hl₂d : l₂ ≤ d := le_trans (min_le_left _ _) hl₁d
    rcases hδ₁_const with htrue | hfalse
    · exact Nat.find_min hex_deg hDdeg_lt
        ⟨hD_ge1, D, l₂, hl₂0, hl₂d, rfl, fun l hl =>
          (htrue l hl.1 (le_trans hl.2.le (le_trans (min_le_right _ _) (min_le_left _ _)))).2.2⟩
    · refine Nat.find_min hex_deg hQP_lt ⟨hQP_ge1, QP, l₂, hl₂0, hl₂d, rfl, fun l hl => ?_⟩
      have hD_l : evalBiv D l (u l) ≠ 0 := fun h0 =>
        hfalse l hl.1 (le_trans hl.2.le (le_trans (min_le_right _ _) (min_le_left _ _)))
          ⟨hl.1, lt_of_lt_of_le hl.2 hl₂d, h0⟩
      have hprod : evalBiv D l (u l) * evalBiv QP l (u l) = 0 := by
        rw [← evalBiv_mul, ← hdivP, evalBiv_mul,
          hPvan l ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_left _ _)⟩, mul_zero]
      exact (mul_eq_zero.mp hprod).resolve_left hD_l
  let R : Polynomial ℝ := D.coeff 0
  have hD_eq_C : D = Polynomial.C R := Polynomial.eq_C_of_natDegree_eq_zero hDdeg0
  have hR_ne : R ≠ 0 := fun h0 => hDne (by rw [hD_eq_C, h0, map_zero])
  rw [hD_eq_C] at hBezD
  obtain ⟨P', R', hy', hR'ne, hvan', hBez'⟩ :=
    strip_lambda_bezout (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natDegree)
      P A B R u l₁ hl₁0 hPne hR_ne le_rfl hPvan hBezD
  exact ⟨P', A, B, R', l₁, hl₁0, hl₁d, hvan', hy', hR'ne, hBez'⟩

/-- Algebraic blow-up ring homomorphism `Φ(x, y) = (t^q, t^p (a + u))` on `ℝ[λ][Y]`. -/
def blowupHom (p q : ℕ) (a : ℝ) :
    Polynomial (Polynomial ℝ) →+* Polynomial (Polynomial ℝ) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ q)))
    (Polynomial.C (Polynomial.X ^ p) * (Polynomial.C (Polynomial.C a) + Polynomial.X))

private lemma blowupHom_C (p q : ℕ) (a : ℝ) (r : Polynomial ℝ) :
    blowupHom p q a (Polynomial.C r) = Polynomial.C (r.comp (Polynomial.X ^ q)) := by
  simp [blowupHom, Polynomial.comp]

private lemma blowupHom_X (p q : ℕ) (a : ℝ) :
    blowupHom p q a Polynomial.X =
      Polynomial.C (Polynomial.X ^ p) * (Polynomial.C (Polynomial.C a) + Polynomial.X) := by
  simp [blowupHom]

private lemma poly_eq_sum_bivSupport (P : Polynomial (Polynomial ℝ)) :
    P = ∑ m ∈ bivSupport P,
      Polynomial.C (Polynomial.monomial m.1 ((P.coeff m.2).coeff m.1)) * Polynomial.X ^ m.2 := by
  ext j i
  symm
  have h1 : (∑ m ∈ bivSupport P,
      Polynomial.C (Polynomial.monomial m.1 ((P.coeff m.2).coeff m.1)) *
        Polynomial.X ^ m.2).coeff j =
      ∑ m ∈ bivSupport P,
        (Polynomial.C (Polynomial.monomial m.1 ((P.coeff m.2).coeff m.1)) *
          Polynomial.X ^ m.2).coeff j := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    rfl
  rw [h1, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hne : (P.coeff j).coeff i ≠ 0
  · have hmem : (i, j) ∈ bivSupport P := mem_bivSupport.mpr hne
    rw [Finset.sum_eq_single (i, j)]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro m _ hmne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hj : j = m.2
      · subst hj
        have hi : i ≠ m.1 := fun h => hmne (Prod.ext h.symm rfl)
        simp [Polynomial.coeff_monomial, Ne.symm hi]
      · simp [hj]
    · intro hnot; exact absurd hmem hnot
  · push Not at hne
    rw [hne]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j = m.2
    · subst hj
      by_cases hi : m.1 = i
      · subst hi
        exact absurd hne (mem_bivSupport.mp hm)
      · simp [Polynomial.coeff_monomial, hi]
    · simp [hj]

/-- Exact algebraic blow-up factorization `blowupHom p q a P = C(X^N) * strictTransform P p q N a`
in `ℝ[λ][Y]`. -/
theorem blowupHom_eq_C_pow_mul_strictTransform (P : Polynomial (Polynomial ℝ))
    {p q N : ℕ} (a : ℝ) (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m) :
    blowupHom p q a P = Polynomial.C (Polynomial.X ^ N) * strictTransform P p q N a := by
  conv_lhs => rw [poly_eq_sum_bivSupport P]
  unfold strictTransform
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_pow, blowupHom_C, blowupHom_X, mul_pow, ← map_pow, ← pow_mul]
  have hmon_comp : (Polynomial.monomial m.1 ((P.coeff m.2).coeff m.1)).comp (Polynomial.X ^ q) =
      Polynomial.monomial (q * m.1) ((P.coeff m.2).coeff m.1) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm q m.1,
      Polynomial.C_mul_X_pow_eq_monomial]
  rw [hmon_comp]
  have hadd : N + (newtonWeight p q m - N) = q * m.1 + p * m.2 := by
    have := hN m hm
    unfold newtonWeight at this ⊢
    omega
  have hinner : Polynomial.monomial (q * m.1) ((P.coeff m.2).coeff m.1) *
      Polynomial.X ^ (p * m.2) =
      Polynomial.X ^ N *
        Polynomial.monomial (newtonWeight p q m - N) ((P.coeff m.2).coeff m.1) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    calc Polynomial.C ((P.coeff m.2).coeff m.1) * Polynomial.X ^ (q * m.1) *
            Polynomial.X ^ (p * m.2)
        = Polynomial.C ((P.coeff m.2).coeff m.1) * Polynomial.X ^ (q * m.1 + p * m.2) := by
          rw [mul_assoc, ← pow_add]
      _ = Polynomial.C ((P.coeff m.2).coeff m.1) *
            (Polynomial.X ^ N * Polynomial.X ^ (newtonWeight p q m - N)) := by
          rw [← pow_add, hadd]
      _ = Polynomial.X ^ N * (Polynomial.C ((P.coeff m.2).coeff m.1) *
            Polynomial.X ^ (newtonWeight p q m - N)) := by ring
  calc Polynomial.C (Polynomial.monomial (q * m.1) ((P.coeff m.2).coeff m.1)) *
          (Polynomial.C (Polynomial.X ^ (p * m.2)) *
            (Polynomial.C (Polynomial.C a) + Polynomial.X) ^ m.2)
      = Polynomial.C (Polynomial.monomial (q * m.1) ((P.coeff m.2).coeff m.1) *
            Polynomial.X ^ (p * m.2)) *
          (Polynomial.C (Polynomial.C a) + Polynomial.X) ^ m.2 := by
        rw [map_mul, mul_assoc]
    _ = Polynomial.C (Polynomial.X ^ N) *
          (Polynomial.C (Polynomial.monomial (newtonWeight p q m - N) ((P.coeff m.2).coeff m.1)) *
            (Polynomial.C (Polynomial.C a) + Polynomial.X) ^ m.2) := by
        rw [hinner, map_mul, mul_assoc]

private lemma derivative_blowupHom (p q : ℕ) (a : ℝ) (Q : Polynomial (Polynomial ℝ)) :
    Polynomial.derivative (blowupHom p q a Q) =
      blowupHom p q a (Polynomial.derivative Q) * Polynomial.C (Polynomial.X ^ p) := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂, add_mul]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, blowupHom_C, blowupHom_X]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
    rw [Polynomial.derivative_pow, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    have hd_arg :
        Polynomial.derivative (Polynomial.C (Polynomial.X ^ p) *
          (Polynomial.C (Polynomial.C a) + Polynomial.X)) =
        Polynomial.C (Polynomial.X ^ p) := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_add, mul_one]
    rw [hd_arg]
    simp only [map_mul, map_natCast, map_pow, blowupHom_C, blowupHom_X]
    ring

private lemma poly_comp_X_pow_ne_zero {R : Polynomial ℝ} {q : ℕ}
    (hR : R ≠ 0) (hq : 0 < q) : R.comp (Polynomial.X ^ q) ≠ 0 := by
  intro h0
  have hlc : R.coeff R.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  have hc := congrArg (fun p => p.coeff (q * R.natDegree)) h0
  rw [Polynomial.coeff_zero] at hc
  have hsum : R.comp (Polynomial.X ^ q) =
      ∑ j ∈ Finset.range (R.natDegree + 1),
        Polynomial.C (R.coeff j) * Polynomial.X ^ (q * j) := by
    conv_lhs => rw [Polynomial.as_sum_range R]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm q j]
  rw [hsum, ← Polynomial.lcoeff_apply, map_sum] at hc
  simp only [Polynomial.lcoeff_apply] at hc
  rw [Finset.sum_eq_single R.natDegree] at hc
  · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hc
    exact hlc hc
  · intro j hj hne
    have hjlt : j < R.natDegree := by
      have := Finset.mem_range.mp hj; omega
    have hmul_ne : q * R.natDegree ≠ q * j := by
      intro heq; exact (ne_of_lt hjlt) (Nat.eq_of_mul_eq_mul_left hq heq.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hmul_ne]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

/-- **Bézout Strict-Transform Descent Theorem:**
Applying a Newton–Puiseux blow-up `(p, q, N, a)` (`p ≤ N`) to a Bézout identity
`A * P + B * derivY P = C R` (`R ≠ 0`) produces a Bézout identity for `strictTransform P p q N a`
with nonzero resultant polynomial `R'` satisfying `R.comp (X^q) = X^(N - p) * R'`. -/
theorem bezout_strictTransform (P A B : Polynomial (Polynomial ℝ)) (R : Polynomial ℝ)
    {p q N : ℕ} (a : ℝ) (hq : 0 < q) (hpN : p ≤ N) (hR : R ≠ 0)
    (hN : ∀ m ∈ bivSupport P, N ≤ newtonWeight p q m)
    (hBez : A * P + B * derivY P = Polynomial.C R) :
    ∃ (A' B' : Polynomial (Polynomial ℝ)) (R' : Polynomial ℝ),
      R' ≠ 0 ∧
      A' * strictTransform P p q N a + B' * derivY (strictTransform P p q N a) =
        Polynomial.C R' ∧
      R.comp (Polynomial.X ^ q) = Polynomial.X ^ (N - p) * R' := by
  let Ptilde := strictTransform P p q N a
  have hPhiP : blowupHom p q a P = Polynomial.C (Polynomial.X ^ N) * Ptilde :=
    blowupHom_eq_C_pow_mul_strictTransform P a hN
  have hCpow_ne : ∀ k : ℕ, (Polynomial.C (Polynomial.X ^ k) : Polynomial (Polynomial ℝ)) ≠ 0 := by
    intro k h0
    have hc := congrArg (fun Q => Q.coeff 0) h0
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
    exact pow_ne_zero k (Polynomial.X_ne_zero (R := ℝ)) hc
  have hPhidP : blowupHom p q a (derivY P) =
      Polynomial.C (Polynomial.X ^ (N - p)) * derivY Ptilde := by
    have h1 := derivative_blowupHom p q a P
    rw [hPhiP, Polynomial.derivative_C_mul] at h1
    have hsplit : Polynomial.C (Polynomial.X ^ N : Polynomial ℝ) =
        Polynomial.C (Polynomial.X ^ (N - p)) * Polynomial.C (Polynomial.X ^ p) := by
      rw [← map_mul, ← pow_add, Nat.sub_add_cancel hpN]
    rw [hsplit] at h1
    have h2 : blowupHom p q a (derivY P) * Polynomial.C (Polynomial.X ^ p) =
        (Polynomial.C (Polynomial.X ^ (N - p)) * derivY Ptilde) *
          Polynomial.C (Polynomial.X ^ p) := by
      calc blowupHom p q a (derivY P) * Polynomial.C (Polynomial.X ^ p)
          = Polynomial.C (Polynomial.X ^ (N - p)) * Polynomial.C (Polynomial.X ^ p) *
              derivY Ptilde := h1.symm
        _ = (Polynomial.C (Polynomial.X ^ (N - p)) * derivY Ptilde) *
              Polynomial.C (Polynomial.X ^ p) := by ring
    exact mul_right_cancel₀ (hCpow_ne p) h2
  let A' := blowupHom p q a A * Polynomial.C (Polynomial.X ^ p)
  let B' := blowupHom p q a B
  let Z := A' * Ptilde + B' * derivY Ptilde
  have hZ_mul : Polynomial.C (Polynomial.X ^ (N - p)) * Z =
      Polynomial.C (R.comp (Polynomial.X ^ q)) := by
    have hmap := congrArg (blowupHom p q a) hBez
    rw [map_add, map_mul, map_mul, blowupHom_C, hPhiP, hPhidP] at hmap
    have hsplit : Polynomial.C (Polynomial.X ^ N : Polynomial ℝ) =
        Polynomial.C (Polynomial.X ^ (N - p)) * Polynomial.C (Polynomial.X ^ p) := by
      rw [← map_mul, ← pow_add, Nat.sub_add_cancel hpN]
    rw [hsplit] at hmap
    calc Polynomial.C (Polynomial.X ^ (N - p)) * Z
        = blowupHom p q a A *
            (Polynomial.C (Polynomial.X ^ (N - p)) * Polynomial.C (Polynomial.X ^ p) * Ptilde) +
          blowupHom p q a B *
            (Polynomial.C (Polynomial.X ^ (N - p)) * derivY Ptilde) := by
          dsimp only [Z, A', B']; ring
      _ = Polynomial.C (R.comp (Polynomial.X ^ q)) := hmap
  let R' : Polynomial ℝ := Z.coeff 0
  have hR_fac : R.comp (Polynomial.X ^ q) = Polynomial.X ^ (N - p) * R' := by
    have hc0 := congrArg (fun Q => Q.coeff 0) hZ_mul
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_zero] at hc0
    exact hc0.symm
  have hR'_ne : R' ≠ 0 := fun h0 =>
    poly_comp_X_pow_ne_zero hR hq (by rw [hR_fac, h0, mul_zero])
  have hZ_eq : Z = Polynomial.C R' := by
    have hmul : Polynomial.C (Polynomial.X ^ (N - p)) * Z =
        Polynomial.C (Polynomial.X ^ (N - p)) * Polynomial.C R' := by
      rw [hZ_mul, hR_fac, map_mul]
    exact mul_left_cancel₀ (hCpow_ne (N - p)) hmul
  exact ⟨A', B', R', hR'_ne, hZ_eq, hR_fac⟩

private lemma coeff_X_sub_C_pow_pred (a : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      ((Polynomial.X - Polynomial.C a) ^ n).coeff (n - 1) = -(n : ℝ) * a ∧
      ((Polynomial.X - Polynomial.C a) ^ n).coeff n = 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ m =>
      obtain ⟨hpred, htop⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hdeg_le : ((Polynomial.X - Polynomial.C a) ^ (m + 1)).natDegree ≤ m + 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hmul : (Polynomial.X - Polynomial.C a) ^ (m + 2) =
          (Polynomial.X - Polynomial.C a) ^ (m + 1) * (Polynomial.X - Polynomial.C a) :=
        pow_succ _ _
      constructor
      · rw [hmul, mul_sub, Polynomial.coeff_sub, show m + 1 + 1 - 1 = m + 1 from rfl,
          Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        change ((Polynomial.X - Polynomial.C a) ^ (m + 1)).coeff m -
            ((Polynomial.X - Polynomial.C a) ^ (m + 1)).coeff (m + 1) * a = -((m + 2 : ℕ) : ℝ) * a
        simp only [Nat.add_sub_cancel] at hpred
        rw [hpred, htop]
        push_cast
        ring
      · rw [hmul, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le (Nat.lt_succ_self _)),
          zero_mul, sub_zero]
        exact htop

/-- **Repeated-Root Binomial Edge Forces Unramified Slope (`q = 1`):**
Whenever `a` achieves full multiplicity `j₀ ≥ 2` as a root of the Newton edge polynomial
`E = newtonEdgePoly P p q (p * j₀)` (`E` has `natDegree = j₀` and at least two nonzero terms),
`E` is a nonzero binomial `c * (Y - a)^j₀` with `a ≠ 0`, so `coeff_{j₀ - 1}(E) ≠ 0`, forcing
`q ∣ p` and hence `q = 1` by coprimality `Nat.Coprime p q`. -/
theorem newton_edge_full_multiplicity_forces_q_eq_one
    (P : Polynomial (Polynomial ℝ)) {p q j₀ : ℕ} {a : ℝ}
    (_hp : 0 < p) (_hq : 0 < q) (hj₀ : 2 ≤ j₀) (hcop : Nat.Coprime p q)
    (hE_ne : newtonEdgePoly P p q (p * j₀) ≠ 0)
    (hE_deg : (newtonEdgePoly P p q (p * j₀)).natDegree = j₀)
    (hE_card : 2 ≤ (newtonEdgePoly P p q (p * j₀)).support.card)
    (hmult : (newtonEdgePoly P p q (p * j₀)).rootMultiplicity a = j₀) :
    q = 1 := by
  let E := newtonEdgePoly P p q (p * j₀)
  have hE_ne' : E ≠ 0 := hE_ne
  have hE_deg' : E.natDegree = j₀ := hE_deg
  have hE_card' : 2 ≤ E.support.card := hE_card
  have hdiv : (Polynomial.X - Polynomial.C a) ^ j₀ ∣ E := by
    rw [← hmult]
    exact Polynomial.pow_rootMultiplicity_dvd E a
  obtain ⟨Q, hQ⟩ := hdiv
  have hQne : Q ≠ 0 := fun h0 => hE_ne' (by rw [hQ, h0, mul_zero])
  have hpow_ne : (Polynomial.X - Polynomial.C a) ^ j₀ ≠ 0 :=
    pow_ne_zero j₀ (Polynomial.X_sub_C_ne_zero a)
  have hQdeg : Q.natDegree = 0 := by
    have hnd := Polynomial.natDegree_mul hpow_ne hQne
    rw [← hQ, hE_deg', Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hnd
    omega
  let c : ℝ := Q.coeff 0
  have hQ_eq : Q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
  have hc_ne : c ≠ 0 := fun h0 => hQne (by rw [hQ_eq, h0, map_zero])
  have hE_eq : E = Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ j₀ := by
    rw [hQ, hQ_eq, mul_comm]
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero, sub_zero, Polynomial.C_mul_X_pow_eq_monomial] at hE_eq
    have hsub : E.support ⊆ {j₀} := by
      rw [hE_eq]
      exact Polynomial.support_monomial_subset j₀ c
    have hcard_le : E.support.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
    omega
  have hE_pred : E.coeff (j₀ - 1) ≠ 0 := by
    rw [hE_eq, Polynomial.coeff_C_mul, (coeff_X_sub_C_pow_pred a j₀ (by omega)).1]
    have hj₀_real : (j₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hc_ne (mul_ne_zero (neg_ne_zero.mpr hj₀_real) ha_ne)
  have hfilt_ne : ((bivSupport P).filter
      (fun m => newtonWeight p q m = p * j₀ ∧ m.2 = j₀ - 1)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : E.coeff (j₀ - 1) = 0 := by
      dsimp only [E]
      rw [coeff_newtonEdgePoly, hemp, Finset.sum_empty]
    exact hE_pred h0
  obtain ⟨m, hm⟩ := hfilt_ne
  rcases Finset.mem_filter.mp hm with ⟨_, hwt, hmj⟩
  unfold newtonWeight at hwt
  rw [hmj] at hwt
  have hqmul : q * m.1 = p := by
    have hsub : p * j₀ = p * (j₀ - 1) + p := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j₀)]
      rw [Nat.mul_add, mul_one]
    omega
  have hqdvd : q ∣ p := ⟨m.1, hqmul.symm⟩
  have hq1 : q ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hqdvd dvd_rfl
  exact Nat.eq_one_of_dvd_one hq1

/-! ### Part C: Root-Multiplicity Helpers & Full Unconditional Puiseux Ramification -/

private lemma X_pow_dvd_of_coeff_zero {p : Polynomial ℝ} {k : ℕ}
    (h : ∀ j < k, p.coeff j = 0) : Polynomial.X ^ k ∣ p := by
  refine ⟨∑ j ∈ p.support, Polynomial.monomial (j - k) (p.coeff j), ?_⟩
  conv_lhs => rw [p.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : k ≤ j := by
    by_contra hlt
    exact (Polynomial.mem_support_iff.mp hj) (h j (by omega))
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  calc Polynomial.C (p.coeff j) * Polynomial.X ^ j
      = Polynomial.C (p.coeff j) * (Polynomial.X ^ k * Polynomial.X ^ (j - k)) := by
        rw [← pow_add, Nat.add_sub_of_le hjk]
    _ = Polynomial.X ^ k * (Polynomial.C (p.coeff j) * Polynomial.X ^ (j - k)) := by ring

private lemma coeff_zero_of_lt_rootMultiplicity {p : Polynomial ℝ} {j : ℕ}
    (hj : j < p.rootMultiplicity 0) : p.coeff j = 0 := by
  obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd p 0
  rw [map_zero, sub_zero] at hQ
  rw [hQ, Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hj]

private lemma coeff_rootMultiplicity_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    p.coeff (p.rootMultiplicity 0) ≠ 0 := by
  intro h0
  have hall : ∀ j < p.rootMultiplicity 0 + 1, p.coeff j = 0 := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact coeff_zero_of_lt_rootMultiplicity hlt
    · exact h0
  have hdvd : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (p.rootMultiplicity 0 + 1) ∣ p := by
    simpa only [map_zero, sub_zero] using X_pow_dvd_of_coeff_zero hall
  have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd
  omega

private lemma rootMultiplicity_zero_eq_of_min_coeff {p : Polynomial ℝ} {j₀ : ℕ}
    (hne : p.coeff j₀ ≠ 0) (hmin : ∀ j < j₀, p.coeff j = 0) :
    p.rootMultiplicity 0 = j₀ := by
  have hp : p ≠ 0 := fun h0 => hne (by simp [h0])
  have hge : j₀ ≤ p.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hp]
    simpa only [map_zero, sub_zero] using X_pow_dvd_of_coeff_zero hmin
  have hle : p.rootMultiplicity 0 ≤ j₀ := by
    by_contra hgt
    exact hne (coeff_zero_of_lt_rootMultiplicity (by omega))
  omega

private lemma rootMultiplicity_zero_X_pow_mul {R' : Polynomial ℝ} (hR' : R' ≠ 0) (k : ℕ) :
    (Polynomial.X ^ k * R').rootMultiplicity 0 = k + R'.rootMultiplicity 0 := by
  refine rootMultiplicity_zero_eq_of_min_coeff ?_ ?_
  · rw [Polynomial.coeff_X_pow_mul']
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    exact coeff_rootMultiplicity_ne_zero hR'
  · intro j hj
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hkj
    · exact coeff_zero_of_lt_rootMultiplicity (by omega)
    · rfl

private lemma eval_derivative_zero_ne_of_rootMultiplicity_one {p : Polynomial ℝ}
    (hp : p ≠ 0) (hmult : p.rootMultiplicity 0 = 1) :
    (Polynomial.derivative p).eval 0 ≠ 0 := by
  have hc1 : p.coeff 1 ≠ 0 := by
    rw [← hmult]
    exact coeff_rootMultiplicity_ne_zero hp
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simpa using hc1

private lemma bezout_divY {P A B : Polynomial (Polynomial ℝ)} {R : Polynomial ℝ}
    (h0 : P.coeff 0 = 0)
    (hBez : A * P + B * derivY P = Polynomial.C R) :
    (A * Polynomial.X + B) * P.divX + (B * Polynomial.X) * derivY P.divX = Polynomial.C R := by
  have hP : P = Polynomial.X * P.divX := by
    have hdiv := Polynomial.divX_mul_X_add P
    rw [h0, map_zero, add_zero, mul_comm] at hdiv
    exact hdiv.symm
  have hdP : derivY P = P.divX + Polynomial.X * derivY P.divX := by
    conv_lhs => rw [hP]
    unfold derivY
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  calc (A * Polynomial.X + B) * P.divX + (B * Polynomial.X) * derivY P.divX
      = A * (Polynomial.X * P.divX) + B * (P.divX + Polynomial.X * derivY P.divX) := by ring
    _ = A * P + B * derivY P := by rw [← hP, ← hdP]
    _ = Polynomial.C R := hBez

/-- **Well-Founded Newton–Puiseux Resolution Induction (`(j₀, ord₀(R))` Lexicographic Descent):**
For any vanishing semialgebraic branch `u` (`u l → 0`) annihilated by a bivariate polynomial
`P` with `P(0, Y) ≠ 0` and Bézout identity `A * P + B * derivY P = C R` (`R ≠ 0`), nested
strong induction on `(rootMultiplicity 0 (P(0, Y)), rootMultiplicity 0 R)` resolves all
singularities (including repeated-root binomial edges) in finitely many blow-ups to a convergent
real-analytic Puiseux branch at `0`. -/
theorem exists_analyticRamifiedBranch_of_bezout :
    ∀ (j₀ m : ℕ) (P : Polynomial (Polynomial ℝ)) (u : ℝ → ℝ) (d : ℝ),
      0 < d →
      IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)} →
      Tendsto u (𝓝[>] 0) (𝓝 0) →
      (∀ l ∈ Set.Ioo 0 d, evalBiv P l (u l) = 0) →
      P.map (Polynomial.evalRingHom 0) ≠ 0 →
      (P.map (Polynomial.evalRingHom 0)).rootMultiplicity 0 = j₀ →
      (∃ (A B : Polynomial (Polynomial ℝ)) (R : Polynomial ℝ),
        R ≠ 0 ∧ R.rootMultiplicity 0 = m ∧ A * P + B * derivY P = Polynomial.C R) →
      ∃ (Q : ℕ) (r : ℝ) (f : ℝ → ℝ), 0 < Q ∧ 0 < r ∧ AnalyticAt ℝ f 0 ∧
        ∀ s ∈ Set.Ioo 0 r, s ^ Q < d ∧ u (s ^ Q) = f s := by
  intro j₀
  induction j₀ using Nat.strongRecOn with
  | ind j₀ ih_j =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih_m =>
      intro P u d hd hGraph hlim hvan hy hj₀ hBez
      -- First prove `evalBiv P 0 0 = 0` by continuity of `evalBiv P`.
      have h00 : evalBiv P 0 0 = 0 := by
        have hpair : Tendsto (fun t : ℝ => (t, u t)) (𝓝[>] 0) (𝓝 (0, 0)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).prodMk_nhds hlim
        have htend : Tendsto (fun t => evalBiv P t (u t)) (𝓝[>] 0) (𝓝 (evalBiv P 0 0)) :=
          (analyticAt_evalBiv P (0, 0)).continuousAt.tendsto.comp hpair
        have hzero : Tendsto (fun t => evalBiv P t (u t)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsGT hd] with t ht
            exact (hvan t ht).symm)
        exact tendsto_nhds_unique htend hzero
      have hj₀_pos : 1 ≤ j₀ := by
        rw [← hj₀]
        exact (Polynomial.rootMultiplicity_pos hy).mpr h00
      rcases eq_or_lt_of_le hj₀_pos with hj1 | hj_ge2
      · -- Case A: `j₀ = 1` (simple root at `(0, 0)`), resolved by Real-Analytic IFT.
        have hderiv : evalBiv (derivY P) 0 0 ≠ 0 := by
          unfold evalBiv derivY
          rw [← Polynomial.derivative_map]
          exact eval_derivative_zero_ne_of_rootMultiplicity_one hy (by omega)
        obtain ⟨r, f, hr, hfan, _, hmatch⟩ :=
          analyticBranch_of_simple_root P u hd hlim h00 hderiv hvan
        exact ⟨1, r, f, one_pos, hr, hfan, fun s hs => by simpa [pow_one] using hmatch s hs⟩
      · -- Case `j₀ ≥ 2`: check whether `u` is eventually `0` near `0⁺`.
        have hZero_sa : IsSemialg {w : Fin 1 → ℝ | 0 < w 0 ∧ w 0 < d ∧ u (w 0) = 0} := by
          have hSet := IsSemialg.inter hGraph (isSemialg_polyZero (MvPolynomial.X 1))
          have hProj := isSemialg_proj_snd hSet
          convert hProj using 1
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pairVec_zero, pairVec_one,
            MvPolynomial.eval_X]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨u (w 0), ⟨h1, h2, rfl⟩, h3⟩
          · rintro ⟨y, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
        obtain ⟨δ, hδ_pos, hδ_const⟩ := isSemialg_one_eventually_const hZero_sa
        rcases hδ_const with hzero_ev | hnz_ev
        · -- Case B: `u` is identically `0` on `(0, min d δ)`.
          let r : ℝ := min d δ
          refine ⟨1, r, fun _ => 0, one_pos, lt_min hd hδ_pos, analyticAt_const, fun s hs => ?_⟩
          have hsd : s < d := lt_of_lt_of_le hs.2 (min_le_left _ _)
          have hsδ : s ≤ δ := (lt_of_lt_of_le hs.2 (min_le_right _ _)).le
          exact ⟨by simpa using hsd, by simpa using (hzero_ev s hs.1 hsδ).2.2⟩
        · -- `u` is nonzero on `(0, min d δ)`.
          by_cases hx0 : P.coeff 0 = 0
          · -- Case C: `Y ∣ P`; divide out `Y` (`P = X * P.divX`) to strictly drop `j₀`.
            obtain ⟨A, B, R, hRne, hRm, hBezEq⟩ := hBez
            let d' : ℝ := min d δ
            have hd'_pos : 0 < d' := lt_min hd hδ_pos
            have hd'_le : d' ≤ d := min_le_left _ _
            have hP_eq : P = Polynomial.X * P.divX := by
              have hdiv := Polynomial.divX_mul_X_add P
              rw [hx0, map_zero, add_zero, mul_comm] at hdiv
              exact hdiv.symm
            have hvan' : ∀ l ∈ Set.Ioo 0 d', evalBiv P.divX l (u l) = 0 := by
              intro l hl
              have hul_ne : u l ≠ 0 := fun h0 =>
                hnz_ev l hl.1 (le_trans hl.2.le (min_le_right _ _))
                  ⟨hl.1, lt_of_lt_of_le hl.2 hd'_le, h0⟩
              have h0 := hvan l ⟨hl.1, lt_of_lt_of_le hl.2 hd'_le⟩
              rw [hP_eq, evalBiv_mul, evalBiv_X] at h0
              exact (mul_eq_zero.mp h0).resolve_left hul_ne
            have hmap_eq : P.map (Polynomial.evalRingHom 0) =
                Polynomial.X * (P.divX).map (Polynomial.evalRingHom 0) := by
              conv_lhs => rw [hP_eq]
              rw [Polynomial.map_mul, Polynomial.map_X]
            have hy' : (P.divX).map (Polynomial.evalRingHom 0) ≠ 0 := fun h0 =>
              hy (by rw [hmap_eq, h0, mul_zero])
            have hj' : ((P.divX).map (Polynomial.evalRingHom 0)).rootMultiplicity 0 = j₀ - 1 := by
              have hmul := rootMultiplicity_zero_X_pow_mul hy' 1
              rw [pow_one, ← hmap_eq, hj₀] at hmul
              omega
            obtain ⟨Q, r, f, hQ, hr, hfan, hmatch⟩ :=
              ih_j (j₀ - 1) (by omega) m P.divX u d' hd'_pos
                (isSemialg_restrict_graph hd'_le hGraph) hlim hvan' hy' hj'
                ⟨A * Polynomial.X + B, B * Polynomial.X, R, hRne, hRm, bezout_divY hx0 hBezEq⟩
            exact ⟨Q, r, f, hQ, hr, hfan, fun s hs =>
              ⟨lt_of_lt_of_le (hmatch s hs).1 hd'_le, (hmatch s hs).2⟩⟩
          · -- Case D: `P.coeff 0 ≠ 0`; execute Newton–Puiseux blow-up along minimal lower edge.
            obtain ⟨A, B, R, hRne, hRm, hBezEq⟩ := hBez
            obtain ⟨p, q, j₀', hp, hq, hj₀'_pos, hcop, hj₀'_supp, hj₀'_min, hwt_le, _,
              hE_ne, hE_deg, hE_card⟩ := exists_newton_lower_edge_slope P h00 hx0 hy
            have hj₀_eq : j₀' = j₀ := by
              have hrm : (P.map (Polynomial.evalRingHom 0)).rootMultiplicity 0 = j₀' := by
                refine rootMultiplicity_zero_eq_of_min_coeff ?_ ?_
                · rw [coeff_map_evalZero]; exact mem_bivSupport.mp hj₀'_supp
                · intro j hj; rw [coeff_map_evalZero]; exact hj₀'_min j hj
              omega
            subst j₀'
            obtain ⟨d₁, a, hd₁_pos, hpow_lt, ha_tend, _⟩ :=
              exists_newton_rescaled_limit P u hp hq hj₀'_pos hd hj₀'_supp hwt_le hGraph hlim hvan
            let Ptilde := strictTransform P p q (p * j₀) a
            let utilde : ℝ → ℝ := fun t => u (t ^ q) / t ^ p - a
            have hGraph_tilde : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d₁ ∧
                z 1 = utilde (z 0)} :=
              isSemialg_blowup_graph hpow_lt hGraph
            have hlim_tilde : Tendsto utilde (𝓝[>] 0) (𝓝 0) := by
              simpa [utilde, sub_self] using ha_tend.sub_const a
            have hvan_tilde : ∀ t ∈ Set.Ioo 0 d₁, evalBiv Ptilde t (utilde t) = 0 := by
              intro t ht
              have htp_ne : t ^ p ≠ 0 := ne_of_gt (pow_pos ht.1 p)
              have hmul : t ^ p * (a + utilde t) = u (t ^ q) := by
                dsimp only [utilde]
                field_simp [htp_ne]
                ring
              have hev := evalBiv_strictTransform P a t (utilde t) hwt_le
              rw [hmul, hvan (t ^ q) ⟨pow_pos ht.1 q, hpow_lt t ht⟩] at hev
              exact (mul_eq_zero.mp hev.symm).resolve_left (ne_of_gt (pow_pos ht.1 (p * j₀)))
            have hy_tilde : Ptilde.map (Polynomial.evalRingHom 0) ≠ 0 :=
              strictTransform_map_evalZero_ne_zero P a hwt_le hE_ne
            have hpN : p ≤ p * j₀ := Nat.le_mul_of_pos_right p hj₀'_pos
            obtain ⟨A', B', R', hR'ne, hBez', hRfac⟩ :=
              bezout_strictTransform P A B R a hq hpN hRne hwt_le hBezEq
            let jtilde := (Ptilde.map (Polynomial.evalRingHom 0)).rootMultiplicity 0
            have hjtilde_le : jtilde ≤ j₀ := by
              have h := rootMultiplicity_strictTransform_le_natDegree P a hwt_le
              rwa [hE_deg] at h
            have hnext : ∃ (Q₂ : ℕ) (r₂ : ℝ) (g : ℝ → ℝ),
                0 < Q₂ ∧ 0 < r₂ ∧ AnalyticAt ℝ g 0 ∧
                ∀ s ∈ Set.Ioo 0 r₂, s ^ Q₂ < d₁ ∧ utilde (s ^ Q₂) = g s := by
              rcases lt_or_eq_of_le hjtilde_le with hlt | heq
              · exact ih_j jtilde hlt (R'.rootMultiplicity 0) Ptilde utilde d₁ hd₁_pos
                  hGraph_tilde hlim_tilde hvan_tilde hy_tilde rfl ⟨A', B', R', hR'ne, rfl, hBez'⟩
              · have hE_mult : (newtonEdgePoly P p q (p * j₀)).rootMultiplicity a = j₀ := by
                  rw [← rootMultiplicity_strictTransform_zero P a hwt_le]
                  exact heq
                have hq1 : q = 1 :=
                  newton_edge_full_multiplicity_forces_q_eq_one P hp hq (by omega) hcop
                    hE_ne hE_deg hE_card hE_mult
                have hR'_lt : R'.rootMultiplicity 0 < m := by
                  rw [hq1, pow_one, Polynomial.comp_X] at hRfac
                  have hrm := rootMultiplicity_zero_X_pow_mul hR'ne (p * j₀ - p)
                  rw [← hRfac, hRm] at hrm
                  have hpos_sub : 1 ≤ p * j₀ - p := by
                    have hmul2 : p * 2 ≤ p * j₀ := Nat.mul_le_mul_left p (by omega)
                    omega
                  omega
                exact ih_m (R'.rootMultiplicity 0) hR'_lt Ptilde utilde d₁ hd₁_pos
                  hGraph_tilde hlim_tilde hvan_tilde hy_tilde heq ⟨A', B', R', hR'ne, rfl, hBez'⟩
            obtain ⟨Q₂, r₂, g, hQ₂, hr₂, hgan, hgmatch⟩ := hnext
            have hpow_comp : ∀ t ∈ Set.Ioo 0 d₁,
                t ^ q < d ∧ u (t ^ q) = t ^ p * (a + utilde t) := by
              intro t ht
              have htp_ne : t ^ p ≠ 0 := ne_of_gt (pow_pos ht.1 p)
              refine ⟨hpow_lt t ht, ?_⟩
              dsimp only [utilde]
              field_simp [htp_ne]
              ring
            obtain ⟨r, f, hr, hfan, hmatch⟩ :=
              analyticRamifiedBranch_compose u utilde hpow_comp ⟨r₂, g, hr₂, hgan, hgmatch⟩
            exact ⟨q * Q₂, r, f, Nat.mul_pos hq hQ₂, hr, hfan, hmatch⟩

/-- **#4 Full Puiseux Ramification Theorem for Bounded Real Semialgebraic Branches:**
For every bounded curve `v : ℝ → ℝ` on `(0, d)` (`d > 0`) with semialgebraic graph, there exist
a positive integer ramification index `q > 0`, a radius `r > 0`, and a function `f : ℝ → ℝ`
real-analytic at `0` such that `t ^ q < d` and `v (t ^ q) = f t` for all `t ∈ (0, r)`. -/
theorem semialg_branch_analyticRamified (v : ℝ → ℝ) {d M : ℝ}
    (hd : 0 < d)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = v (z 0)})
    (hBdd : ∀ l ∈ Set.Ioo 0 d, |v l| ≤ M) :
    ∃ (q : ℕ) (r : ℝ) (f : ℝ → ℝ), 0 < q ∧ 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t := by
  obtain ⟨c, _, hc_tend⟩ := semialg_curve_tendsto hd hGraph hBdd
  let u : ℝ → ℝ := fun l => v l - c
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    simpa [u, sub_self] using hc_tend.sub_const c
  have hGraph_u : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = u (z 0)} :=
    isSemialg_translate_graph c hGraph
  obtain ⟨P, A, B, R, l₁, hl₁0, hl₁d, hvan, hy, hRne, hBez⟩ :=
    exists_bezout_vanishing_poly hd hGraph_u
  obtain ⟨q, r, g, hq, hr, hgan, hmatch⟩ :=
    exists_analyticRamifiedBranch_of_bezout
      ((P.map (Polynomial.evalRingHom 0)).rootMultiplicity 0)
      (R.rootMultiplicity 0) P u l₁ hl₁0
      (isSemialg_restrict_graph hl₁d hGraph_u) hu_tend hvan hy rfl
      ⟨A, B, R, hRne, rfl, hBez⟩
  refine ⟨q, r, fun t => g t + c, hq, hr, hgan.add analyticAt_const, fun t ht => ?_⟩
  obtain ⟨htq, hgu⟩ := hmatch t ht
  refine ⟨lt_of_lt_of_le htq hl₁d, ?_⟩
  dsimp only [u] at hgu
  linarith

/-- A bounded semialgebraic branch is eventually constant or has a nonzero leading
coefficient after centering at its limit. The exponent is positive in the ramified parameter. -/
theorem semialg_branch_leading_term (v : ℝ → ℝ) {d M : ℝ}
    (hd : 0 < d)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < d ∧ z 1 = v (z 0)})
    (hBdd : ∀ l ∈ Set.Ioo 0 d, |v l| ≤ M) :
    ∃ c : ℝ, Tendsto v (𝓝[>] 0) (𝓝 c) ∧
      ((∀ᶠ t in 𝓝[>] 0, v t = c) ∨
        ∃ (p q : ℕ) (a : ℝ), 0 < p ∧ 0 < q ∧ a ≠ 0 ∧
          Tendsto (fun t => (v (t ^ q) - c) / t ^ p) (𝓝[>] 0) (𝓝 a)) := by
  obtain ⟨c, _, hc⟩ := semialg_curve_tendsto hd hGraph hBdd
  refine ⟨c, hc, ?_⟩
  obtain ⟨q, r, f, hq, hr, hf, hm⟩ := semialg_branch_analyticRamified v hd hGraph hBdd
  have he : (fun t => v (t ^ q)) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht using (hm t ht).2
  have hf0 : f 0 = c := tendsto_nhds_unique
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc.comp (tendsto_pow_right_zero hq)).congr' he)
  let F := fun t => f t - c
  have hF : AnalyticAt ℝ F 0 := hf.sub analyticAt_const
  by_cases hz : analyticOrderAt F 0 = ⊤
  · left
    have hconst : ∀ᶠ t in 𝓝[>] 0, F t = 0 :=
      (analyticOrderAt_eq_top.mp hz).filter_mono nhdsWithin_le_nhds
    have hsmall : ∀ᶠ t in 𝓝[>] 0, v (t ^ q) = c := by
      filter_upwards [he, hconst] with t ht hz
      exact ht.trans (sub_eq_zero.mp hz)
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
    filter_upwards [Ioo_mem_nhdsGT (pow_pos hb q)] with t ht
    let s := t ^ (1 / (q : ℝ))
    have hs : 0 < s := Real.rpow_pos_of_pos ht.1 _
    have hsq : s ^ q = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, one_div,
        inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0), Real.rpow_one]
    have hsb : s < b := lt_of_not_ge fun h => ht.2.not_ge
      (hsq ▸ pow_le_pow_left₀ hb.le h q)
    exact hsq ▸ hb' (show s ∈ Set.Ioo 0 b from ⟨hs, hsb⟩)
  · right
    obtain ⟨g, hg, hg0, heq⟩ := hF.analyticOrderAt_ne_top.mp hz
    let p := analyticOrderNatAt F 0
    have hp : 0 < p := by
      by_contra! hn
      have h := heq.eq_of_nhds
      change F 0 = (0 - 0) ^ p • g 0 at h
      simp [F, hf0, Nat.eq_zero_of_le_zero hn] at h
      exact hg0 h.symm
    refine ⟨p, q, g 0, hp, hq, hg0, ?_⟩
    apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [he, heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hgt hpos
    rw [ht, ← show F t = f t - c from rfl, hgt, sub_zero, smul_eq_mul]
    exact (mul_div_cancel_left₀ (g t) (pow_pos hpos p).ne').symm

/-- **Real-Analytic Puiseux Ramification of Shapley's Discounted Value (`v_λ(s)`):**
For every finite two-player zero-sum stochastic game `G` and state `s : S`, the discounted
value curve `λ ↦ vLamReal G λ s` admits a convergent real-analytic Puiseux parameterization
`vLamReal G (t ^ q) s = f t` on `(0, r)` with `0 < q`, `0 < r`, and `AnalyticAt ℝ f 0`. -/
theorem vLamReal_analyticRamified {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) (s : S) :
    ∃ (q : ℕ) (r : ℝ) (f : ℝ → ℝ), 0 < q ∧ 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < 1 ∧ vLamReal G (t ^ q) s = f t :=
  semialg_branch_analyticRamified (fun l => vLamReal G l s) zero_lt_one
    (isSemialg_vLamReal_graph G s)
    (fun l hl => by rw [vLamReal_eq G hl.1 hl.2 s]; exact abs_vLam_le G hl.1 hl.2 s)

/-- **Joint Simultaneous Puiseux Ramification Across All States:**
For every finite two-player zero-sum stochastic game `G`, there exist a single common
ramification index `Q > 0`, a common radius `r > 0`, and state-indexed real-analytic functions
`f : S → ℝ → ℝ` at `0` such that `vLamReal G (t ^ Q) s = f s t` for all `s : S` and
`t ∈ (0, r)`. -/
theorem vLamReal_joint_analyticRamified {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) :
    ∃ (Q : ℕ) (r : ℝ) (f : S → ℝ → ℝ), 0 < Q ∧ 0 < r ∧
      (∀ s, AnalyticAt ℝ (f s) 0) ∧
      ∀ s, ∀ t ∈ Set.Ioo 0 r, t ^ Q < 1 ∧ vLamReal G (t ^ Q) s = f s t := by
  classical
  have hper : ∀ s : S, ∃ (q : ℕ) (r : ℝ) (f : ℝ → ℝ), 0 < q ∧ 0 < r ∧ AnalyticAt ℝ f 0 ∧
      ∀ t ∈ Set.Ioo 0 r, t ^ q < 1 ∧ vLamReal G (t ^ q) s = f t :=
    fun s => vLamReal_analyticRamified G s
  choose qs rs fs hqs hrs hfans hmatch using hper
  let Q : ℕ := ∏ s : S, qs s
  have hQ_pos : 0 < Q := Finset.prod_pos fun s _ => hqs s
  let rf : Option S → ℝ := fun o =>
    match o with | none => 1 / 2 | some u => min (rs u) (1 / 2)
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty rf
  have hr_pos : 0 < r := by
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun o _ => ?_
    cases o with
    | none => norm_num [rf]
    | some s => exact lt_min (hrs s) (by norm_num)
  have hr_le_rs : ∀ s : S, r ≤ rs s := fun s =>
    le_trans (Finset.inf'_le (f := rf) (Finset.mem_univ (some s))) (min_le_left _ _)
  have hr_le_half : r ≤ 1 / 2 :=
    Finset.inf'_le (f := rf) (Finset.mem_univ none)
  let m : S → ℕ := fun s => Q / qs s
  have hqm : ∀ s : S, qs s * m s = Q := fun s =>
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem qs (Finset.mem_univ s))
  have hm_pos : ∀ s : S, 0 < m s := fun s => by
    by_contra h0
    have hm0 : m s = 0 := by omega
    have := hqm s
    rw [hm0, mul_zero] at this
    omega
  let f : S → ℝ → ℝ := fun s t => fs s (t ^ m s)
  refine ⟨Q, r, f, hQ_pos, hr_pos, fun s => ?_, fun s t ht => ?_⟩
  · have hpow_an : AnalyticAt ℝ (fun t : ℝ => t ^ m s) 0 := (analyticAt_id (𝕜 := ℝ)).pow (m s)
    have h0 : (0 : ℝ) ^ m s = 0 := zero_pow (Nat.pos_iff_ne_zero.mp (hm_pos s))
    have hf_at : AnalyticAt ℝ (fs s) ((fun t : ℝ => t ^ m s) 0) := by
      simpa [h0] using hfans s
    exact hf_at.comp (f := fun t : ℝ => t ^ m s) hpow_an
  · have ht1 : t < 1 := lt_of_lt_of_le ht.2 (le_trans hr_le_half (by norm_num))
    have htm_le : t ^ m s ≤ t := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hm_pos s))
      rw [hk, pow_succ']
      have hk1 : t ^ k ≤ 1 := pow_le_one₀ ht.1.le ht1.le
      nlinarith [ht.1]
    have htm_mem : t ^ m s ∈ Set.Ioo 0 (rs s) :=
      ⟨pow_pos ht.1 (m s), lt_of_le_of_lt htm_le (lt_of_lt_of_le ht.2 (hr_le_rs s))⟩
    obtain ⟨hpow1, hveq⟩ := hmatch s (t ^ m s) htm_mem
    have hQpow : t ^ Q = (t ^ m s) ^ qs s := by
      rw [← pow_mul, mul_comm, hqm s]
    rw [hQpow]
    exact ⟨hpow1, hveq⟩

end FullPuiseuxRamification

end Uniform.Phase12
