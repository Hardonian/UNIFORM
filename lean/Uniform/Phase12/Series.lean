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

end Uniform.Phase12
