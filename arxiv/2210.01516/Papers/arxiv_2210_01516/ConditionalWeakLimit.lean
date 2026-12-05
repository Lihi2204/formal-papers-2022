module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation
import Mathlib.Probability.Independence.Integration

/-!
# Discrete-Fiber Conditional Weak Convergence Helper

This module proves the 2-block discrete-fiber characteristic-function conditional weak-convergence
helper `tendstoInDistribution_prod_of_discrete_cond` used in Lemmas 4 and 8 of
`arXiv:2210.01516v2`, under standard Lean axioms. The simplex and covariance matrix definitions
are formalized in `SimplexCovariance.lean`, the Kronecker rank factorization in
`TableCovarianceRank.lean`, and the general `d`-block sequential conditional weak-convergence
criteria (Appendix Lemma 7) in `SequentialWeakLimit.lean`.

## Main declarations

* `Papers.arxiv_2210_01516.tendstoInDistribution_prod_of_discrete_cond`: 2-block discrete-fiber
  characteristic-function product limit helper used in Lemmas 4 and 8.

## Source correspondence

* 2-block discrete-fiber helper for Lemmas 4 and 8 (`Resampling_CMI_revised.tex`,
  `arXiv:2210.01516v2`): `tendstoInDistribution_prod_of_discrete_cond`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal Nat RealInnerProductSpace

namespace Papers.arxiv_2210_01516

/-! ### Discrete-Fiber Conditional Weak Convergence Helper -/

private lemma continuous_cexp_inner {ι : Type*} [Fintype ι] (t : EuclideanSpace ℝ ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (⟪x, t⟫ * Complex.I)) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)

private lemma measurable_cexp_inner {ι : Type*} [Fintype ι] (t : EuclideanSpace ℝ ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (⟪x, t⟫ * Complex.I)) :=
  (continuous_cexp_inner t).measurable

/-- **2-block discrete-fiber conditional weak convergence helper via characteristic functions**
(used in the proofs of Lemmas 4 and 8): let `(X_n, Y_n)` be measurable random vectors valued in
`EuclideanSpace ℝ ι × EuclideanSpace ℝ κ` on `(Ω n, P n)`, where each `Y_n` has countable support
`S n ⊆ EuclideanSpace ℝ κ`, and let `(X, Y)` on `(Ω', P')` be independent with `Y_n → Y` in
distribution. If for `P'.map Y`-almost every `y`, every sequence `ys n → y` with `ys n ∈ S n`
satisfies `(P n)[|Y_seq n ← ys n].map (X_seq n) → P'.map X` weakly, then `(X_n, Y_n) → (X, Y)` in
distribution in `EuclideanSpace ℝ (ι ⊕ κ)`. -/
theorem tendstoInDistribution_prod_of_discrete_cond
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {Y_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {X : Ω' → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ κ}
    {S : ℕ → Set (EuclideanSpace ℝ κ)}
    (hX_meas : ∀ n, Measurable (X_seq n)) (hY_meas : ∀ n, Measurable (Y_seq n))
    (hX : Measurable X) (hY : Measurable Y)
    (hS_count : ∀ n, (S n).Countable)
    (hS_supp : ∀ n, ∀ᵐ ω ∂(P n), Y_seq n ω ∈ S n)
    (hXY_indep : IndepFun X Y P')
    (hY_conv : TendstoInDistribution Y_seq atTop Y P P')
    (hcond : ∀ᵐ y ∂(P'.map Y), ∀ (ys : ℕ → EuclideanSpace ℝ κ),
      (∀ n, ys n ∈ S n) → (∀ hpos : ∀ n, (P n) (Y_seq n ⁻¹' {ys n}) ≠ 0,
      Tendsto ys atTop (𝓝 y) →
      Tendsto (fun n : ℕ ↦
        (let _ : IsProbabilityMeasure ((P n)[|Y_seq n ← ys n]) :=
          ProbabilityTheory.cond_isProbabilityMeasure (hpos n)
        (((P n)[|Y_seq n ← ys n]).map (X_seq n)).toProbabilityMeasure))
        atTop (𝓝 (P'.map X).toProbabilityMeasure))) :
    TendstoInDistribution
      (fun n ω ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (X_seq n ω, Y_seq n ω))
      atTop
      (fun ω' ↦ (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm (X ω', Y ω'))
      P P' := by
  classical
  let eSum : EuclideanSpace ℝ (ι ⊕ κ) ≃L[ℝ]
      EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    EuclideanSpace.sumEquivProd
  have hJoint_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ eSum.symm (X_seq n ω, Y_seq n ω)) (P n) :=
    (eSum.symm.continuous.measurable.comp ((hX_meas n).prodMk (hY_meas n))).aemeasurable
  have hLim_meas :
      AEMeasurable (fun ω' ↦ eSum.symm (X ω', Y ω')) P' :=
    (eSum.symm.continuous.measurable.comp (hX.prodMk hY)).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hJoint_meas hLim_meas fun t ↦ ?_
  set t₁ : EuclideanSpace ℝ ι := (eSum t).1
  set t₂ : EuclideanSpace ℝ κ := (eSum t).2
  have hinner (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
      ⟪eSum.symm (x, y), t⟫ = ⟪x, t₁⟫ + ⟪y, t₂⟫ := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type]
    rfl
  -- Limit characteristic function factors by independence of X and Y
  have hlim_cf : charFun (P'.map (fun ω' ↦ eSum.symm (X ω', Y ω'))) t =
      charFun (P'.map X) t₁ * charFun (P'.map Y) t₂ := by
    rw [charFun_apply, integral_map hLim_meas (measurable_cexp_inner t).aestronglyMeasurable]
    simp_rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hmul := hXY_indep.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
      (f := fun x : EuclideanSpace ℝ ι ↦ Complex.exp (⟪x, t₁⟫ * Complex.I))
      (g := fun y : EuclideanSpace ℝ κ ↦ Complex.exp (⟪y, t₂⟫ * Complex.I))
      (measurable_cexp_inner t₁).aestronglyMeasurable
      (measurable_cexp_inner t₂).aestronglyMeasurable
    rw [hmul, charFun_apply,
      integral_map hX.aemeasurable (measurable_cexp_inner t₁).aestronglyMeasurable,
      charFun_apply,
      integral_map hY.aemeasurable (measurable_cexp_inner t₂).aestronglyMeasurable]
  rw [hlim_cf]
  -- Define measurable fiber conditional characteristic function g_n : EuclideanSpace ℝ κ → ℂ
  let T_pos (n : ℕ) : Set (EuclideanSpace ℝ κ) :=
    {y ∈ S n | (P n) (Y_seq n ⁻¹' {y}) ≠ 0}
  have hT_count (n : ℕ) : (T_pos n).Countable :=
    (hS_count n).mono fun _ hy ↦ hy.1
  have hT_ae (n : ℕ) : ∀ᵐ y ∂((P n).map (Y_seq n)), y ∈ T_pos n := by
    have h1 : ∀ᵐ y ∂((P n).map (Y_seq n)), y ∈ S n :=
      (ae_map_iff (p := (· ∈ S n)) (hY_meas n).aemeasurable ((hS_count n).measurableSet)).mpr
        (hS_supp n)
    let Z0 : Set (EuclideanSpace ℝ κ) := {y ∈ S n | (P n) (Y_seq n ⁻¹' {y}) = 0}
    have hcount0 : Z0.Countable := (hS_count n).mono fun _ hy ↦ hy.1
    have hZ0_null : ((P n).map (Y_seq n)) Z0 = 0 := by
      let _ : Countable Z0 := hcount0.to_subtype
      have hU : Z0 = ⋃ y : Z0, {y.1} := by ext z; simp
      rw [hU]
      refine measure_iUnion_null fun y ↦ ?_
      rw [Measure.map_apply (hY_meas n) (measurableSet_singleton y.1)]
      exact y.2.2
    have h2 : ∀ᵐ y ∂((P n).map (Y_seq n)), y ∉ Z0 := by
      rw [ae_iff]
      simpa using hZ0_null
    filter_upwards [h1, h2] with y hyS hy_not0
    exact ⟨hyS, fun h0 ↦ hy_not0 ⟨hyS, h0⟩⟩
  let g (n : ℕ) (y : EuclideanSpace ℝ κ) : ℂ :=
    if hy : y ∈ T_pos n then
      charFun (((P n)[|Y_seq n ← y]).map (X_seq n)) t₁
    else 0
  have hg_meas (n : ℕ) : Measurable (g n) := by
    refine Measurable.dite (s := T_pos n) (f := fun y : T_pos n ↦
        charFun (((P n)[|Y_seq n ← y.1]).map (X_seq n)) t₁)
      (g := fun _ ↦ 0) ?_ measurable_const ((hT_count n).measurableSet)
    let _ : Countable (T_pos n) := (hT_count n).to_subtype
    exact measurable_of_countable _
  have hg_norm (n : ℕ) (y : EuclideanSpace ℝ κ) : ‖g n y‖ ≤ 1 := by
    dsimp only [g]
    split_ifs with hy
    · let _ : IsProbabilityMeasure ((P n)[|Y_seq n ← y]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hy.2
      exact norm_charFun_le_one t₁
    · simp
  -- Express joint characteristic function at step n as integral of g_n(y) * exp(i <y, t₂>)
  have hcf_n (n : ℕ) :
      charFun ((P n).map (fun ω ↦ eSum.symm (X_seq n ω, Y_seq n ω))) t =
        ∫ y, g n y * Complex.exp (⟪y, t₂⟫ * Complex.I) ∂((P n).map (Y_seq n)) := by
    rw [charFun_apply, integral_map (hJoint_meas n) (measurable_cexp_inner t).aestronglyMeasurable]
    simp_rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hpull : ∫ y, g n y * Complex.exp (⟪y, t₂⟫ * Complex.I) ∂((P n).map (Y_seq n)) =
        ∫ ω, g n (Y_seq n ω) * Complex.exp (⟪Y_seq n ω, t₂⟫ * Complex.I) ∂(P n) :=
      integral_map (hY_meas n).aemeasurable
        (((hg_meas n).mul (measurable_cexp_inner t₂)).aestronglyMeasurable)
    rw [hpull]
    -- Use countable partition over T_pos n since Y_seq n ω ∈ T_pos n a.s.
    have hY_T : ∀ᵐ ω ∂(P n), Y_seq n ω ∈ T_pos n :=
      (ae_map_iff (p := (· ∈ T_pos n)) (hY_meas n).aemeasurable (hT_count n).measurableSet).mp
        (hT_ae n)
    let fL (ω : Ω n) : ℂ :=
      Complex.exp (⟪X_seq n ω, t₁⟫ * Complex.I) * Complex.exp (⟪Y_seq n ω, t₂⟫ * Complex.I)
    let fR (ω : Ω n) : ℂ :=
      g n (Y_seq n ω) * Complex.exp (⟪Y_seq n ω, t₂⟫ * Complex.I)
    have hfL_int : Integrable fL (P n) := by
      refine Integrable.of_bound
        (((measurable_cexp_inner t₁).comp (hX_meas n)).mul
          ((measurable_cexp_inner t₂).comp (hY_meas n))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      simp [fL, Complex.norm_exp_ofReal_mul_I]
    have hfR_int : Integrable fR (P n) := by
      refine Integrable.of_bound
        ((((hg_meas n).comp (hY_meas n)).mul
          ((measurable_cexp_inner t₂).comp (hY_meas n))).aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hg_norm n (Y_seq n ω)
    -- Both integrals restrict to ⋃ y ∈ T_pos n, Y_seq n ⁻¹' {y}
    let U : Set (Ω n) := Y_seq n ⁻¹' T_pos n
    have hU_ae : U =ᵐ[P n] Set.univ := Filter.eventuallyEqSet_univ.mpr hY_T
    have hintU_L : ∫ ω, fL ω ∂(P n) = ∫ ω in U, fL ω ∂(P n) := by
      rw [Measure.restrict_congr_set hU_ae, Measure.restrict_univ]
    have hintU_R : ∫ ω, fR ω ∂(P n) = ∫ ω in U, fR ω ∂(P n) := by
      rw [Measure.restrict_congr_set hU_ae, Measure.restrict_univ]
    change ∫ ω, fL ω ∂(P n) = ∫ ω, fR ω ∂(P n)
    rw [hintU_L, hintU_R]
    have hU_eq : U = ⋃ y : T_pos n, Y_seq n ⁻¹' {y.1} := by
      ext ω
      simp [U]
    have hdisj : Pairwise (Function.onFun Disjoint fun y : T_pos n ↦ Y_seq n ⁻¹' {y.1}) := by
      intro y₁ y₂ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext ?_)
      exact h1.symm.trans h2
    have hmeas_fib (y : T_pos n) : MeasurableSet (Y_seq n ⁻¹' {y.1}) :=
      (measurableSet_singleton y.1).preimage (hY_meas n)
    let _ : Countable (T_pos n) := (hT_count n).to_subtype
    rw [hU_eq, integral_iUnion hmeas_fib hdisj hfL_int.integrableOn,
      integral_iUnion hmeas_fib hdisj hfR_int.integrableOn]
    refine tsum_congr fun y ↦ ?_
    -- On fiber Y_seq n ⁻¹' {y.1}, compute both set integrals
    have hy_ne : (P n) (Y_seq n ⁻¹' {y.1}) ≠ 0 := y.2.2
    have hL_fib : ∫ ω in Y_seq n ⁻¹' {y.1}, fL ω ∂(P n) =
        ((P n).real (Y_seq n ⁻¹' {y.1}) : ℂ) *
          charFun (((P n)[|Y_seq n ← y.1]).map (X_seq n)) t₁ *
          Complex.exp (⟪y.1, t₂⟫ * Complex.I) := by
      have hcongr : ∀ ω ∈ Y_seq n ⁻¹' {y.1},
          fL ω = Complex.exp (⟪X_seq n ω, t₁⟫ * Complex.I) *
            Complex.exp (⟪y.1, t₂⟫ * Complex.I) := by
        intro ω hω
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
        simp [fL, hω]
      rw [setIntegral_congr_fun (hmeas_fib y) hcongr, integral_mul_const]
      congr 1
      let _ : IsProbabilityMeasure ((P n)[|Y_seq n ← y.1]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hy_ne
      rw [charFun_apply,
        integral_map (hX_meas n).aemeasurable (measurable_cexp_inner t₁).aestronglyMeasurable,
        ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def]
      have hpos : 0 < (P n).real (Y_seq n ⁻¹' {y.1}) :=
        ENNReal.toReal_pos hy_ne (measure_ne_top _ _)
      simp only [Complex.real_smul, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
      refine setIntegral_congr_fun (hmeas_fib y) fun a _ ↦ ?_
      rw [mul_comm Complex.I]
    have hR_fib : ∫ ω in Y_seq n ⁻¹' {y.1}, fR ω ∂(P n) =
        ((P n).real (Y_seq n ⁻¹' {y.1}) : ℂ) *
          charFun (((P n)[|Y_seq n ← y.1]).map (X_seq n)) t₁ *
          Complex.exp (⟪y.1, t₂⟫ * Complex.I) := by
      have hcongr : ∀ ω ∈ Y_seq n ⁻¹' {y.1},
          fR ω = g n y.1 * Complex.exp (⟪y.1, t₂⟫ * Complex.I) := by
        intro ω hω
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
        simp [fR, hω]
      rw [setIntegral_congr_fun (hmeas_fib y) hcongr, setIntegral_const]
      have hg_val : g n y.1 = charFun (((P n)[|Y_seq n ← y.1]).map (X_seq n)) t₁ :=
        dite_eq_left y.2
      rw [hg_val, Complex.real_smul]
      ring
    rw [hL_fib, hR_fib]
  change Tendsto (fun n ↦ charFun ((P n).map (fun ω ↦ eSum.symm (X_seq n ω, Y_seq n ω))) t) atTop _
  simp_rw [hcf_n]
  -- Now apply Skorokhod representation to Y_seq → Y in EuclideanSpace ℝ κ!
  obtain ⟨Ω₀, mΩ₀, Q, hQ_prob, Ys_sk, Y₀_sk, hYs_m, hY₀_m, hYs_id, hY₀_id, hYs_ae⟩ :=
    hY_conv.exists_identDistrib_ae_tendsto
  have hQ_supp (n : ℕ) : ∀ᵐ ω₀ ∂Q, Ys_sk n ω₀ ∈ T_pos n := by
    have hmap := (hYs_id n).map_eq
    have ht_ae := hT_ae n
    rw [← hmap] at ht_ae
    exact (ae_map_iff (p := (· ∈ T_pos n)) (hYs_m n).aemeasurable (hT_count n).measurableSet).mp
      ht_ae
  have hQ_cond : ∀ᵐ ω₀ ∂Q, ∀ (ys : ℕ → EuclideanSpace ℝ κ),
      (∀ n, ys n ∈ S n) → (∀ hpos : ∀ n, (P n) (Y_seq n ⁻¹' {ys n}) ≠ 0,
      Tendsto ys atTop (𝓝 (Y₀_sk ω₀)) →
      Tendsto (fun n : ℕ ↦
        (let _ : IsProbabilityMeasure ((P n)[|Y_seq n ← ys n]) :=
          ProbabilityTheory.cond_isProbabilityMeasure (hpos n)
        (((P n)[|Y_seq n ← ys n]).map (X_seq n)).toProbabilityMeasure))
        atTop (𝓝 (P'.map X).toProbabilityMeasure)) := by
    have hmap0 := hY₀_id.map_eq
    rw [← hmap0] at hcond
    exact ae_of_ae_map hY₀_m.aemeasurable hcond
  have hpull_sk (n : ℕ) :
      ∫ y, g n y * Complex.exp (⟪y, t₂⟫ * Complex.I) ∂((P n).map (Y_seq n)) =
        ∫ ω₀, g n (Ys_sk n ω₀) * Complex.exp (⟪Ys_sk n ω₀, t₂⟫ * Complex.I) ∂Q := by
    rw [← (hYs_id n).map_eq]
    exact integral_map (hYs_m n).aemeasurable
      (f := fun y : EuclideanSpace ℝ κ ↦ g n y * Complex.exp (⟪y, t₂⟫ * Complex.I))
      (((hg_meas n).mul (measurable_cexp_inner t₂)).aestronglyMeasurable)
  have hpull_lim :
      charFun (P'.map X) t₁ * charFun (P'.map Y) t₂ =
        ∫ ω₀, charFun (P'.map X) t₁ * Complex.exp (⟪Y₀_sk ω₀, t₂⟫ * Complex.I) ∂Q := by
    rw [integral_const_mul, ← hY₀_id.map_eq, charFun_apply]
    congr 1
    exact integral_map hY₀_m.aemeasurable
      (f := fun y : EuclideanSpace ℝ κ ↦ Complex.exp (⟪y, t₂⟫ * Complex.I))
      (measurable_cexp_inner t₂).aestronglyMeasurable
  simp_rw [hpull_sk]
  rw [hpull_lim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (((hg_meas n).comp (hYs_m n)).mul
      ((measurable_cexp_inner t₂).comp (hYs_m n))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun ω₀ ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hg_norm n (Ys_sk n ω₀)) ?_
  filter_upwards [ae_all_iff.mpr hQ_supp, hYs_ae, hQ_cond] with ω₀ hω_T hω_lim hω_cond
  refine Tendsto.mul ?_ ?_
  · have hcf_tend := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
      (hω_cond (fun n ↦ Ys_sk n ω₀) (fun n ↦ (hω_T n).1) (fun n ↦ (hω_T n).2) hω_lim) t₁
    refine hcf_tend.congr fun n ↦ ?_
    dsimp only [g]
    rw [dite_eq_left (hω_T n)]
    rfl
  · exact ((continuous_cexp_inner t₂).tendsto (Y₀_sk ω₀)).comp hω_lim

end Papers.arxiv_2210_01516
