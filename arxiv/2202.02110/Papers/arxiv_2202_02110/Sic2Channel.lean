module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.GaussianCodebook

import Mathlib.MeasureTheory.Integral.Prod

/-!
# User 2 SIC Phase 2 Effective Channel, Induced Output Law, and Outage/Confusion Bounds

This module formalizes User 2's second successive interference cancellation (SIC) decoding step
(decoding `m₂` from the interference-cancelled signal `√h₂ x₂^{n₂} + Z₂^{n₂}` over the i.i.d.
Gaussian codebook `iidGaussianCodebook n₂ P_bar`) in Appendix C.1
(, `main.tex:559–563, 665`) of Marcel Mross, Pin-Hsun Lin, and
Eduard A. Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
Blocklength Constraints* (`arXiv:2202.02110v1`).

## Main declarations

- `sic2_induced_output_eq_ref`: exact equality between the induced output density of
  `iidGaussianCodebook n₂ P_bar` and the reference density `blockAwgnRefDensity n₂ h₂ P_bar`
  (`K_sic2 = 1`).
- `sic2OutageConst`, `sic2ConfusionConst`: explicit Berry–Esseen outage and exponential-tail
  confusion constants for i.i.d. Gaussian inputs at rate dispersion `iidGaussianDisp (h₂ * P_bar)`.
- `sic2_outage_confusion_bounds`: averaged Berry–Esseen outage and confusion bounds over
  `X₂ ~ iidGaussianCodebook n₂ P_bar`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Appendix C.1 (lines 559–563, 665): `sic2_induced_output_eq_ref`,
  `sic2_outage_confusion_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Standard Gaussian moments for i.i.d. Gaussian information-density analysis -/

private lemma integrable_pow_stdGaussian_sic2 (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) := by
  by_cases hk : k = 0
  · subst hk; exact integrable_const 1
  · have hlp := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_rpow
      (Nat.cast_ne_zero.mpr hk) (by simp)
    refine hlp.mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
    simp [Real.norm_eq_abs]

private lemma integrable_pow_mul_gaussianPDFReal_sic2 (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * gaussianPDFReal 0 1 z) volume := by
  have hint := integrable_pow_stdGaussian_sic2 k
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine hint.congr (Eventually.of_forall fun z ↦ ?_)
  simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]

private lemma hasDerivAt_gaussianPDFReal_std_sic2 (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have hfun : gaussianPDFReal 0 1 =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    ext t; simp [gaussianPDFReal_def]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z := by
    have hp := ((hasDerivAt_pow 2 z).neg).div_const (2 : ℝ)
    convert hp using 1; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-z ^ 2 / 2) * -z)) z :=
    (Real.hasDerivAt_exp (-z ^ 2 / 2) |>.comp z hd1).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
  convert hd2 using 1; ring

private lemma integral_pow_succ_succ_stdGaussian_sic2 (k : ℕ) :
    ∫ z : ℝ, z ^ (k + 2) ∂gaussianReal 0 1 =
      ((k + 1 : ℕ) : ℝ) * ∫ z : ℝ, z ^ k ∂gaussianReal 0 1 := by
  let f : ℝ → ℝ := fun z ↦ z ^ (k + 1) * gaussianPDFReal 0 1 z
  let f' : ℝ → ℝ := fun z ↦
    (((k + 1 : ℕ) : ℝ) * z ^ k - z ^ (k + 2)) * gaussianPDFReal 0 1 z
  have hderiv : ∀ z : ℝ, HasDerivAt f (f' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * z ^ k) z := by
      simpa using hasDerivAt_pow (k + 1) z
    have h2 := h1.mul (hasDerivAt_gaussianPDFReal_std_sic2 z)
    convert h2 using 1
    dsimp only [f']
    ring
  have hf : Integrable f volume := integrable_pow_mul_gaussianPDFReal_sic2 (k + 1)
  have hf' : Integrable f' volume := by
    have heq : f' = fun z ↦ ((k + 1 : ℕ) : ℝ) * (z ^ k * gaussianPDFReal 0 1 z) -
        z ^ (k + 2) * gaussianPDFReal 0 1 z := by
      ext z; dsimp only [f']; ring
    rw [heq]
    exact ((integrable_pow_mul_gaussianPDFReal_sic2 k).const_mul _).sub
      (integrable_pow_mul_gaussianPDFReal_sic2 (k + 2))
  have hzero : ∫ z : ℝ, f' z = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  have hvol_eq : ∀ m : ℕ, ∫ z : ℝ, z ^ m ∂gaussianReal 0 1 =
      ∫ z : ℝ, z ^ m * gaussianPDFReal 0 1 z := fun m ↦ by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), smul_eq_mul,
      mul_comm]
  rw [hvol_eq (k + 2), hvol_eq k]
  have hsplit : ∫ z : ℝ, f' z =
      ((k + 1 : ℕ) : ℝ) * (∫ z : ℝ, z ^ k * gaussianPDFReal 0 1 z) -
        ∫ z : ℝ, z ^ (k + 2) * gaussianPDFReal 0 1 z := by
    have heq : f' = fun z ↦ ((k + 1 : ℕ) : ℝ) * (z ^ k * gaussianPDFReal 0 1 z) -
        z ^ (k + 2) * gaussianPDFReal 0 1 z := by
      ext z; dsimp only [f']; ring
    rw [heq, integral_sub ((integrable_pow_mul_gaussianPDFReal_sic2 k).const_mul _)
      (integrable_pow_mul_gaussianPDFReal_sic2 (k + 2)), integral_const_mul]
  linarith

private lemma integral_sq_stdGaussian_sic2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := integral_pow_succ_succ_stdGaussian_sic2 0
  have huniv : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
  simp only [pow_zero, integral_const, huniv, one_smul, mul_one] at h
  simpa using h

private lemma integral_pow_four_stdGaussian_sic2 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := integral_pow_succ_succ_stdGaussian_sic2 2
  rw [integral_sq_stdGaussian_sic2] at h
  norm_num at h
  exact h

private lemma integral_pow_six_stdGaussian_sic2 : ∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1 = 15 := by
  have h := integral_pow_succ_succ_stdGaussian_sic2 4
  rw [integral_pow_four_stdGaussian_sic2] at h
  norm_num at h
  exact h

private lemma integral_odd_pow_stdGaussian_sic2 (k : ℕ) :
    ∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : ∫ z : ℝ, (-z) ^ (2 * k + 1) ∂gaussianReal 0 1 =
      ∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1 := by
    calc ∫ z : ℝ, (-z) ^ (2 * k + 1) ∂gaussianReal 0 1
        = ∫ z : ℝ, z ^ (2 * k + 1) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ -z)) :=
          (integral_map measurable_neg.aemeasurable
            (measurable_id.pow_const _).aestronglyMeasurable).symm
      _ = ∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1 := by rw [hmap]
  have h2 : ∫ z : ℝ, (-z) ^ (2 * k + 1) ∂gaussianReal 0 1 =
      -(∫ z : ℝ, z ^ (2 * k + 1) ∂gaussianReal 0 1) := by
    simp_rw [Odd.neg_pow ⟨k, rfl⟩, integral_neg]
  linarith

/-! ### Exact induced output density under `iidGaussianCodebook` (`K_sic2 = 1`) -/

/-- When `X₂ ~ iidGaussianCodebook n₂ P_bar` passes through `p2pChannelKernel (awgnSingleKernel h₂)
id`, the induced output density equals `blockAwgnRefDensity n₂ h₂ P_bar`, so `K_sic2 = 1`. -/
theorem sic2_induced_output_eq_ref (n₂ : ℕ) {h₂ P_bar : ℝ} (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar)
    (y₂ : EuclideanSpace ℝ (Fin n₂)) :
    (∫ x₂, blockAwgnDensity n₂ h₂ x₂ y₂ ∂iidGaussianCodebook n₂ P_bar) =
      blockAwgnRefDensity n₂ h₂ P_bar y₂ := by
  have hv_pos : 0 < 1 + h₂ * P_bar := by positivity
  have hv_ne : Real.toNNReal (1 + h₂ * P_bar) ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have h1d : ∀ yᵢ : ℝ,
      (∫ xᵢ : ℝ, awgnDensity h₂ xᵢ yᵢ ∂gaussianReal 0 (Real.toNNReal P_bar)) =
        awgnRefDensity h₂ P_bar yᵢ := fun yᵢ ↦ by
    have hlaw : ((gaussianReal 0 (Real.toNNReal P_bar)).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ Real.sqrt h₂ * p.1 + p.2) =
        gaussianReal 0 (Real.toNNReal (1 + h₂ * P_bar)) := by
      have hm1 : (gaussianReal 0 (Real.toNNReal P_bar)).map (fun xᵢ ↦ Real.sqrt h₂ * xᵢ) =
          gaussianReal 0 (.mk (Real.sqrt h₂ ^ 2) (sq_nonneg _) * Real.toNNReal P_bar) := by
        simpa [mul_zero] using
          gaussianReal_map_const_mul (μ := 0) (v := Real.toNNReal P_bar) (Real.sqrt h₂)
      have hprod : ((gaussianReal 0 (Real.toNNReal P_bar)).prod (gaussianReal 0 1)).map
          (Prod.map (fun xᵢ ↦ Real.sqrt h₂ * xᵢ) id) =
          (gaussianReal 0 (.mk (Real.sqrt h₂ ^ 2) (sq_nonneg _) * Real.toNNReal P_bar)).prod
            (gaussianReal 0 1) := by
        rw [← Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id, hm1, Measure.map_id]
      have hcomp : (fun p : ℝ × ℝ ↦ Real.sqrt h₂ * p.1 + p.2) =
          (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (fun xᵢ ↦ Real.sqrt h₂ * xᵢ) id := by
        ext p; rfl
      rw [hcomp, ← Measure.map_map measurable_add (by fun_prop), hprod]
      change (gaussianReal 0 (.mk (Real.sqrt h₂ ^ 2) (sq_nonneg _) * Real.toNNReal P_bar)) ∗
          (gaussianReal 0 1) =
        gaussianReal 0 (Real.toNNReal (1 + h₂ * P_bar))
      rw [gaussianReal_conv_gaussianReal, zero_add]
      refine congrArg (gaussianReal 0) (NNReal.eq ?_)
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.sq_sqrt hh₂,
        Real.coe_toNNReal P_bar hP, Real.coe_toNNReal (1 + h₂ * P_bar) hv_pos.le]
      ring
    have hconv_cont : Continuous (fun y : ℝ ↦
        ∫ xᵢ : ℝ, awgnDensity h₂ xᵢ y ∂gaussianReal 0 (Real.toNNReal P_bar)) := by
      refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
      refine continuousAt_of_dominated (bound := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹) ?_ ?_
        (integrable_const _) ?_
      · exact Eventually.of_forall fun y ↦ by
          simp_rw [awgnDensity_def, gaussianPDFReal_def]
          exact Continuous.aestronglyMeasurable (by fun_prop)
      · exact Eventually.of_forall fun y ↦ Eventually.of_forall fun xᵢ ↦ by
          rw [awgnDensity_def, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
            gaussianPDFReal_def]
          simp only [NNReal.coe_one, mul_one]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
              (by norm_num)))
      · exact Eventually.of_forall fun xᵢ ↦ by
          simp_rw [awgnDensity_def, gaussianPDFReal_def]
          exact Continuous.continuousAt (by fun_prop)
    have href_cont : Continuous (fun y : ℝ ↦ awgnRefDensity h₂ P_bar y) := by
      simp_rw [awgnRefDensity_def, gaussianPDFReal_def]; fun_prop
    have hset_eq : ∀ s : Set ℝ, MeasurableSet s →
        (∫⁻ y in s, ENNReal.ofReal
          (∫ xᵢ : ℝ, awgnDensity h₂ xᵢ y ∂gaussianReal 0 (Real.toNNReal P_bar))) =
        (∫⁻ y in s, ENNReal.ofReal (awgnRefDensity h₂ P_bar y)) := fun s hs ↦ by
      have hLHS1 : (gaussianReal 0 (Real.toNNReal (1 + h₂ * P_bar))) s =
          ∫⁻ y in s, ENNReal.ofReal (awgnRefDensity h₂ P_bar y) := by
        rw [gaussianReal_of_var_ne_zero _ hv_ne, withDensity_apply _ hs]
        refine setLIntegral_congr_fun hs fun y _ ↦ ?_
        simp [gaussianPDF_def, awgnRefDensity_def]
      have hLHS2 : (gaussianReal 0 (Real.toNNReal (1 + h₂ * P_bar))) s =
          ∫⁻ xᵢ : ℝ, (gaussianReal (Real.sqrt h₂ * xᵢ) 1) s
            ∂gaussianReal 0 (Real.toNNReal P_bar) := by
        have hm_sum : Measurable (fun p : ℝ × ℝ ↦ Real.sqrt h₂ * p.1 + p.2) :=
          (measurable_const.mul measurable_fst).add measurable_snd
        rw [← hlaw, Measure.map_apply hm_sum hs, Measure.prod_apply (hs.preimage hm_sum)]
        refine lintegral_congr fun xᵢ ↦ ?_
        have hpre : Prod.mk xᵢ ⁻¹' ((fun p : ℝ × ℝ ↦ Real.sqrt h₂ * p.1 + p.2) ⁻¹' s) =
            (fun z ↦ Real.sqrt h₂ * xᵢ + z) ⁻¹' s := rfl
        rw [hpre, ← Measure.map_apply (measurable_const_add _) hs, gaussianReal_map_const_add,
          zero_add]
      have hLHS3 : (∫⁻ xᵢ : ℝ, (gaussianReal (Real.sqrt h₂ * xᵢ) 1) s
            ∂gaussianReal 0 (Real.toNNReal P_bar)) =
          ∫⁻ y in s, ENNReal.ofReal
            (∫ xᵢ : ℝ, awgnDensity h₂ xᵢ y ∂gaussianReal 0 (Real.toNNReal P_bar)) := by
        have hmeas_2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (awgnDensity h₂ p.1 p.2)) := by
          refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
          simp_rw [awgnDensity_def, gaussianPDFReal_def]; fun_prop
        have h1 : ∀ xᵢ : ℝ, (gaussianReal (Real.sqrt h₂ * xᵢ) 1) s =
            ∫⁻ y in s, ENNReal.ofReal (awgnDensity h₂ xᵢ y) := fun xᵢ ↦ by
          rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ hs]
          refine setLIntegral_congr_fun hs fun y _ ↦ ?_
          simp [gaussianPDF_def, awgnDensity_def]
        simp_rw [h1]
        rw [lintegral_lintegral_swap hmeas_2.aemeasurable]
        refine setLIntegral_congr_fun hs fun y _ ↦ ?_
        have hmeas_y : Measurable (fun xᵢ : ℝ ↦ awgnDensity h₂ xᵢ y) := by
          refine Continuous.measurable ?_
          simp_rw [awgnDensity_def, gaussianPDFReal_def]; fun_prop
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · refine Integrable.of_bound hmeas_y.aestronglyMeasurable ((Real.sqrt (2 * Real.pi))⁻¹)
              (Eventually.of_forall fun xᵢ ↦ by
            rw [awgnDensity_def, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
              gaussianPDFReal_def]
            simp only [NNReal.coe_one, mul_one]
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))))
        · exact Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _
      exact (hLHS1.symm.trans (hLHS2.trans hLHS3)).symm
    have hmeas_conv : Measurable (fun y : ℝ ↦ ENNReal.ofReal
        (∫ xᵢ : ℝ, awgnDensity h₂ xᵢ y ∂gaussianReal 0 (Real.toNNReal P_bar))) :=
      ENNReal.measurable_ofReal.comp hconv_cont.measurable
    have hmeas_ref : Measurable (fun y : ℝ ↦ ENNReal.ofReal (awgnRefDensity h₂ P_bar y)) :=
      ENNReal.measurable_ofReal.comp href_cont.measurable
    have hae := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hmeas_conv hmeas_ref
      fun s hs _ ↦ hset_eq s hs
    have hcont_eq := Measure.eq_of_ae_eq
      (hae.mono fun y hy ↦ by
        have hnn1 : 0 ≤ ∫ xᵢ : ℝ, awgnDensity h₂ xᵢ y ∂gaussianReal 0 (Real.toNNReal P_bar) :=
          integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _
        have hnn2 : 0 ≤ awgnRefDensity h₂ P_bar y := gaussianPDFReal_nonneg _ _ _
        exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hy)
      hconv_cont href_cont
    exact congrFun hcont_eq yᵢ
  have hcont : Continuous (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ blockAwgnDensity n₂ h₂ x₂ y₂) := by
    simp_rw [blockAwgnDensity_def, awgnDensity_def, gaussianPDFReal_def]; fun_prop
  rw [iidGaussianCodebook_def,
    integral_map (WithLp.measurable_toLp 2 _).aemeasurable hcont.aestronglyMeasurable]
  have hprod_eq : (fun w : Fin n₂ → ℝ ↦ blockAwgnDensity n₂ h₂ (WithLp.toLp 2 w) y₂) =
      fun w ↦ ∏ j : Fin n₂, awgnDensity h₂ (w j) (y₂ j) := by
    ext w; rw [blockAwgnDensity_def]
  rw [hprod_eq]
  have hf_int : ∀ j : Fin n₂,
      Integrable (fun xᵢ : ℝ ↦ awgnDensity h₂ xᵢ (y₂ j)) (gaussianReal 0 (Real.toNNReal P_bar)) :=
    fun j ↦ by
      have hmeas_j : Measurable (fun xᵢ : ℝ ↦ awgnDensity h₂ xᵢ (y₂ j)) := by
        refine Continuous.measurable ?_
        simp_rw [awgnDensity_def, gaussianPDFReal_def]; fun_prop
      refine Integrable.of_bound hmeas_j.aestronglyMeasurable ((Real.sqrt (2 * Real.pi))⁻¹)
        (Eventually.of_forall fun xᵢ ↦ by
          rw [awgnDensity_def, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
            gaussianPDFReal_def]
          simp only [NNReal.coe_one, mul_one]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))))
  have hf_meas : ∀ j : Fin n₂, AEStronglyMeasurable (fun xᵢ : ℝ ↦ awgnDensity h₂ xᵢ (y₂ j))
      (gaussianReal 0 (Real.toNNReal P_bar)) := fun j ↦ (hf_int j).aestronglyMeasurable
  have hpi_prod := integral_fintype_prod_eq_prod (ι := Fin n₂)
    (μ := fun _ ↦ gaussianReal 0 (Real.toNNReal P_bar))
    (f := fun j xᵢ ↦ awgnDensity h₂ xᵢ (y₂ j))
  change (∫ w : Fin n₂ → ℝ, ∏ j : Fin n₂, awgnDensity h₂ (w j) (y₂ j)
      ∂Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 (Real.toNNReal P_bar)) = _
  rw [hpi_prod, blockAwgnRefDensity_def]
  exact Finset.prod_congr rfl fun j _ ↦ h1d (y₂ j)

/-! ### Averaged Berry–Esseen outage and confusion bounds for SIC Phase 2 -/

/-- Explicit Berry–Esseen outage constant for User 2 SIC Phase 2 (i.i.d. Gaussian codebook of
average power `P_bar` over AWGN gain `h₂`), including the Gaussian moment bounds for
`(U, Z) ~ N(0, 1) × N(0, 1)`. -/
@[expose] def sic2OutageConst (h₂ P_bar : ℝ) : ℝ :=
  let S := h₂ * P_bar
  let A := Real.logb 2 (Real.exp 1) / (2 * (1 + S))
  let C₃ := 4 * A ^ 3 * (128 * S ^ ((3 : ℝ) / 2) + 30 * S ^ 3)
  27 * C₃ / (Real.sqrt (iidGaussianDisp S)) ^ 3

/-- Defining formula for `sic2OutageConst`. -/
theorem sic2OutageConst_def (h₂ P_bar : ℝ) :
    sic2OutageConst h₂ P_bar =
      27 * (4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P_bar))) ^ 3 *
          (128 * (h₂ * P_bar) ^ ((3 : ℝ) / 2) + 30 * (h₂ * P_bar) ^ 3)) /
        (Real.sqrt (iidGaussianDisp (h₂ * P_bar))) ^ 3 := rfl

/-- Nonnegativity of `sic2OutageConst`. -/
theorem sic2OutageConst_nonneg {h₂ P_bar : ℝ} (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar) :
    0 ≤ sic2OutageConst h₂ P_bar := by
  have hlog : 0 ≤ Real.logb 2 (Real.exp 1) :=
    (Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)).le
  rw [sic2OutageConst_def]
  positivity

/-- Explicit exponential-tail confusion constant `B₂` for User 2 SIC Phase 2. -/
@[expose] def sic2ConfusionConst (h₂ P_bar : ℝ) : ℝ :=
  2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (iidGaussianDisp (h₂ * P_bar))) +
    4 * sic2OutageConst h₂ P_bar

/-- Defining formula for `sic2ConfusionConst`. -/
theorem sic2ConfusionConst_def (h₂ P_bar : ℝ) :
    sic2ConfusionConst h₂ P_bar =
      2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (iidGaussianDisp (h₂ * P_bar))) +
        4 * sic2OutageConst h₂ P_bar := rfl

/-- Nonnegativity of `sic2ConfusionConst`. -/
theorem sic2ConfusionConst_nonneg {h₂ P_bar : ℝ} (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar) :
    0 ≤ sic2ConfusionConst h₂ P_bar := by
  have hc := sic2OutageConst_nonneg hh₂ hP
  rw [sic2ConfusionConst_def]
  positivity

/-- Averaged Berry–Esseen outage and confusion bounds for User 2 SIC Phase 2
(`X₂ ~ iidGaussianCodebook n₂ P_bar`) at rate dispersion `iidGaussianDisp (h₂ * P_bar)`
(`main.tex:249, 665`). -/
theorem sic2_outage_confusion_bounds {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {h₂ P_bar : ℝ}
    (hh₂ : 0 < h₂) (hP : 0 < P_bar) (γ : ℝ) (hγ : 0 < γ) :
    0 < iidGaussianDisp (h₂ * P_bar) ∧
      (∫ x₂, (p2pChannelKernel (awgnSingleKernel h₂) id x₂).real
          {y₂ | infoDensityBase2 (blockAwgnDensity n₂ h₂) (blockAwgnRefDensity n₂ h₂ P_bar)
            x₂ y₂ ≤ Real.logb 2 γ} ∂iidGaussianCodebook n₂ P_bar) ≤
        gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - Real.logb 2 γ) /
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) +
          sic2OutageConst h₂ P_bar / Real.sqrt n₂ ∧
      (∫ x₂, (blockAwgnRefMeasure n₂ h₂ P_bar).real
          {y₂ | Real.logb 2 γ < infoDensityBase2 (blockAwgnDensity n₂ h₂)
            (blockAwgnRefDensity n₂ h₂ P_bar) x₂ y₂} ∂iidGaussianCodebook n₂ P_bar) ≤
        sic2ConfusionConst h₂ P_bar / (γ * Real.sqrt n₂) := by
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hV_pos : 0 < iidGaussianDisp (h₂ * P_bar) := iidGaussianDisp_pos (mul_pos hh₂ hP)
  let S : ℝ := h₂ * P_bar
  have hS_pos : 0 < S := mul_pos hh₂ hP
  have h1S : 0 < 1 + S := by positivity
  let A : ℝ := Real.logb 2 (Real.exp 1) / (2 * (1 + S))
  have hA_pos : 0 < A := by positivity
  let P_X : Measure (EuclideanSpace ℝ (Fin n₂)) := iidGaussianCodebook n₂ P_bar
  let P_Z : Measure (EuclideanSpace ℝ (Fin n₂)) := stdGaussian (EuclideanSpace ℝ (Fin n₂))
  let P_xz : Measure (EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂)) := P_X.prod P_Z
  have : IsProbabilityMeasure P_X := isProbabilityMeasure_iidGaussianCodebook n₂ P_bar
  have : IsProbabilityMeasure P_Z := inferInstance
  have : IsProbabilityMeasure P_xz := inferInstance
  let μ_single : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let μ_Pi : Measure (Fin n₂ → ℝ × ℝ) := Measure.pi fun _ : Fin n₂ ↦ μ_single
  have : IsProbabilityMeasure μ_single := inferInstance
  have : IsProbabilityMeasure μ_Pi := inferInstance
  have hlaw_channel : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      p2pChannelKernel (awgnSingleKernel h₂) id x₂ =
        P_Z.map (fun z₂ : EuclideanSpace ℝ (Fin n₂) ↦
          WithLp.toLp 2 fun j : Fin n₂ ↦ Real.sqrt h₂ * x₂ j + z₂ j) := fun x₂ ↦ by
    rw [show P_Z = (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1).map (WithLp.toLp 2) from
        (map_pi_eq_stdGaussian (ι := Fin n₂)).symm,
      Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hprod_map : (Measure.pi fun j : Fin n₂ ↦
        (awgnSingleKernel h₂).comap (fun x' : EuclideanSpace ℝ (Fin n₂) ↦ x' (id j))
          ((measurable_pi_apply (id j)).comp (WithLp.measurable_ofLp 2 _)) x₂) =
        (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1).map
          (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦ Real.sqrt h₂ * x₂ j + w j) := by
      refine Measure.pi_eq fun t ht ↦ ?_
      have hmeas_shift : Measurable (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
          Real.sqrt h₂ * x₂ j + w j) :=
        measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
      rw [Measure.map_apply hmeas_shift (MeasurableSet.univ_pi ht)]
      have hpre_pi : (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
          Real.sqrt h₂ * x₂ j + w j) ⁻¹' Set.pi Set.univ t =
          Set.pi Set.univ (fun j : Fin n₂ ↦
            (fun z ↦ Real.sqrt h₂ * x₂ j + z) ⁻¹' t j) := by
        ext w; simp [Set.mem_pi]
      rw [hpre_pi, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Kernel.comap_apply, awgnSingleKernel_apply,
        ← Measure.map_apply (measurable_const_add _) (ht j), gaussianReal_map_const_add, zero_add]
      rfl
    have hshift_meas : Measurable (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
        Real.sqrt h₂ * x₂ j + w j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
    rw [p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
      kernelPi_apply, hprod_map, Measure.map_map (WithLp.measurable_toLp 2 _) hshift_meas]
    rfl
  let Φ : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) :=
    fun p ↦ (p.1, WithLp.toLp 2 fun j : Fin n₂ ↦ Real.sqrt h₂ * p.1 j + p.2 j)
  have hΦ_meas : Measurable Φ :=
    measurable_fst.prodMk ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_const.mul ((measurable_pi_apply j).comp
        ((WithLp.measurable_ofLp 2 _).comp measurable_fst))).add
        ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))))
  have hlaw_eval : ∀ (g : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) → ℝ) (B : ℝ),
      Measurable g → (∀ q, ‖g q‖ ≤ B) →
      (∫ x₂, (∫ y₂, g (x₂, y₂) ∂p2pChannelKernel (awgnSingleKernel h₂) id x₂) ∂P_X) =
        ∫ p, g (Φ p) ∂P_xz := fun g B hg hB ↦ by
    have hint : Integrable (fun p ↦ g (Φ p)) P_xz :=
      Integrable.of_bound (hg.comp hΦ_meas).aestronglyMeasurable B
        (Eventually.of_forall fun p ↦ hB _)
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ ?_)
    have hmap_x : Measurable (fun z₂ : EuclideanSpace ℝ (Fin n₂) ↦
        WithLp.toLp 2 fun j : Fin n₂ ↦ Real.sqrt h₂ * x₂ j + z₂ j) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        measurable_const.add ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
    have hg_x : Measurable (fun y₂ ↦ g (x₂, y₂)) := hg.comp (measurable_const.prodMk measurable_id)
    dsimp only
    rw [hlaw_channel x₂, integral_map hmap_x.aemeasurable hg_x.aestronglyMeasurable]
  let ψ_xz : (Fin n₂ → ℝ × ℝ) → EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) :=
    fun w ↦ (WithLp.toLp 2 fun j : Fin n₂ ↦ Real.sqrt P_bar * (w j).1,
             WithLp.toLp 2 fun j : Fin n₂ ↦ (w j).2)
  have hψ_meas : Measurable ψ_xz :=
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      measurable_const.mul (measurable_fst.comp (measurable_pi_apply j)))).prodMk
      ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        measurable_snd.comp (measurable_pi_apply j)))
  have hmap_pair : μ_Pi.map ψ_xz = P_xz := by
    let pairPi : (Fin n₂ → ℝ) × (Fin n₂ → ℝ) ≃ᵐ (Fin n₂ → ℝ × ℝ) :=
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n₂)).symm
    have hpair_eq : ((Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1)).map pairPi = μ_Pi :=
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n₂)
        (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)).symm.map_eq
    have hcomp_eq : ψ_xz ∘ pairPi =
        Prod.map (fun u : Fin n₂ → ℝ ↦ WithLp.toLp 2 fun j ↦ Real.sqrt P_bar * u j)
          (WithLp.toLp 2) := by
      ext p j <;> rfl
    have hm1 : (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1).map
        (fun u : Fin n₂ → ℝ ↦ WithLp.toLp 2 fun j ↦ Real.sqrt P_bar * u j) = P_X := by
      let sc : (Fin n₂ → ℝ) → (Fin n₂ → ℝ) := fun u j ↦ Real.sqrt P_bar * u j
      have hsc_meas : Measurable sc :=
        measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)
      have hscale : (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1).map sc =
          Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 (Real.toNNReal P_bar) := by
        rw [Measure.pi_map_pi (f := fun (_ : Fin n₂) (u : ℝ) ↦ Real.sqrt P_bar * u)
          fun _ ↦ (measurable_const_mul _).aemeasurable]
        refine congrArg Measure.pi (funext fun j ↦ ?_)
        rw [gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt P_bar), mul_zero, mul_one]
        exact congrArg (gaussianReal 0) (NNReal.eq (by
          simp [Real.sq_sqrt hP.le, Real.coe_toNNReal P_bar hP.le]))
      have hm_comp : (fun u : Fin n₂ → ℝ ↦ WithLp.toLp 2 fun j ↦ Real.sqrt P_bar * u j) =
          (WithLp.toLp 2) ∘ sc := rfl
      rw [hm_comp, ← Measure.map_map (WithLp.measurable_toLp 2 _) hsc_meas, hscale,
        ← iidGaussianCodebook_def]
    have hm1_meas : Measurable
        (fun u : Fin n₂ → ℝ ↦ WithLp.toLp 2 fun j ↦ Real.sqrt P_bar * u j) :=
      (WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j))
    rw [← hpair_eq, Measure.map_map hψ_meas pairPi.measurable, hcomp_eq,
      ← Measure.map_prod_map _ _ hm1_meas (WithLp.measurable_toLp 2 _), hm1, map_pi_eq_stdGaussian]
  let f₁ : ℝ × ℝ → ℝ := fun q ↦
    awgnSingleInfoDensity h₂ P_bar (Real.sqrt P_bar * q.1)
      (Real.sqrt h₂ * (Real.sqrt P_bar * q.1) + q.2)
  have hf₁_meas : Measurable f₁ := by
    have heq : f₁ = fun q ↦ gaussianCap S +
        A * (2 * Real.sqrt S * q.1 * q.2 + S * (q.1 ^ 2 - q.2 ^ 2)) := by
      ext q
      dsimp only [f₁, S, A]
      rw [awgnSingleInfoDensity_eq hh₂.le hP.le]
      have hsq : Real.sqrt h₂ * Real.sqrt P_bar = Real.sqrt (h₂ * P_bar) :=
        (Real.sqrt_mul hh₂.le P_bar).symm
      have hsqP : Real.sqrt P_bar ^ 2 = P_bar := Real.sq_sqrt hP.le
      calc gaussianCap (h₂ * P_bar) +
            Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P_bar)) *
              (h₂ * (Real.sqrt P_bar * q.1) ^ 2 +
                2 * Real.sqrt h₂ * (Real.sqrt P_bar * q.1) * q.2 -
                h₂ * P_bar * q.2 ^ 2)
          = gaussianCap (h₂ * P_bar) +
              Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P_bar)) *
                (2 * (Real.sqrt h₂ * Real.sqrt P_bar) * q.1 * q.2 +
                  h₂ * (Real.sqrt P_bar ^ 2 * q.1 ^ 2 - P_bar * q.2 ^ 2)) := by ring
        _ = gaussianCap (h₂ * P_bar) +
              Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P_bar)) *
                (2 * Real.sqrt (h₂ * P_bar) * q.1 * q.2 + h₂ * P_bar * (q.1 ^ 2 - q.2 ^ 2)) := by
            rw [hsq, hsqP]; ring
    rw [heq]
    fun_prop
  have hf₁_eq : ∀ q : ℝ × ℝ, f₁ q =
      gaussianCap S + A * (2 * Real.sqrt S * q.1 * q.2 + S * (q.1 ^ 2 - q.2 ^ 2)) := by
    intro q
    dsimp only [f₁, S, A]
    rw [awgnSingleInfoDensity_eq hh₂.le hP.le]
    have hsq : Real.sqrt h₂ * Real.sqrt P_bar = Real.sqrt (h₂ * P_bar) :=
      (Real.sqrt_mul hh₂.le P_bar).symm
    have hsqP : Real.sqrt P_bar ^ 2 = P_bar := Real.sq_sqrt hP.le
    calc gaussianCap (h₂ * P_bar) +
          Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P_bar)) *
            (h₂ * (Real.sqrt P_bar * q.1) ^ 2 +
              2 * Real.sqrt h₂ * (Real.sqrt P_bar * q.1) * q.2 -
              h₂ * P_bar * q.2 ^ 2)
        = gaussianCap (h₂ * P_bar) +
            Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P_bar)) *
              (2 * (Real.sqrt h₂ * Real.sqrt P_bar) * q.1 * q.2 +
                h₂ * (Real.sqrt P_bar ^ 2 * q.1 ^ 2 - P_bar * q.2 ^ 2)) := by ring
      _ = _ := by rw [hsq, hsqP]; ring
  have hint_prod_pow : ∀ (a b : ℕ),
      Integrable (fun q : ℝ × ℝ ↦ q.1 ^ a * q.2 ^ b) μ_single ∧
      (∫ q : ℝ × ℝ, q.1 ^ a * q.2 ^ b ∂μ_single) =
        (∫ u : ℝ, u ^ a ∂gaussianReal 0 1) * (∫ z : ℝ, z ^ b ∂gaussianReal 0 1) :=
    fun a b ↦
      ⟨(integrable_pow_stdGaussian_sic2 a).mul_prod (integrable_pow_stdGaussian_sic2 b),
        integral_prod_mul (f := fun u : ℝ ↦ u ^ a) (g := fun z : ℝ ↦ z ^ b)⟩
  have hmean_f₁ : ∫ q : ℝ × ℝ, f₁ q ∂μ_single = gaussianCap S := by
    simp_rw [hf₁_eq]
    have h1 : Integrable (fun q : ℝ × ℝ ↦ q.1 * q.2) μ_single := by
      simpa using (hint_prod_pow 1 1).1
    have h2 : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2) μ_single := by
      simpa using (hint_prod_pow 2 0).1
    have h3 : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) μ_single := by
      simpa using (hint_prod_pow 0 2).1
    have hint_lin : Integrable (fun q : ℝ × ℝ ↦
        A * (2 * Real.sqrt S * (q.1 * q.2) + S * (q.1 ^ 2 - q.2 ^ 2))) μ_single :=
      ((h1.const_mul (2 * Real.sqrt S)).add ((h2.sub h3).const_mul S)).const_mul A
    have heq_f : (fun q : ℝ × ℝ ↦ gaussianCap S +
        A * (2 * Real.sqrt S * q.1 * q.2 + S * (q.1 ^ 2 - q.2 ^ 2))) =
        fun q ↦ gaussianCap S +
          A * (2 * Real.sqrt S * (q.1 * q.2) + S * (q.1 ^ 2 - q.2 ^ 2)) := by
      ext q; ring
    rw [heq_f,
      integral_add (f := fun _ : ℝ × ℝ ↦ gaussianCap S)
        (g := fun q : ℝ × ℝ ↦ A * (2 * Real.sqrt S * (q.1 * q.2) + S * (q.1 ^ 2 - q.2 ^ 2)))
        (integrable_const _) hint_lin,
      integral_const, show μ_single.real univ = 1 by simp [measureReal_def], one_smul,
      integral_const_mul,
      integral_add (f := fun q : ℝ × ℝ ↦ 2 * Real.sqrt S * (q.1 * q.2))
        (g := fun q : ℝ × ℝ ↦ S * (q.1 ^ 2 - q.2 ^ 2))
        (h1.const_mul _) ((h2.sub h3).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sub (f := fun q : ℝ × ℝ ↦ q.1 ^ 2) (g := fun q : ℝ × ℝ ↦ q.2 ^ 2) h2 h3]
    have h11 : ∫ q : ℝ × ℝ, q.1 * q.2 ∂μ_single = 0 := by
      have := (hint_prod_pow 1 1).2
      simp only [pow_one, integral_id_gaussianReal, mul_zero] at this
      exact this
    have h20 : ∫ q : ℝ × ℝ, q.1 ^ 2 ∂μ_single = 1 := by
      have := (hint_prod_pow 2 0).2
      have huniv : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
      simp only [pow_zero, mul_one, integral_const, huniv, one_smul,
        integral_sq_stdGaussian_sic2] at this
      exact this
    have h02 : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂μ_single = 1 := by
      have := (hint_prod_pow 0 2).2
      have huniv : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
      simp only [pow_zero, one_mul, integral_const, huniv, one_smul,
        integral_sq_stdGaussian_sic2] at this
      exact this
    rw [h11, h20, h02]
    ring
  have hvar_f₁ : ∫ q : ℝ × ℝ, (f₁ q - gaussianCap S) ^ 2 ∂μ_single = iidGaussianDisp S := by
    have heq_sq : (fun q : ℝ × ℝ ↦ (f₁ q - gaussianCap S) ^ 2) = fun q ↦
        A ^ 2 * (4 * S * (q.1 ^ 2 * q.2 ^ 2) +
          4 * (S * Real.sqrt S) * (q.1 ^ 3 * q.2 ^ 1 - q.1 ^ 1 * q.2 ^ 3) +
          S ^ 2 * (q.1 ^ 4 * q.2 ^ 0 - 2 * (q.1 ^ 2 * q.2 ^ 2) + q.1 ^ 0 * q.2 ^ 4)) := by
      ext q
      rw [hf₁_eq q]
      have hsqS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
      calc (gaussianCap S +
              A * (2 * Real.sqrt S * q.1 * q.2 + S * (q.1 ^ 2 - q.2 ^ 2)) - gaussianCap S) ^ 2
          = A ^ 2 * (4 * Real.sqrt S ^ 2 * q.1 ^ 2 * q.2 ^ 2 +
              4 * (S * Real.sqrt S) * (q.1 ^ 3 * q.2 ^ 1 - q.1 ^ 1 * q.2 ^ 3) +
              S ^ 2 * (q.1 ^ 4 * q.2 ^ 0 - 2 * (q.1 ^ 2 * q.2 ^ 2) + q.1 ^ 0 * q.2 ^ 4)) := by
            ring
        _ = _ := by rw [hsqS]; ring
    rw [heq_sq, integral_const_mul]
    have i22 := (hint_prod_pow 2 2).1
    have i31 := (hint_prod_pow 3 1).1
    have i13 := (hint_prod_pow 1 3).1
    have i40 := (hint_prod_pow 4 0).1
    have i04 := (hint_prod_pow 0 4).1
    have it1 : Integrable (fun q : ℝ × ℝ ↦ 4 * S * (q.1 ^ 2 * q.2 ^ 2)) μ_single :=
      i22.const_mul _
    have it2 : Integrable (fun q : ℝ × ℝ ↦
        4 * (S * Real.sqrt S) * (q.1 ^ 3 * q.2 ^ 1 - q.1 ^ 1 * q.2 ^ 3)) μ_single :=
      (i31.sub i13).const_mul _
    have it3 : Integrable (fun q : ℝ × ℝ ↦
        S ^ 2 * (q.1 ^ 4 * q.2 ^ 0 - 2 * (q.1 ^ 2 * q.2 ^ 2) + q.1 ^ 0 * q.2 ^ 4)) μ_single :=
      ((i40.sub (i22.const_mul 2)).add i04).const_mul _
    rw [integral_add
        (f := fun q : ℝ × ℝ ↦
          4 * S * (q.1 ^ 2 * q.2 ^ 2) +
            4 * (S * Real.sqrt S) * (q.1 ^ 3 * q.2 ^ 1 - q.1 ^ 1 * q.2 ^ 3))
        (g := fun q : ℝ × ℝ ↦
          S ^ 2 * (q.1 ^ 4 * q.2 ^ 0 - 2 * (q.1 ^ 2 * q.2 ^ 2) + q.1 ^ 0 * q.2 ^ 4))
        (it1.add it2) it3,
      integral_add (f := fun q : ℝ × ℝ ↦ 4 * S * (q.1 ^ 2 * q.2 ^ 2))
        (g := fun q : ℝ × ℝ ↦ 4 * (S * Real.sqrt S) * (q.1 ^ 3 * q.2 ^ 1 - q.1 ^ 1 * q.2 ^ 3))
        it1 it2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (f := fun q : ℝ × ℝ ↦ q.1 ^ 3 * q.2 ^ 1)
        (g := fun q : ℝ × ℝ ↦ q.1 ^ 1 * q.2 ^ 3) i31 i13,
      integral_add (f := fun q : ℝ × ℝ ↦ q.1 ^ 4 * q.2 ^ 0 - 2 * (q.1 ^ 2 * q.2 ^ 2))
        (g := fun q : ℝ × ℝ ↦ q.1 ^ 0 * q.2 ^ 4) (i40.sub (i22.const_mul 2)) i04,
      integral_sub (f := fun q : ℝ × ℝ ↦ q.1 ^ 4 * q.2 ^ 0)
        (g := fun q : ℝ × ℝ ↦ 2 * (q.1 ^ 2 * q.2 ^ 2)) i40 (i22.const_mul 2),
      integral_const_mul,
      (hint_prod_pow 2 2).2, (hint_prod_pow 3 1).2, (hint_prod_pow 1 3).2,
      (hint_prod_pow 4 0).2, (hint_prod_pow 0 4).2]
    have huniv : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by
      have h : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
      simp [integral_const, h]
    have h0_1 : ∫ z : ℝ, z ^ 1 ∂gaussianReal 0 1 = 0 := by
      simp
    have h0_3 : ∫ z : ℝ, z ^ 3 ∂gaussianReal 0 1 = 0 := by
      simpa using integral_odd_pow_stdGaussian_sic2 1
    simp only [pow_zero, huniv, mul_one, one_mul, integral_sq_stdGaussian_sic2,
      integral_pow_four_stdGaussian_sic2, h0_1, h0_3, mul_zero, sub_zero]
    rw [iidGaussianDisp_def]
    dsimp only [A]
    field_simp [h1S.ne']
    ring
  let C₃ : ℝ := 4 * A ^ 3 * (128 * S ^ ((3 : ℝ) / 2) + 30 * S ^ 3)
  have h3_f₁ : Integrable (fun q : ℝ × ℝ ↦ |f₁ q - gaussianCap S| ^ 3) μ_single ∧
      (∫ q : ℝ × ℝ, |f₁ q - gaussianCap S| ^ 3 ∂μ_single) ≤ C₃ := by
    have hbound : ∀ q : ℝ × ℝ, |f₁ q - gaussianCap S| ^ 3 ≤
        4 * A ^ 3 * (8 * S ^ ((3 : ℝ) / 2) * ((1 + q.1 ^ 4) * (1 + q.2 ^ 4)) +
          S ^ 3 * (q.1 ^ 6 * q.2 ^ 0 + q.1 ^ 0 * q.2 ^ 6)) := fun q ↦ by
      rw [hf₁_eq q, add_sub_cancel_left, abs_mul, abs_of_nonneg hA_pos.le, mul_pow]
      have htri : |2 * Real.sqrt S * q.1 * q.2 + S * (q.1 ^ 2 - q.2 ^ 2)| ^ 3 ≤
          4 * (|2 * Real.sqrt S * q.1 * q.2| ^ 3 + |S * (q.1 ^ 2 - q.2 ^ 2)| ^ 3) := by
        let a := 2 * Real.sqrt S * q.1 * q.2
        let b := S * (q.1 ^ 2 - q.2 ^ 2)
        calc |a + b| ^ 3 ≤ (|a| + |b|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 3
          _ ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
              nlinarith [sq_nonneg (|a| - |b|), abs_nonneg a, abs_nonneg b]
      have hpow3_S : (Real.sqrt S) ^ 3 = S ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
        norm_num
      have hcube_le : ∀ z : ℝ, |z| ^ 3 ≤ 1 + z ^ 4 := fun z ↦ by
        by_cases hz : |z| ≤ 1
        · linarith [pow_le_one₀ (n := 3) (abs_nonneg z) hz, show 0 ≤ z ^ 4 by positivity]
        · push Not at hz
          have habs4 : |z| ^ 4 = z ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          nlinarith [sq_nonneg (|z| - 1), abs_nonneg z]
      have hu3 : |2 * Real.sqrt S * q.1 * q.2| ^ 3 ≤
          8 * S ^ ((3 : ℝ) / 2) * ((1 + q.1 ^ 4) * (1 + q.2 ^ 4)) := by
        have h1 : |2 * Real.sqrt S * q.1 * q.2| ^ 3 =
            8 * (Real.sqrt S) ^ 3 * (|q.1| ^ 3 * |q.2| ^ 3) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
            abs_of_nonneg (Real.sqrt_nonneg S)]
          ring
        rw [h1, hpow3_S]
        have hmul3 : |q.1| ^ 3 * |q.2| ^ 3 ≤ (1 + q.1 ^ 4) * (1 + q.2 ^ 4) :=
          mul_le_mul (hcube_le q.1) (hcube_le q.2) (by positivity) (by positivity)
        gcongr
      have hv3 : |S * (q.1 ^ 2 - q.2 ^ 2)| ^ 3 ≤
          S ^ 3 * (q.1 ^ 6 * q.2 ^ 0 + q.1 ^ 0 * q.2 ^ 6) := by
        rw [abs_mul, abs_of_nonneg hS_pos.le, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hS_pos.le 3)
        simp only [pow_zero, mul_one, one_mul]
        by_cases hle : q.2 ^ 2 ≤ q.1 ^ 2
        · have habs : |q.1 ^ 2 - q.2 ^ 2| ≤ q.1 ^ 2 := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [sq_nonneg q.2]
          calc |q.1 ^ 2 - q.2 ^ 2| ^ 3 ≤ (q.1 ^ 2) ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 3
            _ = q.1 ^ 6 := by ring
            _ ≤ q.1 ^ 6 + q.2 ^ 6 := le_add_of_nonneg_right (by positivity)
        · push Not at hle
          have habs : |q.1 ^ 2 - q.2 ^ 2| ≤ q.2 ^ 2 := by
            rw [abs_of_neg (sub_neg.mpr hle)]
            linarith [sq_nonneg q.1]
          calc |q.1 ^ 2 - q.2 ^ 2| ^ 3 ≤ (q.2 ^ 2) ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 3
            _ = q.2 ^ 6 := by ring
            _ ≤ q.1 ^ 6 + q.2 ^ 6 := le_add_of_nonneg_left (by positivity)
      calc A ^ 3 * |2 * Real.sqrt S * q.1 * q.2 + S * (q.1 ^ 2 - q.2 ^ 2)| ^ 3
          ≤ A ^ 3 * (4 * (|2 * Real.sqrt S * q.1 * q.2| ^ 3 + |S * (q.1 ^ 2 - q.2 ^ 2)| ^ 3)) :=
            mul_le_mul_of_nonneg_left htri (pow_nonneg hA_pos.le 3)
        _ ≤ A ^ 3 * (4 * (8 * S ^ ((3 : ℝ) / 2) * ((1 + q.1 ^ 4) * (1 + q.2 ^ 4)) +
              S ^ 3 * (q.1 ^ 6 * q.2 ^ 0 + q.1 ^ 0 * q.2 ^ 6))) := by gcongr
        _ = _ := by ring
    have hint_g1 : Integrable (fun q : ℝ × ℝ ↦ (1 + q.1 ^ 4) * (1 + q.2 ^ 4)) μ_single :=
      ((integrable_const (1 : ℝ)).add (integrable_pow_stdGaussian_sic2 4)).mul_prod
        ((integrable_const (1 : ℝ)).add (integrable_pow_stdGaussian_sic2 4))
    have hint_rhs : Integrable (fun q : ℝ × ℝ ↦
        4 * A ^ 3 * (8 * S ^ ((3 : ℝ) / 2) * ((1 + q.1 ^ 4) * (1 + q.2 ^ 4)) +
          S ^ 3 * (q.1 ^ 6 * q.2 ^ 0 + q.1 ^ 0 * q.2 ^ 6))) μ_single :=
      ((hint_g1.const_mul _).add
        (((hint_prod_pow 6 0).1.add (hint_prod_pow 0 6).1).const_mul _)).const_mul _
    have hint_lhs : Integrable (fun q : ℝ × ℝ ↦ |f₁ q - gaussianCap S| ^ 3) μ_single := by
      refine Integrable.mono' hint_rhs
        ((hf₁_meas.sub_const _).norm.pow_const 3).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound q
    refine ⟨hint_lhs, ?_⟩
    calc ∫ q : ℝ × ℝ, |f₁ q - gaussianCap S| ^ 3 ∂μ_single
        ≤ ∫ q : ℝ × ℝ, 4 * A ^ 3 * (8 * S ^ ((3 : ℝ) / 2) * ((1 + q.1 ^ 4) * (1 + q.2 ^ 4)) +
            S ^ 3 * (q.1 ^ 6 * q.2 ^ 0 + q.1 ^ 0 * q.2 ^ 6)) ∂μ_single :=
          integral_mono hint_lhs hint_rhs hbound
      _ = 4 * A ^ 3 * (8 * S ^ ((3 : ℝ) / 2) * ((1 + 3) * (1 + 3)) +
            S ^ 3 * (15 + 15)) := by
          rw [integral_const_mul,
            integral_add
              (f := fun q : ℝ × ℝ ↦ 8 * S ^ ((3 : ℝ) / 2) * ((1 + q.1 ^ 4) * (1 + q.2 ^ 4)))
              (g := fun q : ℝ × ℝ ↦ S ^ 3 * (q.1 ^ 6 * q.2 ^ 0 + q.1 ^ 0 * q.2 ^ 6))
              (hint_g1.const_mul _)
              (((hint_prod_pow 6 0).1.add (hint_prod_pow 0 6).1).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_add (f := fun q : ℝ × ℝ ↦ q.1 ^ 6 * q.2 ^ 0)
              (g := fun q : ℝ × ℝ ↦ q.1 ^ 0 * q.2 ^ 6)
              (hint_prod_pow 6 0).1 (hint_prod_pow 0 6).1,
            integral_prod_mul (f := fun u : ℝ ↦ 1 + u ^ 4) (g := fun z : ℝ ↦ 1 + z ^ 4),
            (hint_prod_pow 6 0).2, (hint_prod_pow 0 6).2]
          have h14 : ∫ u : ℝ, (1 + u ^ 4) ∂gaussianReal 0 1 = 1 + 3 := by
            rw [integral_add (integrable_const 1) (integrable_pow_stdGaussian_sic2 4),
              integral_const, show (gaussianReal 0 1).real univ = 1 by simp [measureReal_def],
              one_smul, integral_pow_four_stdGaussian_sic2]
          have huniv : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by
            have h : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
            simp [integral_const, h]
          simp only [h14, pow_zero, huniv, mul_one, one_mul, integral_pow_six_stdGaussian_sic2]
      _ = C₃ := by dsimp only [C₃]; ring
  let Z : ℕ → (Fin n₂ → ℝ × ℝ) → ℝ := fun j w ↦
    if hj : j < n₂ then f₁ (w ⟨j, hj⟩) else 0
  have hmeas_Z : ∀ j, Measurable (Z j) := fun j ↦ by
    dsimp only [Z]
    split_ifs with hj
    · exact hf₁_meas.comp (measurable_pi_apply (⟨j, hj⟩ : Fin n₂))
    · exact measurable_const
  have hindZ : iIndepFun ((Finset.range n₂).restrict Z) μ_Pi := by
    have hcoord : iIndepFun (fun j : Fin n₂ ↦ fun w : Fin n₂ → ℝ × ℝ ↦ w j) μ_Pi :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    let emb : Finset.range n₂ ↪ Fin n₂ :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩
    have hsub := hcoord.precomp emb.injective
    have heq : (Finset.range n₂).restrict Z =
        fun j : Finset.range n₂ ↦ f₁ ∘ (fun w : Fin n₂ → ℝ × ℝ ↦ w (emb j)) := by
      ext j w
      have hj : j.1 < n₂ := Finset.mem_range.mp j.2
      have hemb : emb j = ⟨j.1, hj⟩ := rfl
      change Z j.1 w = f₁ (w (emb j))
      rw [hemb]; simp [Z, hj]
    rw [heq]
    exact hsub.comp _ fun _ ↦ hf₁_meas
  have hmean_j : ∀ j (hj : j < n₂), ∫ w, Z j w ∂μ_Pi = gaussianCap S := fun j hj ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n₂ ↦ μ_single) ⟨j, hj⟩
    have hcomp_eq : Z j = f₁ ∘ Function.eval ⟨j, hj⟩ := by ext w; simp [Z, hj]
    have hmap_int : ∫ q, f₁ q ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hf₁_meas.aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq, hmean_f₁]
  have hvar_j : ∀ j (hj : j < n₂), ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi =
      iidGaussianDisp S := fun j hj ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n₂ ↦ μ_single) ⟨j, hj⟩
    rw [hmean_j j hj]
    let f₂ : ℝ × ℝ → ℝ := fun q ↦ (f₁ q - gaussianCap S) ^ 2
    have hcomp_eq : (fun w : Fin n₂ → ℝ × ℝ ↦ (Z j w - gaussianCap S) ^ 2) =
        f₂ ∘ Function.eval ⟨j, hj⟩ := by
      ext w; simp [Z, hj, f₂]
    have hmap_int : ∫ q, f₂ q ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₂ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact ((hf₁_meas.sub_const _).pow_const 2).aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq, hvar_f₁]
  have h3_j : ∀ j < n₂, Integrable (fun w ↦ |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3) μ_Pi ∧
      (∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤ C₃ := fun j hj ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n₂ ↦ μ_single) ⟨j, hj⟩
    rw [hmean_j j hj]
    let g₁ : ℝ × ℝ → ℝ := fun q ↦ |f₁ q - gaussianCap S| ^ 3
    have hcomp_eq : (fun w : Fin n₂ → ℝ × ℝ ↦ |Z j w - gaussianCap S| ^ 3) =
        g₁ ∘ Function.eval ⟨j, hj⟩ := by
      ext w; simp [Z, hj, g₁]
    have hmap_int : ∫ q, g₁ q ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (g₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact h3_f₁.1.aestronglyMeasurable)
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]; exact hmp.integrable_comp_of_integrable h3_f₁.1
    · rw [hcomp_eq, ← hmap_int, hmp.map_eq]; exact h3_f₁.2
  let I_xy : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) → ℝ := fun q ↦
    infoDensityBase2 (blockAwgnDensity n₂ h₂) (blockAwgnRefDensity n₂ h₂ P_bar) q.1 q.2
  have hmeas_I_xy : Measurable I_xy := by
    have heq : I_xy = fun q : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        ∑ j : Fin n₂, awgnSingleInfoDensity h₂ P_bar (q.1 j) (q.2 j) := by
      ext ⟨x₂, y₂⟩; exact blockAwgn_infoDensity_eq_sum n₂ hh₂.le hP.le x₂ y₂
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hr_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        awgnDensity h₂ (q.1 j) (q.2 j) / awgnRefDensity h₂ P_bar (q.2 j)) := by
      have hden_ne : ∀ y : ℝ, awgnRefDensity h₂ P_bar y ≠ 0 := fun y ↦
        (gaussianPDFReal_pos 0 (Real.toNNReal (1 + h₂ * P_bar)) y
          (Real.toNNReal_pos.mpr h1S).ne').ne'
      simp_rw [awgnDensity_def, awgnRefDensity_def, gaussianPDFReal_def]
      refine Continuous.div ?_ ?_ fun q ↦ ?_
      · fun_prop
      · fun_prop
      · have h := hden_ne (q.2 j)
        simp_rw [awgnRefDensity_def, gaussianPDFReal_def] at h
        exact h
    simp_rw [awgnSingleInfoDensity_def, infoDensityBase2_def]
    exact (Real.measurable_log.comp hr_cont.measurable).div_const (Real.log 2)
  let I_xz : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) → ℝ := fun p ↦ I_xy (Φ p)
  have hmeas_I_xz : Measurable I_xz := hmeas_I_xy.comp hΦ_meas
  have hprob_eq : ∀ u_thr : ℝ, P_xz.real {p | I_xz p ≤ u_thr} =
      μ_Pi.real {w : Fin n₂ → ℝ × ℝ | (∑ j ∈ Finset.range n₂, Z j w) ≤ u_thr} := fun u_thr ↦ by
    rw [← hmap_pair, measureReal_def,
      Measure.map_apply hψ_meas (measurableSet_le hmeas_I_xz measurable_const), measureReal_def]
    congr 2
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum : I_xz (ψ_xz w) = ∑ j ∈ Finset.range n₂, Z j w := by
      change infoDensityBase2 (blockAwgnDensity n₂ h₂) (blockAwgnRefDensity n₂ h₂ P_bar)
          (ψ_xz w).1 (WithLp.toLp 2 fun j ↦ Real.sqrt h₂ * (ψ_xz w).1 j + (ψ_xz w).2 j) =
        ∑ j ∈ Finset.range n₂, Z j w
      rw [blockAwgn_infoDensity_eq_sum n₂ hh₂.le hP.le,
        ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Z j w) n₂]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Z, j.isLt, f₁, ψ_xz]
    rw [hsum]
  have hμ_eq : (∑ j ∈ Finset.range n₂, ∫ w, Z j w ∂μ_Pi) = (n₂ : ℝ) * gaussianCap (h₂ * P_bar) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun j : Fin n₂ ↦ hmean_j j.1 j.2]
    simp [S]
  have hV_eq : (∑ j ∈ Finset.range n₂, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi) =
      (n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun j : Fin n₂ ↦ hvar_j j.1 j.2]
    simp [S]
  have hV_pos' : 0 < ∑ j ∈ Finset.range n₂, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi := by
    rw [hV_eq]; exact mul_pos hn₂_pos hV_pos
  have hBE_rhs : 27 * (∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
      (Real.sqrt (∑ j ∈ Finset.range n₂, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 ≤
      sic2OutageConst h₂ P_bar / Real.sqrt n₂ := by
    have hsum3 : (∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤
        (n₂ : ℝ) * C₃ := by
      calc ∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi
          ≤ ∑ _j ∈ Finset.range n₂, C₃ := Finset.sum_le_sum fun j hj ↦
            (h3_j j (Finset.mem_range.mp hj)).2
        _ = (n₂ : ℝ) * C₃ := by simp
    have hden_eq : (Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) ^ 3 =
        ((n₂ : ℝ) * Real.sqrt n₂) * (Real.sqrt (iidGaussianDisp (h₂ * P_bar))) ^ 3 := by
      rw [Real.sqrt_mul hn₂_pos.le, mul_pow,
        show (Real.sqrt n₂) ^ 3 = (n₂ : ℝ) * Real.sqrt n₂ by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hn₂_pos.le]]
    rw [hV_eq]
    calc 27 * (∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
          (Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) ^ 3
        ≤ 27 * ((n₂ : ℝ) * C₃) /
            (Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar))) ^ 3 := by gcongr
      _ = sic2OutageConst h₂ P_bar / Real.sqrt n₂ := by
          rw [hden_eq, sic2OutageConst_def]
          dsimp only [C₃, S, A]
          field_simp [hn₂_pos.ne', (Real.sqrt_pos.mpr hn₂_pos).ne',
            (Real.sqrt_pos.mpr hV_pos).ne']
  have hCDF : ∀ u_thr : ℝ,
      |P_xz.real {p | I_xz p ≤ u_thr} -
        gaussianQ (((n₂ : ℝ) * gaussianCap (h₂ * P_bar) - u_thr) /
          Real.sqrt ((n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)))| ≤
      sic2OutageConst h₂ P_bar / Real.sqrt n₂ := fun u_thr ↦ by
    have hBE := berryEsseen_sum_le_bounds Z (fun j _ ↦ hmeas_Z j)
      hindZ (fun j hj ↦ (h3_j j hj).1) hV_pos' u_thr
    rw [hprob_eq u_thr]
    have hle := hBE.trans hBE_rhs
    rwa [hμ_eq, hV_eq] at hle
  refine ⟨hV_pos, ?_, ?_⟩
  · let g_out : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) → ℝ :=
      {q | I_xy q ≤ Real.logb 2 γ}.indicator (fun _ ↦ 1)
    have hE_meas : MeasurableSet {q | I_xy q ≤ Real.logb 2 γ} :=
      measurableSet_le hmeas_I_xy measurable_const
    have hg_meas : Measurable g_out := measurable_const.indicator hE_meas
    have hg_bd : ∀ q, ‖g_out q‖ ≤ 1 := fun q ↦ by
      dsimp only [g_out]
      by_cases hq : q ∈ {q | I_xy q ≤ Real.logb 2 γ} <;> simp [hq]
    have hint_lhs : (∫ x₂, (p2pChannelKernel (awgnSingleKernel h₂) id x₂).real
          {y₂ | I_xy (x₂, y₂) ≤ Real.logb 2 γ} ∂P_X) =
        P_xz.real {p | I_xz p ≤ Real.logb 2 γ} := by
      have hev := hlaw_eval g_out 1 hg_meas hg_bd
      have hlhs_eq : (∫ x₂, (∫ y₂, g_out (x₂, y₂)
            ∂p2pChannelKernel (awgnSingleKernel h₂) id x₂) ∂P_X) =
          ∫ x₂, (p2pChannelKernel (awgnSingleKernel h₂) id x₂).real
            {y₂ | I_xy (x₂, y₂) ≤ Real.logb 2 γ} ∂P_X := by
        refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ ?_)
        dsimp only
        have hSx : MeasurableSet
            {y₂ : EuclideanSpace ℝ (Fin n₂) | I_xy (x₂, y₂) ≤ Real.logb 2 γ} :=
          hE_meas.preimage (measurable_const.prodMk measurable_id)
        have hind_x : (fun y₂ ↦ g_out (x₂, y₂)) =
            {y₂ : EuclideanSpace ℝ (Fin n₂) | I_xy (x₂, y₂) ≤ Real.logb 2 γ}.indicator
              (fun _ ↦ 1) := by
          ext y₂; by_cases hy : I_xy (x₂, y₂) ≤ Real.logb 2 γ <;> simp [g_out, hy]
        rw [hind_x, integral_indicator hSx, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
      have hrhs_eq : (∫ p, g_out (Φ p) ∂P_xz) = P_xz.real {p | I_xz p ≤ Real.logb 2 γ} := by
        have hind_xz : (fun p ↦ g_out (Φ p)) =
            {p | I_xz p ≤ Real.logb 2 γ}.indicator (fun _ ↦ 1) := by
          ext p; by_cases hp : I_xz p ≤ Real.logb 2 γ <;> simp [g_out, I_xz, hp]
        rw [hind_xz, integral_indicator (measurableSet_le hmeas_I_xz measurable_const),
          setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      rw [← hlhs_eq, ← hrhs_eq]
      exact hev
    rw [hint_lhs]
    have h1 := (abs_sub_le_iff.mp (hCDF (Real.logb 2 γ))).1
    linarith
  · have : IsProbabilityMeasure (blockAwgnRefMeasure n₂ h₂ P_bar) := inferInstance
    have hv_ne : Real.toNNReal (1 + h₂ * P_bar) ≠ 0 := (Real.toNNReal_pos.mpr h1S).ne'
    have hE_meas : MeasurableSet {q | Real.logb 2 γ < I_xy q} :=
      measurableSet_lt measurable_const hmeas_I_xy
    let g_conf : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) → ℝ :=
      {q | Real.logb 2 γ < I_xy q}.indicator (fun q ↦ (2 : ℝ) ^ (-I_xy q))
    have hg_meas : Measurable g_conf :=
      ((Real.continuous_const_rpow (a := (2 : ℝ)) two_ne_zero).measurable.comp
        hmeas_I_xy.neg).indicator hE_meas
    have hg_bd : ∀ q, ‖g_conf q‖ ≤ 1 / γ := fun q ↦ by
      dsimp only [g_conf]
      by_cases hq : q ∈ {q | Real.logb 2 γ < I_xy q}
      · simp only [Set.indicator_of_mem hq, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
        calc (2 : ℝ) ^ (-I_xy q)
            ≤ (2 : ℝ) ^ (-Real.logb 2 γ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (le_of_lt hq))
          _ = 1 / γ := by
              rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hγ, one_div]
      · simp only [Set.indicator_of_notMem hq, norm_zero]
        positivity
    have hint_lhs : (∫ x₂, (blockAwgnRefMeasure n₂ h₂ P_bar).real
          {y₂ | Real.logb 2 γ < I_xy (x₂, y₂)} ∂P_X) =
        ∫ p in {p | Real.logb 2 γ < I_xz p}, (2 : ℝ) ^ (-I_xz p) ∂P_xz := by
      have hev := hlaw_eval g_conf (1 / γ) hg_meas hg_bd
      have hlhs_eq : (∫ x₂, (∫ y₂, g_conf (x₂, y₂)
            ∂p2pChannelKernel (awgnSingleKernel h₂) id x₂) ∂P_X) =
          ∫ x₂, (blockAwgnRefMeasure n₂ h₂ P_bar).real
            {y₂ | Real.logb 2 γ < I_xy (x₂, y₂)} ∂P_X := by
        refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ ?_)
        dsimp only
        have hSx : MeasurableSet
            {y₂ : EuclideanSpace ℝ (Fin n₂) | Real.logb 2 γ < I_xy (x₂, y₂)} :=
          hE_meas.preimage (measurable_const.prodMk measurable_id)
        have hind_x : (fun y₂ ↦ g_conf (x₂, y₂)) =
            {y₂ : EuclideanSpace ℝ (Fin n₂) | Real.logb 2 γ < I_xy (x₂, y₂)}.indicator
              (fun y₂ ↦ (2 : ℝ) ^ (-I_xy (x₂, y₂))) := by
          ext y₂; by_cases hy : Real.logb 2 γ < I_xy (x₂, y₂) <;> simp [g_conf, hy]
        rw [hind_x, integral_indicator hSx]
        exact setIntegral_two_rpow_neg_infoDensityBase2
          (p := blockAwgnDensity n₂ h₂) (q := blockAwgnRefDensity n₂ h₂ P_bar)
          (fun x' ↦ Finset.measurable_prod Finset.univ fun j _ ↦ by
            simp_rw [awgnDensity_def]
            exact (measurable_gaussianPDFReal _ _).comp
              ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
          (Finset.measurable_prod Finset.univ fun j _ ↦ by
            simp_rw [awgnRefDensity_def]
            exact (measurable_gaussianPDFReal _ _).comp
              ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
          (fun x' y₂ ↦ Finset.prod_pos fun j _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero)
          (fun y₂ ↦ Finset.prod_pos fun j _ ↦ gaussianPDFReal_pos _ _ _ hv_ne)
          (p2pChannelKernel_awgn_eq_withDensity n₂ h₂)
          (blockAwgnRefMeasure_eq_withDensity n₂ hh₂.le hP.le) x₂ hSx
      have hrhs_eq : (∫ p, g_conf (Φ p) ∂P_xz) =
          ∫ p in {p | Real.logb 2 γ < I_xz p}, (2 : ℝ) ^ (-I_xz p) ∂P_xz := by
        have hind_xz : (fun p ↦ g_conf (Φ p)) =
            {p | Real.logb 2 γ < I_xz p}.indicator (fun p ↦ (2 : ℝ) ^ (-I_xz p)) := by
          ext p; by_cases hp : Real.logb 2 γ < I_xz p <;> simp [g_conf, I_xz, hp]
        rw [hind_xz, integral_indicator (measurableSet_lt measurable_const hmeas_I_xz)]
      rw [← hlhs_eq, ← hrhs_eq]
      exact hev
    let μ := (n₂ : ℝ) * gaussianCap (h₂ * P_bar)
    let V := (n₂ : ℝ) * iidGaussianDisp (h₂ * P_bar)
    have hCDF' : ∀ u_thr : ℝ,
        |P_xz.real {p | I_xz p ≤ u_thr} - (1 - gaussianQ ((u_thr - μ) / Real.sqrt V))| ≤
          sic2OutageConst h₂ P_bar / Real.sqrt n₂ := fun u_thr ↦ by
      have hsym : 1 - gaussianQ ((u_thr - μ) / Real.sqrt V) =
          gaussianQ ((μ - u_thr) / Real.sqrt V) := by
        rw [show (u_thr - μ) / Real.sqrt V = -((μ - u_thr) / Real.sqrt V) by ring, gaussianQ_neg]
        ring
      rw [hsym]
      exact hCDF u_thr
    have hBE_tail := berryEsseen_exponential_tail_bound (P := P_xz) hmeas_I_xz
      (Real.sqrt_pos.mpr (mul_pos hn₂_pos hV_pos))
      (div_nonneg (sic2OutageConst_nonneg hh₂.le hP.le) (Real.sqrt_nonneg _))
      hCDF' (Real.logb 2 γ)
    have hrpow_t : (2 : ℝ) ^ (-Real.logb 2 γ) = 1 / γ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hγ, one_div]
    have hsqrt_V : Real.sqrt V = Real.sqrt n₂ * Real.sqrt (iidGaussianDisp (h₂ * P_bar)) :=
      Real.sqrt_mul hn₂_pos.le _
    rw [hint_lhs]
    calc ∫ p in {p | Real.logb 2 γ < I_xz p}, (2 : ℝ) ^ (-I_xz p) ∂P_xz
        ≤ (2 : ℝ) ^ (-Real.logb 2 γ) *
            (2 / (Real.sqrt (2 * Real.pi) * Real.sqrt V) +
              4 * (sic2OutageConst h₂ P_bar / Real.sqrt n₂)) := hBE_tail
      _ = sic2ConfusionConst h₂ P_bar / (γ * Real.sqrt n₂) := by
          rw [hrpow_t, hsqrt_V, sic2ConfusionConst_def]
          field_simp [hγ.ne', (Real.sqrt_pos.mpr hn₂_pos).ne',
            (Real.sqrt_pos.mpr hV_pos).ne', Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)]

end Papers.arxiv_2202_02110
