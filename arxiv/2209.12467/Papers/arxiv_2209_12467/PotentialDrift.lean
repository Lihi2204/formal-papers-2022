/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v1),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Papers.arxiv_2209_12467.InvarianceAndMartingale
public import Papers.arxiv_2209_12467.FirstOrderBounds
public import Papers.arxiv_2209_12467.LogProgressBounds
public import Papers.arxiv_2209_12467.SuccessProbability
public import Papers.arxiv_2209_12467.Potential

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Expected Potential Drift Bounds for the (1+1)-ES

Formalizes all-dimension (`0 < d`) integrability of logarithmic progress and potential increments
together with Corollary 3 (`cor:expected_potential_decrease`, L1490–1539; proof
`apdx:cor:expected_potential_decrease`, L3773–3906) of Morinaga, Fukuchi, Sakuma, and Akimoto
(`arXiv:2209.12467v1`).

## Main declarations
- `integrable_logProgress_of_pos`, `ae_esNext_fst_ne_zero`, `integrable_potential_next_sub`:
  all-dimension integrability of `logProgress` and one-step potential increments.
- `cor_expected_potential_decrease_step_small`, `cor_expected_potential_decrease_step_large`,
  `cor_expected_potential_decrease_step_reasonable`, `cor_expected_potential_decrease_step`:
  single-step Gaussian integral drift bounds (Eqs. 40–42).
- `cor_expected_potential_decrease_small`, `cor_expected_potential_decrease_large`,
  `cor_expected_potential_decrease_reasonable`, `cor_expected_potential_decrease`:
  `{ℱ_t}`-conditional expected potential drift bounds for the `(1+1)`-ES Markov chain.

## Source correspondence (`template.tex`, `arXiv:2209.12467v1`)
- Corollary 3 (`cor:expected_potential_decrease`, L1490–1539; proof
  `apdx:cor:expected_potential_decrease`, L3773–3906)

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Integrability of `logProgress` and Potential Steps for All `0 < d` -/

section IntegrabilityAllDim

private lemma integrable_abs_log_abs_affine_gaussianReal (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ |Real.log (|a + b * t|)|) (gaussianReal 0 1) := by
  have hmeas_f : Measurable (fun t : ℝ ↦ |Real.log (|a + b * t|)|) :=
    continuous_abs.measurable.comp (Real.measurable_log.comp (by fun_prop))
  have hpdf_lt : ∀ᵐ t : ℝ ∂volume, gaussianPDF 0 1 t < ⊤ := ae_of_all _ fun _ ↦ gaussianPDF_lt_top
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) hpdf_lt]
  simp_rw [toReal_gaussianPDF]
  let c : ℝ := -a / b; let K : Set ℝ := Set.Icc (c - 1) (c + 1)
  have hloc_log : IntegrableOn (fun u : ℝ ↦ |Real.log (|u|)|) (Set.Icc (-1 : ℝ) 1) volume := by
    have hlog := (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).1
    have hcc : IntegrableOn (fun u : ℝ ↦ ‖Real.log u‖) (Set.Icc (-1 : ℝ) 1) volume :=
      ((integrableOn_Icc_iff_integrableOn_Ioc (ha := by simp)).mpr hlog).norm
    exact hcc.congr_fun (fun u _ ↦ by simp [Real.norm_eq_abs]) measurableSet_Icc
  have haff_K : IntegrableOn (fun t : ℝ ↦ |Real.log (|t - c|)|) K volume := by
    have hpre : (fun t : ℝ ↦ t - c) ⁻¹' Set.Icc (-1 : ℝ) 1 = K := by
      ext t; simp only [K, Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← hpre]
    exact ((measurePreserving_sub_right (volume : Measure ℝ) c).integrableOn_comp_preimage
      (Homeomorph.subRight c).toMeasurableEquiv.measurableEmbedding).mpr hloc_log
  have hon_K : IntegrableOn (fun t : ℝ ↦ |Real.log (|a + b * t|)| * gaussianPDFReal 0 1 t) K
      volume := by
    have haff_K' : IntegrableOn (fun t : ℝ ↦ |Real.log (|a + b * t|)|) K volume := by
      refine ((integrableOn_const (C := |Real.log b|) (hs := measure_Icc_lt_top.ne)).add
        haff_K).mono'
        hmeas_f.aestronglyMeasurable.restrict (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
      by_cases htc : t - c = 0
      · have h0 : a + b * t = 0 := by
          rw [sub_eq_zero.mp htc]; dsimp only [c]; field_simp [hb.ne']; ring
        simp [h0, htc, abs_nonneg]
      · have heq : a + b * t = b * (t - c) := by dsimp only [c]; field_simp [hb.ne']; ring
        rw [heq, abs_mul, abs_of_pos hb, Real.log_mul hb.ne' (abs_pos.mpr htc).ne']
        exact abs_add_le _ _
    refine (haff_K'.const_mul (√(2 * Real.pi))⁻¹).mono'
      (hmeas_f.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable.restrict
      (ae_of_all _ fun t ↦ ?_)
    have hpdf_le : gaussianPDFReal 0 1 t ≤ (√(2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by have := sq_nonneg t; linarith))
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 t))]
    nlinarith [hpdf_le, abs_nonneg (Real.log (|a + b * t|))]
  have hon_Kc : IntegrableOn (fun t : ℝ ↦ |Real.log (|a + b * t|)| * gaussianPDFReal 0 1 t) Kᶜ
      volume := by
    have hg_g : Integrable (fun t : ℝ ↦ |Real.log b| + |a| / b + |t|) (gaussianReal 0 1) :=
      (integrable_const _).add (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) hpdf_lt] at hg_g
    simp_rw [toReal_gaussianPDF] at hg_g
    refine hg_g.integrableOn.mono'
      (hmeas_f.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 t))]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 t)
    have hdist : 1 < |t - c| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or] at ht
      rcases ht with h1 | h2
      · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
    have heq : a + b * t = b * (t - c) := by dsimp only [c]; field_simp [hb.ne']; ring
    have hab_ge : b ≤ |a + b * t| := by rw [heq, abs_mul, abs_of_pos hb]; nlinarith
    have hab_pos : 0 < |a + b * t| := hb.trans_le hab_ge
    have hlo : Real.log b ≤ Real.log (|a + b * t|) := Real.log_le_log hb hab_ge
    have hdiv : |a + b * t| / b ≤ 1 + |a| / b + |t| := by
      rw [div_le_iff₀ hb]
      have htri := abs_add_le a (b * t); rw [abs_mul, abs_of_pos hb] at htri
      have hcancel : |a| / b * b = |a| := div_mul_cancel₀ |a| hb.ne'
      nlinarith
    have hlog_div :=
      (Real.log_le_sub_one_of_pos (div_pos hab_pos hb)).trans (sub_le_sub_right hdiv 1)
    rw [Real.log_div hab_pos.ne' hb.ne'] at hlog_div
    have hneg_abs := neg_abs_le (Real.log b)
    have hle_abs := le_abs_self (Real.log b)
    have hda : 0 ≤ |a| / b := div_nonneg (abs_nonneg a) hb.le
    have hdt : 0 ≤ |t| := abs_nonneg t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← integrableOn_univ, ← Set.union_compl_self K, integrableOn_union]; exact ⟨hon_K, hon_Kc⟩

/-- Integrability of `logProgress f θ` under the standard Gaussian law for ALL `0 < d`,
`SatisfiesAsm1 L U f`, and `θ ∈ Θ_0` (via 1D coordinate projection, without requiring `3 < d`). -/
lemma integrable_logProgress_of_pos {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    Integrable (logProgress f θ) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hd := pos_of_mem_esStateZero hθ
  have hfm := hf.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ); have hσ := esSigma_pos θ
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hlaw : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₀) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h := hasLaw_inner_unit_stdGaussian (by simp [e₀] : ‖e₀‖ = 1)
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, e₀⟫_ℝ) = fun z ↦ z i₀ :=
      funext fun z ↦ by rw [real_inner_comm]; simp [e₀, EuclideanSpace.inner_single_left]
    rwa [heq] at h
  let a : ℝ := θ.1 i₀
  have hcomp : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ |Real.log (|a + esSigma θ * z i₀|)|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h1 := integrable_abs_log_abs_affine_gaussianReal a hσ; rw [← hlaw.map_eq] at h1
    exact (integrable_map_measure
      (continuous_abs.measurable.comp (Real.measurable_log.comp (by fun_prop))).aestronglyMeasurable
      hlaw.aemeasurable).mp h1
  refine ((integrable_const |Real.log (L / (2 * f θ.1))|).add (hcomp.const_mul 2)).mono'
    (measurable_logProgress hf.measurable θ).aestronglyMeasurable ?_
  have hae_coord : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)), a + esSigma θ * z i₀ ≠ 0 := by
    have hnull : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have hne : ∀ᵐ t : ℝ ∂gaussianReal 0 1, t ≠ -a / esSigma θ :=
      @Measure.ae_ne _ _ (gaussianReal 0 1) hnull (-a / esSigma θ)
    have hne' := (ae_map_iff hlaw.aemeasurable (measurableSet_singleton (-a / esSigma θ)).compl).mp
      (hlaw.map_eq.symm ▸ hne)
    filter_upwards [hne'] with z hz h0; apply hz; rw [Set.mem_singleton_iff]; field_simp [hσ.ne']
    linarith
  filter_upwards [ae_add_smul_ne_zero hd θ.1 hσ, hae_coord] with z hmz hcz
  rw [Real.norm_eq_abs, Pi.add_apply,
    logProgress_eq_min (hf.pos_of_ne_zero _ hmz) hfm, abs_of_nonpos (min_le_right _ _)]
  by_cases hle : f (θ.1 + esSigma θ • z) ≤ f θ.1
  · have hcoord_le : |a + esSigma θ * z i₀| ≤ ‖θ.1 + esSigma θ • z‖ := by
      simpa [a, Real.norm_eq_abs] using PiLp.norm_apply_le (θ.1 + esSigma θ • z) i₀
    have hpos_c : 0 < |a + esSigma θ * z i₀| := abs_pos.mpr hcz
    have hquad : L / (2 * f θ.1) * |a + esSigma θ * z i₀| ^ 2 ≤
        f (θ.1 + esSigma θ • z) / f θ.1 := by
      have hsq_le : |a + esSigma θ * z i₀| ^ 2 ≤ ‖θ.1 + esSigma θ • z‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcoord_le 2
      have h1 := hf.half_L_mul_norm_sq_le (θ.1 + esSigma θ • z); rw [le_div_iff₀ hfm]
      have h2 : L / (2 * f θ.1) * |a + esSigma θ * z i₀| ^ 2 * f θ.1 =
          L / 2 * |a + esSigma θ * z i₀| ^ 2 := by field_simp [hfm.ne']
      nlinarith [hf.L_pos]
    have hlog_ge : Real.log (L / (2 * f θ.1)) + 2 * Real.log (|a + esSigma θ * z i₀|) ≤
        Real.log (f (θ.1 + esSigma θ • z) / f θ.1) := by
      have h1 := Real.log_le_log (mul_pos (div_pos hf.L_pos (mul_pos two_pos hfm))
        (sq_pos_of_pos hpos_c)) hquad
      rwa [Real.log_mul (div_pos hf.L_pos (mul_pos two_pos hfm)).ne' (sq_pos_of_pos hpos_c).ne',
        Real.log_pow, Nat.cast_ofNat] at h1
    rw [min_eq_left (Real.log_nonpos (div_pos (hf.pos_of_ne_zero _ hmz) hfm).le
      ((div_le_one hfm).mpr hle))]
    linarith [neg_le_abs (Real.log (L / (2 * f θ.1))),
      neg_le_abs (Real.log (|a + esSigma θ * z i₀|))]
  · rw [min_eq_right (Real.log_nonneg ((one_le_div hfm).mpr (le_of_not_ge hle))), neg_zero]
    positivity

/-- Under `stdGaussian`, the next iterate mean from `θ ∈ Θ_0` is almost surely nonzero. -/
lemma ae_esNext_fst_ne_zero {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)), (esNext p f θ y).1 ≠ 0 := by
  filter_upwards [ae_add_smul_ne_zero (pos_of_mem_esStateZero hθ) θ.1 (esSigma_pos θ)] with y hy
  rw [esNext_fst]; split_ifs <;> [exact hy; exact mem_esStateZero.mp hθ]

/-- Integrability of `y ↦ V(esNext p f θ y) - V(θ)` under `stdGaussian` for ALL `0 < d`,
`f ∈ 𝒮_{d, L, U}`, and `θ ∈ Θ_0`. -/
lemma integrable_potential_next_sub {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ classS d L U) (p : ESParams) {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f)
    (hqHigh : qHigh ∈ intervalIqHigh p f qLow) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    Integrable (fun y ↦ potential p L f qLow qHigh (esNext p f θ y) -
        potential p L f qLow qHigh θ)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hf1 := (mem_classS.mp hf).1
  have hfm_ne := (hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)).ne'
  have hmeas : Measurable (fun y ↦ potential p L f qLow qHigh (esNext p f θ y) -
      potential p L f qLow qHigh θ) :=
    ((measurable_potential p L hf1.measurable qLow qHigh).comp
      ((measurable_esNext p hf1.measurable).comp (measurable_const.prodMk measurable_id))).sub
      measurable_const
  refine (((integrable_logProgress_of_pos hf1 hθ).abs.const_mul
      (1 + potentialV p L f qLow qHigh)).add
      (integrable_const (2 * potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown)))).mono'
      hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_esNext_fst_ne_zero p f hθ] with y hnext
  rw [Real.norm_eq_abs, Pi.add_apply]
  simpa only [log_esNext_div_eq_logProgress p hfm_ne y] using
    abs_potential_next_sub_le hf p hqLow hqHigh hθ hnext

end IntegrabilityAllDim

/-! ### Corollary 3 (`cor:expected_potential_decrease`): Expected Potential Drift Bounds -/

section Corollary3

variable {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma integral_potential_next_sub_le_of_step {d : ℕ} {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_meas : MeasurableSet A) {c₁ c₂ : ℝ}
    (hstep : ∀ y, (esNext p f θ y).1 ≠ 0 →
      potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ ≤
        potentialV p L f qLow qHigh * (c₁ * A.indicator (fun _ ↦ (1 : ℝ)) y - c₂)) :
    ∫ y, (potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      potentialV p L f qLow qHigh *
        (c₁ * (stdGaussian (EuclideanSpace ℝ (Fin d))).real A - c₂) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let rhs : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    potentialV p L f qLow qHigh * (c₁ * A.indicator (fun _ ↦ (1 : ℝ)) y - c₂)
  have hrhs_int : Integrable rhs μ :=
    (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul c₁ |>.sub
      (integrable_const c₂)).const_mul _
  have hae_le : (fun y ↦ potential p L f qLow qHigh (esNext p f θ y) -
      potential p L f qLow qHigh θ) ≤ᵐ[μ] rhs := by
    filter_upwards [ae_esNext_fst_ne_zero p f hθ] with y hnext using hstep y hnext
  have hrhs_val : ∫ y, rhs y ∂μ = potentialV p L f qLow qHigh * (c₁ * μ.real A - c₂) := by
    dsimp only [rhs]
    rw [integral_const_mul, integral_sub
      (((integrable_const (1 : ℝ)).indicator hA_meas).const_mul c₁) (integrable_const c₂),
      integral_const_mul, integral_indicator_const _ hA_meas, smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul]
  exact (integral_mono_ae (integrable_potential_next_sub hf p hqLow hqHigh hθ) hrhs_int
    hae_le).trans_eq hrhs_val

private lemma measurableSet_accept {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf1 : SatisfiesAsm1 L U f) (θ : ESState d) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) | f (θ.1 + esSigma θ • y) ≤ f θ.1} :=
  measurableSet_le (hf1.contDiff.continuous.comp
    (continuous_const.add (continuous_id.const_smul (esSigma θ)))).measurable measurable_const

/-- Single-step Gaussian integral form of **Corollary 3(i)** (`cor:expected_potential_decrease`,
Eq. 40 `eq:small_sigma_expected_potential_decrease`) for all `0 < d`. -/
theorem cor_expected_potential_decrease_step_small (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d)
    (hσ_small : esSigma θ < potentialS p f qHigh * √(L * f θ.1) / (p.αUp * supMeanQ f)) :
    ∫ y, (potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
        (p.pTarget - qHigh) := by
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hv_pos := potentialV_pos hd hf p hqLow hqHigh; have hE := supMeanQ_pos hd hf1
  have hns_lt : normSigma f θ < bInfHigh f qHigh := by
    have hs_eq : potentialS p f qHigh * √(L * f θ.1) / (p.αUp * supMeanQ f) =
        bInfHigh f qHigh * √(2 * L * f θ.1) / supMeanQ f := by
      rw [potentialS_def, show 2 * L * f θ.1 = 2 * (L * f θ.1) by ring, Real.sqrt_mul zero_le_two]
      field_simp [p.αUp_pos.ne', hE.ne']
    rw [hs_eq, lt_div_iff₀ hE] at hσ_small
    rw [normSigma_def, div_lt_iff₀ (hf1.norm_gradient_pos (mem_esStateZero.mp hθ))]
    calc esSigma θ * meanQ f θ ≤ esSigma θ * supMeanQ f :=
          mul_le_mul_of_nonneg_left (meanQ_le_supMeanQ hf1 hθ) (esSigma_pos θ).le
      _ < bInfHigh f qHigh * √(2 * L * f θ.1) := hσ_small
      _ ≤ bInfHigh f qHigh * ‖gradient f θ.1‖ :=
          mul_le_mul_of_nonneg_left (hf1.sqrt_two_mul_L_mul_le_norm_gradient θ.1)
            (bInfHigh_pos hd hf1 (intervalIqHigh_subset_Ioo p f qLow hqHigh)).le
  have hsp_ge := lemma_cases_iv hf1 hθ (intervalIqHigh_subset_Ioo p f qLow hqHigh) hns_lt
  have hA := measurableSet_accept hf1 θ
  have hle := integral_potential_next_sub_le_of_step hf p hqLow hqHigh hθ hA.compl fun y hnext ↦ by
    refine (lemma_potential_decrease_small hf p hqLow hqHigh hθ hnext hσ_small).trans_eq ?_
    congr 2
    by_cases hle : f (θ.1 + esSigma θ • y) ≤ f θ.1
    · rw [ite_eq_right (not_lt.mpr hle), Set.indicator_of_notMem (by simp [hle])]
    · rw [ite_eq_left (not_le.mp hle), Set.indicator_of_mem (by simp [hle])]
  rw [probReal_compl_eq_one_sub hA, ← successProb_def] at hle
  have hpt : Real.log p.αUp = (1 - p.pTarget) * Real.log (p.αUp / p.αDown) := by
    rw [p.one_sub_pTarget, div_mul_cancel₀ _ p.log_ratio_pos.ne']
  have halg : potentialV p L f qLow qHigh *
      (Real.log (p.αUp / p.αDown) * (1 - qHigh) - Real.log p.αUp) =
      min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) * (p.pTarget - qHigh) := by
    rw [← potentialV_mul_log_ratio, hpt]; ring
  rw [← halg]
  exact hle.trans (mul_le_mul_of_nonneg_left (by nlinarith [p.log_ratio_pos, hsp_ge]) hv_pos.le)

/-- Single-step Gaussian integral form of **Corollary 3(ii)** (`cor:expected_potential_decrease`,
Eq. 41 `eq:large_sigma_expected_potential_decrease`) for all `0 < d`. -/
theorem cor_expected_potential_decrease_step_large (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d)
    (hσ_large : potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ) <
      esSigma θ) :
    ∫ y, (potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
        (qLow - p.pTarget) := by
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hv_pos := potentialV_pos hd hf p hqLow hqHigh
  have hE := supMeanQ_pos hd hf1; have hℓ := potentialEll_pos hd hf1 p hqLow
  have hmean_pos := meanQ_pos hd hf1 θ; have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hσ_l6 : potentialEll p f qLow * √(L * f θ.1) / (p.αDown * supMeanQ f) < esSigma θ := by
    have hpl := hf1.sqrt_two_mul_L_mul_le_norm_gradient θ.1
    rw [show 2 * L * f θ.1 = 2 * (L * f θ.1) by ring, Real.sqrt_mul zero_le_two] at hpl
    have hrew : potentialEll p f qLow * √(L * f θ.1) / (p.αDown * supMeanQ f) =
        potentialEll p f qLow * (√2 * √(L * f θ.1)) / (√2 * p.αDown * supMeanQ f) := by
      field_simp [hsqrt2.ne', p.αDown_pos.ne', hE.ne']
    have h1 : potentialEll p f qLow * √(L * f θ.1) / (p.αDown * supMeanQ f) ≤
        potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ) := by
      rw [hrew]
      exact div_le_div₀ (mul_nonneg hℓ.le (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hpl hℓ.le) (mul_pos (mul_pos hsqrt2 p.αDown_pos) hmean_pos)
        (mul_le_mul_of_nonneg_left (meanQ_le_supMeanQ hf1 hθ) (mul_pos hsqrt2 p.αDown_pos).le)
    exact h1.trans_lt hσ_large
  have hns_gt : bSupLow f qLow < normSigma f θ := by
    have hrew : potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ) =
        bSupLow f qLow * ‖gradient f θ.1‖ / meanQ f θ := by
      rw [potentialEll_def]; field_simp [hsqrt2.ne', p.αDown_pos.ne', hmean_pos.ne']
    rw [hrew, div_lt_iff₀ hmean_pos] at hσ_large
    rw [normSigma_def, lt_div_iff₀ (hf1.norm_gradient_pos (mem_esStateZero.mp hθ))]; linarith
  have hsp_le := lemma_cases_v hf1 hθ hqLow hns_gt
  have hA := measurableSet_accept hf1 θ
  have hle := integral_potential_next_sub_le_of_step hf p hqLow hqHigh hθ hA fun y hnext ↦ by
    refine (lemma_potential_decrease_large hf p hqLow hqHigh hθ hnext hσ_l6).trans_eq ?_
    by_cases hle : f (θ.1 + esSigma θ • y) ≤ f θ.1
    · rw [ite_eq_left hle, Set.indicator_of_mem hle]
    · rw [ite_eq_right hle, Set.indicator_of_notMem hle]
  rw [← successProb_def] at hle
  have hpt : Real.log (1 / p.αDown) = p.pTarget * Real.log (p.αUp / p.αDown) := by
    rw [p.pTarget_def, div_mul_cancel₀ _ p.log_ratio_pos.ne']
  have halg : potentialV p L f qLow qHigh *
      (Real.log (p.αUp / p.αDown) * qLow - Real.log (1 / p.αDown)) =
      min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) * (qLow - p.pTarget) := by
    rw [← potentialV_mul_log_ratio, hpt]; ring
  rw [← halg]
  exact hle.trans (mul_le_mul_of_nonneg_left (by nlinarith [p.log_ratio_pos, hsp_le]) hv_pos.le)

private lemma integral_logProgress_reasonable_le {d : ℕ} {L U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d)
    (hσ_lo : potentialS p f qHigh * √(L * f θ.1) / (p.αUp * supMeanQ f) ≤ esSigma θ)
    (hσ_hi : esSigma θ ≤
      potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ)) :
    ∫ y, logProgress f θ y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      -potentialW L f qLow qHigh := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hd := pos_of_mem_esStateZero hθ; obtain ⟨hf1, hf2⟩ := mem_classS.mp hf
  have hE := supMeanQ_pos hd hf1; have hL := hf1.L_pos
  have hfm := hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)
  have hgrad_pos := hf1.norm_gradient_pos (mem_esStateZero.mp hθ)
  have hmean_pos := meanQ_pos hd hf1 θ
  have hκ_pos : 0 < kappaInf f := zero_lt_one.trans_le (kappaInf_ge_one hd hf1)
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hns_le : normSigma f θ ≤ bSupLow f qLow := by
    have hrew : potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ) =
        bSupLow f qLow * ‖gradient f θ.1‖ / meanQ f θ := by
      rw [potentialEll_def]; field_simp [hsqrt2.ne', p.αDown_pos.ne', hmean_pos.ne']
    rw [hrew, le_div_iff₀ hmean_pos] at hσ_hi
    rw [normSigma_def, div_le_iff₀ hgrad_pos]; linarith
  have hsp_ge := lemma_cases_vi hf1 hf2 hθ hqLow hns_le
  have hqg_factor1 : 2 * L * bInfHigh f qHigh / supMeanQ f ≤
      esSigma θ * ‖gradient f θ.1‖ / f θ.1 := by
    have hpl := hf1.sqrt_two_mul_L_mul_le_norm_gradient θ.1
    rw [show 2 * L * f θ.1 = 2 * (L * f θ.1) by ring, Real.sqrt_mul zero_le_two] at hpl
    have hlo' : √2 * bInfHigh f qHigh * √(L * f θ.1) / supMeanQ f ≤ esSigma θ := by
      refine (le_of_eq ?_).trans hσ_lo
      rw [potentialS_def]; field_simp [p.αUp_pos.ne', hE.ne']
    have hmul := mul_le_mul hlo' hpl (by positivity) (esSigma_pos θ).le
    have hsq_eq : (√2 * bInfHigh f qHigh * √(L * f θ.1) / supMeanQ f) *
        (√2 * √(L * f θ.1)) = (2 * L * bInfHigh f qHigh / supMeanQ f) * f θ.1 := by
      have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      have hLf : √(L * f θ.1) * √(L * f θ.1) = L * f θ.1 := Real.mul_self_sqrt (mul_pos hL hfm).le
      calc (√2 * bInfHigh f qHigh * √(L * f θ.1) / supMeanQ f) * (√2 * √(L * f θ.1))
          = (√2 * √2) * (√(L * f θ.1) * √(L * f θ.1)) * bInfHigh f qHigh / supMeanQ f := by ring
        _ = 2 * (L * f θ.1) * bInfHigh f qHigh / supMeanQ f := by rw [h2, hLf]
        _ = (2 * L * bInfHigh f qHigh / supMeanQ f) * f θ.1 := by ring
    rw [hsq_eq] at hmul; exact (le_div_iff₀ hfm).mpr hmul
  have hqg_factor2 : esSigma θ * meanQNeg f θ / (2 * ‖gradient f θ.1‖) - 1 / √(2 * Real.pi) ≤
      bSupLow f qLow / (2 * kappaInf f) - 1 / √(2 * Real.pi) := by
    have hκ_le := (le_div_iff₀ (meanQNeg_pos hf1 hθ)).mp (kappaInf_le_ratio hf1 hθ)
    have hqneg_le : meanQNeg f θ ≤ meanQ f θ / kappaInf f := (le_div_iff₀ hκ_pos).mpr (by linarith)
    calc esSigma θ * meanQNeg f θ / (2 * ‖gradient f θ.1‖) - 1 / √(2 * Real.pi)
        ≤ esSigma θ * (meanQ f θ / kappaInf f) / (2 * ‖gradient f θ.1‖) -
            1 / √(2 * Real.pi) := by
          gcongr; exact (esSigma_pos θ).le
      _ = normSigma f θ / (2 * kappaInf f) - 1 / √(2 * Real.pi) := by
          rw [normSigma_def]; field_simp [hgrad_pos.ne', hκ_pos.ne']
      _ ≤ bSupLow f qLow / (2 * kappaInf f) - 1 / √(2 * Real.pi) := by gcongr
  have hsqrt_id : √(2 / Real.pi) = 2 / √(2 * Real.pi) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hsqrt2.ne']; linarith
  have hfac2_neg : bSupLow f qLow / (2 * kappaInf f) - 1 / √(2 * Real.pi) < 0 := by
    obtain ⟨_, _, hbSup_lt⟩ := mem_intervalIq_bounds hd hf1 hqLow
    rw [hsqrt_id] at hbSup_lt
    have h2 := (div_lt_iff₀ (mul_pos two_pos hκ_pos)).mpr (by
      calc bSupLow f qLow < kappaInf f * (2 / √(2 * Real.pi)) := hbSup_lt
        _ = 1 / √(2 * Real.pi) * (2 * kappaInf f) := by ring)
    linarith
  have hlog_le_rel : ∀ᵐ y ∂μ, logProgress f θ y ≤
      ((f (θ.1 + esSigma θ • y) - f θ.1) / f θ.1) *
        Set.indicator {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} 1 y := by
    filter_upwards [ae_add_smul_ne_zero hd θ.1 (esSigma_pos θ)] with y hmy
    rw [logProgress_def]
    by_cases hle : f (θ.1 + esSigma θ • y) ≤ f θ.1
    · rw [Set.indicator_of_mem hle, Pi.one_apply, mul_one, mul_one]
      have hpos : 0 < f (θ.1 + esSigma θ • y) / f θ.1 := div_pos (hf1.pos_of_ne_zero _ hmy) hfm
      have hsub : f (θ.1 + esSigma θ • y) / f θ.1 - 1 = (f (θ.1 + esSigma θ • y) - f θ.1) / f θ.1 :=
        by field_simp [hfm.ne']
      linarith [Real.log_le_sub_one_of_pos hpos]
    · rw [Set.indicator_of_notMem hle, mul_zero, mul_zero]
  have hrel_int : Integrable (fun y ↦ ((f (θ.1 + esSigma θ • y) - f θ.1) / f θ.1) *
      Set.indicator {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} 1 y) μ := by
    have hgp_int : Integrable (gradProj f θ.1) μ := by
      have hlaw := hasLaw_gradProj_stdGaussian hf1 hθ
      have hi : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
        (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
          measurable_id.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
      rwa [← hlaw.map_eq, integrable_map_measure (by fun_prop) hlaw.aemeasurable] at hi
    have hdiff_int : Integrable (fun z ↦ (f (θ.1 + esSigma θ • z) - f θ.1) / f θ.1) μ := by
      rw [show (fun z ↦ (f (θ.1 + esSigma θ • z) - f θ.1) / f θ.1) =
        fun z ↦ (esSigma θ * ‖gradient f θ.1‖ / f θ.1) * gradProj f θ.1 z +
          (esSigma θ ^ 2 / (2 * f θ.1)) * quadRem f θ z from funext fun z ↦ by
            rw [sub_eq_gradProj_add_quadRem hf1 hθ z]; ring]
      exact (hgp_int.const_mul _).add ((integrable_quadRem hf1 θ).const_mul _)
    rw [show (fun y ↦ ((f (θ.1 + esSigma θ • y) - f θ.1) / f θ.1) *
        Set.indicator {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} 1 y) =
      Set.indicator {z | f (θ.1 + esSigma θ • z) ≤ f θ.1}
        (fun y ↦ (f (θ.1 + esSigma θ • y) - f θ.1) / f θ.1) from funext fun y ↦ by
          by_cases hy : f (θ.1 + esSigma θ • y) ≤ f θ.1 <;> simp [hy]]
    exact hdiff_int.indicator (measurableSet_accept hf1 θ)
  have h1 := (integral_mono_ae (integrable_logProgress_of_pos hf1 hθ) hrel_int hlog_le_rel).trans
    (lemma_qualitygain hf1 hθ)
  rw [← successProb_def] at h1
  have hfac1_nn : 0 ≤ 2 * L * bInfHigh f qHigh / supMeanQ f :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hL.le)
      (bInfHigh_pos hd hf1 (intervalIqHigh_subset_Ioo p f qLow hqHigh)).le) hE.le
  have ha := (mul_le_mul_of_nonpos_right hqg_factor1 (hqg_factor2.trans hfac2_neg.le)).trans
    (mul_le_mul_of_nonneg_left hqg_factor2 hfac1_nn)
  have hprod_le := (mul_le_mul_of_nonneg_right ha (successProb_nonneg f θ)).trans
    (mul_le_mul_of_nonpos_left hsp_ge (mul_nonpos_of_nonneg_of_nonpos hfac1_nn hfac2_neg.le))
  have heq_w : (2 * L * bInfHigh f qHigh / supMeanQ f) *
      (bSupLow f qLow / (2 * kappaInf f) - 1 / √(2 * Real.pi)) * constQ f qLow =
      -potentialW L f qLow qHigh := by
    rw [potentialW_def, hsqrt_id]
    have hsq2pi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hE.ne', hκ_pos.ne', hsq2pi]; ring
  linarith

/-- Single-step Gaussian integral form of **Corollary 3(iii)** (`cor:expected_potential_decrease`,
Eq. 42 `eq:reasonable_sigma_expected_potential_decrease`) for all `0 < d`. -/
theorem cor_expected_potential_decrease_step_reasonable (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d)
    (hσ_lo : potentialS p f qHigh * √(L * f θ.1) / (p.αUp * supMeanQ f) ≤ esSigma θ)
    (hσ_hi : esSigma θ ≤
      potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ)) :
    ∫ y, (potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      -(potentialW L f qLow qHigh / 4) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hd := pos_of_mem_esStateZero hθ; have hf1 := (mem_classS.mp hf).1
  have hv_le1 := potentialV_le_one p L f qLow qHigh
  have hfm := hf1.pos_of_ne_zero θ.1 (mem_esStateZero.mp hθ)
  have hlog_int_le := integral_logProgress_reasonable_le hf p hqLow hqHigh hθ hσ_lo hσ_hi
  let rhs : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (1 - potentialV p L f qLow qHigh / 2) * logProgress f θ y +
      potentialV p L f qLow qHigh * Real.log (p.αUp / p.αDown)
  have hrhs_int : Integrable rhs μ :=
    ((integrable_logProgress_of_pos hf1 hθ).const_mul _).add (integrable_const _)
  have hae_le : (fun y ↦ potential p L f qLow qHigh (esNext p f θ y) -
      potential p L f qLow qHigh θ) ≤ᵐ[μ] rhs := by
    filter_upwards [ae_esNext_fst_ne_zero p f hθ] with y hnext
    simpa only [rhs, log_esNext_div_eq_logProgress p hfm.ne' y] using
      lemma_potential_decrease_upper hf p hqLow hqHigh hθ hnext
  have hle := integral_mono_ae (integrable_potential_next_sub hf p hqLow hqHigh hθ) hrhs_int hae_le
  dsimp only [rhs] at hle
  rw [integral_add ((integrable_logProgress_of_pos hf1 hθ).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, potentialV_mul_log_ratio] at hle
  have hw_pos := potentialW_pos hd hf hqLow hqHigh
  have h1 : (1 - potentialV p L f qLow qHigh / 2) * ∫ y, logProgress f θ y ∂μ ≤
      -(1 / 2 : ℝ) * potentialW L f qLow qHigh :=
    (mul_le_mul_of_nonpos_right (by linarith : (1 / 2 : ℝ) ≤ 1 - potentialV p L f qLow qHigh / 2)
      (hlog_int_le.trans (by linarith))).trans
      ((mul_le_mul_of_nonneg_left hlog_int_le (by norm_num)).trans_eq (by ring))
  linarith [min_le_left (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown))]

/-- Unified single-step Gaussian integral form of **Corollary 3**
(`cor:expected_potential_decrease`), combining regimes (i), (ii), and (iii) for all `0 < d`
and `θ ∈ Θ_0`. -/
theorem cor_expected_potential_decrease_step (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    ∫ y, (potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      -(min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
        min (p.pTarget - qLow) (qHigh - p.pTarget)) := by
  have hd := pos_of_mem_esStateZero hθ
  have hm_pos : 0 < min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) :=
    lt_min (div_pos (potentialW_pos hd hf hqLow hqHigh) (by norm_num)) p.log_ratio_pos
  by_cases h1 : esSigma θ < potentialS p f qHigh * √(L * f θ.1) / (p.αUp * supMeanQ f)
  · refine (cor_expected_potential_decrease_step_small hf p hqLow hqHigh hθ h1).trans ?_
    nlinarith [min_le_right (p.pTarget - qLow) (qHigh - p.pTarget)]
  · by_cases h2 :
        potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ) < esSigma θ
    · refine (cor_expected_potential_decrease_step_large hf p hqLow hqHigh hθ h2).trans ?_
      nlinarith [min_le_left (p.pTarget - qLow) (qHigh - p.pTarget)]
    · refine (cor_expected_potential_decrease_step_reasonable hf p hqLow hqHigh hθ
        (not_lt.mp h1) (not_lt.mp h2)).trans ?_
      have hmin1 := min_le_left (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown))
      have hqHigh_lt := (intervalIqHigh_subset_Ioo p f qLow hqHigh).2
      have hmin2 : min (p.pTarget - qLow) (qHigh - p.pTarget) ≤ 1 :=
        (min_le_right _ _).trans (by linarith [p.pTarget_pos])
      nlinarith

private lemma condExp_potential_step_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    (qLow qHigh : ℝ) {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ)
    (hint : Integrable (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) P)
    {Q : ESState d → Prop} {B : ℝ}
    (hstep : ∀ θ ∈ esStateZero d, Q θ →
      ∫ y, (potential p L f qLow qHigh (esNext p f θ y) - potential p L f qLow qHigh θ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ B) :
    ∀ᵐ ω ∂P, Q (esChain p f θ₀ z t ω) →
      P[fun ω' ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω') -
          potential p L f qLow qHigh (esChain p f θ₀ z t ω') |
          esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz t] ω ≤ B := by
  have hf1 := (mem_classS.mp hf).1
  let φ : ESState d × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    potential p L f qLow qHigh (esNext p f q.1 q.2) - potential p L f qLow qHigh q.1
  have hφ : StronglyMeasurable φ :=
    (((measurable_potential p L hf1.measurable qLow qHigh).comp
      (measurable_esNext p hf1.measurable)).sub
      ((measurable_potential p L hf1.measurable qLow qHigh).comp measurable_fst)).stronglyMeasurable
  have heq : (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
      potential p L f qLow qHigh (esChain p f θ₀ z t ω)) =
    fun ω ↦ φ (esChain p f θ₀ z t ω, z t ω) := funext fun ω ↦ by simp only [φ, esChain_succ]
  rw [heq] at hint
  have hce := condExp_esChain_step_ae_eq p hf1.measurable θ₀ hz hindep hlaw t hφ hint
  filter_upwards [hce, ae_esChain_mem_esStateZero hd p hf1.measurable hθ₀ hz hindep hlaw]
    with ω hω hmem hQ
  have hω' : P[fun ω' ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω') -
      potential p L f qLow qHigh (esChain p f θ₀ z t ω') |
      esFiltration p hf1.measurable θ₀ hz t] ω =
    ∫ y, (potential p L f qLow qHigh (esNext p f (esChain p f θ₀ z t ω) y) -
      potential p L f qLow qHigh (esChain p f θ₀ z t ω))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    simpa only [heq] using hω
  rw [hω']; exact hstep _ (hmem t) hQ

/-- Conditional-expectation form of **Corollary 3(i)** (`cor:expected_potential_decrease`, Eq. 40)
for all `0 < d`: a.s. on `{σ_t < s √(L f(m_t)) / (α_↑ E_𝒬)}`,
`𝔼[V(θ_{t+1}) - V(θ_t) | ℱ_t] ≤ min(w/4, log(α_↑/α_↓)) (p_target - q^high)`. -/
theorem cor_expected_potential_decrease_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ)
    (hint : Integrable (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) P) :
    ∀ᵐ ω ∂P, esSigma (esChain p f θ₀ z t ω) <
        potentialS p f qHigh * √(L * f (esChain p f θ₀ z t ω).1) / (p.αUp * supMeanQ f) →
      P[fun ω' ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω') -
          potential p L f qLow qHigh (esChain p f θ₀ z t ω') |
          esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz t] ω ≤
        min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
          (p.pTarget - qHigh) :=
  condExp_potential_step_ae_le hd hf p qLow qHigh hθ₀ hz hindep hlaw t hint
    fun _ hmem hσ ↦ cor_expected_potential_decrease_step_small hf p hqLow hqHigh hmem hσ

/-- Conditional-expectation form of **Corollary 3(ii)** (`cor:expected_potential_decrease`, Eq. 41)
for all `0 < d`: a.s. on `{σ_t > ℓ ‖∇ f(m_t)‖ / (√2 α_↓ 𝔼[𝒬_z(θ_t)])}`,
`𝔼[V(θ_{t+1}) - V(θ_t) | ℱ_t] ≤ min(w/4, log(α_↑/α_↓)) (q^low - p_target)`. -/
theorem cor_expected_potential_decrease_large {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ)
    (hint : Integrable (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) P) :
    ∀ᵐ ω ∂P, potentialEll p f qLow * ‖gradient f (esChain p f θ₀ z t ω).1‖ /
          (√2 * p.αDown * meanQ f (esChain p f θ₀ z t ω)) <
        esSigma (esChain p f θ₀ z t ω) →
      P[fun ω' ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω') -
          potential p L f qLow qHigh (esChain p f θ₀ z t ω') |
          esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz t] ω ≤
        min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
          (qLow - p.pTarget) :=
  condExp_potential_step_ae_le hd hf p qLow qHigh hθ₀ hz hindep hlaw t hint
    fun _ hmem hσ ↦ cor_expected_potential_decrease_step_large hf p hqLow hqHigh hmem hσ

/-- Conditional-expectation form of **Corollary 3(iii)** (`cor:expected_potential_decrease`, Eq. 42)
for all `0 < d`: a.s. on the reasonable step-size regime,
`𝔼[V(θ_{t+1}) - V(θ_t) | ℱ_t] ≤ -w / 4`. -/
theorem cor_expected_potential_decrease_reasonable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ)
    (hint : Integrable (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) P) :
    ∀ᵐ ω ∂P,
      potentialS p f qHigh * √(L * f (esChain p f θ₀ z t ω).1) / (p.αUp * supMeanQ f) ≤
          esSigma (esChain p f θ₀ z t ω) →
      esSigma (esChain p f θ₀ z t ω) ≤
          potentialEll p f qLow * ‖gradient f (esChain p f θ₀ z t ω).1‖ /
            (√2 * p.αDown * meanQ f (esChain p f θ₀ z t ω)) →
      P[fun ω' ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω') -
          potential p L f qLow qHigh (esChain p f θ₀ z t ω') |
          esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz t] ω ≤
        -(potentialW L f qLow qHigh / 4) :=
  (condExp_potential_step_ae_le hd hf p qLow qHigh hθ₀ hz hindep hlaw t hint
    (Q := fun θ ↦ potentialS p f qHigh * √(L * f θ.1) / (p.αUp * supMeanQ f) ≤ esSigma θ ∧
      esSigma θ ≤ potentialEll p f qLow * ‖gradient f θ.1‖ / (√2 * p.αDown * meanQ f θ))
    fun _ hmem ⟨hlo, hhi⟩ ↦
      cor_expected_potential_decrease_step_reasonable hf p hqLow hqHigh hmem hlo hhi).mono
    fun _ h hlo hhi ↦ h ⟨hlo, hhi⟩

/-- Unified conditional-expectation drift bound from **Corollary 3**
(`cor:expected_potential_decrease`, Appendix G, L3902–3906): for all `0 < d`,
`𝔼[V(θ_{t+1}) - V(θ_t) | ℱ_t] ≤ -min(w/4, log(α_↑/α_↓)) · min(p_target - q^low, q^high - p_target)`
almost surely. -/
theorem cor_expected_potential_decrease {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) (hf : f ∈ classS d L U) (p : ESParams)
    {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f) (hqHigh : qHigh ∈ intervalIqHigh p f qLow)
    {θ₀ : ESState d} (hθ₀ : θ₀ ∈ esStateZero d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (hindep : iIndepFun z P)
    (hlaw : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (t : ℕ)
    (hint : Integrable (fun ω ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω) -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω)) P) :
    P[fun ω' ↦ potential p L f qLow qHigh (esChain p f θ₀ z (t + 1) ω') -
        potential p L f qLow qHigh (esChain p f θ₀ z t ω') |
        esFiltration p (mem_classS.mp hf).1.measurable θ₀ hz t] ≤ᵐ[P]
      fun _ ↦ -(min (potentialW L f qLow qHigh / 4) (Real.log (p.αUp / p.αDown)) *
        min (p.pTarget - qLow) (qHigh - p.pTarget)) :=
  (condExp_potential_step_ae_le hd hf p qLow qHigh hθ₀ hz hindep hlaw t hint
    (Q := fun _ ↦ True)
    fun _ hmem _ ↦ cor_expected_potential_decrease_step hf p hqLow hqHigh hmem).mono
    fun _ h ↦ h trivial

end Corollary3


end Papers.arxiv_2209_12467
