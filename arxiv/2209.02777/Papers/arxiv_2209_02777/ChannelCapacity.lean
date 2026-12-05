module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Anand, Chandra R. Murthy, Ribhu
   Chopra, "Impact of Mobility on Downlink Cell-Free Massive MIMO Systems", arXiv:2209.02777
   (v1), https://arxiv.org/abs/2209.02777. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02777.GaussianLaw
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Achievable Rate Lower Bounds for Fading Additive-Noise Gaussian Channels

This module proves a variational Kullback-Leibler divergence lower bound and derives the
Marzetta et al. achievable spectral efficiency lower bounds for fading additive-noise complex
Gaussian channels with receiver side information and with channel hardening.

## Main declarations

- **Variational KL bound**: `ofReal_integral_log_le_klDiv'`.
- **Capacity lower bounds**: `mutualInfoRV_additive_noise_sideInfo_lower_bound`,
  `mutualInfoRV_additive_noise_sideInfo_condExp_lower_bound`,
  `mutualInfoRV_additive_noise_hardening_lower_bound`.

## Source correspondence

- `main.tex`:
  - Appendix A: capacity lower bound with receiver side
    information `\hat{d}_{kk}`.
  - Appendix C: channel hardening capacity lower bound.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2209_02777

/-! ### 3. Variational KL Bound and Gaussian Channel Capacity Lower Bounds -/

section CapacityLowerBounds

private abbrev comapMS {Ω γ : Type*} [MeasurableSpace γ] (Z : Ω → γ) : MeasurableSpace Ω :=
  MeasurableSpace.comap Z inferInstance

/-- **Variational KL divergence lower bound**: for probability measures `γ`, `μ`, `ν` on `α` with
`γ ≪ μ` and `ν = μ.withDensity (fun x ↦ ENNReal.ofReal (v x))` where `v` is everywhere positive and
integrates to `1` under `μ`, if `log ∘ v` is `γ`-integrable, then
`ENNReal.ofReal (∫ x, Real.log (v x) ∂γ) ≤ klDiv γ μ`. -/
theorem ofReal_integral_log_le_klDiv {α : Type*} [MeasurableSpace α]
    {γ μ ν : Measure α} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hγμ : γ ≪ μ)
    {v : α → ℝ} (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (v x)))
    (hv_pos : ∀ x, 0 < v x) (hv_int : ∫ x, v x ∂μ = 1)
    (hlog : Integrable (fun x ↦ Real.log (v x)) γ) :
    ENNReal.ofReal (∫ x, Real.log (v x) ∂γ) ≤ InformationTheory.klDiv γ μ := by
  by_cases htop : InformationTheory.klDiv γ μ = ∞
  · rw [htop]; exact le_top
  obtain ⟨_, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp htop
  have hv_int_μ : Integrable v μ := Integrable.of_integral_ne_zero (hv_int ▸ one_ne_zero)
  have hv_aem : AEMeasurable v μ := hv_int_μ.aestronglyMeasurable.aemeasurable
  have hν_exp : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (Real.log (v x)))) := by
    rw [hν]; congr 1; ext x; rw [Real.exp_log (hv_pos x)]
  have hllr_νμ : llr ν μ =ᵐ[γ] fun x ↦ Real.log (v x) :=
    hγμ.ae_eq (hν_exp ▸ TauCeti.llr_withDensity_exp hv_aem.log)
  have hγν : γ ≪ ν := by
    intro s hνs
    have hs_m : MeasurableSet (toMeasurable ν s) := measurableSet_toMeasurable ν s
    have hν_tm : (μ.withDensity fun x ↦ ENNReal.ofReal (v x)) (toMeasurable ν s) = 0 := by
      have h0 : ν (toMeasurable ν s) = 0 := by rwa [measure_toMeasurable]
      rwa [← hν]
    rw [withDensity_apply _ hs_m] at hν_tm
    have hae : ∀ᵐ x ∂(μ.restrict (toMeasurable ν s)), ENNReal.ofReal (v x) = 0 :=
      (lintegral_eq_zero_iff' hv_aem.ennreal_ofReal.restrict).mp hν_tm
    rw [ae_restrict_iff' hs_m] at hae
    have hzero : ∀ᵐ x ∂μ, x ∉ toMeasurable ν s := by
      filter_upwards [hae] with x hx hmem
      exact (ENNReal.ofReal_pos.mpr (hv_pos x)).ne' (hx hmem)
    have hμ_tm : μ (toMeasurable ν s) = 0 := by
      simpa only [Set.mem_ofPred_eq, not_not, Set.ofPred_mem_eq] using ae_iff.mp hzero
    exact hγμ (measure_mono_null (subset_toMeasurable ν s) hμ_tm)
  have hllr_γν_eq : llr γ ν =ᵐ[γ] fun x ↦ llr γ μ x - Real.log (v x) := by
    filter_upwards [TauCeti.llr_add_llr hγν hγμ, hllr_νμ] with x h1 h2
    simp only [Pi.add_apply] at h1; linarith
  have hgibbs := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hγν
    ((hllr.sub hlog).congr hllr_γν_eq.symm)
  simp only [probReal_univ, add_sub_cancel_right] at hgibbs
  rw [integral_congr_ae hllr_γν_eq, integral_sub hllr hlog, sub_nonneg] at hgibbs
  rw [InformationTheory.klDiv_of_ac_of_integrable hγμ hllr]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal hgibbs

private lemma ofReal_integral_log_le_klDiv' {α : Type*} [MeasurableSpace α]
    {γ μ : Measure α} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    {v : α → ℝ} (hv_pos : ∀ x, 0 < v x) (hv_int : ∫ x, v x ∂μ = 1)
    (hlog : Integrable (fun x ↦ Real.log (v x)) γ) :
    ENNReal.ofReal (∫ x, Real.log (v x) ∂γ) ≤ InformationTheory.klDiv γ μ := by
  by_cases hγμ : γ ≪ μ
  · let ν : Measure α := μ.withDensity (fun x ↦ ENNReal.ofReal (v x))
    have hv_int_μ : Integrable v μ := Integrable.of_integral_ne_zero (hv_int ▸ one_ne_zero)
    have hprob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hv_int_μ (ae_of_all _ fun x ↦ (hv_pos x).le),
        hv_int, ENNReal.ofReal_one]⟩
    exact @ofReal_integral_log_le_klDiv α _ γ μ ν _ _ hprob hγμ v rfl hv_pos hv_int hlog
  · rw [InformationTheory.klDiv_of_not_ac hγμ]; exact le_top

private lemma integrable_fun_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg

private lemma integrable_fun_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω - g ω) P := hf.sub hg

private lemma integral_fun_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, (f ω + g ω) ∂P = ∫ ω, f ω ∂P + ∫ ω, g ω ∂P := integral_add hf hg

private lemma integral_fun_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, (f ω - g ω) ∂P = ∫ ω, f ω ∂P - ∫ ω, g ω ∂P := integral_sub hf hg

private lemma memLp_conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : MemLp f 2 P) : MemLp (fun ω ↦ starRingEnd ℂ (f ω)) 2 P :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hf

private lemma integrable_conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f P) : Integrable (fun ω ↦ starRingEnd ℂ (f ω)) P :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf

private lemma integral_complex_gaussian_density (q₀ : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫ q : ℂ, (π * s)⁻¹ * Real.exp (-‖q - q₀‖ ^ 2 / s) ∂volume = 1 := by
  have h0 : ∫ q : ℂ, (π * s)⁻¹ * Real.exp (-‖q‖ ^ 2 / s) ∂volume = 1 := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hprod :
        (fun p : ℝ × ℝ ↦
          (π * s)⁻¹ * Real.exp (-‖Complex.measurableEquivRealProd.symm p‖ ^ 2 / s)) =
        fun p : ℝ × ℝ ↦ ((Real.sqrt (π * s))⁻¹ * Real.exp (-s⁻¹ * p.1 ^ 2)) *
          ((Real.sqrt (π * s))⁻¹ * Real.exp (-s⁻¹ * p.2 ^ 2)) := by
      ext p; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.measurableEquivRealProd_symm_apply]
      rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
      congr 2; ring
    rw [hprod, Measure.volume_eq_prod,
      integral_prod_mul (fun x : ℝ ↦ (Real.sqrt (π * s))⁻¹ * Real.exp (-s⁻¹ * x ^ 2))
        (fun y : ℝ ↦ (Real.sqrt (π * s))⁻¹ * Real.exp (-s⁻¹ * y ^ 2))]
    have h1 : ∫ x : ℝ, (Real.sqrt (π * s))⁻¹ * Real.exp (-s⁻¹ * x ^ 2) ∂volume = 1 := by
      rw [integral_const_mul, integral_gaussian, div_inv_eq_mul, inv_mul_cancel₀]
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [h1, mul_one]
  have htrans : (fun q : ℂ ↦ (π * s)⁻¹ * Real.exp (-‖q - q₀‖ ^ 2 / s)) =
      fun q ↦ (fun w : ℂ ↦ (π * s)⁻¹ * Real.exp (-‖w‖ ^ 2 / s)) (q + (-q₀)) := by
    ext q; simp [sub_eq_add_neg]
  rw [htrans, integral_add_right_eq_self (fun w : ℂ ↦ (π * s)⁻¹ * Real.exp (-‖w‖ ^ 2 / s)) (-q₀),
    h0]

private lemma hasLaw_stdComplexNormal_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} (hX : HasLaw X stdComplexNormal P) : MemLp X 2 P :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
    (hX.map_eq ▸ memLp_id_stdComplexNormal)

private lemma hasLaw_stdComplexNormal_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} (hX : HasLaw X stdComplexNormal P) : ∫ ω, X ω ∂P = 0 :=
  hX.integral_eq.trans integral_id_stdComplexNormal

private lemma hasLaw_stdComplexNormal_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} (hX : HasLaw X stdComplexNormal P) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P = 1 :=
  (hX.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
    (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2)).aestronglyMeasurable).trans
    integral_norm_sq_stdComplexNormal

private lemma norm_sq_add_two (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * starRingEnd ℂ b).re + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma integral_norm_sq_add_of_re_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℂ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hAB : ∫ ω, (A ω * starRingEnd ℂ (B ω)).re ∂P = 0) :
    ∫ ω, ‖A ω + B ω‖ ^ 2 ∂P = ∫ ω, ‖A ω‖ ^ 2 ∂P + ∫ ω, ‖B ω‖ ^ 2 ∂P := by
  have hI : Integrable (fun ω ↦ 2 * (A ω * starRingEnd ℂ (B ω)).re) P :=
    (hA.integrable_mul (memLp_conj hB)).re.const_mul 2
  simp_rw [norm_sq_add_two]
  rw [integral_fun_add (integrable_fun_add hA.norm.integrable_sq hI) hB.norm.integrable_sq,
    integral_fun_add hA.norm.integrable_sq hI, integral_const_mul, hAB, mul_zero, add_zero]

private lemma integrable_and_integral_two_re_mul_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W : Ω → ℂ}
    (hXW : IndepFun X W P) (hX : Integrable X P) (hW : HasLaw W stdComplexNormal P) :
    Integrable (fun ω ↦ 2 * (X ω * W ω).re) P ∧ ∫ ω, 2 * (X ω * W ω).re ∂P = 0 := by
  have hW1 : Integrable W P := (hasLaw_stdComplexNormal_memLp hW).integrable one_le_two
  have hmul : Integrable (fun ω ↦ X ω * W ω) P := hXW.integrable_mul hX hW1
  refine ⟨hmul.re.const_mul 2, ?_⟩
  rw [integral_const_mul, ← RCLike.re_eq_complex_re, integral_re hmul,
    hXW.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hW1.aestronglyMeasurable,
    hasLaw_stdComplexNormal_integral hW, mul_zero, map_zero, mul_zero]

private lemma integrable_and_integral_two_re_mul_conj_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W : Ω → ℂ}
    (hXW : IndepFun X W P) (hX : Integrable X P) (hW : HasLaw W stdComplexNormal P) :
    Integrable (fun ω ↦ 2 * (X ω * starRingEnd ℂ (W ω)).re) P ∧
      ∫ ω, 2 * (X ω * starRingEnd ℂ (W ω)).re ∂P = 0 := by
  have hWc : IndepFun X (fun ω ↦ starRingEnd ℂ (W ω)) P :=
    hXW.comp measurable_id Complex.continuous_conj.measurable
  have hW1 : Integrable (fun ω ↦ starRingEnd ℂ (W ω)) P :=
    integrable_conj ((hasLaw_stdComplexNormal_memLp hW).integrable one_le_two)
  have hmul : Integrable (fun ω ↦ X ω * starRingEnd ℂ (W ω)) P := hWc.integrable_mul hX hW1
  refine ⟨hmul.re.const_mul 2, ?_⟩
  rw [integral_const_mul, ← RCLike.re_eq_complex_re, integral_re hmul,
    hWc.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hW1.aestronglyMeasurable,
    integral_conj, hasLaw_stdComplexNormal_integral hW, map_zero, mul_zero, map_zero, mul_zero]

private lemma integrable_and_integral_mul_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {W : Ω → ℂ}
    (hXW : IndepFun X W P) (hX : Integrable X P) (hW : HasLaw W stdComplexNormal P) :
    Integrable (fun ω ↦ X ω * ‖W ω‖ ^ 2) P ∧ ∫ ω, X ω * ‖W ω‖ ^ 2 ∂P = ∫ ω, X ω ∂P := by
  have hWn : IndepFun X (fun ω ↦ ‖W ω‖ ^ 2) P :=
    hXW.comp measurable_id (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2))
  have hW2 : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P :=
    (hasLaw_stdComplexNormal_memLp hW).norm.integrable_sq
  refine ⟨hWn.integrable_mul hX hW2, ?_⟩
  rw [hWn.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hW2.aestronglyMeasurable,
    hasLaw_stdComplexNormal_integral_norm_sq hW, mul_one]

private lemma integrable_bdd_mul_norm_sq {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} {X : Ω → ℂ} {χ : γ → ℝ} {Z : Ω → γ}
    (hX : MemLp X 2 P) (hχ : Measurable χ) (hχ_le : ∀ z, ‖χ z‖ ≤ 1) (hZ : Measurable Z) :
    Integrable (fun ω ↦ χ (Z ω) * ‖X ω‖ ^ 2) P :=
  hX.norm.integrable_sq.bdd_mul (hχ.comp hZ).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ hχ_le (Z ω))

private lemma integral_bdd_mul_norm_sq_add_ge {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} {A B : Ω → ℂ} {χ : γ → ℝ} {Z : Ω → γ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hχ : Measurable χ)
    (hχ_nn : ∀ z, 0 ≤ χ z) (hχ_le : ∀ z, ‖χ z‖ ≤ 1) (hZ : Measurable Z)
    (hAB : ∫ ω, ((χ (Z ω) : ℂ) * A ω * starRingEnd ℂ (B ω)).re ∂P = 0) :
    ∫ ω, χ (Z ω) * ‖A ω‖ ^ 2 ∂P ≤ ∫ ω, χ (Z ω) * ‖A ω + B ω‖ ^ 2 ∂P := by
  have hχc : AEStronglyMeasurable (fun ω ↦ (χ (Z ω) : ℂ)) P :=
    (Complex.continuous_ofReal.measurable.comp (hχ.comp hZ)).aestronglyMeasurable
  have hχc_le : ∀ ω, ‖(χ (Z ω) : ℂ)‖ ≤ 1 := fun ω ↦ by
    rw [Complex.norm_real]; exact hχ_le (Z ω)
  have hI1 := integrable_bdd_mul_norm_sq hA hχ hχ_le hZ
  have hI2 : Integrable (fun ω ↦ 2 * ((χ (Z ω) : ℂ) * A ω * starRingEnd ℂ (B ω)).re) P := by
    have hmul : Integrable (fun ω ↦ (χ (Z ω) : ℂ) * (A ω * starRingEnd ℂ (B ω))) P :=
      (hA.integrable_mul (memLp_conj hB)).bdd_mul hχc (ae_of_all _ hχc_le)
    exact (hmul.congr (ae_of_all _ fun ω ↦ by ring)).re.const_mul 2
  have hI3 := integrable_bdd_mul_norm_sq hB hχ hχ_le hZ
  have hsplit : ∀ ω, χ (Z ω) * ‖A ω + B ω‖ ^ 2 =
      χ (Z ω) * ‖A ω‖ ^ 2 + 2 * ((χ (Z ω) : ℂ) * A ω * starRingEnd ℂ (B ω)).re +
      χ (Z ω) * ‖B ω‖ ^ 2 := fun ω ↦ by
    rw [norm_sq_add_two]; simp only [mul_assoc, Complex.re_ofReal_mul]; ring
  have h3_nn : 0 ≤ ∫ ω, χ (Z ω) * ‖B ω‖ ^ 2 ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hχ_nn (Z ω)) (sq_nonneg _)
  simp_rw [hsplit]
  rw [integral_fun_add (integrable_fun_add hI1 hI2) hI3, integral_fun_add hI1 hI2,
    integral_const_mul, hAB, mul_zero, add_zero]
  linarith

private lemma memLp_additive_noise {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} {Q W0 G Wint Y : Ω → ℂ} {Z : Ω → γ} {Ed : ℝ}
    (hQ : HasLaw Q stdComplexNormal P) (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω, Z ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω) :
    MemLp Y 2 P := by
  have hQ2 := hasLaw_stdComplexNormal_memLp hQ
  have hW02 := hasLaw_stdComplexNormal_memLp hW0
  have hQG : IndepFun Q G P := hQ_indep.comp measurable_id measurable_fst
  have hGQ_aem : AEStronglyMeasurable (fun ω ↦ G ω * Q ω) P :=
    hG.aestronglyMeasurable.mul hQ2.aestronglyMeasurable
  have hGQ2 : MemLp (fun ω ↦ G ω * Q ω) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hGQ_aem]
    have hind : IndepFun (fun ω ↦ ‖G ω‖ ^ 2) (fun ω ↦ ‖Q ω‖ ^ 2) P :=
      hQG.symm.comp (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2))
        (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2))
    exact (hind.integrable_mul hG.norm.integrable_sq hQ2.norm.integrable_sq).congr
      (ae_of_all _ fun ω ↦ by simp [mul_pow])
  have hY_eq : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * (G ω * Q ω) + Wint ω + W0 ω := by
    ext ω; rw [hY]; ring
  rw [hY_eq]; exact ((hGQ2.const_mul ((Real.sqrt Ed : ℝ) : ℂ)).add hWint).add hW02

private lemma stdComplexNormal_map_add_left (s : ℂ) :
    stdComplexNormal.map (fun w : ℂ ↦ s + w) =
      stdComplexNormal.withDensity
        (fun y : ℂ ↦ ENNReal.ofReal (Real.exp (‖y‖ ^ 2 - ‖y - s‖ ^ 2))) := by
  let e : ℂ ≃ᵐ ℂ := MeasurableEquiv.addLeft s
  have he_coe : (e : ℂ → ℂ) = (s + ·) := rfl
  rw [← he_coe, stdComplexNormal_eq_withDensity,
    map_measurableEquiv_withDensity e volume (by fun_prop), he_coe,
    (measurePreserving_add_left volume s).map_eq,
    ← withDensity_mul volume
      (f := fun z : ℂ ↦ ENNReal.ofReal (π⁻¹ * Real.exp (-‖z‖ ^ 2)))
      (g := fun y : ℂ ↦ ENNReal.ofReal (Real.exp (‖y‖ ^ 2 - ‖y - s‖ ^ 2)))
      (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.mul_apply]
  have hsymm : e.symm y = y - s := by simp [e, sub_eq_add_neg, add_comm]
  have hnonneg : 0 ≤ π⁻¹ * Real.exp (-‖y‖ ^ 2) := by positivity
  rw [hsymm, ← ENNReal.ofReal_mul hnonneg]; congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma mutualInfoRV_additive_noise_ne_top {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q W0 G Wint Y : Ω → ℂ} {Z : Ω → γ} {Ed : ℝ}
    (hZ : Measurable Z) (hQ : HasLaw Q stdComplexNormal P) (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω, Z ω)) P)
    (hW0_indep : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω, Z ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω) :
    InformationTheory.mutualInfoRV Q (fun ω ↦ (Y ω, Z ω)) P ≠ ∞ := by
  have hY2 := memLp_additive_noise hQ hW0 hQ_indep hG hWint hY
  have hW02 := hasLaw_stdComplexNormal_memLp hW0
  let U : Ω → ℂ × ℂ × ℂ × γ := fun ω ↦ (Q ω, G ω, Wint ω, Z ω)
  have hU : AEMeasurable U P := hQ.aemeasurable.prodMk (hG.aestronglyMeasurable.aemeasurable.prodMk
    (hWint.aestronglyMeasurable.aemeasurable.prodMk hZ.aemeasurable))
  let πU : Measure (ℂ × ℂ × ℂ × γ) := P.map U
  let μ₀ : Measure ((ℂ × ℂ × ℂ × γ) × ℂ) := πU.prod stdComplexNormal
  let S_of : (ℂ × ℂ × ℂ × γ) → ℂ := fun u ↦ ((Real.sqrt Ed : ℝ) : ℂ) * u.2.1 * u.1 + u.2.2.1
  let w : (ℂ × ℂ × ℂ × γ) × ℂ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp (‖p.2‖ ^ 2 - ‖p.2 - S_of p.1‖ ^ 2))
  let γ₀ : Measure ((ℂ × ℂ × ℂ × γ) × ℂ) := P.map (fun ω ↦ (U ω, Y ω))
  have hγ₀_eq : γ₀ = μ₀.withDensity w := by
    have hprod : P.map (fun ω ↦ (U ω, W0 ω)) = μ₀ := by
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map hW0.aemeasurable hU).mp hW0_indep
      rw [hW0.map_eq] at h1
      have hswap : (P.map fun ω ↦ (W0 ω, U ω)).map Prod.swap = P.map (fun ω ↦ (U ω, W0 ω)) := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
          (hW0.aemeasurable.prodMk hU)]; rfl
      rw [← hswap, h1, Measure.prod_swap]
    let Φ : (ℂ × ℂ × ℂ × γ) × ℂ → (ℂ × ℂ × ℂ × γ) × ℂ := fun p ↦ (p.1, S_of p.1 + p.2)
    have hΦ : γ₀ = μ₀.map Φ := by
      rw [← hprod, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hU.prodMk hW0.aemeasurable)]
      exact Measure.map_congr (ae_of_all _ fun ω ↦ by simp [Φ, S_of, U, hY])
    rw [hΦ]; refine Measure.ext fun A hA ↦ ?_
    have hmap_int : ∫⁻ a, A.indicator (fun _ : (ℂ × ℂ × ℂ × γ) × ℂ ↦ (1 : ℝ≥0∞)) a ∂(μ₀.map Φ) =
        ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ x) ∂μ₀ :=
      lintegral_map (measurable_const.indicator hA) (by fun_prop)
    rw [← setLIntegral_one A, ← lintegral_indicator hA, hmap_int, withDensity_apply _ hA,
      ← lintegral_indicator hA, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    have hind : Measurable (fun x : ℂ ↦
        A.indicator (fun _ : (ℂ × ℂ × ℂ × γ) × ℂ ↦ (1 : ℝ≥0∞)) (u, x)) :=
      measurable_const.indicator (hA.preimage (measurable_const.prodMk measurable_id))
    have hshift : ∫⁻ y : ℂ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (u, y)) ∂stdComplexNormal =
        ∫⁻ y : ℂ, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, y)
          ∂(stdComplexNormal.map (fun y : ℂ ↦ S_of u + y)) :=
      (lintegral_map hind
        (measurable_const.add measurable_id : Measurable fun y : ℂ ↦ S_of u + y)).symm
    rw [hshift, stdComplexNormal_map_add_left (S_of u),
      lintegral_withDensity_eq_lintegral_mul stdComplexNormal (by fun_prop) hind]
    congr 1; ext a; by_cases ha : (u, a) ∈ A <;> simp [ha, w]
  have hllr_eq : llr γ₀ μ₀ =ᵐ[γ₀] fun p ↦ ‖p.2‖ ^ 2 - ‖p.2 - S_of p.1‖ ^ 2 :=
    hγ₀_eq ▸
      (withDensity_absolutelyContinuous μ₀ w).ae_eq (TauCeti.llr_withDensity_exp (by fun_prop))
  have hllr_int : Integrable (llr γ₀ μ₀) γ₀ := by
    rw [integrable_congr hllr_eq]
    refine (integrable_map_measure (by fun_prop) (hU.prodMk hY2.aestronglyMeasurable.aemeasurable)
      ).mpr ?_
    have hsub : (fun ω ↦ ‖Y ω‖ ^ 2 - ‖Y ω - S_of (U ω)‖ ^ 2) =
        fun ω ↦ ‖Y ω‖ ^ 2 - ‖W0 ω‖ ^ 2 := by ext ω; simp [S_of, U, hY]
    change Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - ‖Y ω - S_of (U ω)‖ ^ 2) P
    rw [hsub]; exact hY2.norm.integrable_sq.sub hW02.norm.integrable_sq
  have hkl₀ : InformationTheory.klDiv γ₀ μ₀ ≠ ∞ :=
    InformationTheory.klDiv_ne_top (hγ₀_eq ▸ withDensity_absolutelyContinuous μ₀ w) hllr_int
  let πMap : (ℂ × ℂ × ℂ × γ) × ℂ → ℂ × (ℂ × γ) := fun p ↦ (p.1.1, (p.2, p.1.2.2.2))
  have hγ_map : γ₀.map πMap = P.map (fun ω ↦ (Q ω, (Y ω, Z ω))) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hU.prodMk hY2.aestronglyMeasurable.aemeasurable)]; rfl
  have hμ_map : μ₀.map πMap = (P.map Q).prod (stdComplexNormal.prod (P.map Z)) := by
    have hQZ : IndepFun Q Z P :=
      hQ_indep.comp (φ := id) (ψ := fun u : ℂ × ℂ × γ ↦ u.2.2) measurable_id (by fun_prop)
    have hπU : πU.map (fun u : ℂ × ℂ × ℂ × γ ↦ (u.1, u.2.2.2)) = (P.map Q).prod (P.map Z) := by
      rw [← (indepFun_iff_map_prod_eq_prod_map_map hQ.aemeasurable hZ.aemeasurable).mp hQZ,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop) hU]; rfl
    let eπ : ((ℂ × γ) × ℂ) ≃ᵐ (ℂ × (ℂ × γ)) := MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℂ) MeasurableEquiv.prodComm)
    have hcomp : πMap = (eπ : ((ℂ × γ) × ℂ) → (ℂ × (ℂ × γ))) ∘
        Prod.map (fun u : ℂ × ℂ × ℂ × γ ↦ (u.1, u.2.2.2)) id := rfl
    have heπ_eq : (eπ : ((ℂ × γ) × ℂ) → (ℂ × (ℂ × γ))) =
        Prod.map id MeasurableEquiv.prodComm ∘ MeasurableEquiv.prodAssoc := rfl
    rw [hcomp, ← Measure.map_map eπ.measurable (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, hπU, Measure.map_id,
      heπ_eq, ← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc (P.map Q) (P.map Z) stdComplexNormal).map_eq,
      ← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodComm.measurable,
      Measure.map_id]
    erw [Measure.prod_swap]
  have hle : InformationTheory.klDiv (P.map (fun ω ↦ (Q ω, (Y ω, Z ω))))
      ((P.map Q).prod (stdComplexNormal.prod (P.map Z))) ≤ InformationTheory.klDiv γ₀ μ₀ := by
    rw [← hγ_map, ← hμ_map]; exact InformationTheory.klDiv_map_le γ₀ μ₀ (by fun_prop)
  have hmi_le : InformationTheory.mutualInfoRV Q (fun ω ↦ (Y ω, Z ω)) P ≤
      InformationTheory.klDiv (P.map (fun ω ↦ (Q ω, (Y ω, Z ω))))
        ((P.map Q).prod (stdComplexNormal.prod (P.map Z))) := by
    rw [InformationTheory.mutualInfoRV_def]
    have hfst : (P.map (fun ω ↦ (Q ω, (Y ω, Z ω)))).fst = P.map Q :=
      Measure.fst_map_prodMk₀ hQ.aemeasurable
        (hY2.aestronglyMeasurable.aemeasurable.prodMk hZ.aemeasurable)
    have hle' := InformationTheory.mutualInfo_le_klDiv_fst_prod
      (P.map (fun ω ↦ (Q ω, (Y ω, Z ω)))) (stdComplexNormal.prod (P.map Z))
    rwa [hfst] at hle'
  exact ne_top_of_le_ne_top hkl₀ (hmi_le.trans hle)

private lemma ae_le_of_forall_setIntegral_le_trim {Ω : Type*} {mZ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hmZ : mZ ≤ mΩ) {P : Measure Ω} {f g : Ω → ℝ}
    (hf_m : @StronglyMeasurable Ω ℝ _ mZ f) (hg_m : @StronglyMeasurable Ω ℝ _ mZ g)
    (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hset : ∀ s, @MeasurableSet Ω mZ s → ∫ ω in s, f ω ∂P ≤ ∫ ω in s, g ω ∂P) :
    f ≤ᵐ[P] g := by
  have htrim : f ≤ᵐ[P.trim hmZ] g :=
    @ae_le_of_forall_setIntegral_le Ω mZ (P.trim hmZ) _ _
      (hf_int.trim hmZ hf_m) (hg_int.trim hmZ hg_m) fun s hs _ ↦ by
        rw [← setIntegral_trim hmZ hf_m hs, ← setIntegral_trim hmZ hg_m hs]; exact hset s hs
  exact ae_of_ae_trim hmZ htrim

private lemma ae_one_add_mul_norm_sq_le_vTot {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q W0 G Wint Y : Ω → ℂ} {Z : Ω → γ} {Ed : ℝ}
    (hEd : 0 ≤ Ed) (hZ : Measurable Z)
    (hQ : HasLaw Q stdComplexNormal P) (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω, Z ω)) P)
    (hW0_indep : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω, Z ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω)
    {m : γ → ℂ} {vTot : γ → ℝ} (hm_meas : Measurable m) (hvTot_meas : Measurable vTot)
    (hm_cond : P[G | comapMS Z] =ᵐ[P] fun ω ↦ m (Z ω))
    (hvTot_cond : P[(fun ω ↦ ‖Y ω‖ ^ 2) | comapMS Z] =ᵐ[P] fun ω ↦ vTot (Z ω)) :
    ∀ᵐ ω ∂P, 1 + Ed * ‖m (Z ω)‖ ^ 2 ≤ vTot (Z ω) := by
  have hQ2 := hasLaw_stdComplexNormal_memLp hQ
  have hW02 := hasLaw_stdComplexNormal_memLp hW0
  have hY2 := memLp_additive_noise hQ hW0 hQ_indep hG hWint hY
  have hmZ2 : MemLp (fun ω ↦ m (Z ω)) 2 P := MemLp.ae_eq hm_cond (hG.condExp one_le_two)
  have hLHS_mZ : @StronglyMeasurable Ω ℝ _ (comapMS Z) (fun ω ↦ 1 + Ed * ‖m (Z ω)‖ ^ 2) :=
    ((measurable_const.add (measurable_const.mul (hm_meas.norm.pow_const 2))).comp
      (comap_measurable Z)).stronglyMeasurable
  have hRHS_mZ : @StronglyMeasurable Ω ℝ _ (comapMS Z) (fun ω ↦ vTot (Z ω)) :=
    (hvTot_meas.comp (comap_measurable Z)).stronglyMeasurable
  have hLHS_int : Integrable (fun ω ↦ 1 + Ed * ‖m (Z ω)‖ ^ 2) P :=
    (integrable_const 1).add (hmZ2.norm.integrable_sq.const_mul Ed)
  have hRHS_int : Integrable (fun ω ↦ vTot (Z ω)) P :=
    (integrable_condExp (μ := P) (m := comapMS Z) (f := fun ω ↦ ‖Y ω‖ ^ 2)).congr hvTot_cond
  refine ae_le_of_forall_setIntegral_le_trim hZ.comap_le hLHS_mZ hRHS_mZ hLHS_int hRHS_int
    fun s hs ↦ ?_
  have hset_eq : ∫ ω in s, vTot (Z ω) ∂P = ∫ ω in s, ‖Y ω‖ ^ 2 ∂P := by
    rw [setIntegral_congr_ae (hZ.comap_le s hs) (hvTot_cond.symm.mono fun _ h _ ↦ h)]
    exact setIntegral_condExp hZ.comap_le hY2.norm.integrable_sq hs
  rw [hset_eq]
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let χ : γ → ℝ := B.indicator (fun _ ↦ 1)
  have hχ_meas : Measurable χ := measurable_const.indicator hB
  have hχ_nn : ∀ z, 0 ≤ χ z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hχ_le : ∀ z, ‖χ z‖ ≤ 1 := fun z ↦ by by_cases hz : z ∈ B <;> simp [χ, hz]
  have hχc_le : ∀ ω, ‖(χ (Z ω) : ℂ)‖ ≤ 1 := fun ω ↦ by rw [Complex.norm_real]; exact hχ_le (Z ω)
  have hχc_aem : AEStronglyMeasurable (fun ω ↦ (χ (Z ω) : ℂ)) P :=
    (Complex.continuous_ofReal.measurable.comp (hχ_meas.comp hZ)).aestronglyMeasurable
  have hind_χ : ∀ (f : Ω → ℝ), ∫ ω in Z ⁻¹' B, f ω ∂P = ∫ ω, χ (Z ω) * f ω ∂P := fun f ↦ by
    rw [← integral_indicator (hZ hB)]; congr 1; ext ω; by_cases hω : Z ω ∈ B <;> simp [χ, hω]
  rw [hind_χ, hind_χ]
  let S : Ω → ℂ := fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω
  have hS2 : MemLp S 2 P := (hY2.sub hW02).ae_eq (ae_of_all _ fun ω ↦ by simp [S, hY])
  have hSW0_indep : IndepFun (fun ω ↦ (χ (Z ω) : ℂ) * S ω) W0 P :=
    hW0_indep.symm.comp (φ := fun u : ℂ × ℂ × ℂ × γ ↦
      (χ u.2.2.2 : ℂ) * (((Real.sqrt Ed : ℝ) : ℂ) * u.2.1 * u.1 + u.2.2.1))
      (ψ := id) (by fun_prop) measurable_id
  have hχ_W0_indep : IndepFun (fun ω ↦ χ (Z ω)) W0 P :=
    hW0_indep.symm.comp (φ := fun u : ℂ × ℂ × ℂ × γ ↦ χ u.2.2.2) (ψ := id)
      (by fun_prop) measurable_id
  have hχS_int : Integrable (fun ω ↦ (χ (Z ω) : ℂ) * S ω) P :=
    (hS2.integrable one_le_two).bdd_mul hχc_aem (ae_of_all _ hχc_le)
  have hχ_int : Integrable (fun ω ↦ χ (Z ω)) P :=
    Integrable.of_bound (hχ_meas.comp hZ).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ hχ_le (Z ω))
  have hY_split : ∀ ω, χ (Z ω) * ‖Y ω‖ ^ 2 =
      χ (Z ω) * ‖S ω‖ ^ 2 + 2 * (((χ (Z ω) : ℂ) * S ω) * starRingEnd ℂ (W0 ω)).re +
      χ (Z ω) * ‖W0 ω‖ ^ 2 := fun ω ↦ by
    have h1 : Y ω = S ω + W0 ω := by simp [S, hY]
    rw [h1, norm_sq_add_two]; simp only [mul_assoc, Complex.re_ofReal_mul]; ring
  have hInt_S2 := integrable_bdd_mul_norm_sq hS2 hχ_meas hχ_le hZ
  obtain ⟨hInt_SW0, hSW0_zero⟩ :=
    integrable_and_integral_two_re_mul_conj_zero hSW0_indep hχS_int hW0
  obtain ⟨hInt_W02, hW02_eq⟩ := integrable_and_integral_mul_norm_sq hχ_W0_indep hχ_int hW0
  have hS_step1 : ∫ ω, χ (Z ω) * ‖Y ω‖ ^ 2 ∂P = ∫ ω, χ (Z ω) * ‖S ω‖ ^ 2 ∂P + ∫ ω, χ (Z ω) ∂P := by
    simp_rw [hY_split]
    rw [integral_fun_add (integrable_fun_add hInt_S2 hInt_SW0) hInt_W02,
      integral_fun_add hInt_S2 hInt_SW0, hSW0_zero, add_zero, hW02_eq]
  let Sig : Ω → ℂ := fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω
  have hSig2 : MemLp Sig 2 P := (hS2.sub hWint).ae_eq (ae_of_all _ fun ω ↦ by simp [Sig, S])
  have hS_step2 : ∫ ω, χ (Z ω) * ‖Sig ω‖ ^ 2 ∂P ≤ ∫ ω, χ (Z ω) * ‖S ω‖ ^ 2 ∂P := by
    have hGW_Q_indep : IndepFun
        (fun ω ↦ (χ (Z ω) : ℂ) * (((Real.sqrt Ed : ℝ) : ℂ) * G ω * starRingEnd ℂ (Wint ω))) Q P :=
      hQ_indep.symm.comp (φ := fun u : ℂ × ℂ × γ ↦
        (χ u.2.2 : ℂ) * (((Real.sqrt Ed : ℝ) : ℂ) * u.1 * starRingEnd ℂ u.2.1))
        (ψ := id) (by fun_prop) measurable_id
    have hχGW_int : Integrable
        (fun ω ↦ (χ (Z ω) : ℂ) * (((Real.sqrt Ed : ℝ) : ℂ) * G ω * starRingEnd ℂ (Wint ω))) P :=
      (((hG.integrable_mul (memLp_conj hWint)).const_mul ((Real.sqrt Ed : ℝ) : ℂ)).bdd_mul
        hχc_aem (ae_of_all _ hχc_le)).congr
        (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply]; ring)
    have hcross : ∫ ω, ((χ (Z ω) : ℂ) * Sig ω * starRingEnd ℂ (Wint ω)).re ∂P = 0 := by
      have heq : (fun ω ↦ ((χ (Z ω) : ℂ) * Sig ω * starRingEnd ℂ (Wint ω)).re) =
          fun ω ↦ (((χ (Z ω) : ℂ) * (((Real.sqrt Ed : ℝ) : ℂ) * G ω *
            starRingEnd ℂ (Wint ω))) * Q ω).re := by ext ω; simp only [Sig]; ring_nf
      have h2 := (integrable_and_integral_two_re_mul_zero hGW_Q_indep hχGW_int hQ).2
      rw [integral_const_mul] at h2; rw [heq]; linarith
    have hS_eq : (fun ω ↦ χ (Z ω) * ‖S ω‖ ^ 2) = fun ω ↦ χ (Z ω) * ‖Sig ω + Wint ω‖ ^ 2 := by
      ext ω; simp [Sig, S]
    rw [hS_eq]; exact integral_bdd_mul_norm_sq_add_ge hSig2 hWint hχ_meas hχ_nn hχ_le hZ hcross
  have hSig_eq : ∫ ω, χ (Z ω) * ‖Sig ω‖ ^ 2 ∂P = Ed * ∫ ω, χ (Z ω) * ‖G ω‖ ^ 2 ∂P := by
    have hQ_GWZ_indep : IndepFun (fun ω ↦ χ (Z ω) * (Ed * ‖G ω‖ ^ 2)) Q P :=
      hQ_indep.symm.comp (φ := fun u : ℂ × ℂ × γ ↦ χ u.2.2 * (Ed * ‖u.1‖ ^ 2)) (ψ := id)
        (by fun_prop) measurable_id
    have hχG2_int : Integrable (fun ω ↦ χ (Z ω) * (Ed * ‖G ω‖ ^ 2)) P :=
      (hG.norm.integrable_sq.const_mul Ed).bdd_mul (hχ_meas.comp hZ).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hχ_le (Z ω))
    have heq : (fun ω ↦ χ (Z ω) * ‖Sig ω‖ ^ 2) =
        fun ω ↦ (χ (Z ω) * (Ed * ‖G ω‖ ^ 2)) * ‖Q ω‖ ^ 2 := by
      ext ω; simp only [Sig, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg Ed), mul_pow, Real.sq_sqrt hEd]; ring
    have hmul_eq : (fun ω ↦ χ (Z ω) * (Ed * ‖G ω‖ ^ 2)) =
        fun ω ↦ Ed * (χ (Z ω) * ‖G ω‖ ^ 2) := by ext ω; ring
    rw [heq, (integrable_and_integral_mul_norm_sq hQ_GWZ_indep hχG2_int hQ).2, hmul_eq,
      integral_const_mul]
  have hmZ_sub2 : MemLp (fun ω ↦ G ω - m (Z ω)) 2 P := hG.sub hmZ2
  have hG_step3 : ∫ ω, χ (Z ω) * ‖m (Z ω)‖ ^ 2 ∂P ≤ ∫ ω, χ (Z ω) * ‖G ω‖ ^ 2 ∂P := by
    have hcross : ∫ ω, ((χ (Z ω) : ℂ) * m (Z ω) * starRingEnd ℂ (G ω - m (Z ω))).re ∂P = 0 := by
      have hInt_Gm : Integrable
          (fun ω ↦ (χ (Z ω) : ℂ) * m (Z ω) * starRingEnd ℂ (G ω - m (Z ω))) P :=
        ((hmZ2.integrable_mul (memLp_conj hmZ_sub2)).bdd_mul hχc_aem (ae_of_all _ hχc_le)).congr
          (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply]; ring)
      rw [← RCLike.re_eq_complex_re, integral_re hInt_Gm]
      have hleft_aem : AEStronglyMeasurable[comapMS Z] (fun ω ↦ (χ (Z ω) : ℂ) * m (Z ω)) P :=
        ((Complex.continuous_ofReal.measurable.comp (hχ_meas.comp (comap_measurable Z))).mul
          (hm_meas.comp (comap_measurable Z))).aestronglyMeasurable
      have hprod_eq : ∀ ω', ((χ (Z ω') : ℂ) * m (Z ω') * starRingEnd ℂ (G ω' - m (Z ω'))) =
          ((ContinuousLinearMap.mul ℝ ℂ) ((χ (Z ω') : ℂ) * m (Z ω')))
            (starRingEnd ℂ (G ω' - m (Z ω'))) := fun _ ↦ rfl
      have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        hleft_aem hInt_Gm (integrable_conj (hmZ_sub2.integrable one_le_two))
      have hcond_sub : P[fun ω ↦ starRingEnd ℂ (G ω - m (Z ω)) | comapMS Z] =ᵐ[P] 0 := by
        have hconj_comm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_condExp_comm
          (m := comapMS Z) (hmZ_sub2.integrable one_le_two)
        have hsub_zero : P[fun ω' ↦ G ω' - m (Z ω') | comapMS Z] =ᵐ[P] 0 := by
          have hsub_fn : (fun ω' ↦ G ω' - m (Z ω')) = G - (fun ω' ↦ m (Z ω')) := rfl
          have hsub := condExp_sub (hG.integrable one_le_two) (hmZ2.integrable one_le_two)
            (comapMS Z)
          have hm_self : P[fun ω' ↦ m (Z ω') | comapMS Z] = fun ω' ↦ m (Z ω') :=
            condExp_of_stronglyMeasurable hZ.comap_le
              (hm_meas.comp (comap_measurable Z)).stronglyMeasurable (hmZ2.integrable one_le_two)
          rw [hsub_fn]; filter_upwards [hsub, hm_cond] with ω h1 h2
          simp only [Pi.sub_apply, hm_self] at h1; rw [h1, h2, sub_self, Pi.zero_apply]
        filter_upwards [hconj_comm, hsub_zero] with ω h1 h2
        have h1' : (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (P[fun ω' ↦ G ω' - m (Z ω') | comapMS Z] ω) =
            P[fun ω' ↦ starRingEnd ℂ (G ω' - m (Z ω')) | comapMS Z] ω := h1
        rw [← h1', h2, Pi.zero_apply, map_zero]
      have hint0 : ∫ ω, (χ (Z ω) : ℂ) * m (Z ω) * starRingEnd ℂ (G ω - m (Z ω)) ∂P = 0 := by
        simp_rw [hprod_eq]; rw [← integral_condExp hZ.comap_le]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hpull, hcond_sub] with ω h1 h2
        rw [h1, h2, Pi.zero_apply, map_zero]
      rw [hint0, map_zero]
    have hG_eq : (fun ω ↦ χ (Z ω) * ‖G ω‖ ^ 2) =
        fun ω ↦ χ (Z ω) * ‖m (Z ω) + (G ω - m (Z ω))‖ ^ 2 := by ext ω; simp
    rw [hG_eq]; exact integral_bdd_mul_norm_sq_add_ge hmZ2 hmZ_sub2 hχ_meas hχ_nn hχ_le hZ hcross
  have hInt_G1 : Integrable (fun ω ↦ Ed * (χ (Z ω) * ‖m (Z ω)‖ ^ 2)) P :=
    (integrable_bdd_mul_norm_sq hmZ2 hχ_meas hχ_le hZ).const_mul Ed
  have hadd_eq : (fun ω ↦ χ (Z ω) * (1 + Ed * ‖m (Z ω)‖ ^ 2)) =
      fun ω ↦ χ (Z ω) + Ed * (χ (Z ω) * ‖m (Z ω)‖ ^ 2) := by ext ω; ring
  rw [hadd_eq, integral_fun_add hχ_int hInt_G1, integral_const_mul, hS_step1]
  have hEd_le : Ed * ∫ ω, χ (Z ω) * ‖m (Z ω)‖ ^ 2 ∂P ≤ Ed * ∫ ω, χ (Z ω) * ‖G ω‖ ^ 2 ∂P :=
    mul_le_mul_of_nonneg_left hG_step3 hEd
  linarith [hS_step2, hSig_eq]

private noncomputable def sideInfoSigma2 {γ : Type*} (m : γ → ℂ) (vTot : γ → ℝ) (Ed : ℝ)
    (z : γ) : ℝ :=
  (vTot z - Ed * ‖m z‖ ^ 2) / vTot z

private noncomputable def sideInfoAlpha {γ : Type*} (m : γ → ℂ) (vTot : γ → ℝ) (Ed : ℝ)
    (z : γ) : ℂ :=
  ((Real.sqrt Ed : ℝ) : ℂ) * starRingEnd ℂ (m z) / (vTot z : ℂ)

private noncomputable def sideInfoKZ {γ : Type*} (m : γ → ℂ) (vTot : γ → ℝ) (Ed : ℝ)
    (z : γ) : ℂ :=
  ((Real.sqrt Ed / (vTot z - Ed * ‖m z‖ ^ 2) : ℝ) : ℂ) * starRingEnd ℂ (m z)

private noncomputable def sideInfoDensity {γ : Type*} (m : γ → ℂ) (vTot : γ → ℝ) (Ed : ℝ)
    (p : ℂ × (ℂ × γ)) : ℝ :=
  (sideInfoSigma2 m vTot Ed p.2.2)⁻¹ *
    Real.exp (‖p.1‖ ^ 2 - ‖p.1 - sideInfoAlpha m vTot Ed p.2.2 * p.2.1‖ ^ 2 /
      sideInfoSigma2 m vTot Ed p.2.2)

private lemma measurable_sideInfoSigma2 {γ : Type*} [MeasurableSpace γ]
    {m : γ → ℂ} {vTot : γ → ℝ} (Ed : ℝ) (hm : Measurable m) (hv : Measurable vTot) :
    Measurable (sideInfoSigma2 m vTot Ed) :=
  (hv.sub (measurable_const.mul (hm.norm.pow_const 2))).div hv

private lemma measurable_sideInfoAlpha {γ : Type*} [MeasurableSpace γ]
    {m : γ → ℂ} {vTot : γ → ℝ} (Ed : ℝ) (hm : Measurable m) (hv : Measurable vTot) :
    Measurable (sideInfoAlpha m vTot Ed) :=
  (measurable_const.mul (Complex.continuous_conj.measurable.comp hm)).div
    (Complex.continuous_ofReal.measurable.comp hv)

private lemma measurable_sideInfoKZ {γ : Type*} [MeasurableSpace γ]
    {m : γ → ℂ} {vTot : γ → ℝ} (Ed : ℝ) (hm : Measurable m) (hv : Measurable vTot) :
    Measurable (sideInfoKZ m vTot Ed) :=
  (Complex.continuous_ofReal.measurable.comp
    (measurable_const.div (hv.sub (measurable_const.mul (hm.norm.pow_const 2))))).mul
    (Complex.continuous_conj.measurable.comp hm)

private lemma measurable_sideInfoDensity {γ : Type*} [MeasurableSpace γ]
    {m : γ → ℂ} {vTot : γ → ℝ} (Ed : ℝ) (hm : Measurable m) (hv : Measurable vTot) :
    Measurable (sideInfoDensity m vTot Ed) :=
  ((measurable_sideInfoSigma2 Ed hm hv).comp measurable_snd.snd).inv.mul
    (((measurable_fst.norm.pow_const 2).sub
      (((measurable_fst.sub (((measurable_sideInfoAlpha Ed hm hv).comp measurable_snd.snd).mul
        measurable_snd.fst)).norm.pow_const 2).div
        ((measurable_sideInfoSigma2 Ed hm hv).comp measurable_snd.snd))).exp)

private lemma integral_sideInfo_density_eq_one {γ : Type*} [MeasurableSpace γ]
    {μY : Measure (ℂ × γ)} [IsProbabilityMeasure μY]
    {m : γ → ℂ} {vTot : γ → ℝ} {Ed : ℝ}
    (hm_meas : Measurable m) (hvTot_meas : Measurable vTot)
    (hvTot_pos : ∀ z, 0 < vTot z)
    (hden_pos : ∀ z, 0 < vTot z - Ed * ‖m z‖ ^ 2) :
    ∫ p : ℂ × (ℂ × γ), sideInfoDensity m vTot Ed p ∂(stdComplexNormal.prod μY) = 1 := by
  have hσ2_pos : ∀ z, 0 < sideInfoSigma2 m vTot Ed z := fun z ↦ div_pos (hden_pos z) (hvTot_pos z)
  have hv_meas := measurable_sideInfoDensity Ed hm_meas hvTot_meas
  have hv_pos : ∀ p, 0 < sideInfoDensity m vTot Ed p := fun p ↦
    mul_pos (inv_pos.mpr (hσ2_pos p.2.2)) (Real.exp_pos _)
  have hlint : ∫⁻ p, ENNReal.ofReal (sideInfoDensity m vTot Ed p) ∂(stdComplexNormal.prod μY) =
      1 := by
    rw [lintegral_prod_symm _ hv_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ yz : ℂ × γ,
        ∫⁻ q : ℂ, ENNReal.ofReal (sideInfoDensity m vTot Ed (q, yz)) ∂stdComplexNormal = 1 :=
      fun yz ↦ by
        have hf : Measurable fun z : ℂ ↦ ENNReal.ofReal (π⁻¹ * Real.exp (-‖z‖ ^ 2)) := by
          fun_prop
        have hg : Measurable fun q : ℂ ↦ ENNReal.ofReal (sideInfoDensity m vTot Ed (q, yz)) :=
          (hv_meas.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : ℂ ↦ yz))
            ).ennreal_ofReal
        rw [stdComplexNormal_eq_withDensity, lintegral_withDensity_eq_lintegral_mul volume hf hg]
        have hinv_prod : (sideInfoSigma2 m vTot Ed yz.2)⁻¹ * π⁻¹ =
            (π * sideInfoSigma2 m vTot Ed yz.2)⁻¹ := by ring
        have hdens : (fun q : ℂ ↦ ENNReal.ofReal (π⁻¹ * Real.exp (-‖q‖ ^ 2)) *
            ENNReal.ofReal (sideInfoDensity m vTot Ed (q, yz))) =
            fun q : ℂ ↦ ENNReal.ofReal
              ((π * sideInfoSigma2 m vTot Ed yz.2)⁻¹ *
                Real.exp (-‖q - sideInfoAlpha m vTot Ed yz.2 * yz.1‖ ^ 2 /
                  sideInfoSigma2 m vTot Ed yz.2)) := by
          ext q
          have hnonneg : 0 ≤ π⁻¹ * Real.exp (-‖q‖ ^ 2) := by positivity
          rw [← ENNReal.ofReal_mul hnonneg]; congr 1; simp only [sideInfoDensity]
          rw [mul_comm (π⁻¹ * Real.exp (-‖q‖ ^ 2)), mul_mul_mul_comm, hinv_prod, ← Real.exp_add]
          congr 1; congr 1; field_simp [(hσ2_pos yz.2).ne']; ring
        simp_rw [Pi.mul_apply, hdens]
        have hnn : ∀ q : ℂ, 0 ≤ (π * sideInfoSigma2 m vTot Ed yz.2)⁻¹ *
            Real.exp (-‖q - sideInfoAlpha m vTot Ed yz.2 * yz.1‖ ^ 2 /
              sideInfoSigma2 m vTot Ed yz.2) := fun _ ↦
          mul_nonneg (inv_nonneg.mpr (mul_pos Real.pi_pos (hσ2_pos yz.2)).le) (Real.exp_pos _).le
        rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ hnn)]
        · rw [integral_complex_gaussian_density
            (sideInfoAlpha m vTot Ed yz.2 * yz.1) (hσ2_pos yz.2), ENNReal.ofReal_one]
        · refine Integrable.of_integral_ne_zero ?_
          rw [integral_complex_gaussian_density
            (sideInfoAlpha m vTot Ed yz.2 * yz.1) (hσ2_pos yz.2)]; exact one_ne_zero
    simp_rw [hinner]; simp
  have hv_int_meas : Integrable (sideInfoDensity m vTot Ed) (stdComplexNormal.prod μY) := by
    refine ⟨hv_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hnorm : (fun p ↦ ‖sideInfoDensity m vTot Ed p‖ₑ) =
        fun p ↦ ENNReal.ofReal (sideInfoDensity m vTot Ed p) := by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hv_pos p)]
    rw [hnorm, hlint]; exact ENNReal.one_lt_top
  have hofReal := ofReal_integral_eq_lintegral_ofReal hv_int_meas
    (ae_of_all _ fun p ↦ (hv_pos p).le)
  rw [hlint] at hofReal; exact ENNReal.ofReal_eq_one.mp hofReal

private lemma integral_sideInfo_cross_term {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q W0 G Wint Y : Ω → ℂ} {Z : Ω → γ} {Ed : ℝ}
    (hEd : 0 ≤ Ed) (hZ : Measurable Z)
    (hQ : HasLaw Q stdComplexNormal P) (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω, Z ω)) P)
    (hW0_indep : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω, Z ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω)
    {m : γ → ℂ} {vTot : γ → ℝ} (hm_meas : Measurable m) (hvTot_meas : Measurable vTot)
    (hm_cond : P[G | comapMS Z] =ᵐ[P] fun ω ↦ m (Z ω))
    (hvTot_gt : ∀ z, Ed * ‖m z‖ ^ 2 < vTot z)
    (hsqrt_vTot_2 : MemLp (fun ω ↦ Real.sqrt (vTot (Z ω))) 2 P)
    (hae_den_ge_one : ∀ᵐ ω ∂P, 1 ≤ vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) :
    Integrable
      (fun ω ↦ 2 * (Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) *
        (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)).re) P ∧
    ∫ ω, 2 * (Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) *
        (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)).re ∂P =
      ∫ ω, 2 * Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) ∂P := by
  have hQ2 := hasLaw_stdComplexNormal_memLp hQ
  have hW02 := hasLaw_stdComplexNormal_memLp hW0
  have hden_pos : ∀ z, 0 < vTot z - Ed * ‖m z‖ ^ 2 := fun z ↦ sub_pos.mpr (hvTot_gt z)
  have hkZ_meas := measurable_sideInfoKZ Ed hm_meas hvTot_meas
  let kZ : Ω → ℂ := fun ω ↦ sideInfoKZ m vTot Ed (Z ω)
  have hkZ2 : MemLp kZ 2 P := by
    refine hsqrt_vTot_2.mono (hkZ_meas.comp hZ).aestronglyMeasurable ?_
    filter_upwards [hae_den_ge_one] with ω hd
    have hdpos := hden_pos (Z ω)
    have hnum_le : Real.sqrt Ed * ‖m (Z ω)‖ ≤ Real.sqrt (vTot (Z ω)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul hEd]
      exact Real.sqrt_le_sqrt (hvTot_gt (Z ω)).le
    simp only [kZ, sideInfoKZ, norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg Ed) hdpos.le),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) * ‖m (Z ω)‖
        = (Real.sqrt Ed * ‖m (Z ω)‖) / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) := by ring
      _ ≤ Real.sqrt (vTot (Z ω)) / 1 := div_le_div₀ (Real.sqrt_nonneg _) hnum_le zero_lt_one hd
      _ = Real.sqrt (vTot (Z ω)) := div_one _
  have hkZ_G_int : Integrable (fun ω ↦ kZ ω * G ω) P := hkZ2.integrable_mul hG
  have hkZ_Wint_int : Integrable (fun ω ↦ kZ ω * Wint ω) P := hkZ2.integrable_mul hWint
  have hkZ_Q_int : Integrable (fun ω ↦ kZ ω * starRingEnd ℂ (Q ω)) P :=
    hkZ2.integrable_mul (memLp_conj hQ2)
  let F : Ω → ℂ := fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * (kZ ω * G ω)
  have hT2_split : ∀ ω,
      2 * (Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) *
        (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)).re =
      2 * (((‖Q ω‖ ^ 2 : ℝ) : ℂ) * F ω).re +
      2 * ((kZ ω * Wint ω) * starRingEnd ℂ (Q ω)).re +
      2 * ((kZ ω * starRingEnd ℂ (Q ω)) * W0 ω).re := by
    intro ω
    have hY_eq : Y ω = ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω := by rw [hY]
    have hnormQ : ((‖Q ω‖ ^ 2 : ℝ) : ℂ) = Q ω * starRingEnd ℂ (Q ω) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; ring
    have hmain : ((Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)) =
        ((‖Q ω‖ ^ 2 : ℝ) : ℂ) * F ω + (kZ ω * Wint ω) * starRingEnd ℂ (Q ω) +
        (kZ ω * starRingEnd ℂ (Q ω)) * W0 ω := by
      rw [hY_eq, hnormQ]; simp only [F, kZ, sideInfoKZ]; push_cast; ring
    have hre := congrArg Complex.re hmain
    simp only [Complex.re_ofReal_mul, Complex.add_re] at hre ⊢; linarith
  have hF_Q_indep : IndepFun F Q P :=
    hQ_indep.symm.comp
      (φ := fun u : ℂ × ℂ × γ ↦ ((Real.sqrt Ed : ℝ) : ℂ) * (sideInfoKZ m vTot Ed u.2.2 * u.1))
      (ψ := id) (by fun_prop) measurable_id
  have hkZWint_Q_indep : IndepFun (fun ω ↦ kZ ω * Wint ω) Q P :=
    hQ_indep.symm.comp (φ := fun u : ℂ × ℂ × γ ↦ sideInfoKZ m vTot Ed u.2.2 * u.2.1) (ψ := id)
      (by fun_prop) measurable_id
  have hkZQ_W0_indep : IndepFun (fun ω ↦ kZ ω * starRingEnd ℂ (Q ω)) W0 P :=
    hW0_indep.symm.comp
      (φ := fun u : ℂ × ℂ × ℂ × γ ↦ sideInfoKZ m vTot Ed u.2.2.2 * starRingEnd ℂ u.1)
      (ψ := id) (by fun_prop) measurable_id
  have hF_int : Integrable F P := hkZ_G_int.const_mul ((Real.sqrt Ed : ℝ) : ℂ)
  have hT2a_int : Integrable (fun ω ↦ 2 * (((‖Q ω‖ ^ 2 : ℝ) : ℂ) * F ω).re) P := by
    have hQ2c : Integrable (fun ω ↦ ((‖Q ω‖ ^ 2 : ℝ) : ℂ)) P :=
      Complex.ofRealCLM.integrable_comp hQ2.norm.integrable_sq
    have hind : IndepFun (fun ω ↦ ((‖Q ω‖ ^ 2 : ℝ) : ℂ)) F P :=
      hF_Q_indep.symm.comp (φ := fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) (ψ := id)
        (by fun_prop) measurable_id
    exact (hind.integrable_mul hQ2c hF_int).re.const_mul 2
  obtain ⟨hT2b_int, hT2b_zero⟩ :=
    integrable_and_integral_two_re_mul_conj_zero hkZWint_Q_indep hkZ_Wint_int hQ
  obtain ⟨hT2c_int, hT2c_zero⟩ :=
    integrable_and_integral_two_re_mul_zero hkZQ_W0_indep hkZ_Q_int hW0
  have hT2_int : Integrable
      (fun ω ↦ 2 * (Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) *
        (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)).re) P := by
    simp_rw [hT2_split]; exact integrable_fun_add (integrable_fun_add hT2a_int hT2b_int) hT2c_int
  refine ⟨hT2_int, ?_⟩
  have hT2a_eq : ∫ ω, 2 * (((‖Q ω‖ ^ 2 : ℝ) : ℂ) * F ω).re ∂P =
      ∫ ω, 2 * Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) ∂P := by
    rw [integral_const_mul, ← RCLike.re_eq_complex_re]
    have hre_pull : (fun ω ↦ RCLike.re (((‖Q ω‖ ^ 2 : ℝ) : ℂ) * F ω)) =
        fun ω ↦ RCLike.re (‖Q ω‖ ^ 2 • F ω) := by ext ω; simp [Complex.real_smul]
    have hQ_indep_opp : IndepFun (fun ω ↦ ‖Q ω‖ ^ 2) F P :=
      hF_Q_indep.symm.comp (by fun_prop : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2)) measurable_id
    have hsmul_int : Integrable (fun ω ↦ ‖Q ω‖ ^ 2 • F ω) P :=
      hQ_indep_opp.integrable_smul hQ2.norm.integrable_sq hF_int
    have hQ2_aem : AEStronglyMeasurable (fun ω ↦ ‖Q ω‖ ^ 2) P :=
      (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).comp_aemeasurable hQ.aemeasurable
        |>.aestronglyMeasurable
    rw [hre_pull, integral_re hsmul_int,
      hQ_indep_opp.integral_fun_smul_eq_smul_integral hQ2_aem hF_int.aestronglyMeasurable,
      hasLaw_stdComplexNormal_integral_norm_sq hQ, one_smul]
    have hkZ_aem : AEStronglyMeasurable[comapMS Z] (fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * kZ ω) P :=
      (measurable_const.mul (hkZ_meas.comp (comap_measurable Z))).aestronglyMeasurable
    have hint_mul : Integrable (fun ω ↦ (((Real.sqrt Ed : ℝ) : ℂ) * kZ ω) * G ω) P := by
      simpa only [mul_assoc] using hF_int
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hkZ_aem hint_mul (hG.integrable one_le_two)
    have hce_eq : P[F | comapMS Z] =
        P[fun ω ↦ ((ContinuousLinearMap.mul ℝ ℂ) (((Real.sqrt Ed : ℝ) : ℂ) * kZ ω)) (G ω) |
          comapMS Z] := by congr 1; ext ω; simp [F, mul_assoc]
    have hint_ce : ∫ ω, F ω ∂P =
        ∫ ω, ((Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) : ℝ) : ℂ) ∂P := by
      rw [← integral_condExp hZ.comap_le (f := F), hce_eq]
      refine integral_congr_ae ?_
      filter_upwards [hpull, hm_cond] with ω h1 h2
      rw [h1, h2]; simp only [ContinuousLinearMap.mul_apply', kZ, sideInfoKZ]
      have hconj_self : starRingEnd ℂ (m (Z ω)) * m (Z ω) = ((‖m (Z ω)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      calc ((Real.sqrt Ed : ℝ) : ℂ) *
            (((Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) : ℝ) : ℂ) *
              starRingEnd ℂ (m (Z ω))) * m (Z ω)
          = (((Real.sqrt Ed * Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) : ℝ) : ℂ)) *
              (starRingEnd ℂ (m (Z ω)) * m (Z ω)) := by push_cast; ring
        _ = ((Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) : ℝ) : ℂ) := by
            rw [hconj_self, Real.mul_self_sqrt hEd]; push_cast; ring
    have hint_re : ∫ ω, ((Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) : ℝ) : ℂ) ∂P =
        ((∫ ω, Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) ∂P : ℝ) : ℂ) :=
      integral_complex_ofReal
    rw [hint_ce, hint_re, RCLike.re_eq_complex_re, Complex.ofReal_re, ← integral_const_mul]
    congr 1; ext ω; ring
  simp_rw [hT2_split]
  rw [integral_fun_add (integrable_fun_add hT2a_int hT2b_int) hT2c_int,
    integral_fun_add hT2a_int hT2b_int, hT2b_zero, hT2c_zero, add_zero, add_zero, hT2a_eq]

/-- **Capacity lower bound with receiver side information** (Marzetta et al. bounding technique
for fading channels with non-Gaussian noise and side information `Z`):
if `Y = √Ed * G * Q + Wint + W0` where `Q ~ 𝒞𝒩(0, 1)` is independent of `(G, Wint, Z)`,
`W0 ~ 𝒞𝒩(0, 1)` is independent of `(Q, G, Wint, Z)`, `m(Z) = E[G | Z]`, and
`vTot(Z) = E[‖Y‖² | Z] > Ed * ‖m(Z)‖²`, then
`E[log₂(1 + Ed * ‖m(Z)‖² / (vTot(Z) - Ed * ‖m(Z)‖²))] ≤ I(Q; (Y, Z)) / log 2`. -/
theorem mutualInfoRV_additive_noise_sideInfo_lower_bound
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q W0 G Wint Y : Ω → ℂ} {Z : Ω → γ} {Ed : ℝ} (hEd : 0 ≤ Ed)
    (hZ : Measurable Z)
    (hQ : HasLaw Q stdComplexNormal P)
    (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω, Z ω)) P)
    (hW0_indep : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω, Z ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω)
    {m : γ → ℂ} {vTot : γ → ℝ}
    (hm_meas : Measurable m) (hvTot_meas : Measurable vTot)
    (hm_cond : P[G | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun ω ↦ m (Z ω))
    (hvTot_cond : P[(fun ω ↦ ‖Y ω‖ ^ 2) | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      fun ω ↦ vTot (Z ω))
    (hvTot_gt : ∀ z, Ed * ‖m z‖ ^ 2 < vTot z) :
    ∫ ω, Real.logb 2 (1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) ∂P ≤
      (InformationTheory.mutualInfoRV Q (fun ω ↦ (Y ω, Z ω)) P).toReal / Real.log 2 := by
  have hQ2 := hasLaw_stdComplexNormal_memLp hQ
  have hY2 := memLp_additive_noise hQ hW0 hQ_indep hG hWint hY
  have hvTot_int : Integrable (fun ω ↦ vTot (Z ω)) P :=
    (integrable_condExp (μ := P) (m := comapMS Z) (f := fun ω ↦ ‖Y ω‖ ^ 2)).congr hvTot_cond
  have hvTot_pos : ∀ z, 0 < vTot z := fun z ↦
    lt_of_le_of_lt (mul_nonneg hEd (sq_nonneg _)) (hvTot_gt z)
  have hden_pos : ∀ z, 0 < vTot z - Ed * ‖m z‖ ^ 2 := fun z ↦ sub_pos.mpr (hvTot_gt z)
  have hσ2_pos : ∀ z, 0 < sideInfoSigma2 m vTot Ed z := fun z ↦ div_pos (hden_pos z) (hvTot_pos z)
  have hv_meas := measurable_sideInfoDensity Ed hm_meas hvTot_meas
  have hv_pos : ∀ p, 0 < sideInfoDensity m vTot Ed p := fun p ↦
    mul_pos (inv_pos.mpr (hσ2_pos p.2.2)) (Real.exp_pos _)
  let γM : Measure (ℂ × (ℂ × γ)) := P.map (fun ω ↦ (Q ω, (Y ω, Z ω)))
  let μM : Measure (ℂ × (ℂ × γ)) := γM.fst.prod γM.snd
  have hγM_fst : γM.fst = stdComplexNormal := by
    rw [Measure.fst_map_prodMk₀ hQ.aemeasurable
      (hY2.aestronglyMeasurable.aemeasurable.prodMk hZ.aemeasurable), hQ.map_eq]
  have hv_int_μM : ∫ p, sideInfoDensity m vTot Ed p ∂μM = 1 := by
    change ∫ p, sideInfoDensity m vTot Ed p ∂(γM.fst.prod γM.snd) = 1
    rw [hγM_fst]; exact integral_sideInfo_density_eq_one hm_meas hvTot_meas hvTot_pos hden_pos
  have hae_lb : ∀ᵐ ω ∂P, 1 + Ed * ‖m (Z ω)‖ ^ 2 ≤ vTot (Z ω) :=
    ae_one_add_mul_norm_sq_le_vTot hEd hZ hQ hW0 hQ_indep hW0_indep hG hWint hY
      hm_meas hvTot_meas hm_cond hvTot_cond
  have hae_den_ge_one : ∀ᵐ ω ∂P, 1 ≤ vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2 := by
    filter_upwards [hae_lb] with ω hω; linarith
  have hae_vTot_ge_one : ∀ᵐ ω ∂P, 1 ≤ vTot (Z ω) := by
    filter_upwards [hae_lb] with ω hω
    have hnn : 0 ≤ Ed * ‖m (Z ω)‖ ^ 2 := mul_nonneg hEd (sq_nonneg _); linarith
  let rate : Ω → ℝ := fun ω ↦
    Real.log (1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2))
  have hrate_meas : Measurable rate :=
    (measurable_const.add ((measurable_const.mul ((hm_meas.comp hZ).norm.pow_const 2)).div
      ((hvTot_meas.comp hZ).sub (measurable_const.mul ((hm_meas.comp hZ).norm.pow_const 2))))).log
  have hrate_eq : ∀ ω, rate ω = -Real.log (sideInfoSigma2 m vTot Ed (Z ω)) := fun ω ↦ by
    have hvpos := hvTot_pos (Z ω); have hdpos := hden_pos (Z ω)
    have hfrac : 1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) =
        (sideInfoSigma2 m vTot Ed (Z ω))⁻¹ := by
      simp only [sideInfoSigma2]; field_simp [hvpos.ne', hdpos.ne']; ring
    change Real.log (1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) =
      -Real.log (sideInfoSigma2 m vTot Ed (Z ω))
    rw [hfrac, Real.log_inv]
  have hrate_int : Integrable rate P := by
    refine hvTot_int.mono' hrate_meas.aestronglyMeasurable ?_
    filter_upwards [hae_den_ge_one, hae_vTot_ge_one] with ω hd hv1
    have hdpos := hden_pos (Z ω); have hvpos := hvTot_pos (Z ω)
    have h1 : 1 ≤ 1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) := by
      have hnn : 0 ≤ Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) :=
        div_nonneg (mul_nonneg hEd (sq_nonneg _)) hdpos.le
      linarith
    have hle_v : 1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) ≤ vTot (Z ω) := by
      calc 1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)
          = vTot (Z ω) / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) := by field_simp [hdpos.ne']; ring
        _ ≤ vTot (Z ω) / 1 := div_le_div_of_nonneg_left hvpos.le zero_lt_one hd
        _ = vTot (Z ω) := div_one _
    rw [Real.norm_of_nonneg (Real.log_nonneg h1)]
    exact (Real.log_le_log (by positivity) hle_v).trans ((Real.log_le_sub_one_of_pos hvpos).trans
      (by linarith))
  have hsqrt_vTot_2 : MemLp (fun ω ↦ Real.sqrt (vTot (Z ω))) 2 P := by
    have hsqrt_m : Measurable (fun ω ↦ Real.sqrt (vTot (Z ω))) := (hvTot_meas.comp hZ).sqrt
    rw [memLp_two_iff_integrable_sq_norm hsqrt_m.aestronglyMeasurable]
    refine hvTot_int.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hvTot_pos (Z ω)).le]
  let T1 : Ω → ℝ := fun ω ↦ (sideInfoSigma2 m vTot Ed (Z ω))⁻¹ * ‖Q ω‖ ^ 2
  let T2 : Ω → ℝ := fun ω ↦
    2 * (Real.sqrt Ed / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) *
      (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)).re
  let T3 : Ω → ℝ := fun ω ↦
    (Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) * (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2))) * ‖Y ω‖ ^ 2
  have hlog_expand : ∀ ω, Real.log (sideInfoDensity m vTot Ed (Q ω, (Y ω, Z ω))) =
      rate ω + ‖Q ω‖ ^ 2 - T1 ω + T2 ω - T3 ω := by
    intro ω
    have hvpos := hvTot_pos (Z ω); have hdpos := hden_pos (Z ω); have hσpos := hσ2_pos (Z ω)
    rw [hrate_eq ω]
    simp only [sideInfoDensity, Real.log_mul (inv_pos.mpr hσpos).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    have hnorm_sub : ‖Q ω - sideInfoAlpha m vTot Ed (Z ω) * Y ω‖ ^ 2 =
        ‖Q ω‖ ^ 2 - 2 * (Real.sqrt Ed / vTot (Z ω)) *
          (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)).re +
        (Ed * ‖m (Z ω)‖ ^ 2 / vTot (Z ω) ^ 2) * ‖Y ω‖ ^ 2 := by
      rw [sub_eq_add_neg, norm_sq_add_two]
      have hconj : Q ω * starRingEnd ℂ (-(sideInfoAlpha m vTot Ed (Z ω) * Y ω)) =
          ((-(Real.sqrt Ed / vTot (Z ω)) : ℝ) : ℂ) *
            starRingEnd ℂ (starRingEnd ℂ (m (Z ω)) * Y ω * starRingEnd ℂ (Q ω)) := by
        simp only [sideInfoAlpha, map_neg, map_mul, map_div₀, Complex.conj_ofReal,
          Complex.conj_conj, Complex.ofReal_neg]; push_cast; ring
      have hnorm_a : ‖-(sideInfoAlpha m vTot Ed (Z ω) * Y ω)‖ ^ 2 =
          (Ed * ‖m (Z ω)‖ ^ 2 / vTot (Z ω) ^ 2) * ‖Y ω‖ ^ 2 := by
        simp only [sideInfoAlpha, norm_neg, norm_div, norm_mul, Complex.norm_real,
          RCLike.norm_conj, Real.norm_of_nonneg (Real.sqrt_nonneg Ed),
          Real.norm_of_nonneg hvpos.le, div_pow, mul_pow, Real.sq_sqrt hEd]
      rw [hconj, hnorm_a, Complex.re_ofReal_mul, Complex.conj_re]; ring
    rw [hnorm_sub]; simp only [sideInfoSigma2, T1, T2, T3]; field_simp [hvpos.ne', hdpos.ne']; ring
  have hinv_σ2_meas : Measurable (fun ω ↦ (sideInfoSigma2 m vTot Ed (Z ω))⁻¹) :=
    ((measurable_sideInfoSigma2 Ed hm_meas hvTot_meas).comp hZ).inv
  have hinv_σ2_int : Integrable (fun ω ↦ (sideInfoSigma2 m vTot Ed (Z ω))⁻¹) P := by
    refine hvTot_int.mono' hinv_σ2_meas.aestronglyMeasurable ?_
    filter_upwards [hae_den_ge_one] with ω hd
    have hvpos := hvTot_pos (Z ω)
    have hinv_eq : (sideInfoSigma2 m vTot Ed (Z ω))⁻¹ =
        vTot (Z ω) / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) := by simp only [sideInfoSigma2, inv_div]
    rw [Real.norm_of_nonneg (inv_pos.mpr (hσ2_pos (Z ω))).le, hinv_eq]
    exact (div_le_div_of_nonneg_left hvpos.le zero_lt_one hd).trans_eq (div_one _)
  have hQ_Z_indep : IndepFun (fun ω ↦ (sideInfoSigma2 m vTot Ed (Z ω))⁻¹) Q P :=
    hQ_indep.symm.comp
      (φ := fun u : ℂ × ℂ × γ ↦ (sideInfoSigma2 m vTot Ed u.2.2)⁻¹) (ψ := id)
      ((measurable_sideInfoSigma2 Ed hm_meas hvTot_meas).inv.comp measurable_snd.snd) measurable_id
  obtain ⟨hT1_int, hT1_eq⟩ := integrable_and_integral_mul_norm_sq hQ_Z_indep hinv_σ2_int hQ
  have hT3_aem : AEStronglyMeasurable T3 P := by
    have hcoeff_m : Measurable fun ω ↦
        Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) * (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) :=
      (measurable_const.mul ((hm_meas.comp hZ).norm.pow_const 2)).div
        ((hvTot_meas.comp hZ).mul ((hvTot_meas.comp hZ).sub
          (measurable_const.mul ((hm_meas.comp hZ).norm.pow_const 2))))
    exact hcoeff_m.aestronglyMeasurable.mul hY2.norm.integrable_sq.aestronglyMeasurable
  have hT3_int : Integrable T3 P := by
    refine hY2.norm.integrable_sq.mono' hT3_aem ?_
    filter_upwards [hae_den_ge_one] with ω hd
    have hvpos := hvTot_pos (Z ω); have hdpos := hden_pos (Z ω)
    have hcoeff_nn : 0 ≤ Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) * (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) :=
      div_nonneg (mul_nonneg hEd (sq_nonneg _)) (mul_pos hvpos hdpos).le
    have hcoeff_le : Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) * (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) ≤ 1 := by
      calc Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) * (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2))
          ≤ vTot (Z ω) / (vTot (Z ω) * 1) :=
            div_le_div₀ hvpos.le (hvTot_gt (Z ω)).le (mul_pos hvpos zero_lt_one)
              (mul_le_mul_of_nonneg_left hd hvpos.le)
        _ = 1 := by rw [mul_one, div_self hvpos.ne']
    simp only [T3, Real.norm_of_nonneg (mul_nonneg hcoeff_nn (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hcoeff_le
  have hT3_eq : ∫ ω, T3 ω ∂P =
      ∫ ω, Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) ∂P := by
    let coeff : Ω → ℝ := fun ω ↦
      Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) * (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2))
    have hcoeff_mZ : Measurable[comapMS Z] coeff :=
      ((measurable_const.mul (hm_meas.norm.pow_const 2)).div
        (hvTot_meas.mul (hvTot_meas.sub (measurable_const.mul (hm_meas.norm.pow_const 2))))).comp
        (comap_measurable Z)
    have hT3_fn : T3 = coeff * fun ω ↦ ‖Y ω‖ ^ 2 := rfl
    have hpull := condExp_mul_of_aestronglyMeasurable_left hcoeff_mZ.aestronglyMeasurable
      (hT3_fn ▸ hT3_int) hY2.norm.integrable_sq
    rw [← integral_condExp hZ.comap_le (f := T3), hT3_fn]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hvTot_cond] with ω h1 h2
    have hvpos := hvTot_pos (Z ω); have hdpos := hden_pos (Z ω)
    simp only [Pi.mul_apply] at h1 ⊢
    rw [h1, h2]; simp only [coeff]; field_simp [hvpos.ne', hdpos.ne']
  obtain ⟨hT2_int, hT2_eq⟩ := integral_sideInfo_cross_term hEd hZ hQ hW0 hQ_indep hW0_indep
    hG hWint hY hm_meas hvTot_meas hm_cond hvTot_gt hsqrt_vTot_2 hae_den_ge_one
  have h12 := integrable_fun_add hrate_int hQ2.norm.integrable_sq
  have h123 := integrable_fun_sub h12 hT1_int
  have h1234 := integrable_fun_add h123 hT2_int
  have hlog_int_P :
      Integrable (fun ω ↦ Real.log (sideInfoDensity m vTot Ed (Q ω, (Y ω, Z ω)))) P := by
    simp_rw [hlog_expand]; exact integrable_fun_sub h1234 hT3_int
  have hlog_eq_P :
      ∫ ω, Real.log (sideInfoDensity m vTot Ed (Q ω, (Y ω, Z ω))) ∂P = ∫ ω, rate ω ∂P := by
    simp_rw [hlog_expand]
    rw [integral_fun_sub h1234 hT3_int, integral_fun_add h123 hT2_int,
      integral_fun_sub h12 hT1_int, integral_fun_add hrate_int hQ2.norm.integrable_sq,
      hasLaw_stdComplexNormal_integral_norm_sq hQ, hT1_eq, hT2_eq, hT3_eq]
    have hint_d : Integrable
        (fun ω ↦ Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) P := by
      have hd_m : Measurable fun ω ↦
          Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) :=
        (measurable_const.mul ((hm_meas.comp hZ).norm.pow_const 2)).div
          ((hvTot_meas.comp hZ).sub (measurable_const.mul ((hm_meas.comp hZ).norm.pow_const 2)))
      refine hvTot_int.mono' hd_m.aestronglyMeasurable ?_
      filter_upwards [hae_den_ge_one] with ω hd
      have hdpos := hden_pos (Z ω)
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hEd (sq_nonneg _)) hdpos.le)]
      calc Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)
          ≤ Ed * ‖m (Z ω)‖ ^ 2 / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg hEd (sq_nonneg _)) zero_lt_one hd
        _ = Ed * ‖m (Z ω)‖ ^ 2 := div_one _
        _ ≤ vTot (Z ω) := (hvTot_gt (Z ω)).le
    have h2d : Integrable
        (fun ω ↦ 2 * Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) P :=
      (hint_d.const_mul 2).congr (ae_of_all _ fun ω ↦ by ring)
    have hone : (fun ω ↦ (sideInfoSigma2 m vTot Ed (Z ω))⁻¹ -
        (2 * Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) -
          Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2))) = fun _ ↦ 1 := by
      ext ω
      have hvpos := hvTot_pos (Z ω); have hdpos := hden_pos (Z ω)
      simp only [sideInfoSigma2, inv_div]; field_simp [hvpos.ne', hdpos.ne']; ring
    have hsum1 : (∫ ω, (sideInfoSigma2 m vTot Ed (Z ω))⁻¹ ∂P) -
        ((∫ ω, 2 * Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) ∂P) -
          (∫ ω, Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2) ∂P)) = 1 := by
      rw [← integral_fun_sub h2d hint_d,
        ← integral_fun_sub hinv_σ2_int (integrable_fun_sub h2d hint_d),
        hone, integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact (fun (r a b c : ℝ) (h : a - (b - c) = 1) ↦ by linarith)
      (∫ ω, rate ω ∂P) _ _ _ hsum1
  have hmap_aem : AEMeasurable (fun ω ↦ (Q ω, (Y ω, Z ω))) P :=
    hQ.aemeasurable.prodMk (hY2.aestronglyMeasurable.aemeasurable.prodMk hZ.aemeasurable)
  have hkl_lb := ofReal_integral_log_le_klDiv' (γ := γM) (μ := μM) hv_pos hv_int_μM
    ((integrable_map_measure hv_meas.log.aestronglyMeasurable hmap_aem).mpr hlog_int_P)
  have hlog_eq_γM : ∫ p, Real.log (sideInfoDensity m vTot Ed p) ∂γM = ∫ ω, rate ω ∂P :=
    (integral_map hmap_aem hv_meas.log.aestronglyMeasurable).trans hlog_eq_P
  rw [hlog_eq_γM, ← InformationTheory.mutualInfo_def, ← InformationTheory.mutualInfoRV_def]
    at hkl_lb
  have hne_top := mutualInfoRV_additive_noise_ne_top hZ hQ hW0 hQ_indep hW0_indep hG hWint hY
  have hreal_le :
      ∫ ω, rate ω ∂P ≤ (InformationTheory.mutualInfoRV Q (fun ω ↦ (Y ω, Z ω)) P).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hkl_lb
  have hdiv_le : (∫ ω, rate ω ∂P) / Real.log 2 ≤
      (InformationTheory.mutualInfoRV Q (fun ω ↦ (Y ω, Z ω)) P).toReal / Real.log 2 :=
    div_le_div_of_nonneg_right hreal_le (Real.log_pos one_lt_two).le
  have hlogb_eq :
      (∫ ω, Real.logb 2 (1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2)) ∂P) =
      (∫ ω, rate ω ∂P) / Real.log 2 := by
    have hfun : (fun ω ↦ Real.logb 2 (1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2))) =
        fun ω ↦ rate ω / Real.log 2 := rfl
    rw [hfun, integral_div]
  rw [hlogb_eq]; exact hdiv_le

/-- **Unconditional capacity lower bound with receiver side information** (Doob–Dynkin conditional
expectation form of `mutualInfoRV_additive_noise_sideInfo_lower_bound`):
if `Y = √Ed * G * Q + Wint + W0` where `Q ~ 𝒞𝒩(0, 1)` is independent of `(G, Wint, Z)` and
`W0 ~ 𝒞𝒩(0, 1)` is independent of `(Q, G, Wint, Z)`, then for `mZ = comap Z` and any `mZ`-measurable
version `V` with `P[‖Y‖² | mZ] =ᵐ[P] V`,
`E[log₂(1 + Ed * ‖P[G | mZ]‖² / (V - Ed * ‖P[G | mZ]‖²))] ≤ I(Q; (Y, Z)) / log 2`. -/
theorem mutualInfoRV_additive_noise_sideInfo_condExp_lower_bound
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q W0 G Wint Y : Ω → ℂ} {Z : Ω → γ} {Ed : ℝ} (hEd : 0 ≤ Ed)
    (hZ : Measurable Z)
    (hQ : HasLaw Q stdComplexNormal P)
    (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω, Z ω)) P)
    (hW0_indep : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω, Z ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω)
    {V : Ω → ℝ}
    (hV_sm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] V)
    (hV_cond : P[(fun ω ↦ ‖Y ω‖ ^ 2) | MeasurableSpace.comap Z inferInstance] =ᵐ[P] V) :
    ∫ ω, Real.logb 2 (1 + Ed * ‖P[G | MeasurableSpace.comap Z inferInstance] ω‖ ^ 2 /
        (V ω - Ed * ‖P[G | MeasurableSpace.comap Z inferInstance] ω‖ ^ 2)) ∂P ≤
      (InformationTheory.mutualInfoRV Q (fun ω ↦ (Y ω, Z ω)) P).toReal / Real.log 2 := by
  obtain ⟨m, hm_sm, hm_eq⟩ :=
    (stronglyMeasurable_condExp (μ := P) (m := comapMS Z) (f := G)).exists_eq_measurable_comp
  obtain ⟨v₀, hv₀_sm, hv₀_eq⟩ := hV_sm.exists_eq_measurable_comp
  have hm_meas : Measurable m := hm_sm.measurable
  have hv₀_meas : Measurable v₀ := hv₀_sm.measurable
  have hm_cond : P[G | comapMS Z] =ᵐ[P] fun ω ↦ m (Z ω) :=
    Filter.EventuallyEq.of_eq hm_eq
  have hv₀_cond : P[(fun ω ↦ ‖Y ω‖ ^ 2) | comapMS Z] =ᵐ[P] fun ω ↦ v₀ (Z ω) :=
    hV_cond.trans (Filter.EventuallyEq.of_eq hv₀_eq)
  have hae_lb : ∀ᵐ ω ∂P, 1 + Ed * ‖m (Z ω)‖ ^ 2 ≤ v₀ (Z ω) :=
    ae_one_add_mul_norm_sq_le_vTot hEd hZ hQ hW0 hQ_indep hW0_indep hG hWint hY
      hm_meas hv₀_meas hm_cond hv₀_cond
  let vTot : γ → ℝ := fun z ↦ max (v₀ z) (1 + Ed * ‖m z‖ ^ 2)
  have hvTot_meas : Measurable vTot :=
    hv₀_meas.max (measurable_const.add (measurable_const.mul (hm_meas.norm.pow_const 2)))
  have hvTot_eq_ae : (fun ω ↦ vTot (Z ω)) =ᵐ[P] V := by
    filter_upwards [hae_lb] with ω hle
    simp only [vTot, max_eq_left hle]
    exact (congrFun hv₀_eq ω).symm
  have hvTot_cond : P[(fun ω ↦ ‖Y ω‖ ^ 2) | comapMS Z] =ᵐ[P] fun ω ↦ vTot (Z ω) :=
    hV_cond.trans hvTot_eq_ae.symm
  have hvTot_gt : ∀ z, Ed * ‖m z‖ ^ 2 < vTot z := fun z ↦
    lt_of_lt_of_le (by linarith) (le_max_right (v₀ z) (1 + Ed * ‖m z‖ ^ 2))
  have hbound := mutualInfoRV_additive_noise_sideInfo_lower_bound hEd hZ hQ hW0 hQ_indep hW0_indep
    hG hWint hY hm_meas hvTot_meas hm_cond hvTot_cond hvTot_gt
  refine le_trans (le_of_eq ?_) hbound
  refine integral_congr_ae ?_
  filter_upwards [hvTot_eq_ae] with ω hv
  have hmω : P[G | comapMS Z] ω = m (Z ω) := congrFun hm_eq ω
  change Real.logb 2 (1 + Ed * ‖P[G | comapMS Z] ω‖ ^ 2 /
      (V ω - Ed * ‖P[G | comapMS Z] ω‖ ^ 2)) =
    Real.logb 2 (1 + Ed * ‖m (Z ω)‖ ^ 2 / (vTot (Z ω) - Ed * ‖m (Z ω)‖ ^ 2))
  rw [hmω, hv]

private lemma integral_norm_sq_eq_norm_sq_mean_add_var {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℂ} (hG : MemLp G 2 P) :
    ∫ ω, ‖G ω‖ ^ 2 ∂P = ‖∫ ω, G ω ∂P‖ ^ 2 + ∫ ω, ‖G ω - ∫ ω', G ω' ∂P‖ ^ 2 ∂P := by
  let gMean : ℂ := ∫ ω, G ω ∂P
  let dG : Ω → ℂ := fun ω ↦ G ω - gMean
  have hG_eq : G = fun ω ↦ gMean + dG ω := by ext ω; simp [dG]
  have hdG_mem : MemLp dG 2 P := hG.sub (memLp_const gMean)
  have hcross : ∫ ω, (gMean * starRingEnd ℂ (dG ω)).re ∂P = 0 := by
    have hint : Integrable (fun ω ↦ gMean * starRingEnd ℂ (dG ω)) P :=
      (integrable_conj (hdG_mem.integrable one_le_two)).const_mul gMean
    rw [← RCLike.re_eq_complex_re, integral_re hint, integral_const_mul, integral_conj,
      integral_sub (hG.integrable one_le_two) (integrable_const gMean)]
    simp [gMean]
  conv_lhs => rw [hG_eq]
  rw [integral_norm_sq_add_of_re_zero (memLp_const gMean) hdG_mem hcross,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_additive_noise_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q W0 G Wint Y : Ω → ℂ} {Ed : ℝ} (hEd : 0 ≤ Ed)
    (hQ : HasLaw Q stdComplexNormal P) (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω)) P)
    (hW0_indep : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hWint_mean : ∫ ω, Wint ω ∂P = 0)
    (hGWint_uncorr : ∫ ω, G ω * starRingEnd ℂ (Wint ω) ∂P = 0)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω) :
    ∫ ω, ‖Y ω‖ ^ 2 ∂P =
      Ed * ‖∫ ω, G ω ∂P‖ ^ 2 + Ed * ∫ ω, ‖G ω - ∫ ω', G ω' ∂P‖ ^ 2 ∂P +
        ∫ ω, ‖Wint ω‖ ^ 2 ∂P + 1 := by
  have hQ_indep' : IndepFun Q (fun ω ↦ (G ω, Wint ω, ())) P :=
    hQ_indep.comp (φ := id) (ψ := fun u : ℂ × ℂ ↦ (u.1, u.2, ())) measurable_id (by fun_prop)
  have hQ2 := hasLaw_stdComplexNormal_memLp hQ
  have hW02 := hasLaw_stdComplexNormal_memLp hW0
  have hY2 := memLp_additive_noise hQ hW0 hQ_indep' hG hWint hY
  let S : Ω → ℂ := fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω
  have hS2 : MemLp S 2 P := (hY2.sub hW02).ae_eq (ae_of_all _ fun ω ↦ by simp [S, hY])
  have hSW0_indep : IndepFun S W0 P :=
    hW0_indep.symm.comp
      (φ := fun p : ℂ × ℂ × ℂ ↦ ((Real.sqrt Ed : ℝ) : ℂ) * p.2.1 * p.1 + p.2.2)
      (ψ := id) (by fun_prop) measurable_id
  have hStep1 : ∫ ω, ‖Y ω‖ ^ 2 ∂P = ∫ ω, ‖S ω‖ ^ 2 ∂P + 1 := by
    have hY_eq : Y = fun ω ↦ S ω + W0 ω := by ext ω; simp [S, hY]
    have hSW0_zero : ∫ ω, (S ω * starRingEnd ℂ (W0 ω)).re ∂P = 0 := by
      have h2 :=
        (integrable_and_integral_two_re_mul_conj_zero
          hSW0_indep (hS2.integrable one_le_two) hW0).2
      rw [integral_const_mul] at h2; linarith
    rw [hY_eq, integral_norm_sq_add_of_re_zero hS2 hW02 hSW0_zero,
      hasLaw_stdComplexNormal_integral_norm_sq hW0]
  let Sig : Ω → ℂ := fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω
  have hSig2 : MemLp Sig 2 P := (hS2.sub hWint).ae_eq (ae_of_all _ fun ω ↦ by simp [Sig, S])
  have hSigW_zero : ∫ ω, (Sig ω * starRingEnd ℂ (Wint ω)).re ∂P = 0 := by
    let gMean : ℂ := ∫ ω, G ω ∂P
    let F : Ω → ℂ := fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * (G ω * starRingEnd ℂ (Wint ω))
    have hF_indep : IndepFun F Q P :=
      hQ_indep.symm.comp
        (φ := fun u : ℂ × ℂ ↦ ((Real.sqrt Ed : ℝ) : ℂ) * (u.1 * starRingEnd ℂ u.2))
        (ψ := id) (by fun_prop) measurable_id
    have h1 : Integrable (fun ω ↦ G ω * starRingEnd ℂ (Wint ω)) P :=
      hG.integrable_mul (memLp_conj hWint)
    have h1_sub : Integrable (fun ω ↦ (G ω - gMean) * starRingEnd ℂ (Wint ω)) P :=
      (hG.sub (memLp_const gMean)).integrable_mul (memLp_conj hWint)
    have h2 : Integrable (fun ω ↦ gMean * starRingEnd ℂ (Wint ω)) P :=
      (integrable_conj (hWint.integrable one_le_two)).const_mul gMean
    have hF_int : Integrable F P := h1.const_mul ((Real.sqrt Ed : ℝ) : ℂ)
    have hF_zero : ∫ ω, F ω ∂P = 0 := by
      have hGmW : ∫ ω, (G ω - gMean) * starRingEnd ℂ (Wint ω) ∂P = 0 := by
        have hsub : (fun ω ↦ (G ω - gMean) * starRingEnd ℂ (Wint ω)) =
            fun ω ↦ G ω * starRingEnd ℂ (Wint ω) - gMean * starRingEnd ℂ (Wint ω) := by
          ext ω; ring
        rw [hsub, integral_sub h1 h2, hGWint_uncorr, integral_const_mul, integral_conj,
          hWint_mean, map_zero, mul_zero, sub_zero]
      have hsplit : F = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) *
          ((G ω - gMean) * starRingEnd ℂ (Wint ω) + gMean * starRingEnd ℂ (Wint ω)) := by
        ext ω; simp only [F]; ring
      rw [hsplit, integral_const_mul, integral_add h1_sub h2, hGmW, integral_const_mul,
        integral_conj, hWint_mean, map_zero, mul_zero, add_zero, mul_zero]
    have hFQ_int := hF_indep.integrable_mul hF_int (hQ2.integrable one_le_two)
    have hFQ_eq := hF_indep.integral_fun_mul_eq_mul_integral hF_int.aestronglyMeasurable
      (hQ2.integrable one_le_two).aestronglyMeasurable
    have hprod_eq : (fun ω ↦ (Sig ω * starRingEnd ℂ (Wint ω)).re) =
        fun ω ↦ ((F * Q) ω).re := by ext ω; simp only [Pi.mul_apply, Sig, F]; congr 1; ring
    rw [hprod_eq, ← RCLike.re_eq_complex_re, integral_re hFQ_int]
    change RCLike.re (∫ ω, F ω * Q ω ∂P) = 0
    rw [hFQ_eq, hF_zero, zero_mul, map_zero]
  have hSig_sq : ∫ ω, ‖Sig ω‖ ^ 2 ∂P = Ed * ∫ ω, ‖G ω‖ ^ 2 ∂P := by
    have hQG_indep : IndepFun (fun ω ↦ Ed * ‖G ω‖ ^ 2) Q P :=
      hQ_indep.symm.comp (φ := fun u : ℂ × ℂ ↦ Ed * ‖u.1‖ ^ 2) (ψ := id)
        (by fun_prop) measurable_id
    have heq : (fun ω ↦ ‖Sig ω‖ ^ 2) = fun ω ↦ (Ed * ‖G ω‖ ^ 2) * ‖Q ω‖ ^ 2 := by
      ext ω; simp only [Sig, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg Ed), mul_pow, Real.sq_sqrt hEd]
    rw [heq, (integrable_and_integral_mul_norm_sq hQG_indep
      (hG.norm.integrable_sq.const_mul Ed) hQ).2, integral_const_mul]
  have hS_eq : S = fun ω ↦ Sig ω + Wint ω := rfl
  rw [hStep1, hS_eq, integral_norm_sq_add_of_re_zero hSig2 hWint hSigW_zero, hSig_sq,
    integral_norm_sq_eq_norm_sq_mean_add_var hG]
  ring

/-- **Channel hardening capacity lower bound**: on any probability space `(Ω, P)`, if
`Y = √Ed * G * Q + Wint + W0` where `Q, W0 ~ 𝒞𝒩(0, 1)`, `Q` is independent of `(G, Wint)`,
`W0` is independent of `(Q, G, Wint)`, `G, Wint ∈ L²(P)`, `E[Wint] = 0`, and `E[G * conj Wint] = 0`,
then
`log₂(1 + Ed * ‖E[G]‖² / (Ed * E[‖G - E[G]‖²] + E[‖Wint‖²] + 1)) ≤ I(Q; Y) / log 2`. -/
theorem mutualInfoRV_additive_noise_hardening_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q W0 G Wint Y : Ω → ℂ} {Ed : ℝ} (hEd : 0 ≤ Ed)
    (hQ : HasLaw Q stdComplexNormal P)
    (hW0 : HasLaw W0 stdComplexNormal P)
    (hQ_indep : IndepFun Q (fun ω ↦ (G ω, Wint ω)) P)
    (hW0_indep : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω)) P)
    (hG : MemLp G 2 P) (hWint : MemLp Wint 2 P)
    (hWint_mean : ∫ ω, Wint ω ∂P = 0)
    (hGWint_uncorr : ∫ ω, G ω * starRingEnd ℂ (Wint ω) ∂P = 0)
    (hY : Y = fun ω ↦ ((Real.sqrt Ed : ℝ) : ℂ) * G ω * Q ω + Wint ω + W0 ω) :
    Real.logb 2
      (1 + Ed * ‖∫ ω, G ω ∂P‖ ^ 2 /
        (Ed * ∫ ω, ‖G ω - ∫ ω', G ω' ∂P‖ ^ 2 ∂P + ∫ ω, ‖Wint ω‖ ^ 2 ∂P + 1)) ≤
      (InformationTheory.mutualInfoRV Q Y P).toReal / Real.log 2 := by
  let Z : Ω → Unit := fun _ ↦ ()
  have hZ : Measurable Z := measurable_const
  have hQ_indep' : IndepFun Q (fun ω ↦ (G ω, Wint ω, Z ω)) P :=
    hQ_indep.comp (φ := id) (ψ := fun u : ℂ × ℂ ↦ (u.1, u.2, ())) measurable_id (by fun_prop)
  have hW0_indep' : IndepFun W0 (fun ω ↦ (Q ω, G ω, Wint ω, Z ω)) P :=
    hW0_indep.comp (φ := id) (ψ := fun u : ℂ × ℂ × ℂ ↦ (u.1, u.2.1, u.2.2, ()))
      measurable_id (by fun_prop)
  let gMean : ℂ := ∫ ω, G ω ∂P
  let vTotVal : ℝ :=
    Ed * ‖gMean‖ ^ 2 + Ed * ∫ ω, ‖G ω - gMean‖ ^ 2 ∂P + ∫ ω, ‖Wint ω‖ ^ 2 ∂P + 1
  have hcomap : comapMS Z = ⊥ := by
    ext s
    simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
    constructor
    · rintro ⟨B, _, rfl⟩
      apply Subsingleton.set_cases (p := fun S : Set Unit ↦ Z ⁻¹' S = ∅ ∨ Z ⁻¹' S = Set.univ)
      all_goals simp
    · rintro (rfl | rfl)
      · exact ⟨∅, MeasurableSet.empty, rfl⟩
      · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩
  have hm_cond : P[G | comapMS Z] =ᵐ[P] fun _ ↦ gMean := by
    rw [hcomap, condExp_bot (μ := P) G]
  have hY2 := memLp_additive_noise hQ hW0 hQ_indep' hG hWint hY
  have hY_sq_eq : ∫ ω, ‖Y ω‖ ^ 2 ∂P = vTotVal :=
    integral_additive_noise_norm_sq hEd hQ hW0 hQ_indep hW0_indep hG hWint
      hWint_mean hGWint_uncorr hY
  have hvTot_cond : P[(fun ω ↦ ‖Y ω‖ ^ 2) | comapMS Z] =ᵐ[P] fun _ ↦ vTotVal := by
    rw [hcomap, condExp_bot (μ := P) (fun ω ↦ ‖Y ω‖ ^ 2), hY_sq_eq]
  have hvTot_gt : ∀ _ : Unit, Ed * ‖gMean‖ ^ 2 < vTotVal := fun _ ↦ by
    have h1 : 0 ≤ Ed * ∫ ω, ‖G ω - gMean‖ ^ 2 ∂P :=
      mul_nonneg hEd (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : 0 ≤ ∫ ω, ‖Wint ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    simp only [vTotVal]; linarith
  have hbound := mutualInfoRV_additive_noise_sideInfo_lower_bound hEd hZ hQ hW0 hQ_indep' hW0_indep'
    hG hWint hY (m := fun _ : Unit ↦ gMean) (vTot := fun _ : Unit ↦ vTotVal)
    measurable_const measurable_const hm_cond hvTot_cond hvTot_gt
  have hsub : vTotVal - Ed * ‖gMean‖ ^ 2 =
      Ed * ∫ ω, ‖G ω - gMean‖ ^ 2 ∂P + ∫ ω, ‖Wint ω‖ ^ 2 ∂P + 1 := by
    simp only [vTotVal]; ring
  have hLHS : (∫ _ : Ω, Real.logb 2
      (1 + Ed * ‖gMean‖ ^ 2 / (vTotVal - Ed * ‖gMean‖ ^ 2)) ∂P) =
      Real.logb 2 (1 + Ed * ‖gMean‖ ^ 2 /
        (Ed * ∫ ω, ‖G ω - gMean‖ ^ 2 ∂P + ∫ ω, ‖Wint ω‖ ^ 2 ∂P + 1)) := by
    rw [hsub, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hRHS : InformationTheory.mutualInfoRV Q (fun ω ↦ (Y ω, Z ω)) P =
      InformationTheory.mutualInfoRV Q Y P := by
    refine le_antisymm ?_ ?_
    · have hcomp : (fun ω ↦ (Y ω, Z ω)) = (fun y : ℂ ↦ (y, ())) ∘ Y := rfl
      have hid : Q = id ∘ Q := rfl
      rw [hcomp, hid]
      exact InformationTheory.mutualInfoRV_comp_le hQ.aemeasurable
        hY2.aestronglyMeasurable.aemeasurable measurable_id (measurable_id.prodMk measurable_const)
    · have hcomp : Y = Prod.fst ∘ (fun ω ↦ (Y ω, Z ω)) := rfl
      have hid : Q = id ∘ Q := rfl
      rw [hcomp, hid]
      exact InformationTheory.mutualInfoRV_comp_le hQ.aemeasurable
        (hY2.aestronglyMeasurable.aemeasurable.prodMk hZ.aemeasurable)
        measurable_id measurable_fst
  rw [hLHS, hRHS] at hbound
  exact hbound

end CapacityLowerBounds

end Papers.arxiv_2209_02777
