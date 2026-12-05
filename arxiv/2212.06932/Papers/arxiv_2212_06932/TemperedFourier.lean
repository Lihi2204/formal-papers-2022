module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
public import TauCeti.Analysis.Fourier.ChangeOfVariables
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Tempered Fourier Transforms and Distributional Integrals (Appendix B Foundations)

This module formalizes the foundational tempered-distribution results from Appendix B of
Klyuev and Raman, *Multiplication Kernels for the Analytic Langlands Program in Genus Zero*,
`arXiv:2212.06932`:

* The paper's Fourier transform convention `(𝓕_p f)(y) = ∫ x, exp(i ⟪x, y⟫_ℝ) * f x` on a
  finite-dimensional real inner product space `E`, bridged to Mathlib's `𝓕` and `𝓕⁻` on both
  `𝓢(E, ℂ)` and `𝓢'(E, ℂ)`, together with the complex-bilinear Fourier transform on `ℂ` and
  `EuclideanSpace ℂ (Fin n)`.
* Representation of tempered distributions by locally integrable functions (`IsRepresentedBy`),
  almost-everywhere uniqueness, and pointwise uniqueness at points of continuity.
* Definition B.2 (`HasDistIntegral`, `distIntegral`): the distributional integral
  `∫ dx T(x) := (𝓕_p T)(0)`, its uniqueness, invariance under Fourier transform normalization,
  and consistency with the Bochner integral on `L¹`.
* Proposition B.1 (`prop_conditional_paperFourier`, `prop_conditional_complexBilinFourier`):
  uniformly bounded conditional Fourier integrals converging uniformly on compact sets represent
  the distributional Fourier transform.
* Lemma B.7 (`lemma_conv_schwartz_of_bounded` and its Schwartz and complex-bilinear corollaries):
  convolution of a bounded measurable function whose Fourier transform has temperate growth with a
  Schwartz function is Schwartz and satisfies the Fourier-multiplication identity.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff LineDeriv

/-! ### Private Linear-Equivalence and Measure Helpers -/

section Helpers

private noncomputable def scaleCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) : E ≃L[ℝ] E where
  toFun x := c • x
  map_add' := smul_add c
  map_smul' r x := smul_comm c r x
  invFun x := c⁻¹ • x
  left_inv x := inv_smul_smul₀ hc x
  right_inv x := smul_inv_smul₀ hc x
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private lemma scaleCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (x : E) : scaleCLE c hc x = c • x := rfl

private lemma scaleCLE_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (x : E) : (scaleCLE c hc).symm x = c⁻¹ • x := rfl

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
private lemma inv_two_pi_ne_zero : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero two_pi_ne_zero

private lemma norm_exp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma det_cle_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := by
  rw [← LinearEquiv.coe_det A.toLinearEquiv]
  exact Units.ne_zero _

private lemma det_symm_abs_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) :
    |LinearMap.det (A.symm : E →ₗ[ℝ] E)|⁻¹ = |LinearMap.det (A : E →ₗ[ℝ] E)| := by
  have h : LinearMap.det (A.symm : E →ₗ[ℝ] E) = (LinearMap.det (A : E →ₗ[ℝ] E))⁻¹ :=
    LinearEquiv.det_coe_symm A.toLinearEquiv
  rw [h, abs_inv, inv_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma adjoint_eq_self_of_inner {A : E ≃L[ℝ] E}
    (hA : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) :
    ContinuousLinearMap.adjoint (A : E →L[ℝ] E) = (A : E →L[ℝ] E) := by
  ext x; refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; exact (hA x y).symm

variable [MeasurableSpace E] [BorelSpace E]

private lemma integral_comp_cle (A : E ≃L[ℝ] E) (f : E → ℂ) :
    ∫ x : E, f (A x) = |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ • ∫ y : E, f y := by
  have hmap : Measure.map A (volume : Measure E) =
      ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • (volume : Measure E) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) (det_cle_ne_zero A)
  have heq := MeasureTheory.integral_map_equiv (μ := (volume : Measure E))
    A.toHomeomorph.toMeasurableEquiv f
  change ∫ y, f y ∂Measure.map A volume = ∫ x, f (A x) at heq
  rw [← heq, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

private lemma integrable_comp_cle_iff (A : E ≃L[ℝ] E) (f : E → ℂ) :
    Integrable (fun x => f (A x)) volume ↔ Integrable f volume := by
  have hdet := det_cle_ne_zero A
  have hmap : Measure.map A (volume : Measure E) =
      ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • (volume : Measure E) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
  have hpos : ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))).ne'
  have heq : Integrable f (Measure.map A volume) ↔ Integrable (f ∘ A) volume :=
    A.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrable_map_iff
  rw [hmap, integrable_smul_measure hpos ENNReal.ofReal_ne_top] at heq
  exact heq.symm

private lemma locallyIntegrable_comp_cle_iff (A : E ≃L[ℝ] E) (f : E → ℂ) :
    LocallyIntegrable (fun x => f (A x)) volume ↔ LocallyIntegrable f volume := by
  have haux : ∀ (B : E ≃L[ℝ] E) (g : E → ℂ),
      LocallyIntegrable g volume → LocallyIntegrable (fun x => g (B x)) volume := by
    intro B g hg
    rw [MeasureTheory.locallyIntegrable_iff] at hg ⊢
    intro K hK
    have hK' : IsCompact (B '' K) := hK.image B.continuous
    have hcomp := (integrable_comp_cle_iff B ((B '' K).indicator g)).mpr
      ((integrable_indicator_iff hK'.measurableSet).mpr (hg (B '' K) hK'))
    refine (integrable_indicator_iff hK.measurableSet).mp
      (hcomp.congr (Filter.Eventually.of_forall fun x => ?_))
    by_cases hx : x ∈ K
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_image_of_mem B hx)]
    · have hx' : B x ∉ B '' K := fun ⟨y, hy, hxy⟩ => hx (B.injective hxy ▸ hy)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  exact ⟨fun h => by simpa using haux A.symm (fun x => f (A x)) h, haux A f⟩

/-- Self-adjoint linear change of variables on the inverse Fourier transform of a Schwartz
function: `𝓕⁻ h (A y) = |det A|⁻¹ • 𝓕⁻ (h ∘ A⁻¹) y`. -/
private lemma comp_fourierInv_eq_smul_fourierInv_comp {A : E ≃L[ℝ] E}
    (hA : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (h : 𝓢(E, ℂ)) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕⁻ h) =
      (|LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ : ℝ) •
        𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm h) := by
  ext y
  change (𝓕⁻ h) (A y) = (|LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ : ℝ) •
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm h)) y
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  have hcv := ContinuousLinearEquiv.fourierInv_comp A.symm (h : E → ℂ) y
  have hadj : ContinuousLinearMap.adjoint ((A.symm).symm : E →L[ℝ] E) = (A : E →L[ℝ] E) :=
    adjoint_eq_self_of_inner hA
  rw [hadj] at hcv
  change 𝓕⁻ (⇑h ∘ ⇑A.symm) y = |LinearMap.det (A.symm : E →ₗ[ℝ] E)|⁻¹ • 𝓕⁻ (⇑h) (A y) at hcv
  rw [det_symm_abs_inv A] at hcv
  change 𝓕⁻ (⇑h) (A y) = |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ • 𝓕⁻ (⇑h ∘ ⇑A.symm) y
  rw [hcv, smul_smul, inv_mul_cancel₀ (abs_pos.mpr (det_cle_ne_zero A)).ne', one_smul]

end Helpers

/-! ### Part 1: Paper Fourier Transform Conventions -/

section PaperFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Function-level paper Fourier transform `(𝓕_p f)(y) = ∫ x, exp(i ⟪x, y⟫_ℝ) * f x`. -/
noncomputable def paperFourierFun (f : E → ℂ) (y : E) : ℂ :=
  ∫ x : E, Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f x

theorem paperFourierFun_def :
    paperFourierFun (E := E) =
      fun f y => ∫ x : E, Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f x := by rfl

theorem paperFourierFun_eq_integral (f : E → ℂ) (y : E) :
    paperFourierFun f y = ∫ x : E, Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f x := by rfl

/-- Bridge between the function-level paper Fourier transform and Mathlib's `𝓕⁻`. -/
theorem paperFourierFun_eq_fourierInv (f : E → ℂ) (y : E) :
    paperFourierFun f y = 𝓕⁻ f ((2 * Real.pi)⁻¹ • y) := by
  rw [paperFourierFun_eq_integral, Real.fourierInv_eq']
  congr 1; ext x
  rw [smul_eq_mul, inner_smul_right]
  congr 2; push_cast; field_simp [Real.pi_ne_zero]

@[simp]
theorem paperFourierFun_zero (f : E → ℂ) : paperFourierFun f 0 = ∫ x : E, f x := by
  simp [paperFourierFun_eq_integral]

/-- Function-level inverse paper Fourier transform
`(𝓕_p⁻¹ f)(x) = (2π)^{-dim E} ∫ y, exp(-i ⟪x, y⟫_ℝ) * f y`. -/
noncomputable def paperFourierInvFun (f : E → ℂ) (x : E) : ℂ :=
  ((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ y : E, Complex.exp (-Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f y

theorem paperFourierInvFun_def :
    paperFourierInvFun (E := E) = fun f x =>
      ((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹ *
        ∫ y : E, Complex.exp (-Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f y := by rfl

theorem paperFourierInvFun_eq_fourier (f : E → ℂ) (x : E) :
    paperFourierInvFun f x =
      ((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹ * 𝓕 f ((2 * Real.pi)⁻¹ • x) := by
  rw [paperFourierInvFun, Real.fourier_eq']
  congr 1; congr 1; ext y
  rw [smul_eq_mul, inner_smul_right, real_inner_comm y x]
  congr 2; push_cast; field_simp [Real.pi_ne_zero]

/-- The paper Fourier transform as a continuous linear map on Schwartz space `𝓢(E, ℂ)`. -/
noncomputable def paperFourierSchwartz : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (scaleCLE (E := E) (2 * Real.pi)⁻¹ inv_two_pi_ne_zero)).comp
    (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ))

theorem paperFourierSchwartz_eq_fourierInv (h : 𝓢(E, ℂ)) (y : E) :
    paperFourierSchwartz h y = 𝓕⁻ h ((2 * Real.pi)⁻¹ • y) := by rfl

@[simp]
theorem paperFourierSchwartz_apply (h : 𝓢(E, ℂ)) (y : E) :
    paperFourierSchwartz h y = paperFourierFun h y := by
  rw [paperFourierSchwartz_eq_fourierInv, SchwartzMap.fourierInv_coe,
    paperFourierFun_eq_fourierInv]

theorem paperFourierSchwartz_zero_apply (h : 𝓢(E, ℂ)) :
    paperFourierSchwartz h 0 = ∫ x : E, h x := by
  rw [paperFourierSchwartz_apply, paperFourierFun_zero]

/-- The inverse paper Fourier transform as a continuous linear map on Schwartz space `𝓢(E, ℂ)`. -/
noncomputable def paperFourierInvSchwartz : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (scaleCLE (E := E) (2 * Real.pi)⁻¹ inv_two_pi_ne_zero)).comp
      (FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)))

theorem paperFourierInvSchwartz_eq_fourier (h : 𝓢(E, ℂ)) (x : E) :
    paperFourierInvSchwartz h x =
      ((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹ * 𝓕 h ((2 * Real.pi)⁻¹ • x) := by rfl

@[simp]
theorem paperFourierInvSchwartz_apply (h : 𝓢(E, ℂ)) (x : E) :
    paperFourierInvSchwartz h x = paperFourierInvFun h x := by
  rw [paperFourierInvSchwartz_eq_fourier, SchwartzMap.fourier_coe,
    paperFourierInvFun_eq_fourier]

/-- Fourier inversion on Schwartz space: `𝓕_p⁻¹ (𝓕_p h) = h`. -/
@[simp]
theorem paperFourierInvSchwartz_paperFourierSchwartz (h : 𝓢(E, ℂ)) :
    paperFourierInvSchwartz (paperFourierSchwartz h) = h := by
  ext x
  rw [paperFourierInvSchwartz_eq_fourier, SchwartzMap.fourier_coe]
  have hfun : (paperFourierSchwartz h : E → ℂ) =
      fun y => 𝓕⁻ (h : E → ℂ) ((2 * Real.pi)⁻¹ • y) := by
    ext y; rw [paperFourierSchwartz_eq_fourierInv, SchwartzMap.fourierInv_coe]
  rw [hfun, TauCeti.fourier_comp_smul]
  have hpos : 0 < (2 * Real.pi : ℝ) ^ Module.finrank ℝ E := pow_pos Real.two_pi_pos _
  rw [inv_pow, abs_inv, abs_of_pos hpos, inv_inv, inv_inv, smul_inv_smul₀ two_pi_ne_zero,
    ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq, Complex.real_smul]
  push_cast; rw [inv_mul_cancel_left₀ (by exact_mod_cast hpos.ne')]

/-- Fourier inversion on Schwartz space: `𝓕_p (𝓕_p⁻¹ h) = h`. -/
@[simp]
theorem paperFourierSchwartz_paperFourierInvSchwartz (h : 𝓢(E, ℂ)) :
    paperFourierSchwartz (paperFourierInvSchwartz h) = h := by
  ext y
  rw [paperFourierSchwartz_eq_fourierInv, SchwartzMap.fourierInv_coe]
  have hfun : (paperFourierInvSchwartz h : E → ℂ) =
      fun x => ((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹ •
        𝓕 (h : E → ℂ) ((2 * Real.pi)⁻¹ • x) := by
    ext x; rw [paperFourierInvSchwartz_eq_fourier, SchwartzMap.fourier_coe, smul_eq_mul]
  have hsmul : 𝓕⁻ (fun x => ((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹ •
      𝓕 (h : E → ℂ) ((2 * Real.pi)⁻¹ • x)) ((2 * Real.pi)⁻¹ • y) =
      ((2 * Real.pi : ℂ) ^ Module.finrank ℝ E)⁻¹ •
        𝓕⁻ (fun x => 𝓕 (h : E → ℂ) ((2 * Real.pi)⁻¹ • x)) ((2 * Real.pi)⁻¹ • y) := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]; congr 1; ext x; rw [smul_comm]
  rw [hfun, hsmul, TauCeti.fourierInv_comp_smul]
  have hpos : 0 < (2 * Real.pi : ℝ) ^ Module.finrank ℝ E := pow_pos Real.two_pi_pos _
  rw [inv_pow, abs_inv, abs_of_pos hpos, inv_inv, inv_inv, smul_inv_smul₀ two_pi_ne_zero,
    ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq, Complex.real_smul, smul_eq_mul]
  push_cast; rw [inv_mul_cancel_left₀ (by exact_mod_cast hpos.ne')]

/-- Double paper Fourier transform on Schwartz space:
`(𝓕_p (𝓕_p h))(x) = (2π)^{dim E} • h(-x)`. -/
theorem paperFourierSchwartz_paperFourierSchwartz_apply (h : 𝓢(E, ℂ)) (x : E) :
    paperFourierSchwartz (paperFourierSchwartz h) x =
      ((2 * Real.pi) ^ Module.finrank ℝ E) • h (-x) := by
  rw [paperFourierSchwartz_eq_fourierInv, SchwartzMap.fourierInv_coe]
  have hfun : (paperFourierSchwartz h : E → ℂ) =
      fun y => 𝓕⁻ (h : E → ℂ) ((2 * Real.pi)⁻¹ • y) := by
    ext y; rw [paperFourierSchwartz_eq_fourierInv, SchwartzMap.fourierInv_coe]
  rw [hfun, TauCeti.fourierInv_comp_smul]
  have hpos : 0 < (2 * Real.pi : ℝ) ^ Module.finrank ℝ E := pow_pos Real.two_pi_pos _
  rw [inv_pow, abs_inv, abs_of_pos hpos, inv_inv, inv_inv, smul_inv_smul₀ two_pi_ne_zero,
    Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]

/-- Bilinear transpose identity for the paper Fourier transform on `𝓢(E, ℂ)`. -/
theorem paperFourierSchwartz_integral_mul_eq (f g : 𝓢(E, ℂ)) :
    ∫ y : E, paperFourierSchwartz f y * g y = ∫ x : E, f x * paperFourierSchwartz g x := by
  have hint : Integrable (fun p : E × E =>
      Complex.exp (Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) * f p.2 * g p.1)
      (volume.prod volume) := by
    refine Integrable.mono' ((g.integrable (μ := volume)).norm.mul_prod
        (f.integrable (μ := volume)).norm) ?_ ?_
    · exact (by fun_prop : Continuous fun p : E × E =>
        Complex.exp (Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) * f p.2 * g p.1).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul, mul_comm]
  calc ∫ y : E, paperFourierSchwartz f y * g y
      = ∫ y : E, ∫ x : E, Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f x * g y := by
        congr 1; ext y; rw [paperFourierSchwartz_apply, paperFourierFun_eq_integral,
          integral_mul_const]
    _ = ∫ x : E, ∫ y : E, Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f x * g y :=
        integral_integral_swap hint
    _ = ∫ x : E, f x * paperFourierSchwartz g x := by
        congr 1; ext x
        rw [paperFourierSchwartz_apply, paperFourierFun_eq_integral, ← integral_const_mul]
        congr 1; ext y; rw [real_inner_comm x y]; ring

/-- Directional derivative under the paper Fourier transform on `𝓢(E, ℂ)`. -/
theorem paperFourierSchwartz_lineDerivOp (h : 𝓢(E, ℂ)) (m : E) :
    paperFourierSchwartz (∂_{m} h) =
      (-Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun y => (⟪y, m⟫_ℝ : ℂ))
        (paperFourierSchwartz h) := by
  have htg : (fun y : E => (⟪y, m⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  have htg' : (fun y : E => ⟪y, m⟫_ℝ).HasTemperateGrowth := by fun_prop
  ext y
  rw [paperFourierSchwartz_eq_fourierInv, SchwartzMap.fourierInv_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg,
    SchwartzMap.smulLeftCLM_apply_apply htg', paperFourierSchwartz_eq_fourierInv,
    inner_smul_left, RCLike.conj_to_real, Complex.real_smul, smul_eq_mul]
  push_cast
  have h2 : (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast two_pi_ne_zero)
  linear_combination -(Complex.I * ((⟪y, m⟫_ℝ : ℂ) * 𝓕⁻ h ((2 * Real.pi)⁻¹ • y))) * h2

/-- Directional derivative of the paper Fourier transform on `𝓢(E, ℂ)`. -/
theorem lineDerivOp_paperFourierSchwartz (h : 𝓢(E, ℂ)) (m : E) :
    ∂_{m} (paperFourierSchwartz h) =
      paperFourierSchwartz
        (Complex.I • SchwartzMap.smulLeftCLM ℂ (fun x => (⟪x, m⟫_ℝ : ℂ)) h) := by
  have htg : (fun x : E => (⟪x, m⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  have htg' : (fun x : E => ⟪x, (2 * Real.pi)⁻¹ • m⟫_ℝ).HasTemperateGrowth := by fun_prop
  have hcomp : paperFourierSchwartz h = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (scaleCLE (E := E) (2 * Real.pi)⁻¹ inv_two_pi_ne_zero) (𝓕⁻ h) := rfl
  rw [hcomp, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, scaleCLE_apply,
    SchwartzMap.lineDerivOp_fourierInv_eq]
  ext y
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleCLE_apply, paperFourierSchwartz_eq_fourierInv]
  congr 2; ext x
  rw [smul_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg',
    SchwartzMap.smulLeftCLM_apply_apply htg, inner_smul_right, Complex.real_smul]
  simp only [smul_eq_mul]; push_cast
  have h2 : (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast two_pi_ne_zero)
  linear_combination (Complex.I * ((⟪x, m⟫_ℝ : ℂ) * h x)) * h2

/-- The paper Fourier transform on tempered distributions `𝓢'(E, ℂ)`. -/
noncomputable def paperFourierDist : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (paperFourierSchwartz (E := E))

@[simp]
theorem paperFourierDist_apply (T : 𝓢'(E, ℂ)) (h : 𝓢(E, ℂ)) :
    paperFourierDist T h = T (paperFourierSchwartz h) := by rfl

/-- The inverse paper Fourier transform on tempered distributions `𝓢'(E, ℂ)`. -/
noncomputable def paperFourierInvDist : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (paperFourierInvSchwartz (E := E))

@[simp]
theorem paperFourierInvDist_apply (T : 𝓢'(E, ℂ)) (h : 𝓢(E, ℂ)) :
    paperFourierInvDist T h = T (paperFourierInvSchwartz h) := by rfl

@[simp]
theorem paperFourierInvDist_paperFourierDist (T : 𝓢'(E, ℂ)) :
    paperFourierInvDist (paperFourierDist T) = T := by ext h; simp

@[simp]
theorem paperFourierDist_paperFourierInvDist (T : 𝓢'(E, ℂ)) :
    paperFourierDist (paperFourierInvDist T) = T := by ext h; simp

/-- The distributional and Schwartz paper Fourier transforms agree on `𝓢(E, ℂ)`. -/
theorem paperFourierDist_toTemperedDistributionCLM_eq (f : 𝓢(E, ℂ)) :
    paperFourierDist (f : 𝓢'(E, ℂ)) = (paperFourierSchwartz f : 𝓢'(E, ℂ)) := by
  ext g
  simp only [paperFourierDist_apply, SchwartzMap.coe_apply, smul_eq_mul]
  calc ∫ x : E, paperFourierSchwartz g x * f x
      = ∫ x : E, f x * paperFourierSchwartz g x := by congr 1; ext x; exact mul_comm _ _
    _ = ∫ y : E, paperFourierSchwartz f y * g y := (paperFourierSchwartz_integral_mul_eq f g).symm
    _ = ∫ y : E, g y * paperFourierSchwartz f y := by congr 1; ext y; exact mul_comm _ _

/-- Explicit relation between `paperFourierDist` and Mathlib's `𝓕⁻` on tempered distributions. -/
theorem paperFourierDist_eq_fourierInv_of_comp (T : 𝓢'(E, ℂ)) (h h' : 𝓢(E, ℂ))
    (hh' : ∀ x : E, h' x = h ((2 * Real.pi) • x)) :
    paperFourierDist T h = ((2 * Real.pi : ℝ) ^ Module.finrank ℝ E) • (𝓕⁻ T) h' := by
  have hA : ∀ x y : E,
      ⟪scaleCLE (2 * Real.pi)⁻¹ inv_two_pi_ne_zero x, y⟫_ℝ =
        ⟪x, scaleCLE (2 * Real.pi)⁻¹ inv_two_pi_ne_zero y⟫_ℝ := fun x y => by
    simp [scaleCLE_apply, inner_smul_left, inner_smul_right]
  have hcv := comp_fourierInv_eq_smul_fourierInv_comp hA h
  have hdet : |LinearMap.det (scaleCLE (E := E) (2 * Real.pi)⁻¹ inv_two_pi_ne_zero :
      E →ₗ[ℝ] E)|⁻¹ = (2 * Real.pi : ℝ) ^ Module.finrank ℝ E := by
    have hlin : (scaleCLE (E := E) (2 * Real.pi)⁻¹ inv_two_pi_ne_zero : E →ₗ[ℝ] E) =
        (2 * Real.pi : ℝ)⁻¹ • LinearMap.id := by ext x; rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, inv_pow, abs_inv,
      abs_of_pos (pow_pos Real.two_pi_pos _), inv_inv]
  have hh'eq : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (scaleCLE (E := E) (2 * Real.pi)⁻¹ inv_two_pi_ne_zero).symm h = h' := by
    ext x; simp [scaleCLE_symm_apply, hh' x]
  rw [paperFourierDist_apply]
  change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (scaleCLE (E := E) (2 * Real.pi)⁻¹ inv_two_pi_ne_zero) (𝓕⁻ h)) = _
  rw [hcv, hdet, hh'eq, LinearMapClass.map_smul_of_tower, TemperedDistribution.fourierInv_apply]

/-- Paper Fourier transform of a directional derivative on `𝓢'(E, ℂ)`. -/
theorem paperFourierDist_lineDerivOp (T : 𝓢'(E, ℂ)) (m : E) :
    paperFourierDist (∂_{m} T) =
      (-Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (fun y => (⟪y, m⟫_ℝ : ℂ)) (paperFourierDist T) := by
  ext h
  simp only [paperFourierDist_apply, TemperedDistribution.lineDerivOp_apply_apply,
    smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    lineDerivOp_paperFourierSchwartz, map_neg, map_smul, smul_eq_mul]
  ring

/-- Directional derivative of the paper Fourier transform on `𝓢'(E, ℂ)`. -/
theorem lineDerivOp_paperFourierDist (T : 𝓢'(E, ℂ)) (m : E) :
    ∂_{m} (paperFourierDist T) =
      paperFourierDist
        (Complex.I • TemperedDistribution.smulLeftCLM ℂ (fun x => (⟪x, m⟫_ℝ : ℂ)) T) := by
  ext h
  simp only [TemperedDistribution.lineDerivOp_apply_apply, paperFourierDist_apply,
    smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    map_neg, paperFourierSchwartz_lineDerivOp, map_smul, smul_eq_mul]
  ring

end PaperFourier

/-! ### Complex-Bilinear Fourier Transform on `ℂ` and `EuclideanSpace ℂ (Fin n)` -/

section ComplexBilinearFourier

/-- The real-linear isometry `z ↦ ⟨z.im, z.re⟩` on `ℂ` intertwining the real inner product with
the imaginary part of `z * w`. -/
noncomputable def swapReIm : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := ⟨z.im, z.re⟩
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' _ _ := by apply Complex.ext <;> simp
  invFun z := ⟨z.im, z.re⟩
  left_inv _ := by apply Complex.ext <;> simp
  right_inv _ := by apply Complex.ext <;> simp
  norm_map' z := by
    change ‖(⟨z.im, z.re⟩ : ℂ)‖ = ‖z‖
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    ring_nf

@[simp] theorem swapReIm_re (z : ℂ) : (swapReIm z).re = z.im := by rfl
@[simp] theorem swapReIm_im (z : ℂ) : (swapReIm z).im = z.re := by rfl
@[simp] theorem swapReIm_symm : swapReIm.symm = swapReIm := by rfl

@[simp]
theorem swapReIm_swapReIm (z : ℂ) : swapReIm (swapReIm z) = z := by
  apply Complex.ext <;> simp

theorem inner_swapReIm (z w : ℂ) : ⟪z, swapReIm w⟫_ℝ = (z * w).im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, swapReIm_re, swapReIm_im,
    Complex.mul_im]
  ring

theorem two_mul_sub_conj_eq (z w : ℂ) :
    2 * (z * w) - 2 * starRingEnd ℂ (z * w) = Complex.I * (4 * (⟪z, swapReIm w⟫_ℝ : ℂ)) := by
  rw [inner_swapReIm]; apply Complex.ext <;> simp; ring

/-- Coordinatewise real-linear isometry `swapReIm` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def swapReImVec (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 (fun i => swapReIm (z i))
  map_add' z w := by ext i; exact map_add swapReIm (z i) (w i)
  map_smul' r z := by ext i; exact map_smul swapReIm r (z i)
  invFun z := WithLp.toLp 2 (fun i => swapReIm (z i))
  left_inv z := by ext i; exact swapReIm_swapReIm (z i)
  right_inv z := by ext i; exact swapReIm_swapReIm (z i)
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖swapReIm (z i)‖ ^ 2 = ‖z i‖ ^ 2; rw [swapReIm.norm_map]

@[simp]
theorem swapReImVec_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    swapReImVec n z i = swapReIm (z i) := by rfl

@[simp] theorem swapReImVec_symm (n : ℕ) : (swapReImVec n).symm = swapReImVec n := by rfl

@[simp]
theorem swapReImVec_swapReImVec (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    swapReImVec n (swapReImVec n z) = z := by ext i; simp

theorem inner_swapReImVec {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    ⟪z, swapReImVec n w⟫_ℝ = (∑ i : Fin n, z i * w i).im := by
  rw [PiLp.inner_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [swapReImVec_apply, inner_swapReIm]

theorem two_mul_sum_sub_conj_eq {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    2 * (∑ i : Fin n, z i * w i) - 2 * (∑ i : Fin n, starRingEnd ℂ (z i * w i)) =
      Complex.I * (4 * (⟪z, swapReImVec n w⟫_ℝ : ℂ)) := by
  rw [inner_swapReImVec, ← map_sum]
  set s : ℂ := ∑ i : Fin n, z i * w i
  apply Complex.ext <;> simp; ring

private noncomputable def fourSwapCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) : E ≃L[ℝ] E :=
  U.toContinuousLinearEquiv.trans (scaleCLE (4 : ℝ) (by norm_num))

/-- Function-level complex-bilinear Fourier transform on `EuclideanSpace ℂ (Fin n)` with kernel
`exp(2 ∑ z_i w_i - 2 ∑ conj(z_i w_i))`. -/
noncomputable def complexBilinFourierFun {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ z : EuclideanSpace ℂ (Fin n),
    Complex.exp (2 * (∑ i : Fin n, z i * w i) - 2 * (∑ i : Fin n, starRingEnd ℂ (z i * w i))) *
      f z

theorem complexBilinFourierFun_def {n : ℕ} :
    complexBilinFourierFun (n := n) = fun f w =>
      ∫ z : EuclideanSpace ℂ (Fin n),
        Complex.exp (2 * (∑ i : Fin n, z i * w i) -
          2 * (∑ i : Fin n, starRingEnd ℂ (z i * w i))) * f z := by rfl

theorem complexBilinFourierFun_eq_paperFourierFun {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    complexBilinFourierFun f w = paperFourierFun f ((4 : ℝ) • swapReImVec n w) := by
  rw [complexBilinFourierFun, paperFourierFun_eq_integral]
  congr 1; ext z; rw [two_mul_sum_sub_conj_eq, inner_smul_right]; push_cast; rfl

theorem complexBilinFourierFun_eq_fourierInv {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    complexBilinFourierFun f w = 𝓕⁻ f ((2 / Real.pi) • swapReImVec n w) := by
  rw [complexBilinFourierFun_eq_paperFourierFun, paperFourierFun_eq_fourierInv, smul_smul]
  have h4 : (2 * Real.pi)⁻¹ * (4 : ℝ) = 2 / Real.pi := by field_simp; ring
  rw [h4]

@[simp]
theorem complexBilinFourierFun_zero {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    complexBilinFourierFun f 0 = ∫ z : EuclideanSpace ℂ (Fin n), f z := by
  rw [complexBilinFourierFun_eq_paperFourierFun, map_zero, smul_zero, paperFourierFun_zero]

/-- Complex-bilinear Fourier transform on `𝓢(EuclideanSpace ℂ (Fin n), ℂ)`. -/
noncomputable def complexBilinFourierSchwartz (n : ℕ) :
    𝓢(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℂ (Fin n), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE (swapReImVec n))).comp
    paperFourierSchwartz

theorem complexBilinFourierSchwartz_eq_paperFourierSchwartz {n : ℕ}
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) (w : EuclideanSpace ℂ (Fin n)) :
    complexBilinFourierSchwartz n h w =
      paperFourierSchwartz h ((4 : ℝ) • swapReImVec n w) := by rfl

@[simp]
theorem complexBilinFourierSchwartz_apply {n : ℕ}
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) (w : EuclideanSpace ℂ (Fin n)) :
    complexBilinFourierSchwartz n h w = complexBilinFourierFun h w := by
  rw [complexBilinFourierSchwartz_eq_paperFourierSchwartz, paperFourierSchwartz_apply,
    complexBilinFourierFun_eq_paperFourierFun]

theorem complexBilinFourierSchwartz_zero_apply {n : ℕ}
    (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    complexBilinFourierSchwartz n h 0 = ∫ z : EuclideanSpace ℂ (Fin n), h z := by
  rw [complexBilinFourierSchwartz_apply, complexBilinFourierFun_zero]

/-- Complex-bilinear Fourier transform on `𝓢'(EuclideanSpace ℂ (Fin n), ℂ)`. -/
noncomputable def complexBilinFourierDist (n : ℕ) :
    𝓢'(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (complexBilinFourierSchwartz n)

@[simp]
theorem complexBilinFourierDist_apply {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    complexBilinFourierDist n T h = T (complexBilinFourierSchwartz n h) := by rfl

/-- One-dimensional function-level complex-bilinear Fourier transform on `ℂ`. -/
noncomputable def complexBilinFourierFunC (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ z : ℂ, Complex.exp (2 * (z * w) - 2 * starRingEnd ℂ (z * w)) * f z

theorem complexBilinFourierFunC_def :
    complexBilinFourierFunC = fun f w =>
      ∫ z : ℂ, Complex.exp (2 * (z * w) - 2 * starRingEnd ℂ (z * w)) * f z := by rfl

theorem complexBilinFourierFunC_eq_paperFourierFun (f : ℂ → ℂ) (w : ℂ) :
    complexBilinFourierFunC f w = paperFourierFun f ((4 : ℝ) • swapReIm w) := by
  rw [complexBilinFourierFunC, paperFourierFun_eq_integral]
  congr 1; ext z; rw [two_mul_sub_conj_eq, inner_smul_right]; push_cast; rfl

theorem complexBilinFourierFunC_eq_fourierInv (f : ℂ → ℂ) (w : ℂ) :
    complexBilinFourierFunC f w = 𝓕⁻ f ((2 / Real.pi) • swapReIm w) := by
  rw [complexBilinFourierFunC_eq_paperFourierFun, paperFourierFun_eq_fourierInv, smul_smul]
  have h4 : (2 * Real.pi)⁻¹ * (4 : ℝ) = 2 / Real.pi := by field_simp; ring
  rw [h4]

@[simp]
theorem complexBilinFourierFunC_zero (f : ℂ → ℂ) :
    complexBilinFourierFunC f 0 = ∫ z : ℂ, f z := by
  rw [complexBilinFourierFunC_eq_paperFourierFun, map_zero, smul_zero, paperFourierFun_zero]

/-- One-dimensional complex-bilinear Fourier transform on `𝓢(ℂ, ℂ)`. -/
noncomputable def complexBilinFourierSchwartzC : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE swapReIm)).comp paperFourierSchwartz

theorem complexBilinFourierSchwartzC_eq_paperFourierSchwartz (h : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexBilinFourierSchwartzC h w = paperFourierSchwartz h ((4 : ℝ) • swapReIm w) := by rfl

@[simp]
theorem complexBilinFourierSchwartzC_apply (h : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexBilinFourierSchwartzC h w = complexBilinFourierFunC h w := by
  rw [complexBilinFourierSchwartzC_eq_paperFourierSchwartz, paperFourierSchwartz_apply,
    complexBilinFourierFunC_eq_paperFourierFun]

theorem complexBilinFourierSchwartzC_zero_apply (h : 𝓢(ℂ, ℂ)) :
    complexBilinFourierSchwartzC h 0 = ∫ z : ℂ, h z := by
  rw [complexBilinFourierSchwartzC_apply, complexBilinFourierFunC_zero]

/-- One-dimensional complex-bilinear Fourier transform on `𝓢'(ℂ, ℂ)`. -/
noncomputable def complexBilinFourierDistC : 𝓢'(ℂ, ℂ) →L[ℂ] 𝓢'(ℂ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ complexBilinFourierSchwartzC

@[simp]
theorem complexBilinFourierDistC_apply (T : 𝓢'(ℂ, ℂ)) (h : 𝓢(ℂ, ℂ)) :
    complexBilinFourierDistC T h = T (complexBilinFourierSchwartzC h) := by rfl

end ComplexBilinearFourier

/-! ### Part 2: Representation by Functions and Definition B.2 -/

section RepresentationAndDistIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A tempered distribution `T : 𝓢'(E, ℂ)` is represented by `g : E → ℂ` if `g` is locally
integrable and for every `h : 𝓢(E, ℂ)`, `g * h` is integrable and `T h = ∫ x, g x * h x`. -/
def IsRepresentedBy (T : 𝓢'(E, ℂ)) (g : E → ℂ) : Prop :=
  LocallyIntegrable g volume ∧
    ∀ h : 𝓢(E, ℂ), Integrable (fun x => g x * h x) volume ∧ T h = ∫ x : E, g x * h x

theorem isRepresentedBy_iff (T : 𝓢'(E, ℂ)) (g : E → ℂ) :
    IsRepresentedBy T g ↔
      LocallyIntegrable g volume ∧
        ∀ h : 𝓢(E, ℂ), Integrable (fun x => g x * h x) volume ∧ T h = ∫ x : E, g x * h x := by
  rfl

theorem IsRepresentedBy.locallyIntegrable {T : 𝓢'(E, ℂ)} {g : E → ℂ}
    (hT : IsRepresentedBy T g) : LocallyIntegrable g volume := hT.1

theorem IsRepresentedBy.integrable_mul {T : 𝓢'(E, ℂ)} {g : E → ℂ}
    (hT : IsRepresentedBy T g) (h : 𝓢(E, ℂ)) :
    Integrable (fun x => g x * h x) volume := (hT.2 h).1

theorem IsRepresentedBy.apply_eq {T : 𝓢'(E, ℂ)} {g : E → ℂ}
    (hT : IsRepresentedBy T g) (h : 𝓢(E, ℂ)) : T h = ∫ x : E, g x * h x := (hT.2 h).2

theorem IsRepresentedBy.congr_ae {T : 𝓢'(E, ℂ)} {g₁ g₂ : E → ℂ}
    (hT : IsRepresentedBy T g₁) (hae : g₁ =ᵐ[volume] g₂) : IsRepresentedBy T g₂ := by
  refine ⟨hT.1.congr hae, fun h => ?_⟩
  have hmul : (fun x => g₁ x * h x) =ᵐ[volume] (fun x => g₂ x * h x) := by
    filter_upwards [hae] with x hx using by rw [hx]
  exact ⟨(hT.2 h).1.congr hmul, (hT.2 h).2.trans (integral_congr_ae hmul)⟩

/-- Two locally integrable functions representing the same tempered distribution agree a.e. -/
theorem IsRepresentedBy.ae_eq {T : 𝓢'(E, ℂ)} {g₁ g₂ : E → ℂ}
    (h₁ : IsRepresentedBy T g₁) (h₂ : IsRepresentedBy T g₂) : g₁ =ᵐ[volume] g₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq h₁.1 h₂.1 fun φ hφ_smooth hφ_cpt => ?_
  let φS : 𝓢(E, ℂ) := (hφ_cpt.comp_left rfl).toSchwartzMap
    (by fun_prop : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ))
  have hsmul : ∀ (g : E → ℂ) (x : E), φ x • g x = g x * φS x := fun g x => by
    change (φ x : ℝ) • g x = g x * (φ x : ℂ); rw [Complex.real_smul, mul_comm]
  calc ∫ x : E, φ x • g₁ x = ∫ x : E, g₁ x * φS x := by simp_rw [hsmul]
    _ = T φS := (h₁.apply_eq φS).symm
    _ = ∫ x : E, g₂ x * φS x := h₂.apply_eq φS
    _ = ∫ x : E, φ x • g₂ x := by simp_rw [hsmul]

/-- Two functions representing the same tempered distribution coincide at every common point of
continuity. -/
theorem IsRepresentedBy.eq_at_of_continuousAt {T : 𝓢'(E, ℂ)} {g₁ g₂ : E → ℂ} {x₀ : E}
    (h₁ : IsRepresentedBy T g₁) (h₂ : IsRepresentedBy T g₂)
    (hc₁ : ContinuousAt g₁ x₀) (hc₂ : ContinuousAt g₂ x₀) : g₁ x₀ = g₂ x₀ := by
  have hae : g₁ =ᵐ[volume] g₂ := h₁.ae_eq h₂
  by_contra hne
  have hev : ∀ᶠ x in 𝓝 x₀, g₁ x ≠ g₂ x :=
    (hc₁.sub hc₂).eventually_ne (sub_ne_zero.mpr hne) |>.mono fun _ hx => sub_ne_zero.mp hx
  rcases mem_nhds_iff.mp hev with ⟨U, hUsub, hUopen, hx₀U⟩
  exact (hUopen.measure_pos volume ⟨x₀, hx₀U⟩).ne' (measure_mono_null hUsub (ae_iff.mp hae))

/-- Every Schwartz function represents itself as a tempered distribution. -/
theorem IsRepresentedBy.of_schwartz (f : 𝓢(E, ℂ)) :
    IsRepresentedBy (f : 𝓢'(E, ℂ)) f := by
  refine ⟨f.continuous.locallyIntegrable, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume))
      f.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℂ f x), ?_⟩
  rw [SchwartzMap.coe_apply]; congr 1; ext x; rw [smul_eq_mul, mul_comm]

/-- Canonical tempered distribution associated to a measurable bounded function `f : E → ℂ`. -/
noncomputable def boundedToDist (f : E → ℂ) (hf : AEStronglyMeasurable f volume)
    (hbdd : ∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C) : 𝓢'(E, ℂ) :=
  ((memLp_top_of_bound hf hbdd.choose (Filter.Eventually.of_forall hbdd.choose_spec)).toLp f :
    𝓢'(E, ℂ))

theorem isRepresentedBy_boundedToDist (f : E → ℂ) (hf : AEStronglyMeasurable f volume)
    (hbdd : ∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C) :
    IsRepresentedBy (boundedToDist f hf hbdd) f := by
  have hmem : MemLp f (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound hf hbdd.choose (Filter.Eventually.of_forall hbdd.choose_spec)
  refine ⟨hmem.locallyIntegrable le_top, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume)) hf
      (Filter.Eventually.of_forall hbdd.choose_spec), ?_⟩
  rw [boundedToDist, MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul, mul_comm]

/-- Canonical tempered distribution associated to an integrable function `f : E → ℂ`. -/
noncomputable def integrableToDist (f : E → ℂ) (hf : Integrable f volume) : 𝓢'(E, ℂ) :=
  ((memLp_one_iff_integrable.mpr hf).toLp f : 𝓢'(E, ℂ))

theorem isRepresentedBy_integrableToDist (f : E → ℂ) (hf : Integrable f volume) :
    IsRepresentedBy (integrableToDist f hf) f := by
  have hmem : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  refine ⟨hf.locallyIntegrable, fun h => ?_⟩
  have hint : Integrable (fun x => f x * h x) volume :=
    (MeasureTheory.Integrable.bdd_mul hf h.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℂ h x)).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  refine ⟨hint, ?_⟩
  rw [integrableToDist, MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul, mul_comm]

/-- Unified change-of-variables bridge for `IsRepresentedBy` under a self-adjoint `A : E ≃L[ℝ] E`
composed with `𝓕⁻`. -/
private theorem isRepresentedBy_precomp_fourierInv_iff {A : E ≃L[ℝ] E}
    (hA : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (T : 𝓢'(E, ℂ)) (g : E → ℂ) :
    IsRepresentedBy
      (PointwiseConvergenceCLM.precomp ℂ
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ))) T) g ↔
    IsRepresentedBy (𝓕⁻ T) (fun ξ => g (A.symm ξ)) := by
  have hdetA : |LinearMap.det (A : E →ₗ[ℝ] E)| ≠ 0 := (abs_pos.mpr (det_cle_ne_zero A)).ne'
  constructor
  · intro hg
    refine ⟨(locallyIntegrable_comp_cle_iff A.symm g).mpr hg.1, fun h => ?_⟩
    let hA_sch : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A h
    have hint2 : Integrable (fun ξ => g (A.symm ξ) * h ξ) volume :=
      ((integrable_comp_cle_iff A.symm (fun x => g x * h (A x))).mpr
        (hg.integrable_mul hA_sch)).congr (Filter.Eventually.of_forall fun ξ => by simp)
    refine ⟨hint2, ?_⟩
    have hcv := comp_fourierInv_eq_smul_fourierInv_comp hA hA_sch
    have hcomp_id : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm hA_sch = h := by
      ext x; simp [hA_sch]
    rw [hcomp_id] at hcv
    have hT : (|LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ : ℝ) • (𝓕⁻ T) h = ∫ x : E, g x * h (A x) := by
      have happ := hg.apply_eq hA_sch
      change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕⁻ hA_sch)) =
        ∫ x : E, g x * h (A x) at happ
      rw [hcv, LinearMapClass.map_smul_of_tower] at happ; exact happ
    have hint_eq : ∫ ξ : E, g (A.symm ξ) * h ξ =
        |LinearMap.det (A : E →ₗ[ℝ] E)| • ∫ x : E, g x * h (A x) := by
      have hch := integral_comp_cle A.symm (fun x => g x * h (A x))
      rw [det_symm_abs_inv A] at hch; simpa using hch
    rw [hint_eq, ← hT, smul_smul, mul_inv_cancel₀ hdetA, one_smul]
  · intro hg
    refine ⟨by simpa using (locallyIntegrable_comp_cle_iff A (fun ξ => g (A.symm ξ))).mpr hg.1,
      fun h => ?_⟩
    let hA_inv : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm h
    have hint2 : Integrable (fun x => g x * h x) volume :=
      ((integrable_comp_cle_iff A (fun ξ => g (A.symm ξ) * h (A.symm ξ))).mpr
        (hg.integrable_mul hA_inv)).congr (Filter.Eventually.of_forall fun x => by simp)
    refine ⟨hint2, ?_⟩
    have hcv := comp_fourierInv_eq_smul_fourierInv_comp hA h
    change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕⁻ h)) = ∫ x : E, g x * h x
    rw [hcv, LinearMapClass.map_smul_of_tower]
    change (|LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ : ℝ) • (𝓕⁻ T) hA_inv = _
    rw [hg.apply_eq hA_inv]
    simpa [hA_inv] using (integral_comp_cle A (fun ξ => g (A.symm ξ) * h (A.symm ξ))).symm

/-- Representation under `paperFourierDist` is equivalent to scaled representation under `𝓕⁻`. -/
theorem isRepresentedBy_paperFourierDist_iff_fourierInv (T : 𝓢'(E, ℂ)) (g : E → ℂ) :
    IsRepresentedBy (paperFourierDist T) g ↔
      IsRepresentedBy (𝓕⁻ T) (fun ξ => g ((2 * Real.pi) • ξ)) := by
  have hA : ∀ x y : E,
      ⟪scaleCLE (2 * Real.pi)⁻¹ inv_two_pi_ne_zero x, y⟫_ℝ =
        ⟪x, scaleCLE (2 * Real.pi)⁻¹ inv_two_pi_ne_zero y⟫_ℝ := fun x y => by
    simp [scaleCLE_apply, inner_smul_left, inner_smul_right]
  simpa [paperFourierDist, paperFourierSchwartz, scaleCLE_symm_apply] using
    isRepresentedBy_precomp_fourierInv_iff hA T g

/-- Representation under `𝓕` is equivalent to reflected representation under `𝓕⁻`. -/
theorem isRepresentedBy_fourier_iff_fourierInv (T : 𝓢'(E, ℂ)) (g : E → ℂ) :
    IsRepresentedBy (𝓕 T) g ↔ IsRepresentedBy (𝓕⁻ T) (fun ξ => g (-ξ)) := by
  have hA : ∀ x y : E,
      ⟪scaleCLE (-1 : ℝ) (by norm_num) x, y⟫_ℝ =
        ⟪x, scaleCLE (-1 : ℝ) (by norm_num) y⟫_ℝ := fun x y => by
    simp [scaleCLE_apply]
  have hpre :
      PointwiseConvergenceCLM.precomp ℂ
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE (-1 : ℝ) (by norm_num))).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ))) T = 𝓕 T := by
    ext h
    change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (scaleCLE (-1 : ℝ) (by norm_num)) (𝓕⁻ h)) = T (𝓕 h)
    congr 1; ext x
    simp [scaleCLE_apply, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq_fourier_neg]
  have h := isRepresentedBy_precomp_fourierInv_iff hA T g
  rw [hpre] at h; simpa [scaleCLE_symm_apply] using h

private theorem isRepresentedBy_four_swap_iff {U : E ≃ₗᵢ[ℝ] E}
    (hU_symm : ∀ x, U (U x) = x) (hU_adj : ∀ x y : E, ⟪U x, y⟫_ℝ = ⟪x, U y⟫_ℝ)
    (T : 𝓢'(E, ℂ)) (g : E → ℂ) :
    IsRepresentedBy
      (PointwiseConvergenceCLM.precomp ℂ
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE U)).comp
          paperFourierSchwartz) T) g ↔
    IsRepresentedBy (paperFourierDist T) (fun y => g ((4 : ℝ)⁻¹ • U y)) := by
  let A : E ≃L[ℝ] E :=
    U.toContinuousLinearEquiv.trans
      (scaleCLE (2 / Real.pi) (div_ne_zero two_ne_zero Real.pi_ne_zero))
  have hA : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun x y => by
    change ⟪(2 / Real.pi) • U x, y⟫_ℝ = ⟪x, (2 / Real.pi) • U y⟫_ℝ
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hU_adj]
  have hpre :
      PointwiseConvergenceCLM.precomp ℂ
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A).comp
          (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ))) T =
      PointwiseConvergenceCLM.precomp ℂ
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE U)).comp
          paperFourierSchwartz) T := by
    ext h
    change T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕⁻ h)) =
      T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE U) (paperFourierSchwartz h))
    congr 1; ext w
    change (𝓕⁻ h) ((2 / Real.pi) • U w) = (𝓕⁻ h) ((2 * Real.pi)⁻¹ • ((4 : ℝ) • U w))
    rw [smul_smul]; congr 2; field_simp; ring
  have h1 := isRepresentedBy_precomp_fourierInv_iff hA T g
  rw [hpre] at h1; rw [h1, isRepresentedBy_paperFourierDist_iff_fourierInv]
  have hfun : (fun ξ : E => g (A.symm ξ)) = fun ξ => g ((4 : ℝ)⁻¹ • U ((2 * Real.pi) • ξ)) := by
    ext ξ; congr 1
    have hUinv : ∀ z, U.symm z = U z := fun z =>
      U.injective (by rw [U.apply_symm_apply, hU_symm])
    have hAsymm : A.symm ξ = (2 / Real.pi)⁻¹ • U ξ := by
      change U.symm ((2 / Real.pi)⁻¹ • ξ) = _; rw [hUinv, map_smul]
    rw [hAsymm, map_smul, smul_smul]; congr 1; field_simp; ring
  rw [hfun]

/-- Representation under `complexBilinFourierDist` vs `paperFourierDist` on
`EuclideanSpace ℂ (Fin n)`. -/
theorem isRepresentedBy_complexBilinFourierDist_iff_paperFourierDist {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsRepresentedBy (complexBilinFourierDist n T) g ↔
      IsRepresentedBy (paperFourierDist T) (fun y => g ((4 : ℝ)⁻¹ • swapReImVec n y)) :=
  isRepresentedBy_four_swap_iff (swapReImVec_swapReImVec n)
    (fun x y => by
      rw [real_inner_comm, inner_swapReImVec, inner_swapReImVec]
      exact congrArg Complex.im (Finset.sum_congr rfl fun _ _ => mul_comm _ _)) T g

/-- Representation under `complexBilinFourierDistC` vs `paperFourierDist` on `ℂ`. -/
theorem isRepresentedBy_complexBilinFourierDistC_iff_paperFourierDist
    (T : 𝓢'(ℂ, ℂ)) (g : ℂ → ℂ) :
    IsRepresentedBy (complexBilinFourierDistC T) g ↔
      IsRepresentedBy (paperFourierDist T) (fun y => g ((4 : ℝ)⁻¹ • swapReIm y)) :=
  isRepresentedBy_four_swap_iff swapReIm_swapReIm
    (fun x y => by rw [real_inner_comm, inner_swapReIm, inner_swapReIm, mul_comm]) T g

/-- Predicative distributional integral: `T` has distributional integral `v` if
`paperFourierDist T` is represented by a function continuous at `0` taking value `v` at `0`. -/
def HasDistIntegral (T : 𝓢'(E, ℂ)) (v : ℂ) : Prop :=
  ∃ g : E → ℂ, IsRepresentedBy (paperFourierDist T) g ∧ ContinuousAt g 0 ∧ g 0 = v

theorem hasDistIntegral_iff (T : 𝓢'(E, ℂ)) (v : ℂ) :
    HasDistIntegral T v ↔
      ∃ g : E → ℂ, IsRepresentedBy (paperFourierDist T) g ∧ ContinuousAt g 0 ∧ g 0 = v := by rfl

/-- Distributional integral `distIntegral T := (𝓕_p T)(0)` when defined, and `0` otherwise. -/
noncomputable def distIntegral (T : 𝓢'(E, ℂ)) : ℂ := by
  classical
  exact if h : ∃ v : ℂ, HasDistIntegral T v then h.choose else 0

/-- Uniqueness of the distributional integral. -/
theorem HasDistIntegral.unique {T : 𝓢'(E, ℂ)} {v₁ v₂ : ℂ}
    (h₁ : HasDistIntegral T v₁) (h₂ : HasDistIntegral T v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨g₁, hrep₁, hc₁, rfl⟩
  rcases h₂ with ⟨g₂, hrep₂, hc₂, rfl⟩
  exact hrep₁.eq_at_of_continuousAt hrep₂ hc₁ hc₂

theorem HasDistIntegral.distIntegral_eq {T : 𝓢'(E, ℂ)} {v : ℂ}
    (h : HasDistIntegral T v) : distIntegral T = v := by
  classical
  rw [distIntegral]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact (hex ⟨v, h⟩).elim

theorem distIntegral_eq_zero_of_not_exists {T : 𝓢'(E, ℂ)}
    (h : ¬ ∃ v : ℂ, HasDistIntegral T v) : distIntegral T = 0 := by
  classical
  rw [distIntegral]
  split_ifs
  rfl

private theorem exists_rep_continuousAt_zero_iff {S₁ S₂ : 𝓢'(E, ℂ)} (B : E ≃L[ℝ] E)
    (hiff : ∀ g : E → ℂ, IsRepresentedBy S₁ g ↔ IsRepresentedBy S₂ (fun x => g (B x))) (v : ℂ) :
    (∃ g : E → ℂ, IsRepresentedBy S₁ g ∧ ContinuousAt g 0 ∧ g 0 = v) ↔
    (∃ g : E → ℂ, IsRepresentedBy S₂ g ∧ ContinuousAt g 0 ∧ g 0 = v) := by
  constructor
  · rintro ⟨g, hrep, hcont, h0⟩
    refine ⟨fun x => g (B x), (hiff g).mp hrep, ?_, by simp [h0]⟩
    have hc : ContinuousAt B 0 := B.continuous.continuousAt
    rw [← map_zero B] at hcont; exact hcont.comp hc
  · rintro ⟨g, hrep, hcont, h0⟩
    refine ⟨fun x => g (B.symm x), (hiff _).mpr (by simpa using hrep), ?_, by simp [h0]⟩
    have hc : ContinuousAt B.symm 0 := B.symm.continuous.continuousAt
    rw [← map_zero B.symm] at hcont; exact hcont.comp hc

/-- Invariance of the distributional integral under replacing `paperFourierDist` by `𝓕⁻`. -/
theorem hasDistIntegral_iff_fourierInv (T : 𝓢'(E, ℂ)) (v : ℂ) :
    HasDistIntegral T v ↔
      ∃ g : E → ℂ, IsRepresentedBy (𝓕⁻ T) g ∧ ContinuousAt g 0 ∧ g 0 = v :=
  exists_rep_continuousAt_zero_iff (scaleCLE (2 * Real.pi) two_pi_ne_zero)
    (isRepresentedBy_paperFourierDist_iff_fourierInv T) v

/-- Invariance of the distributional integral under replacing `paperFourierDist` by `𝓕`. -/
theorem hasDistIntegral_iff_fourier (T : 𝓢'(E, ℂ)) (v : ℂ) :
    HasDistIntegral T v ↔
      ∃ g : E → ℂ, IsRepresentedBy (𝓕 T) g ∧ ContinuousAt g 0 ∧ g 0 = v := by
  rw [hasDistIntegral_iff_fourierInv]
  exact (exists_rep_continuousAt_zero_iff (scaleCLE (-1 : ℝ) (by norm_num))
    (fun g => by simpa [scaleCLE_apply] using isRepresentedBy_fourier_iff_fourierInv T g) v).symm

/-- Invariance of the distributional integral under `complexBilinFourierDist`. -/
theorem hasDistIntegral_iff_complexBilin {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) (v : ℂ) :
    HasDistIntegral T v ↔
      ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
        IsRepresentedBy (complexBilinFourierDist n T) g ∧ ContinuousAt g 0 ∧ g 0 = v :=
  (exists_rep_continuousAt_zero_iff (fourSwapCLE (swapReImVec n)).symm
    (fun g => by
      have hsymm : ∀ y, (fourSwapCLE (swapReImVec n)).symm y = (4 : ℝ)⁻¹ • swapReImVec n y :=
        fun y => by change swapReImVec n ((4 : ℝ)⁻¹ • y) = _; rw [map_smul]
      simpa [hsymm] using
        isRepresentedBy_complexBilinFourierDist_iff_paperFourierDist T g) v).symm

/-- Invariance of the distributional integral under `complexBilinFourierDistC`. -/
theorem hasDistIntegral_iff_complexBilinC (T : 𝓢'(ℂ, ℂ)) (v : ℂ) :
    HasDistIntegral T v ↔
      ∃ g : ℂ → ℂ, IsRepresentedBy (complexBilinFourierDistC T) g ∧ ContinuousAt g 0 ∧ g 0 = v :=
  (exists_rep_continuousAt_zero_iff (fourSwapCLE swapReIm).symm
    (fun g => by
      have hsymm : ∀ y, (fourSwapCLE swapReIm).symm y = (4 : ℝ)⁻¹ • swapReIm y := fun y => by
        change swapReIm ((4 : ℝ)⁻¹ • y) = _; rw [map_smul]
      simpa [hsymm] using
        isRepresentedBy_complexBilinFourierDistC_iff_paperFourierDist T g) v).symm

/-- For an `L¹` function `f` representing `T`, `paperFourierDist T` is represented by the
classical continuous Fourier transform `paperFourierFun f`. -/
theorem isRepresentedBy_paperFourierDist_of_integrable {T : 𝓢'(E, ℂ)} {f : E → ℂ}
    (hf : Integrable f volume) (hT : IsRepresentedBy T f) :
    Continuous (paperFourierFun f) ∧
      IsRepresentedBy (paperFourierDist T) (paperFourierFun f) := by
  have hcont : Continuous (paperFourierFun f) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
    · intro y
      have hce : Continuous fun x : E => Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) := by fun_prop
      exact hce.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · exact fun y => Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
    · exact Filter.Eventually.of_forall fun x => by fun_prop
  have hbdd : ∀ y : E, ‖paperFourierFun f y‖ ≤ ∫ x : E, ‖f x‖ := fun y => by
    rw [paperFourierFun_eq_integral]
    calc ‖∫ x : E, Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f x‖
        ≤ ∫ x : E, ‖Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * f x‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : E, ‖f x‖ := by congr 1; ext x; rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
  refine ⟨hcont, hcont.locallyIntegrable, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbdd), ?_⟩
  have hprod : Integrable (fun p : E × E =>
      f p.1 * Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * h p.2) (volume.prod volume) := by
    refine Integrable.mono' (hf.norm.mul_prod (h.integrable (μ := volume)).norm) ?_ ?_
    · exact (hf.aestronglyMeasurable.comp_fst.mul
        ((by fun_prop : Continuous fun p : E × E =>
          Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))).aestronglyMeasurable)).mul
        h.continuous.aestronglyMeasurable.comp_snd
    · exact Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one]
  calc paperFourierDist T h
      = ∫ x : E, f x * paperFourierSchwartz h x := hT.apply_eq (paperFourierSchwartz h)
    _ = ∫ x : E, ∫ y : E, f x * Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * h y := by
        congr 1; ext x
        rw [paperFourierSchwartz_apply, paperFourierFun_eq_integral, ← integral_const_mul]
        congr 1; ext y; rw [real_inner_comm x y]; ring
    _ = ∫ y : E, ∫ x : E, f x * Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * h y :=
        integral_integral_swap hprod
    _ = ∫ y : E, paperFourierFun f y * h y := by
        congr 1; ext y; rw [paperFourierFun_eq_integral, ← integral_mul_const]
        congr 1; ext x; ring

/-- The distributional integral extends the ordinary Bochner integral on `L¹`. -/
theorem hasDistIntegral_of_integrable {T : 𝓢'(E, ℂ)} {f : E → ℂ}
    (hf : Integrable f volume) (hT : IsRepresentedBy T f) :
    HasDistIntegral T (∫ x : E, f x) := by
  obtain ⟨hcont, hrep⟩ := isRepresentedBy_paperFourierDist_of_integrable hf hT
  exact ⟨paperFourierFun f, hrep, hcont.continuousAt, paperFourierFun_zero f⟩

theorem distIntegral_of_integrable {T : 𝓢'(E, ℂ)} {f : E → ℂ}
    (hf : Integrable f volume) (hT : IsRepresentedBy T f) :
    distIntegral T = ∫ x : E, f x :=
  (hasDistIntegral_of_integrable hf hT).distIntegral_eq

end RepresentationAndDistIntegral

/-! ### Part 3: Proposition B.1 (Conditional Fourier Integrals) -/

section PropositionB1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If `T` is represented by a locally integrable function `f`, `K_n` is an increasing compact
exhaustion of `E`, and the truncated Fourier integrals
`I_n(y) = ∫_{K_n} f(x) exp(i ⟪x, y⟫_ℝ) dx` are uniformly bounded in `(n, y)` and converge
uniformly on compact sets to `g`, then `g` is bounded and continuous and represents
`paperFourierDist T`. -/
theorem prop_conditional_paperFourier {T : 𝓢'(E, ℂ)} {f g : E → ℂ} {K : ℕ → Set E}
    (hT : IsRepresentedBy T f)
    (hK_cpt : ∀ n, IsCompact (K n))
    (hK_mono : Monotone K)
    (hK_univ : ⋃ n, K n = Set.univ)
    (h_bdd : ∃ C : ℝ, ∀ n y,
      ‖∫ x in K n, f x * Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ))‖ ≤ C)
    (h_unif : ∀ S : Set E, IsCompact S →
      TendstoUniformlyOn
        (fun n y => ∫ x in K n, f x * Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ))) g atTop S) :
    Continuous g ∧ (∃ C : ℝ, ∀ y : E, ‖g y‖ ≤ C) ∧ IsRepresentedBy (paperFourierDist T) g := by
  let I : ℕ → E → ℂ := fun n y => ∫ x in K n, f x * Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ))
  rcases h_bdd with ⟨C, hC⟩
  have hI_cont : ∀ n, Continuous (I n) := fun n => by
    have hf_Kn : Integrable f (volume.restrict (K n)) :=
      hT.locallyIntegrable.integrableOn_isCompact (hK_cpt n)
    refine MeasureTheory.continuous_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hf_Kn.norm ?_
    · intro y
      exact hf_Kn.aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun x : E =>
          Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ))).aestronglyMeasurable)
    · exact fun y => Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
    · exact Filter.Eventually.of_forall fun x => by fun_prop
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro x₀
    have hcontOn : ContinuousOn g (Metric.closedBall x₀ 1) :=
      (h_unif _ (isCompact_closedBall x₀ 1)).continuousOn
        (Filter.Eventually.of_forall fun n => (hI_cont n).continuousOn).frequently
    exact hcontOn.continuousAt (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  have hI_pt : ∀ y : E, Tendsto (fun n => I n y) atTop (𝓝 (g y)) := fun y =>
    (h_unif {y} isCompact_singleton).tendsto_at (Set.mem_singleton y)
  have hg_bdd : ∀ y : E, ‖g y‖ ≤ C := fun y =>
    le_of_tendsto (hI_pt y).norm (Filter.Eventually.of_forall fun n => hC n y)
  refine ⟨hg_cont, ⟨C, hg_bdd⟩, hg_cont.locallyIntegrable, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume))
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_bdd), ?_⟩
  have hfh_int : Integrable (fun x => f x * paperFourierSchwartz h x) volume :=
    hT.integrable_mul (paperFourierSchwartz h)
  have hlim1 : Tendsto (fun n => ∫ x in K n, f x * paperFourierSchwartz h x) atTop
      (𝓝 (paperFourierDist T h)) := by
    rw [paperFourierDist_apply, hT.apply_eq (paperFourierSchwartz h)]
    have heq_ind : ∀ n, ∫ x in K n, f x * paperFourierSchwartz h x =
        ∫ x : E, (K n).indicator (fun x => f x * paperFourierSchwartz h x) x := fun n =>
      (integral_indicator (hK_cpt n).measurableSet).symm
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x => ‖f x * paperFourierSchwartz h x‖)
      (fun n => hfh_int.aestronglyMeasurable.indicator (hK_cpt n).measurableSet) hfh_int.norm
      (fun n => Filter.Eventually.of_forall fun x => norm_indicator_le_norm_self _ _) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hx : x ∈ ⋃ n, K n := by rw [hK_univ]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨N, hN⟩
    exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn =>
      Set.indicator_of_mem (hK_mono hn hN) _
  have hfubini : ∀ n, ∫ x in K n, f x * paperFourierSchwartz h x = ∫ y : E, I n y * h y := by
    intro n
    have hf_Kn : Integrable f (volume.restrict (K n)) :=
      hT.locallyIntegrable.integrableOn_isCompact (hK_cpt n)
    have hprod : Integrable (fun p : E × E =>
        f p.1 * Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ)) * h p.2)
        ((volume.restrict (K n)).prod volume) := by
      refine Integrable.mono' (hf_Kn.norm.mul_prod (h.integrable (μ := volume)).norm) ?_ ?_
      · exact (hf_Kn.aestronglyMeasurable.comp_fst.mul
          ((by fun_prop : Continuous fun p : E × E =>
            Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))).aestronglyMeasurable)).mul
          h.continuous.aestronglyMeasurable.comp_snd
      · exact Filter.Eventually.of_forall fun p => by
          rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one]
    calc ∫ x in K n, f x * paperFourierSchwartz h x
        = ∫ x in K n, ∫ y : E, f x * Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * h y := by
          congr 1; ext x
          rw [paperFourierSchwartz_apply, paperFourierFun_eq_integral, ← integral_const_mul]
          congr 1; ext y; rw [real_inner_comm x y]; ring
      _ = ∫ y : E, ∫ x in K n, f x * Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * h y :=
          integral_integral_swap hprod
      _ = ∫ y : E, I n y * h y := by congr 1; ext y; exact integral_mul_const _ _
  have hlim2 : Tendsto (fun n => ∫ y : E, I n y * h y) atTop (𝓝 (∫ y : E, g y * h y)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun y => C * ‖h y‖)
      (fun n => (hI_cont n).aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)
      ((h.integrable (μ := volume)).norm.const_mul C)
      (fun n => Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC n y) (norm_nonneg _))
      (Filter.Eventually.of_forall fun y => (hI_pt y).mul_const (h y))
  simp_rw [hfubini] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Complex-bilinear conditional Fourier representation on `EuclideanSpace ℂ (Fin n)`. -/
theorem prop_conditional_complexBilinFourier {n : ℕ}
    {T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} {K : ℕ → Set (EuclideanSpace ℂ (Fin n))}
    (hT : IsRepresentedBy T f)
    (hK_cpt : ∀ k, IsCompact (K k))
    (hK_mono : Monotone K)
    (hK_univ : ⋃ k, K k = Set.univ)
    (h_bdd : ∃ C : ℝ, ∀ (k : ℕ) (w : EuclideanSpace ℂ (Fin n)),
      ‖∫ z in K k, f z *
        Complex.exp (2 * (∑ i : Fin n, z i * w i) -
          2 * (∑ i : Fin n, starRingEnd ℂ (z i * w i)))‖ ≤ C)
    (h_unif : ∀ S : Set (EuclideanSpace ℂ (Fin n)), IsCompact S →
      TendstoUniformlyOn
        (fun k (w : EuclideanSpace ℂ (Fin n)) => ∫ z in K k, f z *
          Complex.exp (2 * (∑ i : Fin n, z i * w i) -
            2 * (∑ i : Fin n, starRingEnd ℂ (z i * w i)))) g atTop S) :
    Continuous g ∧ (∃ C : ℝ, ∀ w, ‖g w‖ ≤ C) ∧
      IsRepresentedBy (complexBilinFourierDist n T) g := by
  let ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun y => (4 : ℝ)⁻¹ • swapReImVec n y
  have hψ_cont : Continuous ψ := continuous_const_smul _ |>.comp (swapReImVec n).continuous
  have hker : ∀ k y,
      ∫ z in K k, f z * Complex.exp (Complex.I * (⟪z, y⟫_ℝ : ℂ)) =
        ∫ z in K k, f z *
          Complex.exp (2 * (∑ i : Fin n, z i * ψ y i) -
            2 * (∑ i : Fin n, starRingEnd ℂ (z i * ψ y i))) := fun k y => by
    congr 1; ext z; dsimp only [ψ]
    rw [two_mul_sum_sub_conj_eq, map_smul, swapReImVec_swapReImVec, inner_smul_right]
    congr 2; push_cast; ring
  have hbdd₀ : ∃ C : ℝ, ∀ k y,
      ‖∫ z in K k, f z * Complex.exp (Complex.I * (⟪z, y⟫_ℝ : ℂ))‖ ≤ C := by
    rcases h_bdd with ⟨C, hC⟩; exact ⟨C, fun k y => by rw [hker k y]; exact hC k (ψ y)⟩
  have hunif₀ : ∀ S : Set (EuclideanSpace ℂ (Fin n)), IsCompact S →
      TendstoUniformlyOn
        (fun k y => ∫ z in K k, f z * Complex.exp (Complex.I * (⟪z, y⟫_ℝ : ℂ)))
        (g ∘ ψ) atTop S := fun S hS => by
    have hu : TendstoUniformlyOn
        (fun k y => ∫ z in K k, f z *
          Complex.exp (2 * (∑ i : Fin n, z i * ψ y i) -
            2 * (∑ i : Fin n, starRingEnd ℂ (z i * ψ y i))))
        (g ∘ ψ) atTop S :=
      ((h_unif (ψ '' S) (hS.image hψ_cont)).comp ψ).mono (Set.subset_preimage_image ψ S)
    exact hu.congr (Filter.Eventually.of_forall fun k y _ => (hker k y).symm)
  obtain ⟨hg₀_cont, ⟨C, hg₀_bdd⟩, hg₀_rep⟩ :=
    prop_conditional_paperFourier hT hK_cpt hK_mono hK_univ hbdd₀ hunif₀
  have hg_eq : g = fun w => (g ∘ ψ) ((4 : ℝ) • swapReImVec n w) := by
    ext w; simp [ψ, map_smul, smul_smul]
  refine ⟨?_, ⟨C, fun w => by rw [hg_eq]; exact hg₀_bdd _⟩, ?_⟩
  · rw [hg_eq]
    exact hg₀_cont.comp (continuous_const_smul _ |>.comp (swapReImVec n).continuous)
  · exact (isRepresentedBy_complexBilinFourierDist_iff_paperFourierDist T g).mpr hg₀_rep

end PropositionB1

/-! ### Part 4: Convolution of Bounded Functions with Temperate-Growth Fourier Transform -/

section LemmaB7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Continuity of convolution `x ↦ ∫ y, f y * h (x - y)` for bounded measurable `f` and
Schwartz `h`. -/
private lemma continuous_conv_of_bounded_schwartz {f : E → ℂ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ x : E, ‖f x‖ ≤ C)
    (h : 𝓢(E, ℂ)) : Continuous (fun x : E => ∫ y : E, f y * h (x - y)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  set k : ℕ := Module.finrank ℝ E + 1
  set M : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup
    (fun m => SchwartzMap.seminorm ℂ m.1 m.2) h
  have hdec : ∀ u : E, (1 + ‖u‖) ^ k * ‖h u‖ ≤ M := fun u => by
    simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0))
        (k := k) (n := 0) le_rfl le_rfl h u
  set R : ℝ := 2 + ‖x₀‖
  let bound : E → ℝ := fun y => max C 0 * (R ^ k * M) * (1 + ‖y‖) ^ (-(k : ℝ))
  have hbound_int : Integrable bound volume := by
    have hkr : (Module.finrank ℝ E : ℝ) < (k : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Module.finrank ℝ E)
    exact (integrable_one_add_norm hkr).const_mul _
  have hcont_sub : Continuous (fun p : Metric.closedBall x₀ 1 =>
      ∫ y : E, f y * h ((p : E) - y)) := by
    refine MeasureTheory.continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact fun p => hf_meas.mul
        ((h.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · refine fun p => Filter.Eventually.of_forall fun y => ?_
      have hdist : ‖(p : E) - x₀‖ ≤ 1 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp p.2
      have hp : ‖(p : E)‖ ≤ ‖x₀‖ + 1 := by
        calc ‖(p : E)‖ = ‖((p : E) - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖(p : E) - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      have h1y : 1 + ‖y‖ ≤ R * (1 + ‖(p : E) - y‖) := by
        have htri : ‖y‖ ≤ ‖(p : E)‖ + ‖(p : E) - y‖ := by
          calc ‖y‖ = ‖(p : E) - ((p : E) - y)‖ := by abel_nf
            _ ≤ ‖(p : E)‖ + ‖(p : E) - y‖ := norm_sub_le _ _
        have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x₀]
        nlinarith [norm_nonneg ((p : E) - y)]
      have hpow : (1 + ‖y‖) ^ k * ‖h ((p : E) - y)‖ ≤ R ^ k * M := by
        have hle1 : (1 + ‖y‖) ^ k ≤ R ^ k * (1 + ‖(p : E) - y‖) ^ k := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1y k
        calc (1 + ‖y‖) ^ k * ‖h ((p : E) - y)‖
            ≤ R ^ k * ((1 + ‖(p : E) - y‖) ^ k * ‖h ((p : E) - y)‖) := by
              nlinarith [norm_nonneg (h ((p : E) - y))]
          _ ≤ R ^ k * M := mul_le_mul_of_nonneg_left (hdec _) (by positivity)
      have hpos_y : 0 < 1 + ‖y‖ := by positivity
      have hh_le : ‖h ((p : E) - y)‖ ≤ R ^ k * M * (1 + ‖y‖) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg hpos_y.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hpos_y k), mul_comm]
        exact hpow
      calc ‖f y * h ((p : E) - y)‖
          = ‖f y‖ * ‖h ((p : E) - y)‖ := norm_mul _ _
        _ ≤ max C 0 * (R ^ k * M * (1 + ‖y‖) ^ (-(k : ℝ))) :=
            mul_le_mul ((hf_bdd y).trans (le_max_left _ _)) hh_le
              (norm_nonneg _) (le_max_right _ _)
        _ = bound y := by dsimp [bound]; ring
    · exact Filter.Eventually.of_forall fun _ =>
        continuous_const.mul (h.continuous.comp (continuous_subtype_val.sub continuous_const))
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt
    (Metric.closedBall_mem_nhds x₀ zero_lt_one)

/-- Key Fubini identity for convolution paired against `paperFourierSchwartz g`. -/
private lemma integral_shift_mul_paperFourierSchwartz (h g : 𝓢(E, ℂ)) (x : E) :
    ∫ y : E, h (y - x) * paperFourierSchwartz g y =
      paperFourierSchwartz (SchwartzMap.smulLeftCLM ℂ (paperFourierSchwartz h) g) x := by
  have hhtg : (paperFourierSchwartz h : E → ℂ).HasTemperateGrowth :=
    (paperFourierSchwartz h).hasTemperateGrowth
  have hprod : Integrable (fun p : E × E =>
      h (p.1 - x) * Complex.exp (Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) * g p.2)
      (volume.prod volume) := by
    refine Integrable.mono'
      (((h.integrable (μ := volume)).norm.comp_sub_right x).mul_prod
        (g.integrable (μ := volume)).norm) ?_ ?_
    · exact (by fun_prop : Continuous fun p : E × E =>
        h (p.1 - x) * Complex.exp (Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) * g p.2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one]
  calc ∫ y : E, h (y - x) * paperFourierSchwartz g y
      = ∫ y : E, ∫ z : E, h (y - x) * Complex.exp (Complex.I * (⟪z, y⟫_ℝ : ℂ)) * g z := by
        congr 1; ext y
        rw [paperFourierSchwartz_apply, paperFourierFun_eq_integral, ← integral_const_mul]
        congr 1; ext z; ring
    _ = ∫ z : E, ∫ y : E, h (y - x) * Complex.exp (Complex.I * (⟪z, y⟫_ℝ : ℂ)) * g z :=
        integral_integral_swap hprod
    _ = ∫ z : E, Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) *
          (paperFourierSchwartz h z * g z) := by
        congr 1; ext z
        rw [integral_mul_const, ← integral_add_right_eq_self
          (fun y : E => h (y - x) * Complex.exp (Complex.I * (⟪z, y⟫_ℝ : ℂ))) x]
        have hstep : ∫ u : E, h (u + x - x) * Complex.exp (Complex.I * (⟪z, u + x⟫_ℝ : ℂ)) =
            Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) * paperFourierSchwartz h z := by
          rw [paperFourierSchwartz_apply, paperFourierFun_eq_integral, ← integral_const_mul]
          congr 1; ext u
          rw [add_sub_cancel_right, inner_add_right]; push_cast
          rw [mul_add, Complex.exp_add, real_inner_comm z u]; ring
        rw [hstep]; ring
    _ = paperFourierSchwartz (SchwartzMap.smulLeftCLM ℂ (paperFourierSchwartz h) g) x := by
        rw [paperFourierSchwartz_apply, paperFourierFun_eq_integral]
        congr 1; ext z; rw [SchwartzMap.smulLeftCLM_apply_apply hhtg, smul_eq_mul]

/-- If `f` is bounded and measurable, represents `T_f`, and `paperFourierDist T_f` is represented
by a function `fHat` of temperate growth, then for every `h ∈ 𝓢(E, ℂ)`, the convolution
`x ↦ ∫ y, f y * h (x - y)` belongs to `𝓢(E, ℂ)` with paper Fourier transform
`fHat * paperFourierSchwartz h`. -/
theorem lemma_conv_schwartz_of_bounded {T_f : 𝓢'(E, ℂ)} {f fHat : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C)
    (hTf : IsRepresentedBy T_f f)
    (hfHat_rep : IsRepresentedBy (paperFourierDist T_f) fHat)
    (hfHat_tg : fHat.HasTemperateGrowth)
    (h : 𝓢(E, ℂ)) :
    ∃ fh : 𝓢(E, ℂ),
      (∀ x : E, fh x = ∫ y : E, f y * h (x - y)) ∧
      paperFourierSchwartz fh = SchwartzMap.smulLeftCLM ℂ fHat (paperFourierSchwartz h) := by
  rcases hf_bdd with ⟨C, hC⟩
  let fh : 𝓢(E, ℂ) :=
    paperFourierInvSchwartz (SchwartzMap.smulLeftCLM ℂ fHat (paperFourierSchwartz h))
  have hfh_fourier : paperFourierSchwartz fh =
      SchwartzMap.smulLeftCLM ℂ fHat (paperFourierSchwartz h) :=
    paperFourierSchwartz_paperFourierInvSchwartz _
  let conv : E → ℂ := fun x => ∫ y : E, f y * h (x - y)
  have hconv_cont : Continuous conv := continuous_conv_of_bounded_schwartz hf_meas hC h
  have hconv_bdd : ∀ x : E, ‖conv x‖ ≤ max C 0 * ∫ u : E, ‖h u‖ := fun x => by
    calc ‖∫ y : E, f y * h (x - y)‖
        ≤ ∫ y : E, ‖f y * h (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, max C 0 * ‖h (x - y)‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (((h.integrable (μ := volume)).norm.comp_sub_left x).const_mul (max C 0))
            (Filter.Eventually.of_forall fun y => by
              dsimp only; rw [norm_mul]
              exact mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left _ _)) (norm_nonneg _))
      _ = max C 0 * ∫ u : E, ‖h u‖ := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun u => ‖h u‖) volume x]
  have hpair_fourier : ∀ g : 𝓢(E, ℂ),
      ∫ y : E, conv y * paperFourierSchwartz g y = ∫ y : E, fh y * paperFourierSchwartz g y := by
    intro g
    have hprod : Integrable (fun p : E × E =>
        f p.2 * h (p.1 - p.2) * paperFourierSchwartz g p.1) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E × E =>
          f p.2 * h (p.1 - p.2) * paperFourierSchwartz g p.1) (volume.prod volume) :=
        (hf_meas.comp_snd.mul
          ((h.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)).mul
          (paperFourierSchwartz g).continuous.aestronglyMeasurable.comp_fst
      have hdom_meas : AEStronglyMeasurable (fun p : E × E =>
          max C 0 * (‖h (p.1 - p.2)‖ * ‖paperFourierSchwartz g p.1‖)) (volume.prod volume) :=
        (by fun_prop : Continuous fun p : E × E =>
          max C 0 * (‖h (p.1 - p.2)‖ * ‖paperFourierSchwartz g p.1‖)).aestronglyMeasurable
      have hdom : Integrable (fun p : E × E =>
          max C 0 * (‖h (p.1 - p.2)‖ * ‖paperFourierSchwartz g p.1‖)) (volume.prod volume) := by
        rw [integrable_prod_iff hdom_meas]
        refine ⟨Filter.Eventually.of_forall fun y =>
          (((h.integrable (μ := volume)).norm.comp_sub_left y).mul_const
            ‖paperFourierSchwartz g y‖).const_mul (max C 0), ?_⟩
        have heq : (fun y : E =>
            ∫ x : E, ‖max C 0 * (‖h (y - x)‖ * ‖paperFourierSchwartz g y‖)‖) =
            fun y : E => (max C 0 * ∫ u : E, ‖h u‖) * ‖paperFourierSchwartz g y‖ := by
          ext y
          have hnn : ∀ x : E, ‖max C 0 * (‖h (y - x)‖ * ‖paperFourierSchwartz g y‖)‖ =
              max C 0 * ‖paperFourierSchwartz g y‖ * ‖h (y - x)‖ := fun x => by
            rw [Real.norm_of_nonneg (by positivity)]; ring
          simp_rw [hnn, integral_const_mul,
            integral_sub_left_eq_self (fun u => ‖h u‖) volume y]; ring
        rw [heq]
        exact ((paperFourierSchwartz g).integrable (μ := volume)).norm.const_mul _
      refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((hC p.2).trans (le_max_left _ _)) (norm_nonneg _))
          (norm_nonneg _))
    calc ∫ y : E, conv y * paperFourierSchwartz g y
        = ∫ y : E, ∫ x : E, f x * h (y - x) * paperFourierSchwartz g y := by
          congr 1; ext y; exact (integral_mul_const _ _).symm
      _ = ∫ x : E, ∫ y : E, f x * h (y - x) * paperFourierSchwartz g y :=
          integral_integral_swap hprod
      _ = ∫ x : E, f x *
            paperFourierSchwartz (SchwartzMap.smulLeftCLM ℂ (paperFourierSchwartz h) g) x := by
          congr 1; ext x
          rw [← integral_shift_mul_paperFourierSchwartz, ← integral_const_mul]
          congr 1; ext y; ring
      _ = (paperFourierDist T_f) (SchwartzMap.smulLeftCLM ℂ (paperFourierSchwartz h) g) :=
          (hTf.apply_eq _).symm
      _ = ∫ z : E, fHat z * (SchwartzMap.smulLeftCLM ℂ (paperFourierSchwartz h) g) z :=
          hfHat_rep.apply_eq _
      _ = ∫ z : E, (paperFourierSchwartz fh) z * g z := by
          congr 1; ext z
          rw [hfh_fourier, SchwartzMap.smulLeftCLM_apply_apply hfHat_tg,
            SchwartzMap.smulLeftCLM_apply_apply (paperFourierSchwartz h).hasTemperateGrowth,
            smul_eq_mul, smul_eq_mul, mul_assoc]
      _ = ∫ y : E, fh y * paperFourierSchwartz g y :=
          paperFourierSchwartz_integral_mul_eq fh g
  have hrep_conv : IsRepresentedBy (fh : 𝓢'(E, ℂ)) conv := by
    refine ⟨hconv_cont.locallyIntegrable, fun φ => ?_⟩
    refine ⟨MeasureTheory.Integrable.bdd_mul (φ.integrable (μ := volume))
      hconv_cont.aestronglyMeasurable (Filter.Eventually.of_forall hconv_bdd), ?_⟩
    have hφ : paperFourierSchwartz (paperFourierInvSchwartz φ) = φ :=
      paperFourierSchwartz_paperFourierInvSchwartz φ
    calc (fh : 𝓢'(E, ℂ)) φ
        = ∫ y : E, fh y * paperFourierSchwartz (paperFourierInvSchwartz φ) y := by
          rw [hφ]; exact (IsRepresentedBy.of_schwartz fh).apply_eq φ
      _ = ∫ y : E, conv y * paperFourierSchwartz (paperFourierInvSchwartz φ) y :=
          (hpair_fourier (paperFourierInvSchwartz φ)).symm
      _ = ∫ y : E, conv y * φ y := by rw [hφ]
  refine ⟨fh, fun x => ?_, hfh_fourier⟩
  exact (IsRepresentedBy.of_schwartz fh).eq_at_of_continuousAt hrep_conv
    fh.continuous.continuousAt hconv_cont.continuousAt

/-- Convolution of two Schwartz functions is Schwartz and transforms into a product under
`paperFourierSchwartz`. -/
theorem lemma_conv_schwartz_of_schwartz (f h : 𝓢(E, ℂ)) :
    ∃ fh : 𝓢(E, ℂ),
      (∀ x : E, fh x = ∫ y : E, f y * h (x - y)) ∧
      paperFourierSchwartz fh =
        SchwartzMap.smulLeftCLM ℂ (paperFourierSchwartz f) (paperFourierSchwartz h) := by
  have hfHat : IsRepresentedBy (paperFourierDist (f : 𝓢'(E, ℂ))) (paperFourierSchwartz f) := by
    rw [paperFourierDist_toTemperedDistributionCLM_eq]
    exact IsRepresentedBy.of_schwartz (paperFourierSchwartz f)
  exact lemma_conv_schwartz_of_bounded f.continuous.aestronglyMeasurable
    ⟨SchwartzMap.seminorm ℂ 0 0 f, fun x => SchwartzMap.norm_le_seminorm ℂ f x⟩
    (IsRepresentedBy.of_schwartz f) hfHat (paperFourierSchwartz f).hasTemperateGrowth h

private theorem lemma_conv_schwartz_of_four_swap {U : E ≃ₗᵢ[ℝ] E}
    (hU_symm : ∀ x, U (U x) = x) (hU_adj : ∀ x y : E, ⟪U x, y⟫_ℝ = ⟪x, U y⟫_ℝ)
    {T_f : 𝓢'(E, ℂ)} {f fHat : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C)
    (hTf : IsRepresentedBy T_f f)
    (hfHat_rep : IsRepresentedBy
      (PointwiseConvergenceCLM.precomp ℂ
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE U)).comp
          paperFourierSchwartz) T_f) fHat)
    (hfHat_tg : fHat.HasTemperateGrowth) (h : 𝓢(E, ℂ)) :
    ∃ fh : 𝓢(E, ℂ), (∀ x : E, fh x = ∫ y : E, f y * h (x - y)) ∧
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE U)).comp
        paperFourierSchwartz) fh =
      SchwartzMap.smulLeftCLM ℂ fHat
        (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE U)).comp
          paperFourierSchwartz) h) := by
  let fHat₀ : E → ℂ := fun y => fHat ((4 : ℝ)⁻¹ • U y)
  have hfHat₀_rep : IsRepresentedBy (paperFourierDist T_f) fHat₀ :=
    (isRepresentedBy_four_swap_iff hU_symm hU_adj T_f fHat).mp hfHat_rep
  have hUinv : ∀ z, U.symm z = U z := fun z =>
    U.injective (by rw [U.apply_symm_apply, hU_symm])
  have hfHat₀_eq : fHat₀ = fHat ∘ (fourSwapCLE U).symm.toContinuousLinearMap := by
    ext y; change fHat ((4 : ℝ)⁻¹ • U y) = fHat (U.symm ((4 : ℝ)⁻¹ • y))
    rw [hUinv, map_smul]
  have hfHat₀_tg : fHat₀.HasTemperateGrowth :=
    hfHat₀_eq ▸ hfHat_tg.comp (fourSwapCLE U).symm.toContinuousLinearMap.hasTemperateGrowth
  obtain ⟨fh, hfh_conv, hfh_four⟩ :=
    lemma_conv_schwartz_of_bounded hf_meas hf_bdd hTf hfHat₀_rep hfHat₀_tg h
  refine ⟨fh, hfh_conv, ?_⟩
  ext w
  change paperFourierSchwartz fh ((4 : ℝ) • U w) =
    SchwartzMap.smulLeftCLM ℂ fHat
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourSwapCLE U) (paperFourierSchwartz h)) w
  rw [hfh_four, SchwartzMap.smulLeftCLM_apply_apply hfHat₀_tg,
    SchwartzMap.smulLeftCLM_apply_apply hfHat_tg]
  have hinv : (4 : ℝ)⁻¹ • U ((4 : ℝ) • U w) = w := by
    rw [map_smul, hU_symm, smul_smul]; norm_num
  change fHat ((4 : ℝ)⁻¹ • U ((4 : ℝ) • U w)) • paperFourierSchwartz h ((4 : ℝ) • U w) =
    fHat w • paperFourierSchwartz h ((4 : ℝ) • U w)
  rw [hinv]

/-- Convolution-multiplication theorem under `complexBilinFourierDist` on
`EuclideanSpace ℂ (Fin n)`. -/
theorem lemma_conv_schwartz_of_bounded_complexBilin {n : ℕ}
    {T_f : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)} {f fHat : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hTf : IsRepresentedBy T_f f)
    (hfHat_rep : IsRepresentedBy (complexBilinFourierDist n T_f) fHat)
    (hfHat_tg : fHat.HasTemperateGrowth) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    ∃ fh : 𝓢(EuclideanSpace ℂ (Fin n), ℂ),
      (∀ x, fh x = ∫ y, f y * h (x - y)) ∧
      complexBilinFourierSchwartz n fh =
        SchwartzMap.smulLeftCLM ℂ fHat (complexBilinFourierSchwartz n h) :=
  lemma_conv_schwartz_of_four_swap (swapReImVec_swapReImVec n)
    (fun x y => by
      rw [real_inner_comm, inner_swapReImVec, inner_swapReImVec]
      exact congrArg Complex.im (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
    hf_meas hf_bdd hTf hfHat_rep hfHat_tg h

/-- Convolution-multiplication theorem under `complexBilinFourierDistC` on `ℂ`. -/
theorem lemma_conv_schwartz_of_bounded_complexBilinC
    {T_f : 𝓢'(ℂ, ℂ)} {f fHat : ℂ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∃ C : ℝ, ∀ x : ℂ, ‖f x‖ ≤ C)
    (hTf : IsRepresentedBy T_f f)
    (hfHat_rep : IsRepresentedBy (complexBilinFourierDistC T_f) fHat)
    (hfHat_tg : fHat.HasTemperateGrowth) (h : 𝓢(ℂ, ℂ)) :
    ∃ fh : 𝓢(ℂ, ℂ),
      (∀ x : ℂ, fh x = ∫ y : ℂ, f y * h (x - y)) ∧
      complexBilinFourierSchwartzC fh =
        SchwartzMap.smulLeftCLM ℂ fHat (complexBilinFourierSchwartzC h) :=
  lemma_conv_schwartz_of_four_swap swapReIm_swapReIm
    (fun x y => by rw [real_inner_comm, inner_swapReIm, inner_swapReIm, mul_comm])
    hf_meas hf_bdd hTf hfHat_rep hfHat_tg h

end LemmaB7

end Papers.arxiv_2212_06932
