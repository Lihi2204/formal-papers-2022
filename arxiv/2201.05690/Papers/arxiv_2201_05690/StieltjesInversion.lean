module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.Continuity

/-!
# Stieltjes Transform and Inversion for Signed Measures

This module formalizes the Stieltjes transform and Stieltjes inversion
formula for finite signed Borel measures on `\mathbb{R}`, in both the
weak topology against arbitrary bounded continuous test functions and the interval-mass form,
together with uniqueness on the upper half-plane.

## Main declarations (in `Papers.arxiv_2201_05690`)

* `signedStieltjes`, `signedStieltjes_def`, `signedStieltjes_toSignedMeasure`,
  `signedStieltjes_jordan`, `signedStieltjes_sub`: the Stieltjes transform
  `g_μ(z) = \int (z - t)⁻¹ dμ(t)` for `μ : SignedMeasure ℝ` and its relation via Jordan
  decomposition to `MeasureTheory.resolventTransform`.
* `tendsto_integral_boundedContinuousFunction_im_resolventTransform`,
  `tendsto_integral_boundedContinuousFunction_im_signedStieltjes`: weak-topology Stieltjes
  inversion for all `f : ℝ →ᵇ ℝ`.
* `tendsto_intervalIntegral_im_signedStieltjes`: interval Stieltjes inversion recovering
  `μ (a, b) + (μ {a} + μ {b}) / 2` for `a < b`.
* `signedMeasure_eq_of_im_signedStieltjes`, `signedMeasure_eq_of_signedStieltjes`: uniqueness of
  signed measures from their Stieltjes transform (or its imaginary part) on the upper half-plane.
* `signedStieltjes_dirac_sub_witness`: concrete non-vacuity witness on a non-positive signed
  measure `2 δ₃ - δ₁`.

## Source correspondence

* `main.tex` (`arXiv:2201.05690v5`, Appendix 2.1, lines 615–616):
  * : `signedStieltjes`.
  * : `tendsto_integral_boundedContinuousFunction_im_signedStieltjes` and
    `tendsto_intervalIntegral_im_signedStieltjes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2201_05690

/-! ### 1. Signed-measure integration and Stieltjes transform -/

section SignedStieltjes

/-- Jordan-decomposition formula for integrating a function against a signed measure `μ`:
`∫ᵛ t, f t ∂<•μ = ∫ t, f t ∂μ⁺ - ∫ t, f t ∂μ⁻` whenever `f` is integrable with respect to both
Jordan parts. -/
theorem integral_signedMeasure_eq_posPart_sub_negPart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : SignedMeasure ℝ) {f : ℝ → E}
    (hf_pos : Integrable f μ.toJordanDecomposition.posPart)
    (hf_neg : Integrable f μ.toJordanDecomposition.negPart) :
    ∫ᵛ t, f t ∂<•μ =
      ∫ t, f t ∂μ.toJordanDecomposition.posPart - ∫ t, f t ∂μ.toJordanDecomposition.negPart := by
  let j := μ.toJordanDecomposition
  have hsub : μ = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure := by
    simpa [j, JordanDecomposition.toSignedMeasure] using
      μ.toSignedMeasure_toJordanDecomposition.symm
  have hpos_int : j.posPart.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf_pos
  have hneg_int : j.negPart.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hf_neg
  conv_lhs => rw [hsub]
  rw [VectorMeasure.integral_sub_vectorMeasure hpos_int hneg_int,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

private lemma integrable_inv_sub_ofReal {ν : Measure ℝ} [IsFiniteMeasure ν] {z : ℂ}
    (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) ν := by
  have heq : (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) = fun t : ℝ ↦ -resolvent (R := ℝ) z t := by
    funext t
    simp [resolvent, Ring.inverse_eq_inv', neg_inv]
  rw [heq]
  exact (integrable_resolvent_of_im_ne_zero hz).neg

/-- The Stieltjes transform `g_μ(z) = \int (z - t)⁻¹ \, dμ(t)` of a signed Borel measure `μ` on
`\mathbb{R}`. -/
noncomputable def signedStieltjes (μ : SignedMeasure ℝ) (z : ℂ) : ℂ :=
  ∫ᵛ t, (z - (t : ℂ))⁻¹ ∂<•μ

/-- Definitional unfolding lemma for `signedStieltjes`. -/
theorem signedStieltjes_def (μ : SignedMeasure ℝ) (z : ℂ) :
    signedStieltjes μ z = ∫ᵛ t, (z - (t : ℂ))⁻¹ ∂<•μ :=
  (rfl)

/-- For a finite positive measure `ν`, the Stieltjes transform of `ν.toSignedMeasure` equals
`-resolventTransform ν z`. -/
@[simp]
theorem signedStieltjes_toSignedMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] (z : ℂ) :
    signedStieltjes ν.toSignedMeasure z = -resolventTransform ν z := by
  rw [signedStieltjes_def, VectorMeasure.integral_toSignedMeasure, resolventTransform_apply,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [resolvent, Ring.inverse_eq_inv', neg_inv]

/-- Jordan decomposition expression for `signedStieltjes μ z` off the real axis. -/
theorem signedStieltjes_jordan (μ : SignedMeasure ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    signedStieltjes μ z =
      -(resolventTransform μ.toJordanDecomposition.posPart z -
        resolventTransform μ.toJordanDecomposition.negPart z) := by
  rw [signedStieltjes_def, integral_signedMeasure_eq_posPart_sub_negPart μ
    (integrable_inv_sub_ofReal hz) (integrable_inv_sub_ofReal hz)]
  have hres (ν : Measure ℝ) [IsFiniteMeasure ν] :
      ∫ t : ℝ, (z - (t : ℂ))⁻¹ ∂ν = -resolventTransform ν z := by
    rw [resolventTransform_apply, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [resolvent, Ring.inverse_eq_inv', neg_inv]
  rw [hres, hres]
  ring

/-- Stieltjes transform of a difference `μ₁.toSignedMeasure - μ₂.toSignedMeasure` of two finite
positive measures off the real axis. -/
theorem signedStieltjes_sub (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {z : ℂ} (hz : z.im ≠ 0) :
    signedStieltjes (μ₁.toSignedMeasure - μ₂.toSignedMeasure) z =
      -(resolventTransform μ₁ z - resolventTransform μ₂ z) := by
  have h1 : μ₁.toSignedMeasure.Integrable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact integrable_inv_sub_ofReal hz
  have h2 : μ₂.toSignedMeasure.Integrable (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact integrable_inv_sub_ofReal hz
  rw [signedStieltjes_def, VectorMeasure.integral_sub_vectorMeasure h1 h2,
    ← signedStieltjes_def, ← signedStieltjes_def,
    signedStieltjes_toSignedMeasure, signedStieltjes_toSignedMeasure]
  ring

end SignedStieltjes

/-! ### 2. Weak-topology and interval Stieltjes inversion -/

section StieltjesInversion

private lemma inv_pi_mul_im_resolventTransform_eq (ν : Measure ℝ) [IsFiniteMeasure ν]
    (x : ℝ) {η : ℝ} (hη : 0 < η) :
    (Real.pi)⁻¹ * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      ∫ t : ℝ, cauchyPDFReal t η.toNNReal x ∂ν := by
  have hzre : ((x : ℂ) + (η : ℂ) * Complex.I).re = x := by simp
  have hzim : ((x : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
  rw [im_resolventTransform, hzre, hzim, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [cauchyPDFReal_def, Real.coe_toNNReal η hη.le, sub_sq_comm]
  ring

private lemma integrable_mul_cauchyPDFReal_prod (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : ℝ →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (Function.uncurry fun x t : ℝ ↦ f x * cauchyPDFReal t η.toNNReal x)
      (volume.prod ν) := by
  have hcont : Continuous (Function.uncurry fun x t : ℝ ↦ f x * cauchyPDFReal t η.toNNReal x) := by
    have heq : (Function.uncurry fun x t : ℝ ↦ f x * cauchyPDFReal t η.toNNReal x) =
        fun p : ℝ × ℝ ↦
          f p.1 * ((Real.pi)⁻¹ * (η.toNNReal : ℝ) *
            ((p.1 - p.2) ^ 2 + (η.toNNReal : ℝ) ^ 2)⁻¹) := by
      funext ⟨x, t⟩
      simp [cauchyPDFReal_def]
    rw [heq]
    refine (f.continuous.comp continuous_fst).mul ?_
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun p ↦ ?_)
    rw [Real.coe_toNNReal η hη.le]
    positivity
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  have hrow : ∀ t : ℝ, Integrable (fun x : ℝ ↦ f x * cauchyPDFReal t η.toNNReal x) volume := by
    intro t
    refine ((integrable_cauchyPDFReal t (γ := η.toNNReal)).const_mul ‖f‖).mono'
      ((f.continuous.mul (continuous_const.mul
        (Continuous.inv₀ (by fun_prop) fun x ↦ ?_))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    · rw [Real.coe_toNNReal η hη.le]
      positivity
    · rw [Real.norm_eq_abs, abs_mul]
      have hpdf_nn : 0 ≤ cauchyPDFReal t η.toNNReal x := by
        rw [cauchyPDFReal_def, Real.coe_toNNReal η hη.le]
        positivity
      rw [abs_of_nonneg hpdf_nn]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
        hpdf_nn
  refine ⟨ae_of_all _ hrow, ?_⟩
  have hsm : StronglyMeasurable
      (fun t : ℝ ↦ ∫ x : ℝ, ‖f x * cauchyPDFReal t η.toNNReal x‖ ∂volume) :=
    (hcont.norm.stronglyMeasurable).integral_prod_left'
  refine Integrable.of_bound hsm.aestronglyMeasurable ‖f‖ (ae_of_all _ fun t ↦ ?_)
  dsimp only [Function.uncurry_apply_pair]
  have hnn : 0 ≤ ∫ x : ℝ, ‖f x * cauchyPDFReal t η.toNNReal x‖ ∂volume :=
    integral_nonneg fun x ↦ norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle_int : ∫ x : ℝ, ‖f x * cauchyPDFReal t η.toNNReal x‖ ∂volume ≤
      ∫ x : ℝ, ‖f‖ * cauchyPDFReal t η.toNNReal x ∂volume := by
    refine integral_mono (hrow t).norm
      ((integrable_cauchyPDFReal t (γ := η.toNNReal)).const_mul ‖f‖) fun x ↦ ?_
    have hpdf_nn : 0 ≤ cauchyPDFReal t η.toNNReal x := by
      rw [cauchyPDFReal_def, Real.coe_toNNReal η hη.le]
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      hpdf_nn
  have hη_ne : η.toNNReal ≠ 0 := by
    intro h0
    have : η ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  have hone : ∫ x : ℝ, cauchyPDFReal t η.toNNReal x ∂volume = 1 :=
    integral_cauchyPDFReal_eq_one t hη_ne
  calc ∫ x : ℝ, ‖f x * cauchyPDFReal t η.toNNReal x‖ ∂volume
      ≤ ∫ x : ℝ, ‖f‖ * cauchyPDFReal t η.toNNReal x ∂volume := hle_int
    _ = ‖f‖ * ∫ x : ℝ, cauchyPDFReal t η.toNNReal x ∂volume := integral_const_mul _ _
    _ = ‖f‖ := by rw [hone, mul_one]

private lemma inv_pi_mul_integral_im_resolventTransform_eq (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : ℝ →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    (Real.pi)⁻¹ * ∫ x : ℝ, f x * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      ∫ t : ℝ, (∫ x : ℝ, f x ∂(cauchyMeasure t η.toNNReal)) ∂ν := by
  have h_int := integrable_mul_cauchyPDFReal_prod ν f hη
  have hη_ne : η.toNNReal ≠ 0 := fun h0 ↦ (Real.toNNReal_eq_zero.mp h0).not_gt hη
  have hx_eq : ∀ x : ℝ,
      f x * ((Real.pi)⁻¹ * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
        ∫ t : ℝ, f x * cauchyPDFReal t η.toNNReal x ∂ν := by
    intro x
    rw [inv_pi_mul_im_resolventTransform_eq ν x hη, ← integral_const_mul]
  have houter : (Real.pi)⁻¹ *
      ∫ x : ℝ, f x * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      ∫ x : ℝ, ∫ t : ℝ, f x * cauchyPDFReal t η.toNNReal x ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, mul_comm Real.pi⁻¹ (f x), mul_assoc, hx_eq x]
  rw [houter, integral_integral_swap h_int]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.integral_cauchyMeasure_eq t hη_ne (⇑f)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- **Weak-topology Stieltjes inversion for finite positive measures**: for every
`ν : Measure ℝ` with `[IsFiniteMeasure ν]` and every `f : ℝ →ᵇ ℝ`,
`π⁻¹ ∫ f(x) Im m_ν(x + i η) dx → ∫ f dν` as `η → 0⁺`. -/
theorem tendsto_integral_boundedContinuousFunction_im_resolventTransform
    (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ →ᵇ ℝ) :
    Tendsto (fun η : ℝ ↦
        (Real.pi)⁻¹ * ∫ x : ℝ, f x * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t : ℝ, f t ∂ν)) := by
  have heq : (fun η : ℝ ↦ ∫ t : ℝ, (∫ x : ℝ, f x ∂(cauchyMeasure t η.toNNReal)) ∂ν) =ᶠ[𝓝[>] 0]
      (fun η : ℝ ↦ (Real.pi)⁻¹ *
        ∫ x : ℝ, f x * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (inv_pi_mul_integral_im_resolventTransform_eq ν f hη).symm
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ ‖f‖) ?_ ?_
    (integrable_const ‖f‖) ?_
  · refine eventually_mem_nhdsWithin.mono fun η hη ↦ ?_
    have hη_pos : 0 < η := hη
    have hη_ne : η.toNNReal ≠ 0 := fun h0 ↦ (Real.toNNReal_eq_zero.mp h0).not_gt hη_pos
    have h_int := integrable_mul_cauchyPDFReal_prod ν f hη_pos
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ ∫ x : ℝ, f x * cauchyPDFReal t η.toNNReal x ∂volume) ν :=
      h_int.integral_prod_right.aestronglyMeasurable
    refine hmeas.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.integral_cauchyMeasure_eq t hη_ne (⇑f)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
  · refine eventually_mem_nhdsWithin.mono fun η _ ↦ ae_of_all _ fun t ↦ ?_
    have hbd := norm_integral_le_of_norm_le_const (μ := cauchyMeasure t η.toNNReal)
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
    simpa [probReal_univ] using hbd
  · refine ae_of_all _ fun t ↦ ?_
    have hdirac : ∫ x : ℝ, f x ∂(Measure.dirac t) = f t :=
      integral_dirac' (⇑f) t f.continuous.stronglyMeasurable
    rw [← hdirac]
    have hnn : Tendsto Real.toNNReal (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h0 : Real.toNNReal 0 = 0 := Real.toNNReal_zero
      rw [← h0]
      exact Continuous.tendsto continuous_real_toNNReal 0 |>.mono_left nhdsWithin_le_nhds
    have hprob : Tendsto (fun η : ℝ ↦ (cauchyMeasure t η.toNNReal).toProbabilityMeasure)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Measure.dirac t).toProbabilityMeasure) :=
      (TauCeti.Probability.tendsto_cauchyMeasure_nhds_zero_dirac t).comp hnn
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprob) f

/-- **Weak-topology Stieltjes inversion** for signed measures: for every
`μ : SignedMeasure ℝ` and every bounded continuous function `f : ℝ →ᵇ ℝ`,
`-π⁻¹ ∫ f(x) Im g_μ(x + i η) dx → ∫ᵛ t, f t ∂<•μ` as `η → 0⁺`. -/
theorem tendsto_integral_boundedContinuousFunction_im_signedStieltjes
    (μ : SignedMeasure ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun η : ℝ ↦
        -(Real.pi)⁻¹ * ∫ x : ℝ, f x * (signedStieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ᵛ t, f t ∂<•μ)) := by
  let j := μ.toJordanDecomposition
  have hf_pos : Integrable (⇑f) j.posPart :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
  have hf_neg : Integrable (⇑f) j.negPart :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)
  rw [integral_signedMeasure_eq_posPart_sub_negPart μ hf_pos hf_neg]
  have hlim_pos := tendsto_integral_boundedContinuousFunction_im_resolventTransform j.posPart f
  have hlim_neg := tendsto_integral_boundedContinuousFunction_im_resolventTransform j.negPart f
  have heq : (fun η : ℝ ↦
      ((Real.pi)⁻¹ *
        ∫ x : ℝ, f x * (resolventTransform j.posPart ((x : ℂ) + (η : ℂ) * Complex.I)).im) -
      ((Real.pi)⁻¹ *
        ∫ x : ℝ, f x * (resolventTransform j.negPart ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      =ᶠ[𝓝[>] 0]
      (fun η : ℝ ↦
        -(Real.pi)⁻¹ * ∫ x : ℝ, f x * (signedStieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη_pos : 0 < η := hη
    have h_int (ν : Measure ℝ) [IsFiniteMeasure ν] :
        Integrable (fun x : ℝ ↦ f x * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im)
          volume := by
      have h_mul_int : Integrable (fun x : ℝ ↦
          (Real.pi)⁻¹ * (f x * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im))
          volume := by
        have hx_eq : (fun x : ℝ ↦
            (Real.pi)⁻¹ * (f x * (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im)) =
            fun x : ℝ ↦ ∫ t : ℝ, f x * cauchyPDFReal t η.toNNReal x ∂ν := by
          funext x
          rw [← mul_assoc, mul_comm Real.pi⁻¹ (f x), mul_assoc,
            inv_pi_mul_im_resolventTransform_eq ν x hη_pos, ← integral_const_mul]
        rw [hx_eq]
        exact (integrable_mul_cauchyPDFReal_prod ν f hη_pos).integral_prod_left
      refine (h_mul_int.const_mul Real.pi).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    have hp := h_int j.posPart
    have hn := h_int j.negPart
    have hfn : (fun x : ℝ ↦ f x * (signedStieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
        fun x : ℝ ↦
          -(f x * (resolventTransform j.posPart ((x : ℂ) + (η : ℂ) * Complex.I)).im -
            f x * (resolventTransform j.negPart ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
      funext x
      have hz : ((x : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη_pos.ne'
      rw [signedStieltjes_jordan μ hz]
      simp only [Complex.neg_im, Complex.sub_im]
      ring
    rw [hfn, integral_neg, integral_sub hp hn]
    ring
  exact (hlim_pos.sub hlim_neg).congr' heq

/-- **Interval Stieltjes inversion for signed measures**: for every `μ : SignedMeasure ℝ` and
`a < b`, `-π⁻¹ ∫_a^b Im g_μ(x + i η) dx → μ (a, b) + (μ {a} + μ {b}) / 2` as `η → 0⁺`. -/
theorem tendsto_intervalIntegral_im_signedStieltjes (μ : SignedMeasure ℝ) {a b : ℝ} (hab : a < b) :
    Tendsto (fun η : ℝ ↦
        -(Real.pi)⁻¹ *
          ∫ x in a..b, (signedStieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (μ (Set.Ioo a b) + (μ {a} + μ {b}) / 2)) := by
  let j := μ.toJordanDecomposition
  have hpos := tendsto_intervalIntegral_im_resolventTransform (μ := j.posPart) hab
  have hneg := tendsto_intervalIntegral_im_resolventTransform (μ := j.negPart) hab
  have hlim_eq :
      (j.posPart.real (Set.Ioo a b) + (j.posPart.real {a} + j.posPart.real {b}) / 2) -
        (j.negPart.real (Set.Ioo a b) + (j.negPart.real {a} + j.negPart.real {b}) / 2) =
      μ (Set.Ioo a b) + (μ {a} + μ {b}) / 2 := by
    rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real μ measurableSet_Ioo,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real μ (measurableSet_singleton a),
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real μ (measurableSet_singleton b)]
    dsimp [j]
    ring
  rw [← hlim_eq]
  have heq : (fun η : ℝ ↦
      ((Real.pi)⁻¹ *
        ∫ x in a..b, (resolventTransform j.posPart ((x : ℂ) + (η : ℂ) * Complex.I)).im) -
      ((Real.pi)⁻¹ *
        ∫ x in a..b, (resolventTransform j.negPart ((x : ℂ) + (η : ℂ) * Complex.I)).im))
      =ᶠ[𝓝[>] 0]
      (fun η : ℝ ↦
        -(Real.pi)⁻¹ *
          ∫ x in a..b, (signedStieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη_pos : 0 < η := hη
    have h_ii (ν : Measure ℝ) [IsFiniteMeasure ν] :
        IntervalIntegrable
          (fun x : ℝ ↦ (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im) volume a b := by
      refine Continuous.intervalIntegrable ?_ a b
      refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
      refine ⟨ε * η ^ 2 / (ν.real Set.univ + 1), by positivity, fun y hy ↦ ?_⟩
      have hzx : ((x : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη_pos.ne'
      have hzy : ((y : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη_pos.ne'
      have hlip := norm_resolventTransform_sub_le (μ := ν) hzy hzx
      have him_le : ‖(resolventTransform ν ((y : ℂ) + (η : ℂ) * Complex.I)).im -
          (resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)).im‖ ≤
          ‖resolventTransform ν ((y : ℂ) + (η : ℂ) * Complex.I) -
            resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I)‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm
          (resolventTransform ν ((y : ℂ) + (η : ℂ) * Complex.I) -
            resolventTransform ν ((x : ℂ) + (η : ℂ) * Complex.I))
      have hdiff : ‖((y : ℂ) + (η : ℂ) * Complex.I) - ((x : ℂ) + (η : ℂ) * Complex.I)‖ =
          dist y x := by
        rw [show ((y : ℂ) + (η : ℂ) * Complex.I) - ((x : ℂ) + (η : ℂ) * Complex.I) =
            ((y - x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            Real.dist_eq]
      rw [hdiff, show |((y : ℂ) + (η : ℂ) * Complex.I).im| = η by simpa using hη_pos.le,
        show |((x : ℂ) + (η : ℂ) * Complex.I).im| = η by simpa using hη_pos.le] at hlip
      have hle1 : dist y x / (η * η) * ν.real Set.univ ≤
          (ε * η ^ 2 / (ν.real Set.univ + 1)) / (η * η) * ν.real Set.univ := by
        gcongr
      have hlt2 : (ε * η ^ 2 / (ν.real Set.univ + 1)) / (η * η) * ν.real Set.univ < ε := by
        have h1 : (ε * η ^ 2 / (ν.real Set.univ + 1)) / (η * η) * ν.real Set.univ =
            ε * (ν.real Set.univ / (ν.real Set.univ + 1)) := by
          field_simp [hη_pos.ne']
        rw [h1]
        have hfrac : ν.real Set.univ / (ν.real Set.univ + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        nlinarith
      exact (him_le.trans hlip).trans_lt (hle1.trans_lt hlt2)
    have hfn : (fun x : ℝ ↦ (signedStieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im) =
        fun x : ℝ ↦
          -((resolventTransform j.posPart ((x : ℂ) + (η : ℂ) * Complex.I)).im -
            (resolventTransform j.negPart ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
      funext x
      have hz : ((x : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη_pos.ne'
      rw [signedStieltjes_jordan μ hz]
      simp only [Complex.neg_im, Complex.sub_im]
      ring
    rw [hfn, intervalIntegral.integral_neg, intervalIntegral.integral_sub (h_ii j.posPart)
      (h_ii j.negPart)]
    ring
  exact (hpos.sub hneg).congr' heq

/-- **Stieltjes uniqueness for signed measures (imaginary-part form)**: two signed Borel measures
on `\mathbb{R}` whose Stieltjes transforms have equal imaginary parts on the upper half-plane are
equal. -/
theorem signedMeasure_eq_of_im_signedStieltjes {μ₁ μ₂ : SignedMeasure ℝ}
    (h : ∀ z : ℂ, 0 < z.im → (signedStieltjes μ₁ z).im = (signedStieltjes μ₂ z).im) :
    μ₁ = μ₂ := by
  let j₁ := μ₁.toJordanDecomposition
  let j₂ := μ₂.toJordanDecomposition
  have hpos_eq : j₁.posPart + j₂.negPart = j₂.posPart + j₁.negPart := by
    refine Measure.ext_of_im_resolventTransform fun z hz ↦ ?_
    have h1 := signedStieltjes_jordan μ₁ hz.ne'
    have h2 := signedStieltjes_jordan μ₂ hz.ne'
    have him := h z hz
    rw [h1, h2] at him
    have hadd (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
        (resolventTransform (ν₁ + ν₂) z).im =
          (resolventTransform ν₁ z).im + (resolventTransform ν₂ z).im := by
      simp only [im_resolventTransform]
      rw [integral_add_measure]
      · refine (integrable_resolvent_of_im_ne_zero (μ := ν₁) hz.ne').im.congr
          (ae_of_all _ fun x ↦ ?_)
        simp [Complex.im_resolvent_real]
      · refine (integrable_resolvent_of_im_ne_zero (μ := ν₂) hz.ne').im.congr
          (ae_of_all _ fun x ↦ ?_)
        simp [Complex.im_resolvent_real]
    rw [hadd j₁.posPart j₂.negPart, hadd j₂.posPart j₁.negPart]
    simp only [Complex.neg_im, Complex.sub_im] at him
    linarith
  have hsm : (j₁.posPart + j₂.negPart).toSignedMeasure =
      (j₂.posPart + j₁.negPart).toSignedMeasure :=
    Measure.toSignedMeasure_congr hpos_eq
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hsm
  have hdiff : j₁.posPart.toSignedMeasure - j₁.negPart.toSignedMeasure =
      j₂.posPart.toSignedMeasure - j₂.negPart.toSignedMeasure := by
    calc j₁.posPart.toSignedMeasure - j₁.negPart.toSignedMeasure
        = (j₁.posPart.toSignedMeasure + j₂.negPart.toSignedMeasure) -
            (j₂.negPart.toSignedMeasure + j₁.negPart.toSignedMeasure) := by abel
      _ = (j₂.posPart.toSignedMeasure + j₁.negPart.toSignedMeasure) -
            (j₂.negPart.toSignedMeasure + j₁.negPart.toSignedMeasure) := by rw [hsm]
      _ = j₂.posPart.toSignedMeasure - j₂.negPart.toSignedMeasure := by abel
  calc μ₁ = j₁.toSignedMeasure := μ₁.toSignedMeasure_toJordanDecomposition.symm
    _ = j₁.posPart.toSignedMeasure - j₁.negPart.toSignedMeasure := rfl
    _ = j₂.posPart.toSignedMeasure - j₂.negPart.toSignedMeasure := hdiff
    _ = j₂.toSignedMeasure := rfl
    _ = μ₂ := μ₂.toSignedMeasure_toJordanDecomposition

/-- **Stieltjes uniqueness for signed measures**: two signed Borel measures on `\mathbb{R}` with
the same Stieltjes transform on the upper half-plane are equal. -/
theorem signedMeasure_eq_of_signedStieltjes {μ₁ μ₂ : SignedMeasure ℝ}
    (h : ∀ z : ℂ, 0 < z.im → signedStieltjes μ₁ z = signedStieltjes μ₂ z) :
    μ₁ = μ₂ :=
  signedMeasure_eq_of_im_signedStieltjes fun z hz ↦ congrArg Complex.im (h z hz)

end StieltjesInversion

/-! ### 3. Concrete non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness for `signedStieltjes` and Stieltjes inversion on the genuine
non-positive signed measure `μ = 2 δ₃ - δ₁` (`μ {3} = 2`, `μ {1} = -1`). -/
theorem signedStieltjes_dirac_sub_witness :
    let μ : SignedMeasure ℝ :=
      (2 : ℝ) • (Measure.dirac (3 : ℝ)).toSignedMeasure - (Measure.dirac (1 : ℝ)).toSignedMeasure
    signedStieltjes μ Complex.I = 2 * (Complex.I - 3)⁻¹ - (Complex.I - 1)⁻¹ ∧
      Tendsto (fun η : ℝ ↦
          -(Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 : ℝ),
            (signedStieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 : ℝ)) := by
  intro μ
  let ν₁ : Measure ℝ := (2 : ℝ≥0) • Measure.dirac (3 : ℝ)
  let ν₂ : Measure ℝ := Measure.dirac (1 : ℝ)
  have hν₁ : ν₁.toSignedMeasure = (2 : ℝ) • (Measure.dirac (3 : ℝ)).toSignedMeasure := by
    rw [Measure.toSignedMeasure_smul]
    rfl
  have hμ_eq : μ = ν₁.toSignedMeasure - ν₂.toSignedMeasure := by
    simp only [μ, hν₁, ν₂]
  have hst : signedStieltjes μ Complex.I = 2 * (Complex.I - 3)⁻¹ - (Complex.I - 1)⁻¹ := by
    rw [hμ_eq, signedStieltjes_sub ν₁ ν₂ (by simp)]
    simp only [resolventTransform_apply, ν₁, ν₂, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul, integral_dirac, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    norm_num
    have h3 : -((3 : ℂ) - Complex.I)⁻¹ = (Complex.I - 3)⁻¹ := by rw [← inv_neg]; ring_nf
    have h1 : -((1 : ℂ) - Complex.I)⁻¹ = (Complex.I - 1)⁻¹ := by rw [← inv_neg]; ring_nf
    calc ((1 : ℂ) - Complex.I)⁻¹ - 2 * ((3 : ℂ) - Complex.I)⁻¹
        = 2 * (-((3 : ℂ) - Complex.I)⁻¹) - (-((1 : ℂ) - Complex.I)⁻¹) := by ring
      _ = 2 * (Complex.I - 3)⁻¹ - (Complex.I - 1)⁻¹ := by rw [h3, h1]
  refine ⟨hst, ?_⟩
  have hinv := tendsto_intervalIntegral_im_signedStieltjes μ (a := (0 : ℝ)) (b := 2) (by norm_num)
  have heval : μ (Set.Ioo 0 2) + (μ {(0 : ℝ)} + μ {(2 : ℝ)}) / 2 = -1 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
    have h3 : (3 : ℝ) ∉ Set.Ioo (0 : ℝ) 2 := by norm_num
    have h10 : (1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ) := by norm_num
    have h30 : (3 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ) := by norm_num
    have h12 : (1 : ℝ) ∉ ({(2 : ℝ)} : Set ℝ) := by norm_num
    have h32 : (3 : ℝ) ∉ ({(2 : ℝ)} : Set ℝ) := by norm_num
    simp only [μ, sub_apply, smul_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioo,
      Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
      measureReal_def, Measure.dirac_apply' _ measurableSet_Ioo,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem h1, Set.indicator_of_notMem h3,
      Set.indicator_of_notMem h10, Set.indicator_of_notMem h30,
      Set.indicator_of_notMem h12, Set.indicator_of_notMem h32]
    norm_num
  simpa [heval] using hinv

end NonVacuity

end Papers.arxiv_2201_05690

end
