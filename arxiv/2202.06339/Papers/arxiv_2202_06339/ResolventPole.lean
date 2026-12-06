module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Douglas Wright, "A simple model of
   radiating solitary waves", arXiv:2202.06339, https://arxiv.org/abs/2202.06339. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WeightedExponential.Basic
public import PaperLib.Analysis.Sobolev.WeightedExponential.Correlations
public import PaperLib.Analysis.Sobolev.WeightedExponential.Laplace
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2202_06339.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Resolvent Pole Analysis and Simple-Pole Subtraction for `V_ω(z)`

This module formalizes Section 3 (`\eqref{elementary}`, `\eqref{not so elementary}`,
`\eqref{nse deriv}`, `\eqref{K thing}`, `\eqref{K est}`, `\eqref{K' est}`, and Lemma 3.1
) of J. Douglas Wright, "A simple model of radiating solitary waves"
(`arXiv:2202.06339v1`), together with a `Complex.differentiableOn_dslope` simple-pole removal
theorem for meromorphic quotients `M(z) / f(z)`.

## Main declarations

- **Preliminary Laplace bounds (`\eqref{elementary}`, `\eqref{not so elementary}`,
  `\eqref{nse deriv}`)**:
  `Papers.arxiv_2202_06339.norm_complexLaplace_le_of_expBoundedOnIci`,
  `Papers.arxiv_2202_06339.exists_norm_complexLaplace_le_of_memExpW1InftyPos`,
  `Papers.arxiv_2202_06339.exists_norm_deriv_complexLaplace_le_of_memExpW1InftyPos`.
- **Analyticity, real-axis symmetry, and elementary bound for `K_ω`**:
  `Papers.arxiv_2202_06339.differentiableOn_laplaceKernel`,
  `Papers.arxiv_2202_06339.laplaceKernel_ofReal_im_eq_zero`,
  `Papers.arxiv_2202_06339.deriv_laplaceKernel_ofReal_im_eq_zero`,
  `Papers.arxiv_2202_06339.norm_laplaceKernel_le_of_expBoundedOnIci`.
- **Frequency shifting and uniform-in-`ω` high-frequency decay (`\eqref{K thing}`,
  `\eqref{K est}`, `\eqref{K' est}`)**:
  `Papers.arxiv_2202_06339.laplaceKernel_eq_half_add`,
  `Papers.arxiv_2202_06339.exists_norm_laplaceKernel_le_div_omega`,
  `Papers.arxiv_2202_06339.exists_norm_deriv_laplaceKernel_le_div_omega`.
- **Resolvent pole location and asymptotic expansion (Lemma 3.1 )**:
  `Papers.arxiv_2202_06339.existsUnique_pole_laplaceResolv`,
  `Papers.arxiv_2202_06339.exists_uniform_laplaceKernel_bound_of_memExpW1Infty`,
  `Papers.arxiv_2202_06339.existsUnique_pole_laplaceResolv_of_memExpW1Infty`.
- **Simple-pole subtraction via `dslope`**:
  `Papers.arxiv_2202_06339.differentiableOn_sub_simple_pole_of_dslope`.

## Source correspondence

- Specification file: `simplestmodel.tex` (`arXiv:2202.06339v1`):
  - Section 3 (`lines 415–438`), `\eqref{elementary}`, `\eqref{not so elementary}`,
    `\eqref{nse deriv}`: preliminary Laplace transform decay bounds.
  - Section 3 (`lines 440–532`), `\eqref{K thing}`, `\eqref{K est}`, `\eqref{K' est}`, and
    Lemma 3.1: `laplaceKernel_eq_half_add`,
    `exists_norm_laplaceKernel_le_div_omega`, `exists_norm_deriv_laplaceKernel_le_div_omega`,
    `existsUnique_pole_laplaceResolv`, `existsUnique_pole_laplaceResolv_of_memExpW1Infty`.
  - Section 4 (`lines 560–575`): `differentiableOn_sub_simple_pole_of_dslope`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2202_06339

/-! ### 1. Preliminary Laplace Bounds and Properties of `K_ω` -/

/-- Elementary exponential-weight bound `\eqref{elementary}` on `LaplaceTransform.complexLaplace`
for `f` satisfying `MeasureTheory.ExpBoundedOnIci ρ f`. -/
theorem norm_complexLaplace_le_of_expBoundedOnIci {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MeasureTheory.ExpBoundedOnIci ρ f) {z : ℂ} (hz : -ρ < z.re) :
    ‖LaplaceTransform.complexLaplace (fun t ↦ (f t : ℂ)) z‖ ≤
      MeasureTheory.expSupNorm ρ f / (z.re + ρ) := by
  rw [LaplaceTransform.complexLaplace_def]
  exact MeasureTheory.norm_integral_cexp_neg_mul_le_of_expBoundedOnIci hf hz

/-- Integration-by-parts `1 / ‖z‖` Laplace bound `\eqref{not so elementary}` for a continuous
function on `[0, ∞)` satisfying `MeasureTheory.MemExpW1InftyPos ρ f`. -/
theorem exists_norm_complexLaplace_le_of_memExpW1InftyPos {ρ : ℝ} {f : ℝ → ℝ}
    (hf : MeasureTheory.MemExpW1InftyPos ρ f) (hcont : ContinuousOn f (Set.Ici 0)) :
    ∃ C₁ ≥ 0, ∀ z : ℂ, -ρ < z.re → z ≠ 0 →
      ‖LaplaceTransform.complexLaplace (fun t ↦ (f t : ℂ)) z‖ ≤
        ‖z‖⁻¹ * (|f 0| + C₁ / (z.re + ρ)) := by
  obtain ⟨C₁, hC₁, hbd⟩ :=
    MeasureTheory.exists_norm_integral_cexp_neg_mul_le_of_memExpW1InftyPos_continuousOn hf hcont
  refine ⟨C₁, hC₁, fun z hz hz0 ↦ ?_⟩
  rw [LaplaceTransform.complexLaplace_def]
  exact hbd z hz hz0

/-- Derivative decay bound `\eqref{nse deriv}` for `LaplaceTransform.complexLaplace` at any
strictly smaller exponential rate `ρ' < ρ`. -/
theorem exists_norm_deriv_complexLaplace_le_of_memExpW1InftyPos {ρ ρ' : ℝ} {f : ℝ → ℝ}
    (hf : MeasureTheory.MemExpW1InftyPos ρ f) (hρ' : ρ' < ρ) :
    ∃ C₂ ≥ 0, ∀ z : ℂ, -ρ' < z.re → z ≠ 0 →
      ‖deriv (fun w : ℂ ↦ LaplaceTransform.complexLaplace (fun t ↦ (f t : ℂ)) w) z‖ ≤
        ‖z‖⁻¹ * (C₂ / (z.re + ρ')) := by
  obtain ⟨C₂, hC₂, hbd⟩ :=
    MeasureTheory.exists_norm_deriv_integral_cexp_neg_mul_le_of_memExpW1InftyPos hf hρ'
  have heq : (fun w : ℂ ↦ LaplaceTransform.complexLaplace (fun t ↦ (f t : ℂ)) w) =
      fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (f t : ℂ) :=
    funext (LaplaceTransform.complexLaplace_def _)
  rw [heq]
  exact ⟨C₂, hC₂, hbd⟩

private lemma expBoundedOnIci_delayKernel {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω : ℝ) :
    MeasureTheory.ExpBoundedOnIci ρ (delayKernel q ω) := by
  rw [MeasureTheory.expBoundedOnIci_iff] at hqq ⊢
  obtain ⟨C, hC⟩ := hqq
  refine ⟨C, fun t ht ↦ ?_⟩
  rw [delayKernel_def, Real.norm_eq_abs, abs_mul]
  calc Real.exp (ρ * t) * (|Real.cos (ω * t)| * |autoCorr q t|)
      ≤ Real.exp (ρ * t) * (1 * |autoCorr q t|) := by gcongr; exact Real.abs_cos_le_one (ω * t)
    _ = Real.exp (ρ * t) * |autoCorr q t| := by rw [one_mul]
    _ ≤ C := by simpa [Real.norm_eq_abs] using hC t ht

private lemma expSupNorm_delayKernel_le {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω : ℝ) :
    MeasureTheory.expSupNorm ρ (delayKernel q ω) ≤ MeasureTheory.expSupNorm ρ (autoCorr q) := by
  refine MeasureTheory.expSupNorm_le fun t ht ↦ ?_
  rw [delayKernel_def, Real.norm_eq_abs, abs_mul]
  calc Real.exp (ρ * t) * (|Real.cos (ω * t)| * |autoCorr q t|)
      ≤ Real.exp (ρ * t) * (1 * |autoCorr q t|) := by gcongr; exact Real.abs_cos_le_one (ω * t)
    _ = Real.exp (ρ * t) * ‖autoCorr q t‖ := by rw [one_mul, Real.norm_eq_abs]
    _ ≤ MeasureTheory.expSupNorm ρ (autoCorr q) := MeasureTheory.mul_norm_le_expSupNorm hqq ht

/-- Complex differentiability (analyticity) of `laplaceKernel q ω` on `{z : ℂ | -ρ < z.re}`
when `autoCorr q` is exponentially bounded at rate `ρ`. -/
theorem differentiableOn_laplaceKernel {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω : ℝ) :
    DifferentiableOn ℂ (laplaceKernel q ω) {z : ℂ | -ρ < z.re} := by
  have heq : laplaceKernel q ω =
      fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (delayKernel q ω t : ℂ) :=
    funext fun w ↦ by rw [laplaceKernel_def, LaplaceTransform.complexLaplace_def]
  rw [heq]
  exact MeasureTheory.differentiableOn_integral_cexp_neg_mul_of_expBoundedOnIci
    (expBoundedOnIci_delayKernel hqq ω)

private lemma cexp_ofReal_mul_ofReal (s : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    Complex.exp (-(s : ℂ) * (t : ℂ)) * (g t : ℂ) = ((Real.exp (-s * t) * g t : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- On the real axis `z = (s : ℂ)`, `laplaceKernel q ω (s : ℂ)` is real-valued. -/
theorem laplaceKernel_ofReal_im_eq_zero (q : ℝ → ℝ) (ω s : ℝ) :
    (laplaceKernel q ω (s : ℂ)).im = 0 := by
  rw [laplaceKernel_def, LaplaceTransform.complexLaplace_def]
  have hfun : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (delayKernel q ω t : ℂ)) =
      fun t : ℝ ↦ ((Real.exp (-s * t) * delayKernel q ω t : ℝ) : ℂ) :=
    funext (cexp_ofReal_mul_ofReal s (delayKernel q ω))
  have hcast : (∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-s * t) * delayKernel q ω t : ℝ) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * delayKernel q ω t : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hfun, hcast, Complex.ofReal_im]

/-- On the real interval `(-ρ, ∞)`, the complex derivative `deriv (laplaceKernel q ω) (s : ℂ)` is
real-valued. -/
theorem deriv_laplaceKernel_ofReal_im_eq_zero {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω s : ℝ) (hs : -ρ < s) :
    (deriv (laplaceKernel q ω) (s : ℂ)).im = 0 := by
  have heq : laplaceKernel q ω =
      fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (delayKernel q ω t : ℂ) :=
    funext fun w ↦ by rw [laplaceKernel_def, LaplaceTransform.complexLaplace_def]
  have hd := MeasureTheory.hasDerivAt_integral_cexp_neg_mul_of_expBoundedOnIci
    (expBoundedOnIci_delayKernel hqq ω) (by simpa using hs : -ρ < (s : ℂ).re)
  rw [heq, hd.deriv, Complex.neg_im]
  have hfun : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((t * delayKernel q ω t : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((Real.exp (-s * t) * (t * delayKernel q ω t) : ℝ) : ℂ) :=
    funext (cexp_ofReal_mul_ofReal s (fun t ↦ t * delayKernel q ω t))
  have hcast : (∫ t in Set.Ioi (0 : ℝ),
        ((Real.exp (-s * t) * (t * delayKernel q ω t) : ℝ) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (t * delayKernel q ω t) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hfun, hcast, Complex.ofReal_im, neg_zero]

/-- Elementary decay bound `\eqref{elementary}` for `laplaceKernel q ω` on `{z : ℂ | -ρ < z.re}`:
`‖laplaceKernel q ω z‖ ≤ expSupNorm ρ (autoCorr q) / (z.re + ρ)`. -/
theorem norm_laplaceKernel_le_of_expBoundedOnIci {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω : ℝ) {z : ℂ} (hz : -ρ < z.re) :
    ‖laplaceKernel q ω z‖ ≤ MeasureTheory.expSupNorm ρ (autoCorr q) / (z.re + ρ) := by
  rw [laplaceKernel_def]
  have hbound := norm_complexLaplace_le_of_expBoundedOnIci (expBoundedOnIci_delayKernel hqq ω) hz
  exact hbound.trans (div_le_div_of_nonneg_right (expSupNorm_delayKernel_le hqq ω) (by linarith))

/-! ### 2. Frequency Splitting and High-Frequency Bounds (`\eqref{K thing}`, `\eqref{K est}`) -/

private lemma ae_cos_mul_ne_zero (ω : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), Real.cos (ω * t) ≠ 0 := by
  by_cases hω : ω = 0
  · subst hω; exact Eventually.of_forall fun _ ↦ by simp
  · have hzero : {t : ℝ | Real.cos (ω * t) = 0} ⊆
        Set.range (fun k : ℤ ↦ ((2 * (k : ℝ) + 1) * Real.pi / 2) / ω) := by
      intro t ht
      rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at ht
      obtain ⟨k, hk⟩ := ht
      refine ⟨k, ?_⟩
      field_simp [hω]; linarith
    exact ae_iff.2 (by simpa using measure_mono_null hzero ((Set.countable_range _).measure_zero _))

private lemma aestronglyMeasurable_delayKernel_iff_autoCorr (q : ℝ → ℝ) (ω : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (delayKernel q ω t : ℂ)) (volume.restrict (Set.Ioi 0)) ↔
      AEStronglyMeasurable (fun t : ℝ ↦ (autoCorr q t : ℂ)) (volume.restrict (Set.Ioi 0)) := by
  constructor
  · intro hdk
    have hinv : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.cos (ω * t) : ℝ) : ℂ)⁻¹)
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).measurable.inv.aestronglyMeasurable
    refine (hinv.mul hdk).congr ?_
    filter_upwards [ae_restrict_of_ae (ae_cos_mul_ne_zero ω)] with t ht
    simp only [Pi.mul_apply, delayKernel_def, Complex.ofReal_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul]
  · intro hac
    have hcos : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.cos (ω * t) : ℝ) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ ((Real.cos (ω * t) : ℝ) : ℂ)).aestronglyMeasurable
    refine (hcos.mul hac).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.mul_apply, delayKernel_def, Complex.ofReal_mul]

private lemma integral_cexp_neg_mul_undef {f : ℝ → ℂ}
    (hm : ¬ AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) (w : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * f t = 0 := by
  refine integral_undef fun hi ↦ hm ?_
  have hrec := ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (w * (t : ℂ))
    ).aestronglyMeasurable).mul hi.aestronglyMeasurable
  exact hrec.congr (Eventually.of_forall fun t ↦ by
    simp only [Pi.mul_apply, ← mul_assoc, ← Complex.exp_add, neg_mul]; simp)

private lemma ofReal_cos_eq_half_exp (ω t : ℝ) :
    ((Real.cos (ω * t) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
  have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : -Complex.I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg]
    norm_num; ring
  · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    norm_num

/-- Frequency-splitting identity `\eqref{K thing}`: when `autoCorr q` is exponentially bounded at
rate `ρ` and `-ρ < z.re`,
`laplaceKernel q ω z = (1/2) * L[autoCorr q](z + i ω) + (1/2) * L[autoCorr q](z - i ω)`. -/
theorem laplaceKernel_eq_half_add {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω : ℝ) {z : ℂ} (hz : -ρ < z.re) :
    laplaceKernel q ω z =
      (1 / 2 : ℂ) * LaplaceTransform.complexLaplace (fun t ↦ (autoCorr q t : ℂ))
          (z + Complex.I * (ω : ℂ)) +
        (1 / 2 : ℂ) * LaplaceTransform.complexLaplace (fun t ↦ (autoCorr q t : ℂ))
          (z - Complex.I * (ω : ℂ)) := by
  rw [laplaceKernel_def, LaplaceTransform.complexLaplace_def,
    LaplaceTransform.complexLaplace_def, LaplaceTransform.complexLaplace_def]
  by_cases hm : AEStronglyMeasurable (fun t : ℝ ↦ (autoCorr q t : ℂ))
      (volume.restrict (Set.Ioi 0))
  · have hbound : ∀ t ≥ 0, ‖(autoCorr q t : ℂ)‖ ≤
        MeasureTheory.expSupNorm ρ (autoCorr q) * Real.exp (-ρ * t) := fun t ht ↦ by
      rw [Complex.norm_real, show (-ρ * t) = -(ρ * t) by ring]
      exact MeasureTheory.norm_le_expSupNorm_mul_exp_neg hqq ht
    have hi_plus : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(z + Complex.I * (ω : ℂ)) * (t : ℂ)) * (autoCorr q t : ℂ))
        (Set.Ioi 0) :=
      LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound hm hbound (by simpa using hz)
    have hi_minus : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(z - Complex.I * (ω : ℂ)) * (t : ℂ)) * (autoCorr q t : ℂ))
        (Set.Ioi 0) :=
      LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound hm hbound (by simpa using hz)
    have hsplit : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (delayKernel q ω t : ℂ)) =
        fun t : ℝ ↦ (1 / 2 : ℂ) *
            (Complex.exp (-(z + Complex.I * (ω : ℂ)) * (t : ℂ)) * (autoCorr q t : ℂ)) +
          (1 / 2 : ℂ) *
            (Complex.exp (-(z - Complex.I * (ω : ℂ)) * (t : ℂ)) * (autoCorr q t : ℂ)) := by
      ext1 t
      rw [delayKernel_def, Complex.ofReal_mul, ofReal_cos_eq_half_exp]
      have hexp1 : Complex.exp (-z * (t : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
          Complex.exp (-(z - Complex.I * (ω : ℂ)) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hexp2 : Complex.exp (-z * (t : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) =
          Complex.exp (-(z + Complex.I * (ω : ℂ)) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (1 / 2 : ℂ) * (autoCorr q t : ℂ) * hexp2 +
        (1 / 2 : ℂ) * (autoCorr q t : ℂ) * hexp1
    rw [hsplit, integral_add (hi_plus.const_mul _) (hi_minus.const_mul _),
      integral_const_mul, integral_const_mul]
  · have hm_dk : ¬ AEStronglyMeasurable (fun t : ℝ ↦ (delayKernel q ω t : ℂ))
        (volume.restrict (Set.Ioi 0)) := by
      rwa [aestronglyMeasurable_delayKernel_iff_autoCorr]
    rw [integral_cexp_neg_mul_undef hm_dk, integral_cexp_neg_mul_undef hm,
      integral_cexp_neg_mul_undef hm, mul_zero, add_zero]

private lemma half_add_shift_bound {G : ℂ → ℂ} {ρb ρ' A B R : ℝ}
    (hρ' : ρ' < ρb) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG : ∀ w : ℂ, -ρb < w.re → w ≠ 0 → ‖G w‖ ≤ ‖w‖⁻¹ * (A + B / (w.re + ρb)))
    {ω : ℝ} (hω : 2 * R + 1 ≤ ω) {z : ℂ} (hz_re : -ρ' ≤ z.re) (hz_norm : ‖z‖ ≤ R) :
    ‖(1 / 2 : ℂ) * G (z + Complex.I * (ω : ℂ)) +
      (1 / 2 : ℂ) * G (z - Complex.I * (ω : ℂ))‖ ≤ (2 * (A + B / (ρb - ρ')) + 1) / ω := by
  have hdiff : 0 < ρb - ρ' := sub_pos.mpr hρ'
  have hR : 0 ≤ R := (norm_nonneg z).trans hz_norm
  have hω_pos : 0 < ω := by linarith
  have hnorm_Iω : ‖Complex.I * (ω : ℂ)‖ = ω := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
  have hshift_ge : ∀ s : ℝ, |s| = 1 → ω / 2 ≤ ‖z + (s : ℂ) * (Complex.I * (ω : ℂ))‖ := by
    intro s hs
    have htri := norm_add_le (z + (s : ℂ) * (Complex.I * (ω : ℂ))) (-z)
    have heq : (z + (s : ℂ) * (Complex.I * (ω : ℂ))) + -z = (s : ℂ) * (Complex.I * (ω : ℂ)) := by
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, one_mul, hnorm_Iω, norm_neg] at htri
    linarith
  have hbound_shift : ∀ w : ℂ, ω / 2 ≤ ‖w‖ → -ρ' ≤ w.re →
      ‖G w‖ ≤ 2 / ω * (A + B / (ρb - ρ')) := by
    intro w hw hre
    have hinv : ‖w‖⁻¹ ≤ 2 / ω := by rw [← one_div, div_le_div_iff₀ (by linarith) hω_pos]; linarith
    refine (hG w (by linarith) (norm_pos_iff.mp (by linarith))).trans (mul_le_mul hinv
      (add_le_add le_rfl (div_le_div_of_nonneg_left hB hdiff (by linarith)))
      (add_nonneg hA (div_nonneg hB (by linarith))) (div_nonneg zero_le_two hω_pos.le))
  have hb_p := hbound_shift (z + Complex.I * (ω : ℂ))
    (by simpa using hshift_ge 1 (by simp)) (by simpa using hz_re)
  have hb_m := hbound_shift (z - Complex.I * (ω : ℂ))
    (by simpa [sub_eq_add_neg] using hshift_ge (-1) (by simp)) (by simpa using hz_re)
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  calc ‖(1 / 2 : ℂ) * G (z + Complex.I * (ω : ℂ)) + (1 / 2 : ℂ) * G (z - Complex.I * (ω : ℂ))‖
      ≤ ‖(1 / 2 : ℂ) * G (z + Complex.I * (ω : ℂ))‖ +
          ‖(1 / 2 : ℂ) * G (z - Complex.I * (ω : ℂ))‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖G (z + Complex.I * (ω : ℂ))‖ +
          (1 / 2 : ℝ) * ‖G (z - Complex.I * (ω : ℂ))‖ := by rw [norm_mul, norm_mul, hhalf]
    _ ≤ (1 / 2 : ℝ) * (2 / ω * (A + B / (ρb - ρ'))) +
          (1 / 2 : ℝ) * (2 / ω * (A + B / (ρb - ρ'))) :=
        add_le_add (mul_le_mul_of_nonneg_left hb_p (by norm_num))
          (mul_le_mul_of_nonneg_left hb_m (by norm_num))
    _ = 2 * (A + B / (ρb - ρ')) / ω := by ring
    _ ≤ (2 * (A + B / (ρb - ρ')) + 1) / ω := div_le_div_of_nonneg_right (by linarith) hω_pos.le

private lemma exists_norm_laplaceKernel_le_div_omega_on {ρ ρ' R : ℝ}
    (hρ' : ρ' < ρ) (hR : 0 ≤ R) {q : ℝ → ℝ} (hq_l2 : MemLp q 2 volume)
    (hqq : MeasureTheory.MemExpW1InftyPos ρ (autoCorr q)) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω → ∀ z : ℂ, -ρ' ≤ z.re → ‖z‖ ≤ R →
      ‖laplaceKernel q ω z‖ ≤ C / ω := by
  have hbd_ac := hqq.expBoundedOnIci_of_continuousOn (continuous_autoCorr hq_l2).continuousOn
  obtain ⟨C₁, hC₁, hlap⟩ :=
    exists_norm_complexLaplace_le_of_memExpW1InftyPos hqq (continuous_autoCorr hq_l2).continuousOn
  have hdiff : 0 < ρ - ρ' := sub_pos.mpr hρ'
  refine ⟨2 * R + 1, by positivity, 2 * (|autoCorr q 0| + C₁ / (ρ - ρ')) + 1, by positivity,
    fun ω hω z hz_re hz_norm ↦ ?_⟩
  rw [laplaceKernel_eq_half_add hbd_ac ω (by linarith : -ρ < z.re)]
  exact half_add_shift_bound hρ' (abs_nonneg _) hC₁ hlap hω hz_re hz_norm

private lemma deriv_laplaceKernel_eq_half_add {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω : ℝ) {z : ℂ} (hz : -ρ < z.re) :
    deriv (laplaceKernel q ω) z =
      (1 / 2 : ℂ) *
          deriv (fun w : ℂ ↦ LaplaceTransform.complexLaplace (fun t ↦ (autoCorr q t : ℂ)) w)
            (z + Complex.I * (ω : ℂ)) +
        (1 / 2 : ℂ) *
          deriv (fun w : ℂ ↦ LaplaceTransform.complexLaplace (fun t ↦ (autoCorr q t : ℂ)) w)
            (z - Complex.I * (ω : ℂ)) := by
  let F : ℂ → ℂ := fun w ↦ LaplaceTransform.complexLaplace (fun t ↦ (autoCorr q t : ℂ)) w
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | -ρ < w.re} := by
    have heq : F = fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (t : ℂ)) * (autoCorr q t : ℂ) :=
      funext (LaplaceTransform.complexLaplace_def _)
    rw [heq]
    exact MeasureTheory.differentiableOn_integral_cexp_neg_mul_of_expBoundedOnIci hqq
  have hopen : IsOpen {w : ℂ | -ρ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : laplaceKernel q ω =ᶠ[𝓝 z]
      fun w : ℂ ↦ (1 / 2 : ℂ) * F (w + Complex.I * (ω : ℂ)) +
        (1 / 2 : ℂ) * F (w - Complex.I * (ω : ℂ)) :=
    eventually_of_mem (hopen.mem_nhds hz) fun _ hw ↦ laplaceKernel_eq_half_add hqq ω hw
  have hd_p : HasDerivAt (fun w : ℂ ↦ F (w + Complex.I * (ω : ℂ)))
      (deriv F (z + Complex.I * (ω : ℂ))) z := by
    have hFa : HasDerivAt F (deriv F (z + Complex.I * (ω : ℂ))) (z + Complex.I * (ω : ℂ)) :=
      (hF_diff.differentiableAt (hopen.mem_nhds (by simpa using hz))).hasDerivAt
    exact (hFa.comp z ((hasDerivAt_id z).add_const (Complex.I * (ω : ℂ)))).congr_deriv (mul_one _)
  have hd_m : HasDerivAt (fun w : ℂ ↦ F (w - Complex.I * (ω : ℂ)))
      (deriv F (z - Complex.I * (ω : ℂ))) z := by
    have hFa : HasDerivAt F (deriv F (z - Complex.I * (ω : ℂ))) (z - Complex.I * (ω : ℂ)) :=
      (hF_diff.differentiableAt (hopen.mem_nhds (by simpa using hz))).hasDerivAt
    exact (hFa.comp z ((hasDerivAt_id z).sub_const (Complex.I * (ω : ℂ)))).congr_deriv (mul_one _)
  exact (((hd_p.const_mul (1 / 2 : ℂ)).add (hd_m.const_mul (1 / 2 : ℂ))).congr_of_eventuallyEq
    hev).deriv

private lemma exists_norm_deriv_laplaceKernel_le_div_omega_on {ρ ρ' R : ℝ}
    (hρ' : ρ' < ρ) (hR : 0 ≤ R) {q : ℝ → ℝ} (hq_l2 : MemLp q 2 volume)
    (hqq : MeasureTheory.MemExpW1InftyPos ρ (autoCorr q)) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω → ∀ z : ℂ, -ρ' ≤ z.re → ‖z‖ ≤ R →
      ‖deriv (laplaceKernel q ω) z‖ ≤ C / ω := by
  have hbd_ac := hqq.expBoundedOnIci_of_continuousOn (continuous_autoCorr hq_l2).continuousOn
  set ρ_mid : ℝ := (ρ' + ρ) / 2
  have hρ_mid_lt : ρ_mid < ρ := by dsimp only [ρ_mid]; linarith
  have hdiff_mid : 0 < ρ_mid - ρ' := by dsimp only [ρ_mid]; linarith
  obtain ⟨C₂, hC₂, hderiv_bd⟩ :=
    exists_norm_deriv_complexLaplace_le_of_memExpW1InftyPos hqq hρ_mid_lt
  refine ⟨2 * R + 1, by positivity, 2 * (0 + C₂ / (ρ_mid - ρ')) + 1, by positivity,
    fun ω hω z hz_re hz_norm ↦ ?_⟩
  rw [deriv_laplaceKernel_eq_half_add hbd_ac ω (by linarith : -ρ < z.re)]
  exact half_add_shift_bound (by dsimp only [ρ_mid]; linarith : ρ' < ρ_mid) le_rfl hC₂
    (fun w hw hw0 ↦ by simpa only [zero_add] using hderiv_bd w hw hw0) hω hz_re hz_norm

/-- High-frequency `C / ω` bound `\eqref{K est}` for `laplaceKernel q ω` on the compact
truncation `U_ρ = {z : ℂ | -(ρ / 2) ≤ z.re ∧ ‖z‖ ≤ 2 * expSupNorm ρ (autoCorr q) / ρ}`. -/
theorem exists_norm_laplaceKernel_le_div_omega {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq_l2 : MemLp q 2 volume) (hqq : MeasureTheory.MemExpW1InftyPos ρ (autoCorr q)) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω → ∀ z : ℂ, -(ρ / 2) ≤ z.re →
      ‖z‖ ≤ 2 * MeasureTheory.expSupNorm ρ (autoCorr q) / ρ → ‖laplaceKernel q ω z‖ ≤ C / ω :=
  exists_norm_laplaceKernel_le_div_omega_on (by linarith : ρ / 2 < ρ)
    (div_nonneg (mul_nonneg two_pos.le (MeasureTheory.expSupNorm_nonneg ρ (autoCorr q))) hρ.le)
    hq_l2 hqq

/-- High-frequency `C / ω` bound `\eqref{K' est}` for `deriv (laplaceKernel q ω)` on
`U_ρ = {z : ℂ | -(ρ / 2) ≤ z.re ∧ ‖z‖ ≤ 2 * expSupNorm ρ (autoCorr q) / ρ}`. -/
theorem exists_norm_deriv_laplaceKernel_le_div_omega {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq_l2 : MemLp q 2 volume) (hqq : MeasureTheory.MemExpW1InftyPos ρ (autoCorr q)) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω → ∀ z : ℂ, -(ρ / 2) ≤ z.re →
      ‖z‖ ≤ 2 * MeasureTheory.expSupNorm ρ (autoCorr q) / ρ →
      ‖deriv (laplaceKernel q ω) z‖ ≤ C / ω :=
  exists_norm_deriv_laplaceKernel_le_div_omega_on (by linarith : ρ / 2 < ρ)
    (div_nonneg (mul_nonneg two_pos.le (MeasureTheory.expSupNorm_nonneg ρ (autoCorr q))) hρ.le)
    hq_l2 hqq

/-! ### 3. Resolvent Pole Location and Asymptotic Expansion (Lemma 3.1 ) -/

private lemma hasDerivAt_real_add_laplaceKernel {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω : ℝ) {s : ℝ} (hs : -ρ < s) :
    HasDerivAt (fun u : ℝ ↦ u + (laplaceKernel q ω (u : ℂ)).re)
      (1 + (deriv (laplaceKernel q ω) (s : ℂ)).re) s := by
  have hopen : IsOpen {z : ℂ | -ρ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd_C : HasDerivAt (laplaceKernel q ω) (deriv (laplaceKernel q ω) (s : ℂ)) (s : ℂ) :=
    ((differentiableOn_laplaceKernel hqq ω).differentiableAt
      (hopen.mem_nhds (by simpa using hs))).hasDerivAt
  have hd_K : HasDerivAt (fun u : ℝ ↦ (laplaceKernel q ω (u : ℂ)).re)
      (deriv (laplaceKernel q ω) (s : ℂ)).re s := by
    have hcomp := Complex.reCLM.hasFDerivAt.comp s
      ((hd_C.hasFDerivAt.restrictScalars ℝ).comp s Complex.ofRealCLM.hasFDerivAt)
    simpa [Function.comp_def] using hcomp.hasDerivAt
  exact (hasDerivAt_id s).add hd_K

private lemma finsum_analyticOrderNatAt_id_ball {r : ℝ} (hr : 0 < r) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt id z) = 1 := by
  have han : AnalyticOnNhd ℂ (id : ℂ → ℂ) (Metric.closedBall (0 : ℂ) r) :=
    fun _ _ ↦ analyticAt_id
  have ha : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨S, hS_mem, hS_sum⟩ := han.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha
    (by simp [hr.ne'])
  have hS_eq : S = {0} := by
    ext z
    rw [hS_mem, Finset.mem_singleton]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hz ▸ Metric.mem_ball_self hr, hz⟩⟩
  rw [hS_sum, hS_eq, Finset.sum_singleton, analyticOrderNatAt, analyticOrderAt_id, ENat.toNat_one]

private lemma unique_simple_zero_of_finsum_eq_one {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) r))
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, F z ≠ 0)
    (hcount : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt F z) = 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) r) (hFz₀ : F z₀ = 0) (hd₀ : deriv F z₀ ≠ 0) :
    analyticOrderNatAt F z₀ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, F z = 0 → z = z₀ := by
  have hord_z₀ : analyticOrderNatAt F z₀ = 1 := by
    have h1 := (hFan z₀ (Metric.ball_subset_closedBall hz₀)
      ).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hFz₀ hd₀
    rw [analyticOrderNatAt, h1, ENat.toNat_one]
  refine ⟨hord_z₀, fun z hz hFz ↦ ?_⟩
  by_contra hne
  obtain ⟨a, ha, hFa⟩ := TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero
    hr.le hsphere
  obtain ⟨S, hS_mem, hS_sum⟩ := hFan.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha hFa
  have htop_z : analyticOrderAt F z ≠ ⊤ :=
    hFan.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 r).isPreconnected ha
      (Metric.ball_subset_closedBall hz) (by simp [(hFan a ha).analyticOrderAt_eq_zero.2 hFa])
  have hord_z_pos : 1 ≤ analyticOrderNatAt F z := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have htop0 : (analyticOrderAt F z).toNat = 0 := h0
    rw [ENat.toNat_eq_zero] at htop0
    rcases htop0 with h0' | htop'
    · exact ((hFan z (Metric.ball_subset_closedBall hz)).analyticOrderAt_ne_zero.2 hFz) h0'
    · exact htop_z htop'
  have hsum2 : analyticOrderNatAt F z₀ + analyticOrderNatAt F z ≤
      ∑ w ∈ S, analyticOrderNatAt F w := by
    rw [← Finset.add_sum_erase S _ ((hS_mem z₀).2 ⟨hz₀, hFz₀⟩)]
    exact add_le_add_right (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hne, (hS_mem z).2 ⟨hz, hFz⟩⟩)) _
  linarith [hS_sum, hcount, hord_z₀, hord_z_pos, hsum2]

/-- **Lemma 3.1**: Under `0 < ρ`, `q ∈ L¹(ℝ) ∩ L²(ℝ)`, and
`MeasureTheory.MemExpW1InftyPos ρ (autoCorr q)`, for all sufficiently large `ω`, the resolvent
denominator `z + laplaceKernel q ω z` has a unique zero in `{z : ℂ | -(ρ / 2) ≤ z.re}`, which is
a simple real zero `z = -θ` (`0 ≤ θ < ρ / 2`) satisfying `1/2 ≤ 1 + Re K'_ω(-θ)` and
`|θ - 2π² ‖paperFourierReal q ω‖²| ≤ (C / ω) * (2π² ‖paperFourierReal q ω‖²)`. -/
theorem existsUnique_pole_laplaceResolv {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq_int : Integrable q volume) (hq_l2 : MemLp q 2 volume)
    (hqq : MeasureTheory.MemExpW1InftyPos ρ (autoCorr q)) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        (∀ z : ℂ, -(ρ / 2) ≤ z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ)) ∧
        analyticOrderNatAt (fun z : ℂ ↦ z + laplaceKernel q ω z) (-(θ : ℝ) : ℂ) = 1 ∧
        1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) := by
  have hbd_ac : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q) :=
    hqq.expBoundedOnIci_of_continuousOn (continuous_autoCorr hq_l2).continuousOn
  set R₀ : ℝ := 2 * MeasureTheory.expSupNorm ρ (autoCorr q) / ρ
  set R_big : ℝ := max R₀ (ρ / 4)
  obtain ⟨ω₁, hω₁, C₀, hC₀, hK_est⟩ := exists_norm_laplaceKernel_le_div_omega_on
    (by linarith : ρ / 2 < ρ) (le_trans (by positivity) (le_max_right R₀ (ρ / 4))) hq_l2 hqq
  obtain ⟨ω₂, hω₂, C₂, hC₂, hK'_est⟩ := exists_norm_deriv_laplaceKernel_le_div_omega_on
    (by linarith : ρ / 2 < ρ) (le_trans (by positivity) (le_max_right R₀ (ρ / 4))) hq_l2 hqq
  set ω₀ : ℝ := max (max ω₁ ω₂) (max (8 * C₀ / ρ + 1) (2 * C₂ + 1))
  have hω₀_pos : 0 < ω₀ := lt_of_lt_of_le (by positivity) (le_max_of_le_right (le_max_left _ _))
  refine ⟨ω₀, hω₀_pos, 2 * C₂, by positivity, fun ω hω ↦ ?_⟩
  have hω₁_le : ω₁ ≤ ω := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hω
  have hω₂_le : ω₂ ≤ ω := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hω
  have hω_K : 8 * C₀ / ρ < ω :=
    lt_of_lt_of_le (by linarith) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hω)
  have hω_K' : 2 * C₂ ≤ ω :=
    le_trans (by linarith) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hω)
  have hω_pos : 0 < ω := lt_of_lt_of_le hω₀_pos hω
  have hC₀_lt : C₀ / ω < ρ / 8 := by
    rw [div_lt_iff₀ hω_pos]
    have h1 := mul_lt_mul_of_pos_right hω_K hρ
    rw [div_mul_cancel₀ _ hρ.ne'] at h1; linarith
  have hC₂_half : C₂ / ω ≤ 1 / 2 := by rw [div_le_iff₀ hω_pos]; linarith
  have hK_ball : ∀ z ∈ Metric.closedBall (0 : ℂ) (ρ / 4), ‖laplaceKernel q ω z‖ ≤ C₀ / ω := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz_re : -(ρ / 2) ≤ z.re := by
      linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm z).trans hz)]
    exact hK_est ω hω₁_le z hz_re (hz.trans (le_max_right R₀ (ρ / 4)))
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (ρ / 4), ‖laplaceKernel q ω z‖ < ‖(id : ℂ → ℂ) z‖ := by
    intro z hz
    have hnorm : ‖z‖ = ρ / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hk := hK_ball z (Metric.sphere_subset_closedBall hz)
    simp only [id_eq, hnorm]; linarith
  have hopen_half : IsOpen {z : ℂ | -ρ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub_half : Metric.closedBall (0 : ℂ) (ρ / 4) ⊆ {z : ℂ | -ρ < z.re} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Set.mem_ofPred_eq]
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm z).trans hz)]
  have hK_an : AnalyticOnNhd ℂ (laplaceKernel q ω) (Metric.closedBall (0 : ℂ) (ρ / 4)) :=
    ((Complex.analyticOnNhd_iff_differentiableOn hopen_half).2
      (differentiableOn_laplaceKernel hbd_ac ω)).mono hsub_half
  have hF_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z + laplaceKernel q ω z)
      (Metric.closedBall (0 : ℂ) (ρ / 4)) :=
    (show AnalyticOnNhd ℂ (fun z : ℂ ↦ z) (Metric.closedBall 0 (ρ / 4)) from
      fun _ _ ↦ analyticAt_id).add hK_an
  have hcount : (∑ᶠ z ∈ Metric.ball (0 : ℂ) (ρ / 4),
      analyticOrderNatAt (fun w : ℂ ↦ w + laplaceKernel q ω w) z) = 1 := by
    have hrouche := TauCeti.rouche_add
      (show AnalyticOnNhd ℂ (id : ℂ → ℂ) (Metric.closedBall 0 (ρ / 4)) from
        fun _ _ ↦ analyticAt_id) hK_an hsphere
    simpa only [id_eq] using hrouche.symm.trans (finsum_analyticOrderNatAt_id_ball (by positivity))
  -- Real-axis zero via IVT on `[-(ρ / 8), 0]`
  let h : ℝ → ℝ := fun s ↦ s + (laplaceKernel q ω (s : ℂ)).re
  have hh_cont : ContinuousOn h (Set.Icc (-(ρ / 8)) 0) := by
    refine continuousOn_id.add (Complex.continuous_re.comp_continuousOn ?_)
    have hsub_icc : Complex.ofReal '' Set.Icc (-(ρ / 8)) 0 ⊆ {z : ℂ | -ρ < z.re} := by
      rintro _ ⟨s, hs, rfl⟩; rw [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith [hs.1]
    exact ((differentiableOn_laplaceKernel hbd_ac ω).continuousOn.mono hsub_icc).comp
      Complex.continuous_ofReal.continuousOn (Set.mapsTo_image _ _)
  have hh_left : h (-(ρ / 8)) < 0 := by
    dsimp only [h]
    have hk := hK_ball ((-(ρ / 8) : ℝ) : ℂ) (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith : -(ρ / 8) < 0)]
      linarith)
    linarith [Complex.re_le_norm (laplaceKernel q ω ((-(ρ / 8) : ℝ) : ℂ))]
  have hh_right : 0 ≤ h 0 := by
    dsimp only [h]
    rw [Complex.ofReal_zero, laplaceKernel_zero hq_int ω, zero_add, Complex.ofReal_re]
    positivity
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc (by linarith : -(ρ / 8) ≤ 0) hh_cont
    ⟨hh_left.le, hh_right⟩
  set θ : ℝ := -s₀
  have hθ_nonneg : 0 ≤ θ := neg_nonneg.mpr hs₀_mem.2
  have hθ_le : θ ≤ ρ / 8 := by dsimp only [θ]; linarith [hs₀_mem.1]
  have hθ_ball : (-(θ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hθ_nonneg]
    linarith
  have hθ_zero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 := by
    rw [show (-(θ : ℝ) : ℂ) = (s₀ : ℂ) by simp [θ]]
    exact Complex.ext (by simpa [h] using hs₀_eq) (by simp [laplaceKernel_ofReal_im_eq_zero])
  have hK'_θ : ‖deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)‖ ≤ C₂ / ω := by
    refine hK'_est ω hω₂_le (-(θ : ℝ) : ℂ) ?_ ?_
    · rw [Complex.neg_re, Complex.ofReal_re]; linarith
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ_nonneg]
      exact le_trans (by linarith) (le_max_right R₀ (ρ / 4))
  have hd_re : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re := by
    have hre := Complex.re_le_norm (-(deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)))
    rw [Complex.neg_re, norm_neg] at hre; linarith
  have hd_F_ne : deriv (fun z : ℂ ↦ z + laplaceKernel q ω z) (-(θ : ℝ) : ℂ) ≠ 0 := by
    have hd_sum : HasDerivAt (fun z : ℂ ↦ z + laplaceKernel q ω z)
        (1 + deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)) (-(θ : ℝ) : ℂ) :=
      (hasDerivAt_id _).add ((differentiableOn_laplaceKernel hbd_ac ω).differentiableAt
        (hopen_half.mem_nhds (by simpa using by linarith))).hasDerivAt
    rw [hd_sum.deriv]; intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0; linarith
  have hsphere_F : ∀ z ∈ Metric.sphere (0 : ℂ) (ρ / 4),
      z + laplaceKernel q ω z ≠ 0 := fun z hz h0 ↦ by
    have hlt := hsphere z hz
    have hnorm : ‖z‖ = ‖laplaceKernel q ω z‖ := by
      have heq := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      simpa [norm_neg] using heq
    simp only [id_eq] at hlt; linarith
  obtain ⟨hord, huniq_ball⟩ := unique_simple_zero_of_finsum_eq_one (by positivity : 0 < ρ / 4)
    hF_an hsphere_F hcount hθ_ball hθ_zero hd_F_ne
  have huniq : ∀ z : ℂ, -(ρ / 2) ≤ z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ) := by
    intro z hz_re hz0
    refine huniq_ball z ?_ hz0
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge
    push Not at hge
    have hnorm : ‖z‖ = ‖laplaceKernel q ω z‖ := by
      simpa [norm_neg] using congrArg norm (eq_neg_of_add_eq_zero_left hz0)
    by_cases hz_U : ‖z‖ ≤ R₀
    · have hk := hK_est ω hω₁_le z hz_re (hz_U.trans (le_max_left R₀ (ρ / 4))); linarith
    · push Not at hz_U
      have hzn := norm_laplaceKernel_le_of_expBoundedOnIci hbd_ac ω (by linarith : -ρ < z.re)
      have hle_R₀ : MeasureTheory.expSupNorm ρ (autoCorr q) / (z.re + ρ) ≤ R₀ := by
        calc MeasureTheory.expSupNorm ρ (autoCorr q) / (z.re + ρ)
            ≤ MeasureTheory.expSupNorm ρ (autoCorr q) / (ρ / 2) :=
              div_le_div_of_nonneg_left (MeasureTheory.expSupNorm_nonneg ρ (autoCorr q))
                (by positivity) (by linarith)
          _ = R₀ := by dsimp only [R₀]; ring
      linarith
  have herr : |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
      ((2 * C₂) / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) := by
    rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
    · have hs0 : s₀ = 0 := by dsimp only [θ] at hθ0; linarith
      have h0 : h 0 = 0 := hs0 ▸ hs₀_eq
      dsimp only [h] at h0
      rw [Complex.ofReal_zero, laplaceKernel_zero hq_int ω, zero_add, Complex.ofReal_re] at h0
      rw [← hθ0, h0, sub_zero, abs_zero, mul_zero]
    · have hmvt_diff : ∀ s ∈ Set.Icc (-θ) 0, HasDerivAt h
          (1 + (deriv (laplaceKernel q ω) (s : ℂ)).re) s := fun s hs ↦
        hasDerivAt_real_add_laplaceKernel hbd_ac ω (by linarith [hs.1])
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope h
        (fun s ↦ 1 + (deriv (laplaceKernel q ω) (s : ℂ)).re) (neg_lt_zero.mpr hθ_pos)
        (fun s hs ↦ (hmvt_diff s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hmvt_diff s (Set.Ioo_subset_Icc_self hs))
      have hh0 : h 0 = 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 := by
        dsimp only [h]; rw [Complex.ofReal_zero, laplaceKernel_zero hq_int ω, zero_add,
          Complex.ofReal_re]
      have hhθ : h (-θ) = 0 := by simpa [θ] using hs₀_eq
      rw [hh0, hhθ, sub_zero, sub_neg_eq_add, zero_add, eq_div_iff hθ_pos.ne'] at hξ_eq
      have hξ_est : ‖deriv (laplaceKernel q ω) (ξ : ℂ)‖ ≤ C₂ / ω := by
        refine hK'_est ω hω₂_le (ξ : ℂ) (by rw [Complex.ofReal_re]; linarith [hξ_mem.1]) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hξ_mem.2]
        exact le_trans (by linarith [hξ_mem.1]) (le_max_right R₀ (ρ / 4))
      set δ : ℝ := (deriv (laplaceKernel q ω) (ξ : ℂ)).re
      have hδ_abs : |δ| ≤ C₂ / ω := (Complex.abs_re_le_norm _).trans hξ_est
      have hδ_half : 1 / 2 ≤ 1 + δ := by linarith [(abs_le.mp hδ_abs).1]
      have hrate : 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 = (1 + δ) * θ := hξ_eq.symm
      have hdiff_eq : θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 = -(θ * δ) := by
        rw [hrate]; ring
      have hθ_bd : θ ≤ 2 * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) := by
        rw [hrate]; nlinarith
      rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos hθ_pos]
      calc θ * |δ| ≤ (2 * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2)) * (C₂ / ω) :=
            mul_le_mul hθ_bd hδ_abs (abs_nonneg _) (by positivity)
        _ = ((2 * C₂) / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) := by ring
  exact ⟨θ, hθ_nonneg, by linarith, hθ_zero, huniq, hord, hd_re, herr⟩

/-- Uniform-in-`ω` bound on `laplaceKernel q ω z` on `{z : ℂ | -(ρ / 2) ≤ z.re}` deduced directly
from `hq : MeasureTheory.MemExpW1Infty ρ q` via `ExpBoundedOnIci (3 * ρ / 4) (autoCorr q)`. -/
theorem exists_uniform_laplaceKernel_bound_of_memExpW1Infty {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ M_K ≥ 0, ∀ ω : ℝ, ∀ z : ℂ, -(ρ / 2) ≤ z.re → ‖laplaceKernel q ω z‖ ≤ M_K := by
  have hqq_pos : MeasureTheory.MemExpW1InftyPos (3 * ρ / 4) (autoCorr q) := by
    rw [show autoCorr q = fun t : ℝ ↦ ∫ x : ℝ, q (x + t) * q x from funext (autoCorr_def q)]
    exact MeasureTheory.memExpW1InftyPos_autoCorr_of_memExpW1Infty hρ hq (by linarith)
  have hbd : MeasureTheory.ExpBoundedOnIci (3 * ρ / 4) (autoCorr q) :=
    hqq_pos.expBoundedOnIci_of_continuousOn (continuous_autoCorr (hq.memLp_two hρ)).continuousOn
  refine ⟨MeasureTheory.expSupNorm (3 * ρ / 4) (autoCorr q) / (ρ / 4),
    div_nonneg (MeasureTheory.expSupNorm_nonneg _ _) (by positivity), fun ω z hz ↦ ?_⟩
  have h1 := norm_laplaceKernel_le_of_expBoundedOnIci hbd ω (by linarith : -(3 * ρ / 4) < z.re)
  exact h1.trans (div_le_div_of_nonneg_left (MeasureTheory.expSupNorm_nonneg _ _) (by positivity)
    (by linarith))

/-- Deduction of Lemma 3.1 directly from
`hq : MeasureTheory.MemExpW1Infty ρ q` alone on `{z : ℂ | -(ρ / 2) ≤ z.re}`. -/
theorem existsUnique_pole_laplaceResolv_of_memExpW1Infty {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        (∀ z : ℂ, -(ρ / 2) ≤ z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ)) ∧
        analyticOrderNatAt (fun z : ℂ ↦ z + laplaceKernel q ω z) (-(θ : ℝ) : ℂ) = 1 ∧
        1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) := by
  have hq_int : Integrable q volume := hq.integrable hρ
  have hq_l2 : MemLp q 2 volume := hq.memLp_two hρ
  have hqq : MeasureTheory.MemExpW1InftyPos (3 * ρ / 4) (autoCorr q) := by
    rw [show autoCorr q = fun t : ℝ ↦ ∫ x : ℝ, q (x + t) * q x from funext (autoCorr_def q)]
    exact MeasureTheory.memExpW1InftyPos_autoCorr_of_memExpW1Infty hρ hq (by linarith)
  obtain ⟨ω₁, hω₁, C, hC, hmain⟩ :=
    existsUnique_pole_laplaceResolv (by positivity : 0 < 3 * ρ / 4) hq_int hq_l2 hqq
  obtain ⟨M_K, hM_K, hMK_bd⟩ := exists_uniform_laplaceKernel_bound_of_memExpW1Infty hρ hq
  obtain ⟨ω₂, hω₂, C_K, hC_K, hK_est⟩ :=
    exists_norm_laplaceKernel_le_div_omega_on (by linarith : ρ / 2 < 3 * ρ / 4) hM_K hq_l2 hqq
  set ω₀ : ℝ := max (max ω₁ ω₂) (8 * C_K / (3 * ρ) + 1)
  have hω₀_pos : 0 < ω₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨ω₀, hω₀_pos, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ_nonneg, hθ_lt, hθ_zero, huniq_34, hord, hd_re, herr⟩ :=
    hmain ω (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hω)
  have hω₂_le : ω₂ ≤ ω := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hω
  have hω_K : 8 * C_K / (3 * ρ) < ω := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hω)
  have hω_pos : 0 < ω := lt_of_lt_of_le hω₀_pos hω
  refine ⟨θ, hθ_nonneg, by linarith, hθ_zero, fun z hz_re hz0 ↦ huniq_34 z ?_ hz0,
    hord, hd_re, herr⟩
  have heq_norm : ‖z‖ = ‖laplaceKernel q ω z‖ := by
    simpa [norm_neg] using congrArg norm (eq_neg_of_add_eq_zero_left hz0)
  have hz_norm_CK : ‖z‖ ≤ C_K / ω :=
    heq_norm ▸ hK_est ω hω₂_le z hz_re (heq_norm ▸ hMK_bd ω z hz_re)
  have hCK_lt : C_K / ω < 3 * ρ / 8 := by
    rw [div_lt_iff₀ hω_pos]
    have h1 := mul_lt_mul_of_pos_right hω_K (by positivity : 0 < 3 * ρ)
    rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith
  have habs_re : |z.re| < 3 * ρ / 8 :=
    (Complex.abs_re_le_norm z).trans_lt (hz_norm_CK.trans_lt hCK_lt)
  linarith [(abs_lt.mp habs_re).1]

/-! ### 4. Simple-Pole Subtraction via `Complex.differentiableOn_dslope` -/

/-- Simple-pole removal on an open domain `U ⊆ ℂ` via `Complex.differentiableOn_dslope`:
if `f, M` are holomorphic on `U`, `c ∈ U` is the unique zero of `f` in `U`, and `deriv f c ≠ 0`,
then subtracting the simple pole `M(c) / (f'(c) (z - c))` from `M(z) / f(z)` yields a function
holomorphic on all of `U`. -/
theorem differentiableOn_sub_simple_pole_of_dslope {U : Set ℂ} (hU : IsOpen U)
    {f M : ℂ → ℂ} {c : ℂ} (hc : c ∈ U) (hf : DifferentiableOn ℂ f U)
    (hM : DifferentiableOn ℂ M U) (hfc : f c = 0) (hf'c : deriv f c ≠ 0)
    (hf_ne : ∀ z ∈ U, z ≠ c → f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ z ∈ U, z ≠ c → g z = M z * (f z)⁻¹ - M c * (deriv f c)⁻¹ * (z - c)⁻¹ := by
  let q : ℂ → ℂ := dslope f c
  have hq_diff : DifferentiableOn ℂ q U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hc)).2 hf
  have hq_ne : ∀ z ∈ U, q z ≠ 0 := fun z hz ↦ by
    rcases eq_or_ne z c with rfl | hne
    · simpa [q, dslope_same] using hf'c
    · rw [show q z = (z - c)⁻¹ * f z by
        dsimp only [q]
        rw [dslope_of_ne f hne, slope_def_field, hfc, sub_zero, div_eq_inv_mul]]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne)) (hf_ne z hz hne)
  let H : ℂ → ℂ := fun z ↦ M z * (q z)⁻¹
  have hH_diff : DifferentiableOn ℂ H U := hM.mul (hq_diff.inv hq_ne)
  refine ⟨dslope H c, (Complex.differentiableOn_dslope (hU.mem_nhds hc)).2 hH_diff,
    fun z hz hne ↦ ?_⟩
  have hHc : H c = M c * (deriv f c)⁻¹ := by simp [H, q, dslope_same]
  have hHz : H z = (z - c) * (M z * (f z)⁻¹) := by
    have hqz : q z = (z - c)⁻¹ * f z := by
      dsimp only [q]
      rw [dslope_of_ne f hne, slope_def_field, hfc, sub_zero, div_eq_inv_mul]
    dsimp only [H]
    rw [hqz, mul_inv, inv_inv]
    ring
  rw [dslope_of_ne H hne, slope_def_field, hHz, hHc, div_eq_inv_mul]
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hzc]

end Papers.arxiv_2202_06339
