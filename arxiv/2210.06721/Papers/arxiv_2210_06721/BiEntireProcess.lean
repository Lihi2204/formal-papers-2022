module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721v1,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06721.ChernKacRice
public import Papers.arxiv_2210_06721.LandauPolyanalytic
public import Papers.arxiv_2210_06721.WeylHeisenbergField

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Gaussian Bi-Entire Functions and Expected Zero Density `5 / 4`

This module formalizes the Gaussian bi-entire random function `F(z) = F⁰(z) + ∇'_z F¹(z)` from
Section 5.5 of Luis Daniel Abreu, *Local maxima of white noise spectrograms and Gaussian Entire
Functions* (`arXiv:2210.06721v1`), under standard Lean axioms only:

1. **Construction and polyanalyticity**: `biEntireGef`, `isPolyanalytic_two_biEntireGef`, and its
   STFT sum representation `biEntireGef_stft_sum`.
2. **Correlation kernel**: `biEntireGef_correlation_kernel` and
   `biEntireGef_correlation_kernel_eq_genLaguerre`, matching `L_1^{(1)}(‖z - w‖²) exp(z w̄)`.
3. **Kac–Rice expected zero density**: `ae_regular_zeros_biEntireGef` and
   `expected_zeros_biEntireGef` establishing the expected zero density `(5 / 4) * nuMeasure S`.

## Source correspondence

* Section 5.5 (`21136FIN.tex:1492-1537`): `biEntireGef`, `isPolyanalytic_two_biEntireGef`,
  `biEntireGef_stft_sum`, `biEntireGef_correlation_kernel`,
  `biEntireGef_correlation_kernel_eq_genLaguerre`, `ae_regular_zeros_biEntireGef`,
  `expected_zeros_biEntireGef`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal NNReal BigOperators
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2210_06721

/-! ### 1. Definition, Polyanalyticity, STFT Representation, and Covariance Kernel -/

/-- Gaussian bi-entire function `F(z) = F⁰(z) + ∇'_z F¹(z)` formed from two independent Gaussian
entire functions `gef p.1` and `gef p.2`. -/
def biEntireGef (p : (ℕ → ℂ) × (ℕ → ℂ)) (z : ℂ) : ℂ :=
  gef p.1 z + chernRaise (gef p.2) z

/-- Unapplied definitional unfolding of `biEntireGef`. -/
theorem biEntireGef_def (p : (ℕ → ℂ) × (ℕ → ℂ)) :
    biEntireGef p = fun z ↦ gef p.1 z + chernRaise (gef p.2) z := by rfl

/-- Pointwise evaluation of `biEntireGef`. -/
@[simp, grind =]
theorem biEntireGef_apply (p : (ℕ → ℂ) × (ℕ → ℂ)) (z : ℂ) :
    biEntireGef p z = gef p.1 z + chernRaise (gef p.2) z := by rfl

/-- For tempered coefficient sequences `p.1, p.2`, `biEntireGef p` is polyanalytic of order `2`
(bi-entire). -/
theorem isPolyanalytic_two_biEntireGef {p : (ℕ → ℂ) × (ℕ → ℂ)}
    (h1 : IsTemperedSeq p.1) (h2 : IsTemperedSeq p.2) :
    IsPolyanalytic 2 (biEntireGef p) := by
  have hc1 : ContDiff ℝ 2 (gef p.1) := (contDiff_gef h1).of_le (by simp)
  have hc2 : ContDiff ℝ 2 (chernRaise (gef p.2)) :=
    (contDiff_chernRaise_gef h2).of_le (by simp)
  have hp2 : IsPolyanalytic 2 (chernRaise (gef p.2)) := by
    simpa only [Function.iterate_one] using
      isPolyanalytic_iterate_chernRaise_of_differentiable (differentiable_gef h2) 1
  rw [isPolyanalytic_iff]
  refine ⟨biEntireGef_def p ▸ hc1.add hc2, fun z ↦ ?_⟩
  have hcl : chernLower (biEntireGef p) = chernLower (chernRaise (gef p.2)) := funext fun w ↦ by
    rw [chernLower_apply, biEntireGef_def, Complex.planarWirtingerDerivBar_add
      (hc1.differentiable (by norm_num) w) (hc2.differentiable (by norm_num) w),
      Complex.planarWirtingerDerivBar_of_differentiableAt (differentiable_gef h1 w),
      zero_add, chernLower_apply]
  rw [Function.iterate_succ_apply, Function.iterate_one, hcl]
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
    ((isPolyanalytic_iff 2 _).mp hp2).2 z

/-- STFT sum representation of the Gaussian bi-entire function `biEntireGef p` for tempered
`p.1, p.2`. -/
theorem biEntireGef_stft_sum {p : (ℕ → ℂ) × (ℕ → ℂ)}
    (h1 : IsTemperedSeq p.1) (h2 : IsTemperedSeq p.2) (z : ℂ) :
    whiteNoiseStft (hermiteFunLp 0) p.1
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) +
      whiteNoiseStft (hermiteFunLp 1) p.2
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
        ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * biEntireGef p z := by
  rw [whiteNoiseStft_hermiteFunZero_eq h1 z, whiteNoiseStft_hermiteFunOne_eq h2 z,
    biEntireGef_apply]; ring

private lemma coeFn_whiteNoiseSeriesLp_fockCoef0 (z : ℂ) :
    (⇑(whiteNoiseSeriesLp (fockCoef0 z)) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ gef a z := by
  have hsum : ∀ᵐ a ∂whiteNoiseMeasure, Summable (fun k : ℕ ↦ a k * fockCoef0 z k) :=
    ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦
      summable_whiteNoisePairing_of_isTemperedSeq ha (rapidDecay_fockCoef0 z)
  filter_upwards [coeFn_whiteNoiseSeriesLp_of_ae_summable
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z)) hsum] with a ha
  rw [ha, gef_apply]; exact tsum_congr fun k ↦ by simp [fockCoef0_apply]; ring

private lemma coeFn_whiteNoiseSeriesLp_fockCoef1 (z : ℂ) :
    (⇑(whiteNoiseSeriesLp (fockCoef1 z)) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ chernRaise (gef a) z := by
  have hsum : ∀ᵐ a ∂whiteNoiseMeasure, Summable (fun k : ℕ ↦ a k * fockCoef1 z k) :=
    ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦
      summable_whiteNoisePairing_of_isTemperedSeq ha (rapidDecay_fockCoef1 z)
  filter_upwards [coeFn_whiteNoiseSeriesLp_of_ae_summable
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef1 z)) hsum,
    ae_isTemperedSeq_whiteNoiseMeasure] with a ha htemp
  rw [ha, chernRaise_gef_eq_chernCritFun htemp z, chernCritFun_apply]
  exact tsum_congr fun k ↦ by simp [fockCoef1_apply]

/-- Correlation kernel of the Gaussian bi-entire function `biEntireGef` equals the bi-analytic
Fock reproducing kernel `polyanalyticKernel 2 z w`. -/
theorem biEntireGef_correlation_kernel (z w : ℂ) :
    ∫ p : (ℕ → ℂ) × (ℕ → ℂ), biEntireGef p z * conj (biEntireGef p w)
        ∂(whiteNoiseMeasure.prod whiteNoiseMeasure) =
      polyanalyticKernel 2 z w := by
  have hf0z := coeFn_whiteNoiseSeriesLp_fockCoef0 z
  have hf0w := coeFn_whiteNoiseSeriesLp_fockCoef0 w
  have hf1z := coeFn_whiteNoiseSeriesLp_fockCoef1 z
  have hf1w := coeFn_whiteNoiseSeriesLp_fockCoef1 w
  have hmem0z : MemLp (fun a ↦ gef a z) 2 whiteNoiseMeasure :=
    (Lp.memLp (whiteNoiseSeriesLp (fockCoef0 z))).ae_eq hf0z
  have hmem0w : MemLp (fun a ↦ gef a w) 2 whiteNoiseMeasure :=
    (Lp.memLp (whiteNoiseSeriesLp (fockCoef0 w))).ae_eq hf0w
  have hmem1z : MemLp (fun a ↦ chernRaise (gef a) z) 2 whiteNoiseMeasure :=
    (Lp.memLp (whiteNoiseSeriesLp (fockCoef1 z))).ae_eq hf1z
  have hmem1w : MemLp (fun a ↦ chernRaise (gef a) w) 2 whiteNoiseMeasure :=
    (Lp.memLp (whiteNoiseSeriesLp (fockCoef1 w))).ae_eq hf1w
  have hmem0wc : MemLp (fun a ↦ conj (gef a w)) 2 whiteNoiseMeasure :=
    hmem0w.mono (Complex.continuous_conj.comp_aestronglyMeasurable hmem0w.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Complex.norm_conj, le_rfl])
  have hmem1wc : MemLp (fun a ↦ conj (chernRaise (gef a) w)) 2 whiteNoiseMeasure :=
    hmem1w.mono (Complex.continuous_conj.comp_aestronglyMeasurable hmem1w.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Complex.norm_conj, le_rfl])
  have hmean0 : ∫ a, gef a z ∂whiteNoiseMeasure = 0 := by
    rw [← integral_congr_ae hf0z]
    exact integral_whiteNoiseSeriesLp (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have hmean1 : ∫ a, chernRaise (gef a) z ∂whiteNoiseMeasure = 0 := by
    rw [← integral_congr_ae hf1z]
    exact integral_whiteNoiseSeriesLp (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef1 z))
  have hcov0 : ∫ a, gef a z * conj (gef a w) ∂whiteNoiseMeasure = landauKernel 0 z w := by
    have hinner := inner_whiteNoiseSeriesLp
      (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
      (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 w))
    rw [L2.inner_def] at hinner
    have hae : (fun a ↦ ⟪(whiteNoiseSeriesLp (fockCoef0 w) : (ℕ → ℂ) → ℂ) a,
        (whiteNoiseSeriesLp (fockCoef0 z) : (ℕ → ℂ) → ℂ) a⟫_ℂ) =ᵐ[whiteNoiseMeasure]
        fun a ↦ gef a z * conj (gef a w) := by
      filter_upwards [hf0z, hf0w] with a hz hw; rw [hz, hw, RCLike.inner_apply]
    rw [← integral_congr_ae hae, hinner, tsum_fockCoef0_mul_conj, landauKernel_zero]
  have hcov1 : ∫ a, chernRaise (gef a) z * conj (chernRaise (gef a) w) ∂whiteNoiseMeasure =
      landauKernel 1 z w := by
    have hinner := inner_whiteNoiseSeriesLp
      (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef1 z))
      (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef1 w))
    rw [L2.inner_def] at hinner
    have hae : (fun a ↦ ⟪(whiteNoiseSeriesLp (fockCoef1 w) : (ℕ → ℂ) → ℂ) a,
        (whiteNoiseSeriesLp (fockCoef1 z) : (ℕ → ℂ) → ℂ) a⟫_ℂ) =ᵐ[whiteNoiseMeasure]
        fun a ↦ chernRaise (gef a) z * conj (chernRaise (gef a) w) := by
      filter_upwards [hf1z, hf1w] with a hz hw; rw [hz, hw, RCLike.inner_apply]
    rw [← integral_congr_ae hae, hinner, tsum_fockCoef1_mul_conj, landauKernel_one]
    push_cast; rfl
  have hI00 : Integrable (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ gef p.1 z * conj (gef p.1 w))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) :=
    (hmem0z.integrable_mul hmem0wc).comp_fst whiteNoiseMeasure
  have hI01 : Integrable (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ gef p.1 z * conj (chernRaise (gef p.2) w))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) :=
    (hmem0z.integrable one_le_two).mul_prod (hmem1wc.integrable one_le_two)
  have hI10 : Integrable (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ chernRaise (gef p.2) z * conj (gef p.1 w))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) :=
    ((hmem0wc.integrable one_le_two).mul_prod (hmem1z.integrable one_le_two)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hI11 : Integrable
      (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ chernRaise (gef p.2) z * conj (chernRaise (gef p.2) w))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) :=
    (hmem1z.integrable_mul hmem1wc).comp_snd whiteNoiseMeasure
  have hexpand : (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ biEntireGef p z * conj (biEntireGef p w)) =
      fun p ↦ ((gef p.1 z * conj (gef p.1 w) + gef p.1 z * conj (chernRaise (gef p.2) w)) +
        chernRaise (gef p.2) z * conj (gef p.1 w)) +
        chernRaise (gef p.2) z * conj (chernRaise (gef p.2) w) :=
    funext fun p ↦ by simp only [biEntireGef_apply, map_add]; ring
  rw [hexpand, integral_add ((hI00.fun_add hI01).fun_add hI10) hI11,
    integral_add (hI00.fun_add hI01) hI10, integral_add hI00 hI01,
    integral_prod _ hI00, integral_prod _ hI11,
    integral_prod_mul (f := fun a ↦ gef a z) (g := fun b ↦ conj (chernRaise (gef b) w)),
    show (∫ p : (ℕ → ℂ) × (ℕ → ℂ), chernRaise (gef p.2) z * conj (gef p.1 w)
        ∂(whiteNoiseMeasure.prod whiteNoiseMeasure)) =
      ∫ p : (ℕ → ℂ) × (ℕ → ℂ), conj (gef p.1 w) * chernRaise (gef p.2) z
        ∂(whiteNoiseMeasure.prod whiteNoiseMeasure) from
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _),
    integral_prod_mul (f := fun a ↦ conj (gef a w)) (g := fun b ↦ chernRaise (gef b) z),
    hmean0, hmean1, polyanalyticKernel_two]
  simp only [integral_const, probReal_univ, one_smul, zero_mul, mul_zero, add_zero, hcov0, hcov1]

/-- Generalized Laguerre form of `biEntireGef_correlation_kernel`:
`∫ p, biEntireGef p z * conj (biEntireGef p w) = L_1^{(1)}(‖z - w‖²) exp(z w̄)`. -/
theorem biEntireGef_correlation_kernel_eq_genLaguerre (z w : ℂ) :
    ∫ p : (ℕ → ℂ) × (ℕ → ℂ), biEntireGef p z * conj (biEntireGef p w)
        ∂(whiteNoiseMeasure.prod whiteNoiseMeasure) =
      (((Polynomial.genLaguerre ℝ 1 1).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (z * conj w) := by
  rw [biEntireGef_correlation_kernel, polyanalyticKernel_two_eq_genLaguerre]

/-! ### 2. Kac–Rice Engine and Expected Zero Density `5 / 4` -/

private def biEntireSplitH (q : (ℕ → ℂ) × (ℕ → ℂ)) (z : ℂ) : ℂ :=
  @ite _ (IsTemperedSeq q.1 ∧ IsTemperedSeq q.2) (Classical.propDecidable _)
    (gefSplitH0 q.1 z - chernCritFun q.2 z) 0

private def biEntireY (z : ℂ) (x : ℂ) (q : (ℕ → ℂ) × (ℕ → ℂ)) : Fin 2 → ℂ :=
  @ite _ (IsTemperedSeq q.1 ∧ IsTemperedSeq q.2) (Classical.propDecidable _)
    ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
        (-conj z * x + chernCritFun (insertCoord 0 0 q.1) z +
          whiteNoisePairing q.2 (fockCoef2 z)),
      ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef q.2 z)]
    0

private lemma measurableSet_temperedProd :
    MeasurableSet {q : (ℕ → ℂ) × (ℕ → ℂ) | IsTemperedSeq q.1 ∧ IsTemperedSeq q.2} :=
  measurableSet_isTemperedSeq.prod measurableSet_isTemperedSeq

private lemma ae_temperedProd :
    ∀ᵐ p ∂(whiteNoiseMeasure.prod whiteNoiseMeasure), IsTemperedSeq p.1 ∧ IsTemperedSeq p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isTemperedSeq_whiteNoiseMeasure,
    Measure.quasiMeasurePreserving_snd.ae ae_isTemperedSeq_whiteNoiseMeasure] with p h1 h2
  exact ⟨h1, h2⟩

private lemma chernRaise_chernRaise_gef_eq_pairing {b : ℕ → ℂ} (hb : IsTemperedSeq b) (z : ℂ) :
    chernRaise (chernRaise (gef b)) z = whiteNoisePairing b (fockCoef2 z) := by
  rw [chernRaise_chernRaise_of_differentiable (differentiable_gef hb) z,
    deriv_deriv_gef hb z, deriv_gef hb z, gef_apply, whiteNoisePairing_apply]
  have h2 := summable_gef_deriv2_term hb z
  have h1 := (summable_gef_deriv_term hb z).mul_left (2 * conj z)
  have h0 := (summable_gef_term hb z).mul_left (conj z ^ 2)
  rw [← tsum_mul_left, ← tsum_mul_left, ← h2.tsum_sub h1, ← (h2.sub h1).tsum_add h0]
  exact tsum_congr fun k ↦ by simp [fockCoef2_apply]; ring

private lemma measurable_biEntireSplitH (z : ℂ) :
    Measurable (fun q : (ℕ → ℂ) × (ℕ → ℂ) ↦ biEntireSplitH q z) := by
  classical
  exact Measurable.ite measurableSet_temperedProd
    (((measurable_gefSplitH0 z).comp measurable_fst).sub
      ((measurable_chernCritFun z).comp measurable_snd)) measurable_const

private lemma contDiffOn_biEntireSplitH (q : (ℕ → ℂ) × (ℕ → ℂ)) :
    ContDiffOn ℝ 1 (biEntireSplitH q) univ := by
  classical
  by_cases hq : IsTemperedSeq q.1 ∧ IsTemperedSeq q.2
  · have heq : biEntireSplitH q = fun z ↦ gefSplitH0 q.1 z - chernRaise (gef q.2) z := funext
      fun z ↦ by simp only [biEntireSplitH, hq, and_self, ite_true,
        chernRaise_gef_eq_chernCritFun hq.2 z]
    rw [heq]
    exact (((contDiff_gefSplitH0 hq.1).sub (contDiff_chernRaise_gef hq.2)).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn
  · have heq : biEntireSplitH q = fun _ ↦ (0 : ℂ) := funext fun z ↦ by
      simp only [biEntireSplitH, hq, ite_false]
    rw [heq]; exact contDiffOn_const

private lemma continuous_biEntireY (z : ℂ) (q : (ℕ → ℂ) × (ℕ → ℂ)) :
    Continuous (fun x : ℂ ↦ biEntireY z x q) := by
  classical
  by_cases hq : IsTemperedSeq q.1 ∧ IsTemperedSeq q.2
  · refine continuous_pi fun i ↦ ?_
    simp only [biEntireY, hq, and_self, ite_true]
    fin_cases i
    · simp only [Fin.mk_zero, Matrix.cons_val_zero]; fun_prop
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact continuous_const
  · simp only [biEntireY, hq, ite_false]; exact continuous_const

private lemma measurable_biEntireY (z x : ℂ) :
    Measurable (fun q : (ℕ → ℂ) × (ℕ → ℂ) ↦ biEntireY z x q) := by
  classical
  refine Measurable.ite measurableSet_temperedProd (Measurable.of_eval fun i ↦ ?_) measurable_const
  fin_cases i
  · simp only [Fin.mk_zero, Matrix.cons_val_zero]
    exact measurable_const.mul ((measurable_const.add
        (((measurable_chernCritFun z).comp (measurable_insertCoord 0 0)).comp measurable_fst)).add
      ((measurable_whiteNoisePairing (fockCoef2 z)).comp measurable_snd))
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact measurable_const.mul (((measurable_gef z).comp measurable_snd).neg)

private lemma hasLaw_fst_eval0_prod :
    HasLaw (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ p.1 0) stdComplexGaussianMeasure
      (whiteNoiseMeasure.prod whiteNoiseMeasure) :=
  (hasLaw_eval_whiteNoiseMeasure 0).comp
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩

private lemma indepFun_fst_eval0_dropCoord_prod :
    IndepFun (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ p.1 0)
      (fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ (dropCoord 0 p.1, p.2))
      (whiteNoiseMeasure.prod whiteNoiseMeasure) := by
  let X : (ℕ → ℂ) × (ℕ → ℂ) → ℂ := fun p ↦ p.1 0
  let T : (ℕ → ℂ) × (ℕ → ℂ) → (ℕ → ℂ) × (ℕ → ℂ) := fun p ↦ (dropCoord 0 p.1, p.2)
  have hX_m : Measurable X := (measurable_pi_apply 0).comp measurable_fst
  have hT_m : Measurable T := ((measurable_dropCoord 0).comp measurable_fst).prodMk measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hX_m.aemeasurable hT_m.aemeasurable]
  have hT_map : (whiteNoiseMeasure.prod whiteNoiseMeasure).map T =
      whiteNoiseMeasure.prod whiteNoiseMeasure := by
    have h := (Measure.map_prod_map whiteNoiseMeasure whiteNoiseMeasure (measurable_dropCoord 0)
      measurable_id).symm
    rw [map_dropCoord_whiteNoiseMeasure, Measure.map_id] at h
    exact h
  rw [hasLaw_fst_eval0_prod.map_eq, hT_map]
  let f1 : (ℕ → ℂ) → ℂ × (ℕ → ℂ) := fun a ↦ (a 0, dropCoord 0 a)
  have hf1_m : Measurable f1 := (measurable_pi_apply 0).prodMk (measurable_dropCoord 0)
  have hstep1 := Measure.map_prod_map whiteNoiseMeasure whiteNoiseMeasure hf1_m measurable_id
  rw [map_eval_dropCoord_whiteNoiseMeasure 0, Measure.map_id] at hstep1
  let assoc := MeasurableEquiv.prodAssoc (α := ℂ) (β := ℕ → ℂ) (γ := ℕ → ℂ)
  have hstep2 := congrArg (Measure.map assoc) hstep1.symm
  rw [Measure.map_map assoc.measurable (hf1_m.prodMap measurable_id), Measure.prodAssoc_prod]
    at hstep2
  exact hstep2

private lemma biEntireGef_eq_shift {p : (ℕ → ℂ) × (ℕ → ℂ)}
    (hp : IsTemperedSeq p.1 ∧ IsTemperedSeq p.2) (z : ℂ) :
    biEntireGef p z = p.1 0 - biEntireSplitH (dropCoord 0 p.1, p.2) z := by
  classical
  have hd : IsTemperedSeq (dropCoord 0 p.1) := isTemperedSeq_dropCoord hp.1
  simp only [biEntireSplitH, hd, hp.2, and_self, ite_true,
    ← chernRaise_gef_eq_chernCritFun hp.2 z, biEntireGef_apply, gef_split_zero hp.1 z]; ring

private lemma chernRaise_gef_insertCoord_zero {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) (x z : ℂ) :
    chernRaise (gef (insertCoord 0 x υ)) z =
      -conj z * x + chernCritFun (insertCoord 0 0 υ) z := by
  have hins : IsTemperedSeq (insertCoord 0 x υ) := isTemperedSeq_insertCoord hυ
  have hins0 : IsTemperedSeq (insertCoord 0 0 υ) := isTemperedSeq_insertCoord hυ
  have hfun : gef (insertCoord 0 x υ) = fun w ↦ x + gef (insertCoord 0 0 υ) w := funext fun w ↦ by
    have hsplit := gef_split_zero hins w
    simp only [insertCoord_apply, lt_self_iff_false, ite_false, ite_true,
      dropCoord_insertCoord, gefSplitH0_apply] at hsplit
    linear_combination hsplit
  rw [chernRaise_of_differentiableAt (differentiable_gef hins z), hfun,
    deriv_const_add, ← chernRaise_gef_eq_chernCritFun hins0 z,
    chernRaise_of_differentiableAt (differentiable_gef hins0 z)]; ring

/-- Almost surely under `whiteNoiseMeasure.prod whiteNoiseMeasure`, every zero of `biEntireGef p`
is regular (`(fderiv ℝ (biEntireGef p) z).det ≠ 0`). -/
theorem ae_regular_zeros_biEntireGef :
    ∀ᵐ p ∂(whiteNoiseMeasure.prod whiteNoiseMeasure),
      ∀ z : ℂ, biEntireGef p z = 0 → (fderiv ℝ (biEntireGef p) z).det ≠ 0 := by
  have hreg := ae_regular_zeros_of_shift
    (P := whiteNoiseMeasure.prod whiteNoiseMeasure)
    (X := fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ p.1 0)
    (T := fun p : (ℕ → ℂ) × (ℕ → ℂ) ↦ (dropCoord 0 p.1, p.2))
    (U := univ) (ψ := fun _ ↦ (1 : ℂ)) (H := biEntireSplitH)
    hasLaw_fst_eval0_prod.aemeasurable
    (((measurable_dropCoord 0).comp measurable_fst).prodMk measurable_snd).aemeasurable
    indepFun_fst_eval0_dropCoord_prod
    (hasLaw_fst_eval0_prod.map_eq ▸ stdComplexGaussianMeasure_ac_volume)
    isOpen_univ contDiffOn_const (fun _ _ ↦ one_ne_zero)
    measurable_biEntireSplitH contDiffOn_biEntireSplitH
  filter_upwards [hreg, ae_temperedProd] with p ⟨hdet, _, _⟩ hp z hz
  have hfun : shiftField (fun _ ↦ (1 : ℂ)) (fun q : (ℕ → ℂ) × (ℕ → ℂ) ↦ q.1 0)
      biEntireSplitH (fun q ↦ (dropCoord 0 q.1, q.2)) p = biEntireGef p :=
    funext fun w ↦ by rw [shiftField_apply, one_mul, ← biEntireGef_eq_shift hp w]
  rw [← hfun] at hz ⊢; exact (hdet z (mem_univ z) hz).2

private def biEntireLambda : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (2 : ℂ)) ![(3 : ℂ), 1])

private def unitSumFin2EquivFin3 : Unit ⊕ Fin 2 ≃ Fin 3 where
  toFun
    | Sum.inl () => 0
    | Sum.inr 0 => 1
    | Sum.inr 1 => 2
  invFun
    | 0 => Sum.inl ()
    | 1 => Sum.inr 0
    | 2 => Sum.inr 1
  left_inv x := by
    rcases x with ⟨⟩ | i
    · rfl
    · fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma posDef_biEntireLambda : biEntireLambda.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  rcases i with ⟨⟩ | j
  · simp
  · fin_cases j <;> norm_num [Complex.pos_iff]

private lemma biEntireLambda_eq_submatrix :
    biEntireLambda =
      (Matrix.diagonal ![(2 : ℂ), 3, 1]).submatrix unitSumFin2EquivFin3 unitSumFin2EquivFin3 := by
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
  · simp [biEntireLambda, unitSumFin2EquivFin3]
  · fin_cases j <;> simp [biEntireLambda, unitSumFin2EquivFin3]
  · fin_cases i <;> simp [biEntireLambda, unitSumFin2EquivFin3]
  · fin_cases i <;> fin_cases j <;> simp [biEntireLambda, unitSumFin2EquivFin3]

private lemma properComplexGaussianPDF_biEntireLambda_zero (y : Fin 2 → ℂ) :
    properComplexGaussianPDF 0 biEntireLambda (Sum.elim (fun _ : Unit ↦ 0) y) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        ((3 * Real.pi)⁻¹ * Real.exp (-‖y 0‖ ^ 2 / 3)) *
        (Real.pi⁻¹ * Real.exp (-‖y 1‖ ^ 2))) := by
  have hdet : biEntireLambda.det = 6 := by
    rw [biEntireLambda, Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_unique,
      Fin.prod_univ_two]; norm_num
  have hinv : biEntireLambda⁻¹ =
      Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (2 : ℂ)⁻¹) ![(3 : ℂ)⁻¹, 1]) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [biEntireLambda, Matrix.diagonal_mul_diagonal]
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp
    · fin_cases j <;> simp
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> norm_num
  rw [properComplexGaussianPDF_eq_ofReal]; dsimp only
  rw [properComplexGaussianPDFReal_of_posDef 0 _ posDef_biEntireLambda, hdet, hinv]
  congr 1
  simp only [sub_zero, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin,
    show 1 + 2 = 3 by norm_num, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    map_zero, zero_mul, zero_add, one_mul, Complex.re_ofNat]
  have hq0 : (conj (y 0) * ((3 : ℂ)⁻¹ * y 0)).re = ‖y 0‖ ^ 2 / 3 := by
    rw [show conj (y 0) * ((3 : ℂ)⁻¹ * y 0) = ((‖y 0‖ ^ 2 / 3 : ℝ) : ℂ) by
      rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', Complex.ofReal_ofNat]
      ring, Complex.ofReal_re]
  have hq1 : (conj (y 1) * y 1).re = ‖y 1‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.add_re, hq0, hq1, neg_add, Real.exp_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma lintegral_abs_three_mul_sub_expMeasure :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |3 * p.1 - p.2|
        ∂((expMeasure 1).prod (expMeasure 1)) = ENNReal.ofReal (5 / 2) := by
  have hpos3 : (0 : ℝ) < 1 / 3 := by norm_num
  have hpos43 : (0 : ℝ) < 4 / 3 := by norm_num
  have := isProbabilityMeasure_expMeasure one_pos
  have := isProbabilityMeasure_expMeasure hpos3
  have := isProbabilityMeasure_expMeasure hpos43
  have hmap3 : (expMeasure 1).map (fun x : ℝ ↦ 3 * x) = expMeasure (1 / 3 : ℝ) :=
    expMeasure_map_const_mul (r := (1 : ℝ)) (c := 3) (by norm_num)
  have hprod_map : ((expMeasure 1).prod (expMeasure 1)).map
      (Prod.map (fun x : ℝ ↦ 3 * x) id) = (expMeasure (1 / 3 : ℝ)).prod (expMeasure 1) := by
    rw [← Measure.map_prod_map _ _ (measurable_const_mul 3) measurable_id, hmap3, Measure.map_id]
  have hl1 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |3 * p.1 - p.2| ∂((expMeasure 1).prod (expMeasure 1)) =
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal |q.1 - q.2| ∂((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) := by
    rw [← hprod_map, lintegral_map (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal |q.1 - q.2|) (by fun_prop)
      ((measurable_const_mul 3).prodMap measurable_id)]; rfl
  rw [hl1]
  have hint13 : Integrable (fun x : ℝ ↦ x) (expMeasure (1 / 3 : ℝ)) := by
    simpa only [pow_one] using integrable_pow_expMeasure hpos3 1
  have hint1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa only [pow_one] using integrable_pow_expMeasure one_pos 1
  have hint_fst : Integrable (fun q : ℝ × ℝ ↦ q.1)
      ((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) := hint13.comp_fst (expMeasure 1)
  have hint_snd : Integrable (fun q : ℝ × ℝ ↦ q.2)
      ((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) := hint1.comp_snd (expMeasure (1 / 3))
  have hmin_map : ((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)).map (fun q : ℝ × ℝ ↦ min q.1 q.2) =
      expMeasure (4 / 3 : ℝ) := by
    have h := map_min_expMeasure hpos3 one_pos
    rwa [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at h
  have hint_min : Integrable (fun q : ℝ × ℝ ↦ min q.1 q.2)
      ((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) := by
    have h1 : Integrable (fun x : ℝ ↦ x)
        (((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)).map (fun q : ℝ × ℝ ↦ min q.1 q.2)) := by
      rw [hmin_map]; simpa only [pow_one] using integrable_pow_expMeasure hpos43 1
    exact (integrable_map_measure continuous_id.aestronglyMeasurable
      (continuous_fst.min continuous_snd).measurable.aemeasurable).mp h1
  have habs_eq : ∀ q : ℝ × ℝ, |q.1 - q.2| = q.1 + q.2 - 2 * min q.1 q.2 := fun q ↦ by
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hint_abs : Integrable (fun q : ℝ × ℝ ↦ |q.1 - q.2|)
      ((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) := by
    simp_rw [habs_eq]; exact (hint_fst.fun_add hint_snd).sub (hint_min.const_mul 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
  congr 1; simp_rw [habs_eq]
  rw [integral_sub (hint_fst.fun_add hint_snd) (hint_min.const_mul 2),
    integral_add hint_fst hint_snd, integral_const_mul]
  have hE1 : ∫ q : ℝ × ℝ, q.1 ∂((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) = 3 := by
    rw [integral_prod _ hint_fst]
    simp only [integral_const, probReal_univ, one_smul, integral_id_expMeasure hpos3]; norm_num
  have hE2 : ∫ q : ℝ × ℝ, q.2 ∂((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) = 1 := by
    rw [integral_prod _ hint_snd]
    simp only [integral_const, probReal_univ, one_smul, integral_id_expMeasure one_pos]; norm_num
  have hEmin :
      ∫ q : ℝ × ℝ, min q.1 q.2 ∂((expMeasure (1 / 3 : ℝ)).prod (expMeasure 1)) = 3 / 4 := by
    have h := integral_map (f := fun x : ℝ ↦ x)
      (continuous_fst.min continuous_snd).measurable.aemeasurable
      continuous_id.aestronglyMeasurable (μ := (expMeasure (1 / 3 : ℝ)).prod (expMeasure 1))
    rw [hmin_map, integral_id_expMeasure hpos43] at h
    simpa [inv_div] using h.symm
  rw [hE1, hE2, hEmin]; norm_num

private lemma lintegral_complex_comp_sqrt3 {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v : ℂ, f v ∂volume = ENNReal.ofReal 3 * ∫⁻ w : ℂ, f ((Real.sqrt 3 : ℝ) • w) ∂volume := by
  let L : ℂ →ₗ[ℝ] ℂ := (Real.sqrt 3 : ℝ) • LinearMap.id
  have hdet : L.det = 3 := by
    simp only [L, LinearMap.det_smul, LinearMap.det_id, mul_one, Complex.finrank_real_complex,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hmap : (volume : Measure ℂ).map L = ENNReal.ofReal 3⁻¹ • (volume : Measure ℂ) := by
    ext s hs
    rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hs, smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_linearMap (μ := (volume : Measure ℂ)) (by rw [hdet]; norm_num),
      hdet, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
  have hl := lintegral_map hf L.continuous_of_finiteDimensional.measurable
    (μ := (volume : Measure ℂ))
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hl
  have h3 : ENNReal.ofReal 3 * ENNReal.ofReal 3⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_inv_cancel₀ (by norm_num),
      ENNReal.ofReal_one]
  calc ∫⁻ v : ℂ, f v ∂volume = (ENNReal.ofReal 3 * ENNReal.ofReal 3⁻¹) * ∫⁻ v : ℂ, f v ∂volume :=
        by rw [h3, one_mul]
    _ = ENNReal.ofReal 3 * ∫⁻ w : ℂ, f ((Real.sqrt 3 : ℝ) • w) ∂volume := by
        rw [mul_assoc, hl]; rfl

private lemma biEntire_kacRice_inner_integral :
    ∫⁻ y : Fin 2 → ℂ,
        properComplexGaussianPDF 0 biEntireLambda (Sum.elim (fun _ : Unit ↦ 0) y) *
          ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| ∂volume =
      ENNReal.ofReal (5 / (4 * Real.pi)) := by
  let e2 := MeasurableEquiv.finTwoArrow (α := ℂ)
  let G : ℂ × ℂ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((2 * Real.pi)⁻¹ *
      ((3 * Real.pi)⁻¹ * Real.exp (-‖q.1‖ ^ 2 / 3)) *
      (Real.pi⁻¹ * Real.exp (-‖q.2‖ ^ 2))) *
      ENNReal.ofReal |‖q.1‖ ^ 2 - ‖q.2‖ ^ 2|
  have hcongr : ∀ y : Fin 2 → ℂ,
      properComplexGaussianPDF 0 biEntireLambda (Sum.elim (fun _ : Unit ↦ 0) y) *
          ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| = G (e2 y) := fun y ↦ by
    rw [properComplexGaussianPDF_biEntireLambda_zero]; rfl
  simp_rw [hcongr]
  rw [(volume_preserving_finTwoArrow ℂ).lintegral_comp_emb e2.measurableEmbedding G]
  have hG_m : Measurable G := by dsimp [G]; fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod G hG_m.aemeasurable,
    lintegral_lintegral_swap hG_m.aemeasurable]
  have hdens_m : Measurable (fun x : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))) := by
    fun_prop
  have hscale : ∀ u : ℂ,
      ∫⁻ v : ℂ, G (v, u) ∂volume =
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) *
            ∫⁻ w : ℂ, ENNReal.ofReal |3 * ‖w‖ ^ 2 - ‖u‖ ^ 2| ∂stdComplexGaussianMeasure) :=
    fun u ↦ by
      rw [lintegral_complex_comp_sqrt3 (by dsimp [G]; fun_prop),
        stdComplexGaussianMeasure_eq_withDensity,
        lintegral_withDensity_eq_lintegral_mul _ hdens_m (by fun_prop),
        ← lintegral_const_mul _ (by dsimp [G]; fun_prop),
        ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun w ↦ ?_
      simp only [G, Pi.mul_apply]
      have hnw : ‖(Real.sqrt 3 : ℝ) • w‖ ^ 2 = 3 * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 3), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hnw, show -(3 * ‖w‖ ^ 2) / 3 = -‖w‖ ^ 2 by ring,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
  simp_rw [hscale]
  have hprod_m : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal |3 * ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2|) := by
    fun_prop
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hwd : (∫⁻ u : ℂ, ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) *
        ∫⁻ w : ℂ, ENNReal.ofReal |3 * ‖w‖ ^ 2 - ‖u‖ ^ 2| ∂stdComplexGaussianMeasure ∂volume) =
      ∫⁻ q : ℂ × ℂ, ENNReal.ofReal |3 * ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2|
        ∂(stdComplexGaussianMeasure.prod stdComplexGaussianMeasure) := by
    rw [lintegral_prod_symm _ hprod_m.aemeasurable, stdComplexGaussianMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hdens_m hprod_m.lintegral_prod_left']
    rfl
  rw [hwd]
  have hsq_m : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := by fun_prop
  have hnorm_map : (stdComplexGaussianMeasure.prod stdComplexGaussianMeasure).map
      (Prod.map (fun z : ℂ ↦ ‖z‖ ^ 2) (fun z : ℂ ↦ ‖z‖ ^ 2)) =
      (expMeasure 1).prod (expMeasure 1) := by
    rw [← Measure.map_prod_map _ _ hsq_m hsq_m, map_norm_sq_stdComplexGaussianMeasure]
  have hpush : ∫⁻ q : ℂ × ℂ, ENNReal.ofReal |3 * ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2|
        ∂(stdComplexGaussianMeasure.prod stdComplexGaussianMeasure) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |3 * p.1 - p.2| ∂((expMeasure 1).prod (expMeasure 1)) := by
    rw [← hnorm_map, lintegral_map (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal |3 * p.1 - p.2|)
      (by fun_prop) (hsq_m.prodMap hsq_m)]; rfl
  rw [hpush, lintegral_abs_three_mul_sub_expMeasure, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- Expected zero density of the Gaussian bi-entire function `biEntireGef`: for every measurable
set `S ⊆ ℂ`, the expected number of zeros of `biEntireGef p` in `S` equals `(5 / 4) * nuMeasure S`.
-/
theorem expected_zeros_biEntireGef {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ p : (ℕ → ℂ) × (ℕ → ℂ), (S ∩ {z : ℂ | biEntireGef p z = 0}).encard
        ∂(whiteNoiseMeasure.prod whiteNoiseMeasure) =
      (5 / 4 : ℝ≥0∞) * nuMeasure S := by
  classical
  let P : Measure ((ℕ → ℂ) × (ℕ → ℂ)) := whiteNoiseMeasure.prod whiteNoiseMeasure
  let X : (ℕ → ℂ) × (ℕ → ℂ) → ℂ := fun p ↦ p.1 0
  let T : (ℕ → ℂ) × (ℕ → ℂ) → (ℕ → ℂ) × (ℕ → ℂ) := fun p ↦ (dropCoord 0 p.1, p.2)
  let ψ : ℂ → ℂ := fun z ↦ ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)
  have hψ_ne : ∀ z ∈ S, ψ z ≠ 0 := fun z _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hT_meas : AEMeasurable T P :=
    (((measurable_dropCoord 0).comp measurable_fst).prodMk measurable_snd).aemeasurable
  have hjoint : ∀ z ∈ S,
      HasLaw (fun p ↦ Sum.elim (fun _ : Unit ↦ shiftField ψ X biEntireSplitH T p z)
          (biEntireY z (X p) (T p)))
        (properComplexGaussianMeasure 0 biEntireLambda) P := fun z _ ↦ by
    have hcomp := (hasLaw_weightedBiEntireJet z).comp_properComplexGaussianMeasure
      posDef_diagonal_231.posSemidef unitSumFin2EquivFin3
    rw [← biEntireLambda_eq_submatrix, show (0 : Fin 3 → ℂ) ∘ unitSumFin2EquivFin3 = 0 from rfl]
      at hcomp
    refine hcomp.congr (ae_temperedProd.mono fun p hp ↦ ?_)
    have hd : IsTemperedSeq (dropCoord 0 p.1) := isTemperedSeq_dropCoord hp.1
    ext k
    rcases k with ⟨⟩ | i
    · simp only [Function.comp_apply, unitSumFin2EquivFin3, Equiv.coe_fn_mk,
        weightedBiEntireJet_apply, Matrix.cons_val_zero, Sum.elim_inl, shiftField_apply, ψ, X, T,
        ← biEntireGef_eq_shift hp z, biEntireGef_apply]
    · fin_cases i
      · simp only [Function.comp_apply, unitSumFin2EquivFin3, Equiv.coe_fn_mk,
          weightedBiEntireJet_apply, Fin.mk_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          Sum.elim_inr, biEntireY, hd, hp.2, and_self, ite_true, X, T,
          ← chernRaise_chernRaise_gef_eq_pairing hp.2 z]
        have hcr := chernRaise_gef_insertCoord_zero hd (p.1 0) z
        rw [insertCoord_dropCoord] at hcr; rw [hcr]
      · simp only [Function.comp_apply, unitSumFin2EquivFin3, Equiv.coe_fn_mk,
          weightedBiEntireJet_apply, Fin.mk_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inr,
          biEntireY, hd, hp.2, and_self, ite_true, T]
  let detMap : (Fin 2 → ℂ) → ℝ := fun y ↦ ‖y 0‖ ^ 2 - ‖y 1‖ ^ 2
  have hdet : ∀ z ∈ S, ∀ q : (ℕ → ℂ) × (ℕ → ℂ),
      ‖ψ z‖ ^ 2 * |(fderiv ℝ (biEntireSplitH q) z).det| =
        |detMap (biEntireY z (biEntireSplitH q z) q)| := fun z _ q ↦ by
    by_cases hq : IsTemperedSeq q.1 ∧ IsTemperedSeq q.2
    · let x : ℂ := biEntireSplitH q z
      let a : ℕ → ℂ := insertCoord 0 x q.1
      have ha : IsTemperedSeq a := isTemperedSeq_insertCoord hq.1
      let F : ℂ → ℂ := fun w ↦ gef a w + chernRaise (gef q.2) w
      have hF_eq : F = fun w ↦ (1 : ℂ) * (x - biEntireSplitH q w) := funext fun w ↦ by
        have hsp := biEntireGef_eq_shift (p := (a, q.2)) ⟨ha, hq.2⟩ w
        dsimp only at hsp
        rw [biEntireGef_apply, show a 0 = x by simp [a, insertCoord_apply],
          dropCoord_insertCoord 0 x q.1] at hsp
        simp only [F, one_mul, hsp]
      have hFz : F z = 0 := by simp [hF_eq, x]
      have hHdiff : DifferentiableAt ℝ (biEntireSplitH q) z :=
        ((contDiffOn_biEntireSplitH q).differentiableOn one_ne_zero).differentiableAt
          (isOpen_univ.mem_nhds (mem_univ z))
      have hjac : Complex.complexJacobian F z = (fderiv ℝ (biEntireSplitH q) z).det := by
        rw [hF_eq]
        simpa using complexJacobian_mul_const_sub_of_eq (ψ := fun _ ↦ (1 : ℂ))
          (differentiableAt_const (1 : ℂ)) hHdiff rfl
      have hda : DifferentiableAt ℝ (gef a) z := (differentiable_gef ha z).restrictScalars ℝ
      have hdb : DifferentiableAt ℝ (chernRaise (gef q.2)) z :=
        (contDiff_chernRaise_gef hq.2).differentiable (by simp) z
      have hdz : Complex.planarWirtingerDeriv F z =
          -conj z * x + chernCritFun (insertCoord 0 0 q.1) z +
            whiteNoisePairing q.2 (fockCoef2 z) := by
        rw [show F = fun w ↦ gef a w + chernRaise (gef q.2) w from rfl,
          Complex.planarWirtingerDeriv_add hda hdb,
          show Complex.planarWirtingerDeriv (gef a) z = chernRaise (gef a) z + conj z * gef a z by
            rw [chernRaise_apply]; ring,
          show Complex.planarWirtingerDeriv (chernRaise (gef q.2)) z =
              chernRaise (chernRaise (gef q.2)) z + conj z * chernRaise (gef q.2) z by
            rw [chernRaise_apply]; ring,
          chernRaise_gef_insertCoord_zero hq.1 x z, chernRaise_chernRaise_gef_eq_pairing hq.2 z]
        have hzero : conj z * gef a z + conj z * chernRaise (gef q.2) z = 0 := by
          rw [← mul_add]; change conj z * F z = 0; rw [hFz, mul_zero]
        linear_combination hzero
      have hdzb : Complex.planarWirtingerDerivBar F z = -gef q.2 z := by
        rw [show F = fun w ↦ gef a w + chernRaise (gef q.2) w from rfl,
          Complex.planarWirtingerDerivBar_add hda hdb,
          Complex.planarWirtingerDerivBar_of_differentiableAt (differentiable_gef ha z),
          zero_add, ← chernLower_apply,
          chernLower_chernRaise_of_differentiable (differentiable_gef hq.2) z]
      rw [← hjac, Complex.complexJacobian_apply, hdz, hdzb]
      simp only [detMap, biEntireY, hq, and_self, ite_true, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul, mul_pow, ← mul_sub, abs_mul]
      dsimp only [ψ, x]
      rw [abs_of_nonneg (sq_nonneg ‖((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)‖)]
    · have hH0 : biEntireSplitH q = Function.const ℂ (0 : ℂ) := funext fun w ↦ by
        simp only [biEntireSplitH, hq, ite_false, Function.const_apply]
      have hdet0 : (0 : ℂ →L[ℝ] ℂ).det = 0 := by
        simp [ContinuousLinearMap.det, Complex.finrank_real_complex]
      rw [hH0, fderiv_const, Pi.zero_apply, hdet0]
      simp only [detMap, biEntireY, hq, ite_false, abs_zero, mul_zero, Pi.zero_apply, norm_zero,
        zero_pow two_ne_zero, sub_self]
  have hkr := lintegral_tsum_zeros_gaussian_kacRice
    (P := P) (X := X) (T := T) (U := univ) (S := S) (ψ := ψ) (H := biEntireSplitH)
    (Y_fn := biEntireY) (Λ := fun _ ↦ biEntireLambda) (detMap := detMap)
    (Φ_fn := fun _ _ ↦ (1 : ℝ≥0∞))
    hasLaw_fst_eval0_prod.aemeasurable hT_meas indepFun_fst_eval0_dropCoord_prod
    hasLaw_fst_eval0_prod isOpen_univ hS (subset_univ S) hψ_ne measurable_biEntireSplitH
    contDiffOn_biEntireSplitH (fun z _ q ↦ continuous_biEntireY z q)
    (fun z _ x ↦ measurable_biEntireY z x) (fun _ _ ↦ posDef_biEntireLambda) hjoint
    (by dsimp [detMap]; fun_prop) hdet (fun _ _ ↦ measurable_const)
    (by simp)
  have hlhs : ∫⁻ p : (ℕ → ℂ) × (ℕ → ℂ), (S ∩ {z : ℂ | biEntireGef p z = 0}).encard ∂P =
      ∫⁻ p : (ℕ → ℂ) × (ℕ → ℂ),
        (∑' _ : ↑(S ∩ (shiftField ψ X biEntireSplitH T p) ⁻¹' {0}), (1 : ℝ≥0∞)) ∂P := by
    refine lintegral_congr_ae (ae_temperedProd.mono fun p hp ↦ ?_)
    have hset : S ∩ {z : ℂ | biEntireGef p z = 0} =
        S ∩ (shiftField ψ X biEntireSplitH T p) ⁻¹' {0} := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, shiftField_apply]
      refine and_congr_right fun hz ↦ ?_
      rw [← biEntireGef_eq_shift hp z, mul_eq_zero, or_iff_right (hψ_ne z hz)]
    dsimp only; rw [hset, tsum_one_coe_eq_encard]
  rw [hlhs, hkr]
  simp only [mul_one, detMap, biEntire_kacRice_inner_integral]
  rw [setLIntegral_const, nuMeasure_apply]
  have h54 : ENNReal.ofReal (5 / (4 * Real.pi)) = (5 / 4 : ℝ≥0∞) * ENNReal.ofReal Real.pi⁻¹ := by
    rw [show (5 / (4 * Real.pi) : ℝ) = (5 / 4 : ℝ) * Real.pi⁻¹ by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 4),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [h54, mul_assoc]

end Papers.arxiv_2210_06721
