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

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Point Process Densities for Gaussian Entire Functions and White-Noise Spectrograms

This module formalizes the exact covariance kernels and first-intensity (expected point count)
theorems from Luis Daniel Abreu, *Local maxima of white noise spectrograms and Gaussian Entire
Functions* (`arXiv:2210.06721v1`), under standard Lean axioms only:

1. **Covariance kernels (`Section 2.2`)**: exact reproducing-kernel formulas
   `integral_gef_mul_conj` and `integral_chernRaise_gef_mul_conj_eq_genLaguerre` for `gef a` and
   `chernRaise (gef a)`.
2. **Edelman–Kostlan zero density (`1`)**: expected zero count `nuMeasure S`, disc formula `R ^ 2`,
   and the `R → ∞` disc density limit `1`.
3. **Theorem 1 (`5/3`, `1/3`, `4/3`) and Corollary 1 (Gaussian spectrogram)**: exact expected
   counts of Chern critical points, local maxima, and saddle points of `weightedModSq (gef a)` and
   `whiteNoiseSpectrogram (hermiteFunLp 0) a`.
4. **Remark 1 and gravitational allocation ratios (`8/3`, `8`)**: expected holomorphic critical
   point count with density `1 + (1 + ‖z‖²)⁻²`, almost-sure saddle property for `‖gef a w‖²`, and
   the allocation ratios.
5. **Section 5.2 and Remark 7**: zero density `5/3` for the first Hermite window spectrogram
   `whiteNoiseSpectrogram (hermiteFunLp 1) a`, and intertwining of `h₀` local maxima with `h₁`
   zeros.

## Source correspondence

* Section 2.2 (`21136FIN.tex:365-368, 408-422`): `integral_gef_mul_conj`,
  `integral_chernRaise_gef_mul_conj_eq_genLaguerre`, `expected_zeros_gef`,
  `expected_zeros_gef_ball`, `tendsto_expected_zeros_gef_ball_div_nuMeasure`.
* Section 3, Theorem 1 (`21136FIN.tex:433-448`): `expected_chernCrit_gef`,
  `expected_localMax_weightedModSq_gef`, `expected_saddle_weightedModSq_gef`, `theorem1_gef`,
  `expected_localMax_weightedModSq_gef_real`.
* Section 3, Corollary 1 (`21136FIN.tex:463-469`): `corollary1_spectrogram`.
* Section 3, Remark 1 (`21136FIN.tex:512-535`): `expected_holCrit_gef`,
  `ae_holCrit_isSaddlePoint_norm_sq`.
* Section 3, gravitational allocation (`21136FIN.tex:611-621`): `gravitational_allocation_ratios`.
* Section 5.2 and Remark 7 (`21136FIN.tex:1331-1362`): `expected_zeros_hermiteOne_spectrogram`,
  `ae_localMax_hermiteZero_is_zero_hermiteOne`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal NNReal BigOperators
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2210_06721

/-! ### 1. Private Helpers: Series Splitting, Matrix Reindexing, and Sub-Exponential Kernels -/

private def truncH (H : (ℕ → ℂ) → ℂ → ℂ) (υ : ℕ → ℂ) (z : ℂ) : ℂ :=
  @ite _ (IsTemperedSeq υ) (Classical.propDecidable _) (H υ z) 0

private lemma truncH_of_pos {H : (ℕ → ℂ) → ℂ → ℂ} {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) :
    truncH H υ = H υ := funext fun _ ↦ by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hυ h

private lemma truncH_of_neg {H : (ℕ → ℂ) → ℂ → ℂ} {υ : ℕ → ℂ} (hυ : ¬ IsTemperedSeq υ) :
    truncH H υ = fun _ ↦ 0 := funext fun _ ↦ by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hυ

private lemma measurable_truncH {H : (ℕ → ℂ) → ℂ → ℂ}
    (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z)) (z : ℂ) :
    Measurable (fun υ ↦ truncH H υ z) := by
  classical
  exact Measurable.ite measurableSet_isTemperedSeq (hH_meas z) measurable_const

private lemma contDiffOn_truncH {H : (ℕ → ℂ) → ℂ → ℂ} {U : Set ℂ}
    (hH_sm : ∀ υ, IsTemperedSeq υ → ContDiffOn ℝ 1 (H υ) U) (υ : ℕ → ℂ) :
    ContDiffOn ℝ 1 (truncH H υ) U := by
  by_cases hυ : IsTemperedSeq υ
  · rw [truncH_of_pos hυ]; exact hH_sm υ hυ
  · rw [truncH_of_neg hυ]; exact contDiffOn_const

private lemma contDiffOn_one_of_top {f : ℂ → ℂ} {U : Set ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiffOn ℝ 1 f U :=
  (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn

private lemma det_fderiv_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 := by
  rw [← complexJacobian_eq_det_fderiv, Complex.complexJacobian_apply,
    Complex.planarWirtingerDeriv_of_differentiableAt hf,
    Complex.planarWirtingerDerivBar_of_differentiableAt hf, norm_zero, zero_pow two_ne_zero,
    sub_zero]

private lemma det_fderiv_zero_fun (z : ℂ) : (fderiv ℝ (fun _ : ℂ ↦ (0 : ℂ)) z).det = 0 := by
  rw [det_fderiv_of_differentiableAt_complex (differentiableAt_const (0 : ℂ))]; simp

private lemma tsum_insertCoord_split' {j : ℕ} {a : ℕ → ℂ} {φ : ℕ → ℂ}
    (hsum : Summable (fun k : ℕ ↦ a k * φ k)) :
    ∑' k : ℕ, a k * φ k = a j * φ j + ∑' k : ℕ, insertCoord j 0 (dropCoord j a) k * φ k := by
  have hzero : Summable (fun k : ℕ ↦ if k = j then a j * φ j else 0) :=
    (hasSum_ite_eq j (a j * φ j)).summable
  have hterm : ∀ k : ℕ, a k * φ k =
      (if k = j then a j * φ j else 0) + insertCoord j 0 (dropCoord j a) k * φ k := fun k ↦ by
    simp only [insertCoord_apply, dropCoord_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hlt : k < j
      · simp [hkj, hlt]
      · have h1 : ¬(k - 1 < j) := by omega
        have h2 : k - 1 + 1 = k := by omega
        simp [hkj, hlt, h1, h2]
  have hrem : Summable (fun k : ℕ ↦ insertCoord j 0 (dropCoord j a) k * φ k) :=
    (hsum.sub hzero).congr fun k ↦ by rw [hterm k]; ring
  rw [show (fun k ↦ a k * φ k) = _ from funext hterm, hzero.tsum_add hrem, tsum_ite_eq]

private lemma measurable_tsum_complex' {α : Type*} [MeasurableSpace α] {u : ℕ → α → ℂ}
    (hu : ∀ k : ℕ, Measurable (u k)) :
    Measurable (fun x : α ↦ ∑' k : ℕ, u k x) := by
  classical
  let S : Set α := {x : α | Summable (fun k : ℕ ↦ u k x)}
  have hS : MeasurableSet S := by
    have heq : S =
        ⋃ M : ℕ, ⋂ N : ℕ, {x : α | ∑ k ∈ Finset.range N, ‖u k x‖ ≤ (M : ℝ)} := by
      ext x; simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]; rw [← summable_norm_iff]
      exact ⟨fun hx ↦ let ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, ‖u k x‖)
        ⟨M, fun N ↦ (hx.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hM⟩,
        fun ⟨_, hM⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hM⟩
    rw [heq]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦
      (Finset.measurable_sum _ fun k _ ↦ continuous_norm.measurable.comp (hu k))
        isClosed_Iic.measurableSet
  let s : ℕ → α → ℂ := fun N x ↦ if x ∈ S then ∑ k ∈ Finset.range N, u k x else 0
  have hs_meas : ∀ N : ℕ, Measurable (s N) := fun N ↦
    Measurable.ite hS (Finset.measurable_sum _ fun k _ ↦ hu k) measurable_const
  refine measurable_of_tendsto_metrizable hs_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simpa only [s, hx, ite_true] using hx.hasSum.tendsto_sum_nat
  · have hfx : (fun N ↦ s N x) = fun _ ↦ 0 :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [hfx, tsum_eq_zero_of_not_summable hx]; exact tendsto_const_nhds

private lemma hasLaw_comp_equiv_properComplexGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Z : Ω → κ → ℂ} {C : Matrix κ κ ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) (e : ι ≃ κ) :
    HasLaw (fun ω i ↦ Z ω (e i)) (properComplexGaussianMeasure 0 (C.submatrix e e)) P := by
  let L : Matrix ι κ ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have haff := hZ.affine_properComplexGaussianMeasure hC L 0
  have hfun : (fun ω ↦ L *ᵥ Z ω + 0) = fun ω i ↦ Z ω (e i) := by
    funext ω i; simp [L, Matrix.mulVec, dotProduct]
  have hcov : L * C * Lᴴ = C.submatrix e e := by
    ext i j; simp [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rwa [hfun, hcov, Matrix.mulVec_zero, add_zero] at haff

private def equivUnitFin1 : Unit ⊕ Fin 1 ≃ Fin 2 where
  toFun
    | Sum.inl () => 0
    | Sum.inr _ => 1
  invFun i := if i = 0 then Sum.inl () else Sum.inr 0
  left_inv x := by
    rcases x with ⟨⟩ | i
    · rfl
    · fin_cases i; simp
  right_inv i := by fin_cases i <;> rfl

private lemma norm_exp_neg_half_sq (z : ℂ) :
    ‖((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)‖ ^ 2 = Real.exp (-‖z‖ ^ 2) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

private lemma ofReal_exp_neg_half_sq_ne_zero (z : ℂ) :
    ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private lemma lintegral_fin1_gaussian_norm_sq {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) :
    ∫⁻ y : Fin 1 → ℂ,
        ENNReal.ofReal (c * Real.exp (-(α * ‖y 0‖ ^ 2))) * (ENNReal.ofReal |‖y 0‖ ^ 2| * 1)
        ∂volume =
      ENNReal.ofReal (Real.pi * c * (α ^ 2)⁻¹) := by
  let g : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (c * (‖u‖ ^ 2 * Real.exp (-(α * ‖u‖ ^ 2))))
  have hcomp := (volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding g
  have h1 : ∫⁻ y : Fin 1 → ℂ,
        ENNReal.ofReal (c * Real.exp (-(α * ‖y 0‖ ^ 2))) * (ENNReal.ofReal |‖y 0‖ ^ 2| * 1)
        ∂volume = ∫⁻ u : ℂ, g u ∂volume := by
    rw [← hcomp]
    refine lintegral_congr fun y ↦ ?_
    rw [mul_one, ← ENNReal.ofReal_mul (by positivity), abs_of_nonneg (sq_nonneg _)]
    dsimp only [g]; rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]; congr 1; ring
  rw [h1]
  dsimp only [g]
  rw [lintegral_complex_radial (f := fun r ↦ ENNReal.ofReal (c * (r * Real.exp (-(α * r)))))
    (by fun_prop)]
  have hpull : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (c * (r * Real.exp (-(α * r)))) ∂volume =
      ENNReal.ofReal c *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(α * r))) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [← ENNReal.ofReal_mul hc]
  rw [hpull, lintegral_Ioi_mul_exp_neg_mul hα, ← mul_assoc,
    ← ENNReal.ofReal_mul Real.pi_nonneg, ← ENNReal.ofReal_mul (mul_nonneg Real.pi_nonneg hc)]

private def subExpKern (a b r s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a * r + b * s))) *
    (ENNReal.ofReal |r - s| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, s))

private lemma measurable_subExpKern (a b : ℝ) :
    Measurable (Function.uncurry (subExpKern a b)) :=
  ((Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd)).neg).ennreal_ofReal).mul
    (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).mul
      (measurable_const.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet))

private lemma lintegral_fin2_subExpKern {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ y : Fin 2 → ℂ, subExpKern a b (‖y 0‖ ^ 2) (‖y 1‖ ^ 2) ∂volume =
      ENNReal.ofReal (Real.pi ^ 2 * (b ^ 2 * (a + b))⁻¹) := by
  rw [lintegral_fin2_complex_radial (f := subExpKern a b) (measurable_subExpKern a b),
    show ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        subExpKern a b r s ∂volume ∂volume =
      ENNReal.ofReal ((b ^ 2 * (a + b))⁻¹) from lintegral_Ioi_Ioi_sub_exp ha hb,
    ← ENNReal.ofReal_mul (sq_nonneg Real.pi)]

private def subExpKernGt (a b r s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a * r + b * s))) *
    (ENNReal.ofReal |r - s| * Set.indicator {p : ℝ × ℝ | p.2 < p.1} 1 (r, s))

private lemma measurable_subExpKernGt (a b : ℝ) :
    Measurable (Function.uncurry (subExpKernGt a b)) :=
  ((Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd)).neg).ennreal_ofReal).mul
    (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).mul
      (measurable_const.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet))

private lemma lintegral_fin2_subExpKernGt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ y : Fin 2 → ℂ, subExpKernGt a b (‖y 0‖ ^ 2) (‖y 1‖ ^ 2) ∂volume =
      ENNReal.ofReal (Real.pi ^ 2 * (a ^ 2 * (b + a))⁻¹) := by
  rw [lintegral_fin2_complex_radial (f := subExpKernGt a b) (measurable_subExpKernGt a b),
    lintegral_lintegral_swap (measurable_subExpKernGt a b).aemeasurable]
  have hswap : ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioi (0 : ℝ),
        subExpKernGt a b r s ∂volume ∂volume =
      ENNReal.ofReal ((a ^ 2 * (b + a))⁻¹) := by
    rw [← lintegral_Ioi_Ioi_sub_exp hb ha]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hind : Set.indicator {p : ℝ × ℝ | p.2 < p.1} (1 : ℝ × ℝ → ℝ≥0∞) (r, s) =
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} (1 : ℝ × ℝ → ℝ≥0∞) (s, r) := by
      by_cases h : s < r
      · rw [Set.indicator_of_mem (show (r, s) ∈ {p : ℝ × ℝ | p.2 < p.1} from h),
          Set.indicator_of_mem (show (s, r) ∈ {p : ℝ × ℝ | p.1 < p.2} from h)]
        rfl
      · rw [Set.indicator_of_notMem (show (r, s) ∉ {p : ℝ × ℝ | p.2 < p.1} from h),
          Set.indicator_of_notMem (show (s, r) ∉ {p : ℝ × ℝ | p.1 < p.2} from h)]
    simp only [subExpKernGt, abs_sub_comm r s, add_comm (a * r) (b * s), hind]
  rw [hswap, ← ENNReal.ofReal_mul (sq_nonneg Real.pi)]

/-! ### 2. Covariance Kernels (`Section 2.2`) and Chern Density Evaluation (`Section 4.2`) -/

private lemma coeFn_whiteNoiseSeriesLp_fockCoef0' (z : ℂ) :
    (⇑(whiteNoiseSeriesLp (fockCoef0 z)) : (ℕ → ℂ) → ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ gef a z := by
  have hsum : ∀ᵐ a ∂whiteNoiseMeasure, Summable (fun k : ℕ ↦ a k * fockCoef0 z k) :=
    ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦
      summable_whiteNoisePairing_of_isTemperedSeq ha (rapidDecay_fockCoef0 z)
  filter_upwards [coeFn_whiteNoiseSeriesLp_of_ae_summable
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z)) hsum] with a ha
  rw [ha, gef_apply]; exact tsum_congr fun k ↦ by simp [fockCoef0_apply]; ring

private lemma coeFn_whiteNoiseSeriesLp_fockCoef1' (z : ℂ) :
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

/-- Covariance kernel of the planar Gaussian Entire Function `gef a`:
`∫ a, gef a z * conj (gef a w) ∂whiteNoiseMeasure = exp (z * conj w) = landauKernel 0 z w`. -/
theorem integral_gef_mul_conj (z w : ℂ) :
    ∫ a : ℕ → ℂ, gef a z * conj (gef a w) ∂whiteNoiseMeasure = landauKernel 0 z w := by
  have hinner := inner_whiteNoiseSeriesLp
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 w))
  rw [L2.inner_def] at hinner
  have hae : (fun a ↦ ⟪(whiteNoiseSeriesLp (fockCoef0 w) : (ℕ → ℂ) → ℂ) a,
      (whiteNoiseSeriesLp (fockCoef0 z) : (ℕ → ℂ) → ℂ) a⟫_ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ gef a z * conj (gef a w) := by
    filter_upwards [coeFn_whiteNoiseSeriesLp_fockCoef0' z,
      coeFn_whiteNoiseSeriesLp_fockCoef0' w] with a hz hw
    rw [hz, hw, RCLike.inner_apply]
  rw [← integral_congr_ae hae, hinner, tsum_fockCoef0_mul_conj, landauKernel_zero]

/-- Covariance kernel (`Section 2.2`, `21136FIN.tex:367-368`, and `Section 5.1`,
`21136FIN.tex:1280-1282`) of `chernRaise (gef a)`:
`∫ a, chernRaise (gef a) z * conj (chernRaise (gef a) w) = landauKernel 1 z w`. -/
theorem integral_chernRaise_gef_mul_conj (z w : ℂ) :
    ∫ a : ℕ → ℂ, chernRaise (gef a) z * conj (chernRaise (gef a) w) ∂whiteNoiseMeasure =
      landauKernel 1 z w := by
  have hinner := inner_whiteNoiseSeriesLp
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef1 w))
  rw [L2.inner_def] at hinner
  have hae : (fun a ↦ ⟪(whiteNoiseSeriesLp (fockCoef1 w) : (ℕ → ℂ) → ℂ) a,
      (whiteNoiseSeriesLp (fockCoef1 z) : (ℕ → ℂ) → ℂ) a⟫_ℂ) =ᵐ[whiteNoiseMeasure]
      fun a ↦ chernRaise (gef a) z * conj (chernRaise (gef a) w) := by
    filter_upwards [coeFn_whiteNoiseSeriesLp_fockCoef1' z,
      coeFn_whiteNoiseSeriesLp_fockCoef1' w] with a hz hw
    rw [hz, hw, RCLike.inner_apply]
  rw [← integral_congr_ae hae, hinner, tsum_fockCoef1_mul_conj, landauKernel_one]
  push_cast; rfl

/-- Generalized Laguerre form of `integral_chernRaise_gef_mul_conj`:
`∫ a, chernRaise (gef a) z * conj (chernRaise (gef a) w) = L_1^0(‖z - w‖²) exp(z w̄)`. -/
theorem integral_chernRaise_gef_mul_conj_eq_genLaguerre (z w : ℂ) :
    ∫ a : ℕ → ℂ, chernRaise (gef a) z * conj (chernRaise (gef a) w) ∂whiteNoiseMeasure =
      (((Polynomial.genLaguerre ℝ 0 1).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (z * conj w) := by
  rw [integral_chernRaise_gef_mul_conj, landauKernel_apply]; simp

/-- Local-maximum Chern Kac–Rice inner density equals `(3 * π)⁻¹`. -/
theorem lintegral_max_chern_density :
    ∫⁻ y : Fin 2 → ℂ,
        ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
          (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| *
            Set.indicator {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} 1 y) ∂volume =
      ENNReal.ofReal (3 * Real.pi)⁻¹ := by
  have hrew : ∀ y : Fin 2 → ℂ,
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
        (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| *
          Set.indicator {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} 1 y) =
      ENNReal.ofReal (2 * Real.pi ^ 3)⁻¹ *
        subExpKern (1 / 2) 1 (‖y 0‖ ^ 2) (‖y 1‖ ^ 2) := fun y ↦ by
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hexp : -(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2) = -((1 / 2 : ℝ) * ‖y 0‖ ^ 2 + 1 * ‖y 1‖ ^ 2) := by
      ring
    have hind : Set.indicator {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} (1 : (Fin 2 → ℂ) → ℝ≥0∞) y =
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} (1 : ℝ × ℝ → ℝ≥0∞) (‖y 0‖ ^ 2, ‖y 1‖ ^ 2) := by
      by_cases h : ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2
      · rw [Set.indicator_of_mem (show y ∈ {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} from h),
          Set.indicator_of_mem (show (‖y 0‖ ^ 2, ‖y 1‖ ^ 2) ∈ {p : ℝ × ℝ | p.1 < p.2} from h)]
        rfl
      · rw [Set.indicator_of_notMem (show y ∉ {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} from h),
          Set.indicator_of_notMem (show (‖y 0‖ ^ 2, ‖y 1‖ ^ 2) ∉ {p : ℝ × ℝ | p.1 < p.2} from h)]
    simp only [subExpKern, hexp, hind]
  have hm : Measurable (fun y : Fin 2 → ℂ ↦ subExpKern (1 / 2) 1 (‖y 0‖ ^ 2) (‖y 1‖ ^ 2)) :=
    (measurable_subExpKern (1 / 2) 1).comp
      (((continuous_norm.measurable.comp (measurable_pi_apply 0)).pow_const 2).prodMk
        ((continuous_norm.measurable.comp (measurable_pi_apply 1)).pow_const 2))
  rw [lintegral_congr hrew, lintegral_const_mul _ hm,
    lintegral_fin2_subExpKern (by norm_num : (0 : ℝ) < 1 / 2) one_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- Saddle-point Chern Kac–Rice inner density equals `4 / (3 * π)`. -/
theorem lintegral_sadd_chern_density :
    ∫⁻ y : Fin 2 → ℂ,
        ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
          (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| *
            Set.indicator {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} 1 y) ∂volume =
      ENNReal.ofReal (4 / (3 * Real.pi)) := by
  have hrew : ∀ y : Fin 2 → ℂ,
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
        (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| *
          Set.indicator {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} 1 y) =
      ENNReal.ofReal (2 * Real.pi ^ 3)⁻¹ *
        subExpKernGt (1 / 2) 1 (‖y 0‖ ^ 2) (‖y 1‖ ^ 2) := fun y ↦ by
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hexp : -(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2) = -((1 / 2 : ℝ) * ‖y 0‖ ^ 2 + 1 * ‖y 1‖ ^ 2) := by
      ring
    have hind : Set.indicator {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} (1 : (Fin 2 → ℂ) → ℝ≥0∞) y =
        Set.indicator {p : ℝ × ℝ | p.2 < p.1} (1 : ℝ × ℝ → ℝ≥0∞) (‖y 0‖ ^ 2, ‖y 1‖ ^ 2) := by
      by_cases h : ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2
      · rw [Set.indicator_of_mem (show y ∈ {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} from h),
          Set.indicator_of_mem (show (‖y 0‖ ^ 2, ‖y 1‖ ^ 2) ∈ {p : ℝ × ℝ | p.2 < p.1} from h)]
        rfl
      · rw [Set.indicator_of_notMem (show y ∉ {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} from h),
          Set.indicator_of_notMem (show (‖y 0‖ ^ 2, ‖y 1‖ ^ 2) ∉ {p : ℝ × ℝ | p.2 < p.1} from h)]
    simp only [subExpKernGt, hexp, hind]
  have hm : Measurable (fun y : Fin 2 → ℂ ↦ subExpKernGt (1 / 2) 1 (‖y 0‖ ^ 2) (‖y 1‖ ^ 2)) :=
    (measurable_subExpKernGt (1 / 2) 1).comp
      (((continuous_norm.measurable.comp (measurable_pi_apply 0)).pow_const 2).prodMk
        ((continuous_norm.measurable.comp (measurable_pi_apply 1)).pow_const 2))
  rw [lintegral_congr hrew, lintegral_const_mul _ hm,
    lintegral_fin2_subExpKernGt (by norm_num : (0 : ℝ) < 1 / 2) one_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- Total Chern critical-point Kac–Rice inner density equals `5 / (3 * π)`. -/
theorem lintegral_crit_chern_density :
    ∫⁻ y : Fin 2 → ℂ,
        ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
          (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| * 1) ∂volume =
      ENNReal.ofReal (5 / (3 * Real.pi)) := by
  have hsum_pt : ∀ y : Fin 2 → ℂ,
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
        (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| * 1) =
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
        (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| *
          Set.indicator {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} 1 y) +
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
        (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| *
          Set.indicator {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} 1 y) := fun y ↦ by
    rcases lt_trichotomy (‖y 0‖ ^ 2) (‖y 1‖ ^ 2) with hlt | heq | hgt
    · simp [Set.indicator, hlt, not_lt.mpr hlt.le]
    · simp [heq]
    · simp [Set.indicator, hgt, not_lt.mpr hgt.le]
  have hmeas_max : Measurable (fun y : Fin 2 → ℂ ↦
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
        (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| *
          Set.indicator {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} 1 y)) := by
    have hopen : IsOpen {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} :=
      isOpen_lt ((continuous_norm.comp (continuous_apply 0)).pow 2)
        ((continuous_norm.comp (continuous_apply 1)).pow 2)
    exact (show Measurable (fun y : Fin 2 → ℂ ↦ ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ *
      Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2)))) by fun_prop).mul
      ((show Measurable (fun y : Fin 2 → ℂ ↦ ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2|) by
        fun_prop).mul (measurable_const.indicator hopen.measurableSet))
  simp_rw [hsum_pt]
  rw [lintegral_add_left hmeas_max, lintegral_max_chern_density, lintegral_sadd_chern_density,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! ### 3. Edelman–Kostlan Zero Density (`1`) -/

private def gefY (z x : ℂ) (υ : ℕ → ℂ) : Fin 1 → ℂ :=
  @ite _ (IsTemperedSeq υ) (Classical.propDecidable _)
    ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
        (x * fockCoef1 z 0 + chernCritFun (insertCoord 0 0 υ) z)]
    0

private lemma gefY_of_neg {z x : ℂ} {υ : ℕ → ℂ} (hυ : ¬ IsTemperedSeq υ) :
    gefY z x υ = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hυ

private lemma gefY_eq_weighted {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    gefY z (a 0) (dropCoord 0 a) =
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (gef a) z] := by
  classical
  rw [gefY, ite_eq_left_iff.mpr fun h ↦ absurd (isTemperedSeq_dropCoord (j := 0) ha) h]
  ext i; fin_cases i
  simp only [Fin.mk_zero, Matrix.cons_val_zero]; congr 1
  rw [chernRaise_gef_eq_chernCritFun ha z, chernCritFun_apply, chernCritFun_apply]
  have h1 : ∀ b : ℕ → ℂ, (∑' k : ℕ, b k * (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) = ∑' k : ℕ, b k * fockCoef1 z k :=
    fun _ ↦ tsum_congr fun k ↦ by rw [fockCoef1_apply]
  rw [h1 a, h1 (insertCoord 0 0 (dropCoord 0 a))]
  exact (tsum_insertCoord_split' (j := 0)
    (summable_whiteNoisePairing_of_isTemperedSeq ha (rapidDecay_fockCoef1 z))).symm

private lemma hasLaw_weightedGefJet (z : ℂ) :
    HasLaw (fun a : ℕ → ℂ ↦
        Sum.elim (fun _ : Unit ↦ ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * gef a z)
          (fun _ : Fin 1 ↦ ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (gef a) z))
      (properComplexGaussianMeasure 0 (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℂ))
      whiteNoiseMeasure := by
  let w : ℂ := ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)
  let v : ℕ → Unit ⊕ Fin 1 → ℂ := fun k ↦
    Sum.elim (fun _ : Unit ↦ w * fockCoef0 z k) (fun _ : Fin 1 ↦ w * fockCoef1 z k)
  have hw_exp : w * conj w * ((Real.exp (‖z‖ ^ 2) : ℝ) : ℂ) = 1 := by
    simp only [w, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -(‖z‖ ^ 2 / 2) + -(‖z‖ ^ 2 / 2) + ‖z‖ ^ 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one]
  have hcov : seriesCov v = 1 := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp only [seriesCov_apply, v, Sum.elim_inl, Matrix.one_apply_eq, map_mul]
      calc ∑' k : ℕ, w * fockCoef0 z k * (conj w * conj (fockCoef0 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef0 z k * conj (fockCoef0 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        _ = 1 := by
            rw [tsum_fockCoef0_mul_conj, Complex.mul_conj' z, ← Complex.ofReal_pow,
              ← Complex.ofReal_exp, hw_exp]
    · fin_cases j
      rw [Matrix.one_apply_ne Sum.inl_ne_inr]
      simp only [seriesCov_apply, v, Sum.elim_inl, Sum.elim_inr, map_mul]
      have h := congrArg Complex.conjCLE (tsum_fockCoef1_mul_conj_fockCoef0 z)
      rw [Complex.conjCLE.map_tsum, map_zero] at h
      calc ∑' k : ℕ, w * fockCoef0 z k * (conj w * conj (fockCoef1 z k))
          = (w * conj w) * ∑' k : ℕ,
              Complex.conjCLE (fockCoef1 z k * conj (fockCoef0 z k)) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp; ring
        _ = 0 := by rw [h, mul_zero]
    · fin_cases i
      rw [Matrix.one_apply_ne Sum.inr_ne_inl]
      simp only [seriesCov_apply, v, Sum.elim_inl, Sum.elim_inr, map_mul]
      calc ∑' k : ℕ, w * fockCoef1 z k * (conj w * conj (fockCoef0 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef1 z k * conj (fockCoef0 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        _ = 0 := by rw [tsum_fockCoef1_mul_conj_fockCoef0, mul_zero]
    · fin_cases i; fin_cases j
      simp only [seriesCov_apply, v, Sum.elim_inr, Matrix.one_apply_eq, map_mul]
      calc ∑' k : ℕ, w * fockCoef1 z k * (conj w * conj (fockCoef1 z k))
          = (w * conj w) * ∑' k : ℕ, fockCoef1 z k * conj (fockCoef1 z k) := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
        _ = 1 := by
            rw [tsum_fockCoef1_mul_conj, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero,
              Complex.ofReal_one, one_mul, Complex.mul_conj' z, ← Complex.ofReal_pow,
              ← Complex.ofReal_exp, hw_exp]
  have hseries := hasLaw_tsum_properComplexGaussian_of_rapidDecay (v := v) fun k N ↦ by
    rcases k with ⟨⟩ | i
    · simpa [v, norm_mul, mul_left_comm] using (rapidDecay_fockCoef0 z N).mul_left ‖w‖
    · simpa [v, norm_mul, mul_left_comm] using (rapidDecay_fockCoef1 z N).mul_left ‖w‖
  rw [hcov] at hseries
  refine hseries.congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
  ext k; rcases k with ⟨⟩ | i
  · simp only [Sum.elim_inl, v, w, gef_apply]
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by simp [fockCoef0_apply]; ring
  · simp only [Sum.elim_inr, v, w, chernRaise_gef_eq_chernCritFun ha z, chernCritFun_apply]
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by simp [fockCoef1_apply]; ring

/-- Edelman–Kostlan expected zero count for the planar GEF `gef a`:
`𝔼[#{z ∈ S : gef a z = 0}] = nuMeasure S` (density `1` with respect to `dν = π⁻¹ dz`). -/
theorem expected_zeros_gef {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ a : ℕ → ℂ, (S ∩ {z : ℂ | gef a z = 0}).encard ∂whiteNoiseMeasure = nuMeasure S := by
  classical
  let w : ℂ → ℂ := fun z ↦ ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)
  let Ht := truncH gefSplitH0
  have hae : ∀ᵐ a ∂whiteNoiseMeasure,
      (S ∩ {z : ℂ | gef a z = 0}).encard =
      ∑' _ : ↑(S ∩ (shiftField w (fun b : ℕ → ℂ ↦ b 0) Ht (dropCoord 0) a) ⁻¹' {0}),
        (1 : ℝ≥0∞) := by
    filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure] with a ha
    rw [← tsum_one_coe_eq_encard]
    have hset : S ∩ (shiftField w (fun b : ℕ → ℂ ↦ b 0) Ht (dropCoord 0) a) ⁻¹' {0} =
        S ∩ {z : ℂ | gef a z = 0} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        shiftField_apply, Ht]
      rw [truncH_of_pos (isTemperedSeq_dropCoord (j := 0) ha), ← gef_split_zero ha z,
        mul_eq_zero, or_iff_right (ofReal_exp_neg_half_sq_ne_zero z)]
    rw [hset]
  rw [lintegral_congr_ae hae]
  have hY_cont : ∀ z ∈ S, ∀ υ : ℕ → ℂ, Continuous (fun x ↦ gefY z x υ) := fun z _ υ ↦ by
    by_cases hυ : IsTemperedSeq υ
    · rw [show (fun x ↦ gefY z x υ) = _ from funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hυ h]
      exact continuous_pi fun i ↦ by fin_cases i; dsimp; fun_prop
    · rw [show (fun x ↦ gefY z x υ) = fun _ ↦ 0 from funext fun _ ↦ gefY_of_neg hυ]
      exact continuous_const
  have hY_meas : ∀ z ∈ S, ∀ x : ℂ, Measurable (fun υ ↦ gefY z x υ) := fun z _ x ↦ by
    have hm : Measurable (fun υ : ℕ → ℂ ↦
        ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
            (x * fockCoef1 z 0 + chernCritFun (insertCoord 0 0 υ) z)]) :=
      Measurable.of_eval fun i ↦ by
        fin_cases i
        exact measurable_const.mul
          (measurable_const.add ((measurable_chernCritFun z).comp (measurable_insertCoord 0 0)))
    exact Measurable.ite measurableSet_isTemperedSeq hm measurable_const
  have hjoint : ∀ z ∈ S, HasLaw
      (fun a : ℕ → ℂ ↦ Sum.elim (fun _ : Unit ↦
          shiftField w (fun b : ℕ → ℂ ↦ b 0) Ht (dropCoord 0) a z)
        (gefY z (a 0) (dropCoord 0 a)))
      (properComplexGaussianMeasure 0 (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℂ))
      whiteNoiseMeasure := fun z _ ↦ by
    refine (hasLaw_weightedGefJet z).congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
    ext k; rcases k with ⟨⟩ | i
    · simp only [Sum.elim_inl, shiftField_apply, w, Ht]
      rw [truncH_of_pos (isTemperedSeq_dropCoord (j := 0) ha), ← gef_split_zero ha z]
    · fin_cases i
      simp only [Sum.elim_inr, gefY_eq_weighted ha z, Fin.mk_zero, Matrix.cons_val_zero, w]
  have hdet_meas : Measurable (fun y : Fin 1 → ℂ ↦ ‖y 0‖ ^ 2) :=
    (continuous_norm.measurable.comp (measurable_pi_apply 0)).pow_const 2
  have hdet : ∀ z ∈ S, ∀ υ : ℕ → ℂ,
      ‖w z‖ ^ 2 * |(fderiv ℝ (Ht υ) z).det| = |‖gefY z (Ht υ z) υ 0‖ ^ 2| := fun z _ υ ↦ by
    by_cases hυ : IsTemperedSeq υ
    · let a : ℕ → ℂ := insertCoord 0 (gefSplitH0 υ z) υ
      have ha : IsTemperedSeq a := isTemperedSeq_insertCoord hυ
      have ha0 : a 0 = gefSplitH0 υ z := by simp [a, insertCoord_apply]
      have hadrop : dropCoord 0 a = υ := dropCoord_insertCoord 0 (gefSplitH0 υ z) υ
      have hHt_eq : Ht υ = gefSplitH0 υ := truncH_of_pos hυ
      have hfa0 : gef a z = 0 := by rw [gef_split_zero ha z, ha0, hadrop, sub_self]
      have hfun : shiftField (fun _ ↦ (1 : ℂ)) (fun _ : Unit ↦ gefSplitH0 υ z) gefSplitH0
          (fun _ : Unit ↦ υ) () = gef a := funext fun ζ ↦ by
        rw [shiftField_apply, one_mul, ← ha0, ← hadrop, ← gef_split_zero ha ζ]
      have hHd : DifferentiableAt ℝ (gefSplitH0 υ) z :=
        (contDiff_gefSplitH0 hυ).differentiable (by simp) z
      have hdetH : (fderiv ℝ (gefSplitH0 υ) z).det = ‖chernRaise (gef a) z‖ ^ 2 := by
        have h1 := det_fderiv_shiftField_of_eq (ψ := fun _ ↦ (1 : ℂ))
          (X := fun _ : Unit ↦ gefSplitH0 υ z) (T := fun _ : Unit ↦ υ) (ω := ())
          (differentiableAt_const (1 : ℂ)) hHd rfl
        rw [hfun, norm_one, one_pow, one_mul,
          det_fderiv_of_differentiableAt_complex (differentiable_gef ha z)] at h1
        rw [← h1, chernRaise_of_differentiableAt (differentiable_gef ha z), hfa0, mul_zero,
          sub_zero]
      rw [hHt_eq, hdetH, ← ha0, ← hadrop, gefY_eq_weighted ha z]
      simp only [Matrix.cons_val_zero, norm_mul, mul_pow, w]
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
    · dsimp only [Ht]; rw [truncH_of_neg hυ, gefY_of_neg hυ, det_fderiv_zero_fun]; simp
  rw [lintegral_tsum_zeros_gaussian_kacRice (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a 0) (T := dropCoord 0)
    (measurable_pi_apply 0).aemeasurable (measurable_dropCoord 0).aemeasurable
    (indepFun_eval_dropCoord 0) (hasLaw_eval_whiteNoiseMeasure 0) isOpen_univ hS (subset_univ S)
    (fun z _ ↦ ofReal_exp_neg_half_sq_ne_zero z) (measurable_truncH measurable_gefSplitH0)
    (contDiffOn_truncH fun _ hυ ↦ contDiffOn_one_of_top (contDiff_gefSplitH0 hυ))
    hY_cont hY_meas (Λ := fun _ ↦ 1) (fun _ _ ↦ Matrix.PosDef.one) hjoint hdet_meas hdet
    (Φ_fn := fun _ _ ↦ (1 : ℝ≥0∞)) (fun _ _ ↦ measurable_const) (by simp)]
  have hpdf1 : ∀ y : Fin 1 → ℂ,
      properComplexGaussianPDF 0 (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℂ)
        (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y) =
      ENNReal.ofReal ((Real.pi ^ 2)⁻¹ * Real.exp (-(1 * ‖y 0‖ ^ 2))) := fun y ↦ by
    rw [properComplexGaussianPDF_eq_ofReal]; dsimp only
    rw [properComplexGaussianPDFReal_of_posDef 0 _ Matrix.PosDef.one]; congr 1
    have hinv1 : (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (mul_one 1)
    have hcard : Fintype.card (Unit ⊕ Fin 1) = 2 := by decide
    have hq : (star (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y) ⬝ᵥ
        Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y).re = ‖y 0‖ ^ 2 := by
      simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr, Pi.star_apply, RCLike.star_def, Fin.default_eq_zero,
        Complex.conj_mul', ← Complex.ofReal_pow, norm_zero, zero_pow two_ne_zero,
        Complex.ofReal_zero, zero_add, Complex.ofReal_re]
    rw [hinv1, Matrix.det_one, Complex.one_re, mul_one, sub_zero, Matrix.one_mulVec, hcard, hq,
      one_mul, div_eq_inv_mul]
  have hpi2 : (0 : ℝ) ≤ (Real.pi ^ 2)⁻¹ := inv_nonneg.mpr (pow_nonneg Real.pi_nonneg 2)
  simp_rw [hpdf1, lintegral_fin1_gaussian_norm_sq hpi2 one_pos]
  rw [setLIntegral_const, nuMeasure_apply]
  congr 2; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Expected number of zeros of `gef a` in an open disc `Metric.ball z R` (`0 ≤ R`) equals
`R ^ 2`. -/
theorem expected_zeros_gef_ball (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ a : ℕ → ℂ, (Metric.ball z R ∩ {w : ℂ | gef a w = 0}).encard ∂whiteNoiseMeasure =
      ENNReal.ofReal (R ^ 2) := by
  rw [expected_zeros_gef Metric.isOpen_ball.measurableSet, nuMeasure_ball z R hR]

/-- Disc asymptotic zero-density limit (`Section 2.2`, `21136FIN.tex:417-422`):
`lim_{R → ∞} 𝔼[#{w ∈ D(z, R) : gef a w = 0}] / R² = 1`. -/
theorem tendsto_expected_zeros_gef_ball_div_sq (z : ℂ) :
    Tendsto (fun R : ℝ ↦
      (∫⁻ a : ℕ → ℂ, (Metric.ball z R ∩ {w : ℂ | gef a w = 0}).encard ∂whiteNoiseMeasure).toReal /
        R ^ 2) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun R hR ↦ ?_⟩)
  have hR0 : 0 < R := by linarith
  dsimp only
  rw [expected_zeros_gef_ball z hR0.le, ENNReal.toReal_ofReal (sq_nonneg R),
    div_self (pow_ne_zero 2 hR0.ne')]

/-- Disc normalized-area zero-density limit (`Section 2.2`, `21136FIN.tex:417-422`):
`lim_{R → ∞} 𝔼[#{w ∈ D(z, R) : gef a w = 0}] / nuMeasure.real (D(z, R)) = 1`. -/
theorem tendsto_expected_zeros_gef_ball_div_nuMeasure (z : ℂ) :
    Tendsto (fun R : ℝ ↦
      (∫⁻ a : ℕ → ℂ, (Metric.ball z R ∩ {w : ℂ | gef a w = 0}).encard ∂whiteNoiseMeasure).toReal /
        nuMeasure.real (Metric.ball z R)) atTop (𝓝 1) := by
  refine (tendsto_expected_zeros_gef_ball_div_sq z).congr' (eventually_atTop.2 ⟨1, fun R hR ↦ ?_⟩)
  have hR0 : 0 ≤ R := by linarith
  dsimp only
  rw [measureReal_def, nuMeasure_ball z R hR0, ENNReal.toReal_ofReal (sq_nonneg R)]

/-! ### 4. Theorem 1 (`5/3`, `1/3`, `4/3`) and Corollary 1 (Gaussian Spectrogram) -/

private lemma ofReal_div_pi_mul_volume (c : ℝ) (hc : 0 ≤ c) (S : Set ℂ) :
    ENNReal.ofReal (c / Real.pi) * volume S = ENNReal.ofReal c * nuMeasure S := by
  rw [nuMeasure_apply, ← mul_assoc, ← ENNReal.ofReal_mul hc, div_eq_mul_inv]

/-- Expected count of Chern critical points `chernRaise (gef a) z = 0` in `S` equals
`(5 / 3) * nuMeasure S`. -/
theorem expected_chernCrit_gef {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ a : ℕ → ℂ, (S ∩ {z : ℂ | chernRaise (gef a) z = 0}).encard ∂whiteNoiseMeasure =
      (5 / 3 : ℝ≥0∞) * nuMeasure S := by
  have h1 := lintegral_tsum_chernCrit_eq hS (Φ := fun _ _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp_rw [tsum_one_coe_eq_encard] at h1
  rw [h1]
  simp_rw [lintegral_crit_chern_density]
  rw [setLIntegral_const, show (5 : ℝ) / (3 * Real.pi) = (5 / 3 : ℝ) / Real.pi by ring,
    ofReal_div_pi_mul_volume (5 / 3) (by norm_num)]
  congr 1; rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num

/-- Expected count of local maxima of `weightedModSq (gef a)` in `S` equals
`(1 / 3) * nuMeasure S`. -/
theorem expected_localMax_weightedModSq_gef {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ a : ℕ → ℂ,
        (S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}).encard ∂whiteNoiseMeasure =
      (1 / 3 : ℝ≥0∞) * nuMeasure S := by
  have hB : MeasurableSet {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} :=
    (isOpen_lt ((continuous_norm.comp (continuous_apply 0)).pow 2)
      ((continuous_norm.comp (continuous_apply 1)).pow 2)).measurableSet
  have hae : ∀ᵐ a ∂whiteNoiseMeasure,
      (S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}).encard =
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Set.indicator {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} (1 : (Fin 2 → ℂ) → ℝ≥0∞)
          ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
            ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] := by
    filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop
    have hset : S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z} =
        (S ∩ {z : ℂ | chernRaise (gef a) z = 0}) ∩ {z : ℂ | 0 < chernHessianDet (gef a) z} := by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, (hprop z).2.2.2.1]; tauto
    rw [hset, ← tsum_indicator_one_coe_eq_encard]
    refine tsum_congr fun z ↦ ?_
    have hiff : z.1 ∈ {w : ℂ | 0 < chernHessianDet (gef a) w} ↔
        ![((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z.1,
          ((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z.1)] ∈
          {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} := by
      simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_mul, mul_pow, norm_neg, norm_exp_neg_half_sq,
        chernHessianDet_of_differentiable (differentiable_gef ha) z.1, sub_pos]
      exact (mul_lt_mul_iff_right₀ (Real.exp_pos (-‖z.1‖ ^ 2))).symm
    by_cases h : z.1 ∈ {w : ℂ | 0 < chernHessianDet (gef a) w}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
  rw [lintegral_congr_ae hae,
    lintegral_tsum_chernCrit_eq hS
      (Φ := fun _ y ↦ Set.indicator {y : Fin 2 → ℂ | ‖y 0‖ ^ 2 < ‖y 1‖ ^ 2} 1 y)
      ((measurable_const.indicator hB).comp measurable_snd)]
  simp_rw [lintegral_max_chern_density]
  rw [setLIntegral_const, show (3 * Real.pi)⁻¹ = (1 / 3 : ℝ) / Real.pi by ring,
    ofReal_div_pi_mul_volume (1 / 3) (by norm_num)]
  congr 1; rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num

/-- Expected count of saddle points of `weightedModSq (gef a)` in `S` equals
`(4 / 3) * nuMeasure S`. -/
theorem expected_saddle_weightedModSq_gef {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ a : ℕ → ℂ,
        (S ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}).encard ∂whiteNoiseMeasure =
      (4 / 3 : ℝ≥0∞) * nuMeasure S := by
  have hB : MeasurableSet {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} :=
    (isOpen_lt ((continuous_norm.comp (continuous_apply 1)).pow 2)
      ((continuous_norm.comp (continuous_apply 0)).pow 2)).measurableSet
  have hae : ∀ᵐ a ∂whiteNoiseMeasure,
      (S ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}).encard =
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Set.indicator {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} (1 : (Fin 2 → ℂ) → ℝ≥0∞)
          ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
            ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] := by
    filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop
    have hset : S ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z} =
        (S ∩ {z : ℂ | chernRaise (gef a) z = 0}) ∩ {z : ℂ | chernHessianDet (gef a) z < 0} := by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, (hprop z).2.2.2.2]; tauto
    rw [hset, ← tsum_indicator_one_coe_eq_encard]
    refine tsum_congr fun z ↦ ?_
    have hiff : z.1 ∈ {w : ℂ | chernHessianDet (gef a) w < 0} ↔
        ![((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z.1,
          ((Real.exp (-(‖z.1‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z.1)] ∈
          {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} := by
      simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_mul, mul_pow, norm_neg, norm_exp_neg_half_sq,
        chernHessianDet_of_differentiable (differentiable_gef ha) z.1, sub_neg]
      exact (mul_lt_mul_iff_right₀ (Real.exp_pos (-‖z.1‖ ^ 2))).symm
    by_cases h : z.1 ∈ {w : ℂ | chernHessianDet (gef a) w < 0}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
  rw [lintegral_congr_ae hae,
    lintegral_tsum_chernCrit_eq hS
      (Φ := fun _ y ↦ Set.indicator {y : Fin 2 → ℂ | ‖y 1‖ ^ 2 < ‖y 0‖ ^ 2} 1 y)
      ((measurable_const.indicator hB).comp measurable_snd)]
  simp_rw [lintegral_sadd_chern_density]
  rw [setLIntegral_const, show (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) / Real.pi by ring,
    ofReal_div_pi_mul_volume (4 / 3) (by norm_num)]
  congr 1; rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num

/-- Real-valued expected number of local maxima of `weightedModSq (gef a)` in a finite-measure
set `S` equals `(1 / 3) * nuMeasure.real S`. -/
theorem expected_localMax_weightedModSq_gef_real {S : Set ℂ} (hS : MeasurableSet S)
    (_hfin : nuMeasure S ≠ ⊤) :
    (∫⁻ a : ℕ → ℂ,
        (S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}).encard ∂whiteNoiseMeasure).toReal =
      (1 / 3 : ℝ) * nuMeasure.real S := by
  rw [expected_localMax_weightedModSq_gef hS, ENNReal.toReal_mul, Measure.real,
    show ((1 / 3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ) by rw [ENNReal.toReal_div]; norm_num]

/-- Theorem 1 (Abreu, `arXiv:2210.06721v1`): almost-sure classification of local minima,
non-minimal critical points, local maxima, and saddle points of `H(z) = weightedModSq (gef a) z`,
together with the exact expected counts `5/3`, `1/3`, and `4/3` per unit `nuMeasure`. -/
theorem theorem1_gef :
    (∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ,
      (IsLocalMin (weightedModSq (gef a)) z ↔ gef a z = 0) ∧
      (IsLocalMin (weightedModSq (gef a)) z → chernRaise (gef a) z ≠ 0) ∧
      ((fderiv ℝ (weightedModSq (gef a)) z = 0 ∧ ¬ IsLocalMin (weightedModSq (gef a)) z) ↔
        chernRaise (gef a) z = 0) ∧
      (IsLocalMax (weightedModSq (gef a)) z ↔
        (chernRaise (gef a) z = 0 ∧ 0 < chernHessianDet (gef a) z)) ∧
      (IsSaddlePoint (weightedModSq (gef a)) z ↔
        (chernRaise (gef a) z = 0 ∧ chernHessianDet (gef a) z < 0))) ∧
    (∀ {S : Set ℂ}, MeasurableSet S →
      ∫⁻ a : ℕ → ℂ, (S ∩ {z : ℂ | chernRaise (gef a) z = 0}).encard ∂whiteNoiseMeasure =
        (5 / 3 : ℝ≥0∞) * nuMeasure S) ∧
    (∀ {S : Set ℂ}, MeasurableSet S →
      ∫⁻ a : ℕ → ℂ,
          (S ∩ {z : ℂ | IsLocalMax (weightedModSq (gef a)) z}).encard ∂whiteNoiseMeasure =
        (1 / 3 : ℝ≥0∞) * nuMeasure S) ∧
    (∀ {S : Set ℂ}, MeasurableSet S →
      ∫⁻ a : ℕ → ℂ,
          (S ∩ {z : ℂ | IsSaddlePoint (weightedModSq (gef a)) z}).encard ∂whiteNoiseMeasure =
        (4 / 3 : ℝ≥0∞) * nuMeasure S) :=
  ⟨ae_proposition1_gef, fun hS ↦ expected_chernCrit_gef hS,
    fun hS ↦ expected_localMax_weightedModSq_gef hS,
    fun hS ↦ expected_saddle_weightedModSq_gef hS⟩

/-- Corollary 1 (Abreu, `arXiv:2210.06721v1`): spectrogram formulation for the Gaussian window
`hermiteFunLp 0`. Almost surely, all local minima of `Spec_g W` are zeros of `V_g W`, the remaining
critical points are non-minimal zeros of `fderiv ℝ (Spec_g W)`, and the expected counts of
non-minimal critical points, local maxima, and saddle points in `S` are `5/3`, `1/3`, and `4/3`
times `nuMeasure S`. -/
theorem corollary1_spectrogram :
    (∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ,
      (IsLocalMin (whiteNoiseSpectrogram (hermiteFunLp 0) a) z ↔
        whiteNoiseStft (hermiteFunLp 0) a
          (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) = 0) ∧
      ((fderiv ℝ (whiteNoiseSpectrogram (hermiteFunLp 0) a) z = 0 ∧
          ¬ IsLocalMin (whiteNoiseSpectrogram (hermiteFunLp 0) a) z) ↔
        chernRaise (gef a) z = 0)) ∧
    (∀ {S : Set ℂ}, MeasurableSet S →
      ∫⁻ a : ℕ → ℂ,
          (S ∩ {z : ℂ | fderiv ℝ (whiteNoiseSpectrogram (hermiteFunLp 0) a) z = 0 ∧
              ¬ IsLocalMin (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}).encard
        ∂whiteNoiseMeasure = (5 / 3 : ℝ≥0∞) * nuMeasure S) ∧
    (∀ {S : Set ℂ}, MeasurableSet S →
      ∫⁻ a : ℕ → ℂ,
          (S ∩ {z : ℂ | IsLocalMax (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}).encard
        ∂whiteNoiseMeasure = (1 / 3 : ℝ≥0∞) * nuMeasure S) ∧
    (∀ {S : Set ℂ}, MeasurableSet S →
      ∫⁻ a : ℕ → ℂ,
          (S ∩ {z : ℂ | IsSaddlePoint (whiteNoiseSpectrogram (hermiteFunLp 0) a) z}).encard
        ∂whiteNoiseMeasure = (4 / 3 : ℝ≥0∞) * nuMeasure S) := by
  have hae_spec : ∀ᵐ a ∂whiteNoiseMeasure,
      whiteNoiseSpectrogram (hermiteFunLp 0) a = weightedModSq (gef a) :=
    ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦
      funext (whiteNoiseSpectrogram_hermiteFunZero_eq ha)
  refine ⟨?_, fun hS ↦ ?_, fun hS ↦ ?_, fun hS ↦ ?_⟩
  · filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef, hae_spec] with
      a ha hprop hspec z
    rw [hspec]
    refine ⟨(hprop z).1.trans ?_, (hprop z).2.2.1⟩
    rw [whiteNoiseStft_hermiteFunZero_eq ha z, mul_eq_zero, mul_eq_zero]
    have h1 : Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have h2 : ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    tauto
  · rw [← expected_chernCrit_gef hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_spec, ae_proposition1_gef] with a hspec hprop
    congr 2; ext z; simp only [mem_inter_iff, mem_ofPred_eq, hspec, (hprop z).2.2.1]
  · rw [← expected_localMax_weightedModSq_gef hS]
    exact lintegral_congr_ae (hae_spec.mono fun a hspec ↦ by dsimp only; rw [hspec])
  · rw [← expected_saddle_weightedModSq_gef hS]
    exact lintegral_congr_ae (hae_spec.mono fun a hspec ↦ by dsimp only; rw [hspec])

/-! ### 5. Remark 1 (Holomorphic Critical Points) and Gravitational Allocation Ratios -/

private def holDeriv2Series (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k : ℕ, a k * holDerivCoef2 z k

private def holDerivY (z : ℂ) (υ : ℕ → ℂ) : Fin 1 → ℂ :=
  @ite _ (IsTemperedSeq υ) (Classical.propDecidable _)
    ![holDeriv2Series (insertCoord 1 0 υ) z] 0

private lemma holDerivY_of_neg {z : ℂ} {υ : ℕ → ℂ} (hυ : ¬ IsTemperedSeq υ) :
    holDerivY z υ = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hυ

private lemma holDerivY_eq_deriv2 {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    holDerivY z (dropCoord 1 a) = ![deriv (deriv (gef a)) z] := by
  classical
  rw [holDerivY, ite_eq_left_iff.mpr fun h ↦ absurd (isTemperedSeq_dropCoord (j := 1) ha) h]
  ext i; fin_cases i
  simp only [Fin.mk_zero, Matrix.cons_val_zero, deriv_deriv_gef ha z, holDeriv2Series]
  have hrew : (∑' k : ℕ, a k * ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) = ∑' k : ℕ, a k * holDerivCoef2 z k :=
    tsum_congr fun k ↦ by simp [holDerivCoef2_apply]
  rw [hrew]
  have hsplit := tsum_insertCoord_split' (j := 1)
    (summable_whiteNoisePairing_of_isTemperedSeq ha (rapidDecay_holDerivCoef2 z))
  have hc1 : holDerivCoef2 z 1 = 0 := by simp [holDerivCoef2_apply]
  rw [hc1, mul_zero, zero_add] at hsplit; exact hsplit.symm

private lemma properComplexGaussianPDF_holCritCov_slice (z : ℂ) (y : Fin 1 → ℂ) :
    properComplexGaussianPDF 0
        ((holCritCov z).submatrix equivUnitFin1 equivUnitFin1)
        (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y) =
      ENNReal.ofReal ((Real.pi ^ 2 * (holCritCov z).det.re)⁻¹ *
        Real.exp (-(((holCritCov z) 0 0).re / (holCritCov z).det.re * ‖y 0‖ ^ 2))) := by
  let A := holCritCov z
  let Λ := A.submatrix equivUnitFin1 equivUnitFin1
  have hA : A.PosDef := posDef_holCritCov z
  rw [properComplexGaussianPDF_eq_ofReal]; dsimp only
  rw [properComplexGaussianPDFReal_of_posDef 0 _ (hA.submatrix equivUnitFin1.injective)]; congr 1
  have hdetΛ : Λ.det = A.det := Matrix.det_submatrix_equiv_self equivUnitFin1 A
  have hΛinv : Λ⁻¹ = A⁻¹.submatrix equivUnitFin1 equivUnitFin1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    have hmul : Λ * A⁻¹.submatrix equivUnitFin1 equivUnitFin1 =
        (A * A⁻¹).submatrix equivUnitFin1 equivUnitFin1 := by
      ext r s
      simp only [Λ, Matrix.mul_apply, Matrix.submatrix_apply]
      exact equivUnitFin1.sum_comp fun k ↦ A (equivUnitFin1 r) k * A⁻¹ k (equivUnitFin1 s)
    rw [hmul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
    simp [Matrix.one_apply, equivUnitFin1.injective.eq_iff]
  have hAinv11 : A⁻¹ 1 1 = A 0 0 / A.det := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
  have hAdet_re : A.det = ((A.det.re : ℝ) : ℂ) := by rw [det_holCritCov z, Complex.ofReal_re]
  have hA00_re : A 0 0 = (((A 0 0).re : ℝ) : ℂ) := by
    simp only [A, holCritCov_apply, Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_re]
  have hquad : (star (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y) ⬝ᵥ
      Λ⁻¹ *ᵥ Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y).re = (A 0 0).re / A.det.re * ‖y 0‖ ^ 2 := by
    rw [hΛinv]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, RCLike.star_def,
      map_zero, zero_mul, zero_add, mul_zero, Fin.default_eq_zero, Matrix.submatrix_apply]
    change (conj (y 0) * (A⁻¹ 1 1 * y 0)).re = _
    rw [hAinv11, hA00_re, hAdet_re, ← Complex.ofReal_div, mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.ofReal_re]
  have hcard : Fintype.card (Unit ⊕ Fin 1) = 2 := by decide
  rw [sub_zero, hdetΛ, hquad, hcard, div_eq_inv_mul]

/-- Remark 1 (Abreu, `arXiv:2210.06721v1`): expected number of holomorphic critical points
`deriv (gef a) z = 0` in `S` equals `∫⁻ z in S, (1 + (1 + ‖z‖²)⁻²) dν(z)`. -/
theorem expected_holCrit_gef {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ a : ℕ → ℂ, (S ∩ {z : ℂ | deriv (gef a) z = 0}).encard ∂whiteNoiseMeasure =
      ∫⁻ z in S, ENNReal.ofReal (1 + (1 + ‖z‖ ^ 2)⁻¹ ^ 2) ∂nuMeasure := by
  classical
  let Ht := truncH holDerivSplitH1
  have hae : ∀ᵐ a ∂whiteNoiseMeasure,
      (S ∩ {z : ℂ | deriv (gef a) z = 0}).encard =
      ∑' _ : ↑(S ∩ (shiftField (fun _ ↦ (1 : ℂ)) (fun b : ℕ → ℂ ↦ b 1)
          Ht (dropCoord 1) a) ⁻¹' {0}), (1 : ℝ≥0∞) := by
    filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure] with a ha
    rw [← tsum_one_coe_eq_encard]
    have hset : S ∩ (shiftField (fun _ ↦ (1 : ℂ)) (fun b : ℕ → ℂ ↦ b 1)
          Ht (dropCoord 1) a) ⁻¹' {0} = S ∩ {z : ℂ | deriv (gef a) z = 0} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, shiftField_apply,
        one_mul, Ht]
      rw [truncH_of_pos (isTemperedSeq_dropCoord (j := 1) ha), ← deriv_gef_split_one ha z]
    rw [hset]
  rw [lintegral_congr_ae hae]
  have hY_meas : ∀ z ∈ S, ∀ _ : ℂ, Measurable (fun υ ↦ holDerivY z υ) := fun z _ _ ↦ by
    have hm : Measurable (fun υ : ℕ → ℂ ↦ ![holDeriv2Series (insertCoord 1 0 υ) z]) :=
      Measurable.of_eval fun i ↦ by
        fin_cases i; simp only [Fin.mk_zero, Matrix.cons_val_zero, holDeriv2Series]
        exact (measurable_tsum_complex' fun k ↦ (measurable_pi_apply k).mul measurable_const).comp
          (measurable_insertCoord 1 0)
    exact Measurable.ite measurableSet_isTemperedSeq hm measurable_const
  have hjoint : ∀ z ∈ S, HasLaw
      (fun a : ℕ → ℂ ↦ Sum.elim (fun _ : Unit ↦
          shiftField (fun _ ↦ (1 : ℂ)) (fun b : ℕ → ℂ ↦ b 1) Ht (dropCoord 1) a z)
        (holDerivY z (dropCoord 1 a)))
      (properComplexGaussianMeasure 0 ((holCritCov z).submatrix equivUnitFin1 equivUnitFin1))
      whiteNoiseMeasure := fun z _ ↦ by
    have hre := hasLaw_comp_equiv_properComplexGaussian (hasLaw_holDerivJet z)
      (posDef_holCritCov z).posSemidef equivUnitFin1
    refine hre.congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
    ext k; rcases k with ⟨⟩ | i
    · simp only [Sum.elim_inl, shiftField_apply, one_mul, equivUnitFin1, Equiv.coe_fn_mk,
        holDerivJet_apply, Matrix.cons_val_zero, Ht]
      rw [truncH_of_pos (isTemperedSeq_dropCoord (j := 1) ha), ← deriv_gef_split_one ha z]
    · fin_cases i
      simp only [Sum.elim_inr, holDerivY_eq_deriv2 ha z, equivUnitFin1, Equiv.coe_fn_mk,
        holDerivJet_apply, Fin.mk_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdet_meas : Measurable (fun y : Fin 1 → ℂ ↦ ‖y 0‖ ^ 2) :=
    (continuous_norm.measurable.comp (measurable_pi_apply 0)).pow_const 2
  have hdet : ∀ z ∈ S, ∀ υ : ℕ → ℂ,
      ‖(1 : ℂ)‖ ^ 2 * |(fderiv ℝ (Ht υ) z).det| = |‖holDerivY z υ 0‖ ^ 2| := fun z _ υ ↦ by
    by_cases hυ : IsTemperedSeq υ
    · let a : ℕ → ℂ := insertCoord 1 (holDerivSplitH1 υ z) υ
      have ha : IsTemperedSeq a := isTemperedSeq_insertCoord hυ
      have ha1 : a 1 = holDerivSplitH1 υ z := by simp [a, insertCoord_apply]
      have hadrop : dropCoord 1 a = υ := dropCoord_insertCoord 1 (holDerivSplitH1 υ z) υ
      have hHt_eq : Ht υ = holDerivSplitH1 υ := truncH_of_pos hυ
      have hfun : shiftField (fun _ ↦ (1 : ℂ)) (fun _ : Unit ↦ holDerivSplitH1 υ z)
          holDerivSplitH1 (fun _ : Unit ↦ υ) () = deriv (gef a) := funext fun ζ ↦ by
        rw [shiftField_apply, one_mul, ← ha1, ← hadrop, ← deriv_gef_split_one ha ζ]
      have hHd : DifferentiableAt ℝ (holDerivSplitH1 υ) z :=
        (contDiff_holDerivSplitH1 hυ).differentiable (by simp) z
      have hdetH : (fderiv ℝ (holDerivSplitH1 υ) z).det = ‖deriv (deriv (gef a)) z‖ ^ 2 := by
        have h1 := det_fderiv_shiftField_of_eq (ψ := fun _ ↦ (1 : ℂ))
          (X := fun _ : Unit ↦ holDerivSplitH1 υ z) (T := fun _ : Unit ↦ υ) (ω := ())
          (differentiableAt_const (1 : ℂ)) hHd rfl
        rw [hfun, norm_one, one_pow, one_mul,
          det_fderiv_of_differentiableAt_complex ((differentiable_gef ha).deriv z)] at h1
        exact h1.symm
      rw [hHt_eq, hdetH, ← hadrop, holDerivY_eq_deriv2 ha z]
      simp only [norm_one, one_pow, one_mul, Matrix.cons_val_zero]
    · dsimp only [Ht]; rw [truncH_of_neg hυ, holDerivY_of_neg hυ, det_fderiv_zero_fun]; simp
  rw [lintegral_tsum_zeros_gaussian_kacRice (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a 1) (T := dropCoord 1)
    (measurable_pi_apply 1).aemeasurable (measurable_dropCoord 1).aemeasurable
    (indepFun_eval_dropCoord 1) (hasLaw_eval_whiteNoiseMeasure 1) isOpen_univ hS (subset_univ S)
    (fun _ _ ↦ one_ne_zero) (measurable_truncH measurable_holDerivSplitH1)
    (contDiffOn_truncH fun _ hυ ↦ contDiffOn_one_of_top (contDiff_holDerivSplitH1 hυ))
    (Y_fn := fun z _ υ ↦ holDerivY z υ) (fun _ _ _ ↦ continuous_const) hY_meas
    (Λ := fun z ↦ (holCritCov z).submatrix equivUnitFin1 equivUnitFin1)
    (fun z _ ↦ (posDef_holCritCov z).submatrix equivUnitFin1.injective) hjoint hdet_meas hdet
    (Φ_fn := fun _ _ ↦ (1 : ℝ≥0∞)) (fun _ _ ↦ measurable_const) (by simp)]
  have hinner : ∀ z : ℂ, ∫⁻ y : Fin 1 → ℂ,
      properComplexGaussianPDF 0 ((holCritCov z).submatrix equivUnitFin1 equivUnitFin1)
        (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y) * (ENNReal.ofReal |‖y 0‖ ^ 2| * 1) ∂volume =
      ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (1 + (1 + ‖z‖ ^ 2)⁻¹ ^ 2) := fun z ↦ by
    have hdet_pos : 0 < (holCritCov z).det.re :=
      (Complex.pos_iff.mp (posDef_holCritCov z).det_pos).1
    have h00_pos : 0 < ((holCritCov z) 0 0).re := by
      simp only [holCritCov_apply, Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_re]
      positivity
    simp_rw [properComplexGaussianPDF_holCritCov_slice z]
    rw [lintegral_fin1_gaussian_norm_sq (by positivity) (div_pos h00_pos hdet_pos),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_nonneg), ← holCritCov_det_div_var_sq z]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd : (holCritCov z).det.re ≠ 0 := hdet_pos.ne'
    have h0 : ((holCritCov z) 0 0).re ≠ 0 := h00_pos.ne'
    field_simp
  simp_rw [hinner]
  rw [lintegral_const_mul _ (by fun_prop), nuMeasure_def, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

/-- Remark 1 (Abreu, `arXiv:2210.06721v1`): almost surely under `whiteNoiseMeasure`, every
holomorphic critical point `deriv (gef a) z = 0` is a saddle point of `w ↦ ‖gef a w‖ ^ 2`. -/
theorem ae_holCrit_isSaddlePoint_norm_sq :
    ∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ,
      deriv (gef a) z = 0 → IsSaddlePoint (fun w ↦ ‖gef a w‖ ^ 2) z := by
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_simple_zeros_gef,
    ae_simple_holCrit_gef] with a ha hsimp hhol z hd1
  exact isSaddlePoint_norm_sq_of_deriv_eq_zero (differentiable_gef ha)
    (fun hz0 ↦ hsimp z hz0 hd1) hd1 (hhol z hd1)

/-- Gravitational allocation ratios (`21136FIN.tex:611-621`):
`R^{sadd/zeros} = 2 * ((4/3) / 1) = 8/3` and `R^{sadd/local max} = 2 * ((4/3) / (1/3)) = 8`. -/
theorem gravitational_allocation_ratios :
    2 * ((4 / 3 : ℝ) / 1) = 8 / 3 ∧ 2 * ((4 / 3 : ℝ) / (1 / 3)) = 8 := by
  constructor <;> norm_num

/-! ### 6. Section 5.2: First Hermite Window Spectrogram and Remark 7 -/

/-- Section 5.2 (`21136FIN.tex:1331-1343`): expected zero count of the first Hermite window
white-noise spectrogram `whiteNoiseSpectrogram (hermiteFunLp 1) a` in `S` equals
`(5 / 3) * nuMeasure S`. -/
theorem expected_zeros_hermiteOne_spectrogram {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ a : ℕ → ℂ,
        (S ∩ {z : ℂ | whiteNoiseSpectrogram (hermiteFunLp 1) a z = 0}).encard ∂whiteNoiseMeasure =
      (5 / 3 : ℝ≥0∞) * nuMeasure S := by
  rw [← expected_chernCrit_gef hS]
  refine lintegral_congr_ae (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
  refine congrArg (fun T : Set ℂ ↦ (T.encard : ℝ≥0∞)) ?_
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, whiteNoiseSpectrogram_hermiteFunOne_eq ha z,
    weightedModSq_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, Real.exp_ne_zero, or_false]

/-- Remark 7 (`21136FIN.tex:1354-1362`): almost surely under `whiteNoiseMeasure`, every local
maximum of `w ↦ ‖V_{h₀} W(w̄ / √π)‖` is a zero of `V_{h₁} W(w̄ / √π)`. -/
theorem ae_localMax_hermiteZero_is_zero_hermiteOne :
    ∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ,
      IsLocalMax (fun w ↦ ‖whiteNoiseStft (hermiteFunLp 0) a
          (w.re / Real.sqrt Real.pi) (-w.im / Real.sqrt Real.pi)‖) z →
        whiteNoiseStft (hermiteFunLp 1) a
          (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) = 0 := by
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_proposition1_gef] with a ha hprop z hmax
  have hmax_sq : IsLocalMax (weightedModSq (gef a)) z := by
    rw [show weightedModSq (gef a) = whiteNoiseSpectrogram (hermiteFunLp 0) a from
      (funext (whiteNoiseSpectrogram_hermiteFunZero_eq ha)).symm]
    rw [IsLocalMax, IsMaxFilter] at hmax ⊢
    filter_upwards [hmax] with w hw
    simp only [whiteNoiseSpectrogram_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hc : chernRaise (gef a) z = 0 := ((hprop z).2.2.2.1.mp hmax_sq).1
  rw [whiteNoiseStft_hermiteFunOne_eq ha z, hc, mul_zero]

end Papers.arxiv_2210_06721
