module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.Analytic.OfScalars
public import Papers.arxiv_2210_06721.ChernHessian
public import Papers.arxiv_2210_06721.StftBargmannHermite
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Complex White Noise, Gaussian Entire Functions, and STFT–GEF Identifications

This module formalizes the probability space of complex Gaussian white noise coefficients, almost
sure polynomial growth (`IsTemperedSeq`) and almost sure failure of square-summability, the
Gaussian entire function `gef`, the Chern critical field `chernCritFun`, white-noise STFT and
spectrograms, entire smoothness and termwise differentiation on tempered sequences, pointwise and
joint measurability, and the STFT–GEF identities for the first two Hermite windows from Abreu
(`arXiv:2210.06721`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.06721».whiteNoiseMeasure`, `Papers.«arxiv-2210.06721».IsTemperedSeq`,
  `Papers.«arxiv-2210.06721».ae_isTemperedSeq_whiteNoiseMeasure`,
  `Papers.«arxiv-2210.06721».ae_not_summable_norm_sq_whiteNoiseMeasure`,
  `Papers.«arxiv-2210.06721».measurableSet_isTemperedSeq`,
  `Papers.«arxiv-2210.06721».whiteNoisePairing`: i.i.d. standard complex Gaussian sequence space,
  almost sure temperedness and non-`ℓ²` property, and tempered pairing.
* `Papers.«arxiv-2210.06721».gef`, `Papers.«arxiv-2210.06721».chernCritFun`,
  `Papers.«arxiv-2210.06721».whiteNoiseStft`, `Papers.«arxiv-2210.06721».whiteNoiseSpectrogram`:
  Gaussian entire function, Chern raising field, and white-noise STFT and spectrogram.
* `Papers.«arxiv-2210.06721».differentiable_gef`, `Papers.«arxiv-2210.06721».contDiff_gef`,
  `Papers.«arxiv-2210.06721».deriv_gef`, `Papers.«arxiv-2210.06721».deriv_deriv_gef`,
  `Papers.«arxiv-2210.06721».chernRaise_gef_eq_chernCritFun`,
  `Papers.«arxiv-2210.06721».contDiff_chernRaise_gef`,
  `Papers.«arxiv-2210.06721».contDiff_chernRaise_chernRaise_gef`: convergence, analyticity,
  smoothness, and termwise derivatives for tempered sequences.
* `Papers.«arxiv-2210.06721».whiteNoiseStft_hermiteFunZero_eq`,
  `Papers.«arxiv-2210.06721».whiteNoiseSpectrogram_hermiteFunZero_eq`,
  `Papers.«arxiv-2210.06721».whiteNoiseStft_hermiteFunOne_eq`,
  `Papers.«arxiv-2210.06721».whiteNoiseSpectrogram_hermiteFunOne_eq`: exact STFT–GEF and
  spectrogram identifications for `hermiteFunLp 0` and `hermiteFunLp 1`.

## Source correspondence

* Section 2.2 (`\label{wn}`, `\label{calc}`, `\label{GEF}`, `\label{H}`, `\label{GnEF}`,
  `21136FIN.tex:294-364`): `whiteNoiseMeasure`, `IsTemperedSeq`,
  `ae_isTemperedSeq_whiteNoiseMeasure`, `ae_not_summable_norm_sq_whiteNoiseMeasure`,
  `whiteNoisePairing`, `gef`, `chernCritFun`, `whiteNoiseStft`, `whiteNoiseSpectrogram`,
  `chernRaise_gef_eq_chernCritFun`, `whiteNoiseStft_hermiteFunZero_eq`,
  `whiteNoiseSpectrogram_hermiteFunZero_eq`.
* Section 5.2 (`21136FIN.tex:1333-1340`): `whiteNoiseStft_hermiteFunOne_eq`,
  `whiteNoiseSpectrogram_hermiteFunOne_eq`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ComplexConjugate ENNReal NNReal BigOperators

namespace Papers.arxiv_2210_06721

/-! ### 1. Complex White Noise Probability Space and Sequence Properties -/

/-- Probability measure on `ℕ → ℂ` making the coordinates i.i.d. standard circularly symmetric
complex Gaussian random variables `stdComplexGaussianMeasure` ($\mathcal{CN}(0, 1)$). -/
def whiteNoiseMeasure : Measure (ℕ → ℂ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdComplexGaussianMeasure)

/-- Unapplied definitional unfolding of `whiteNoiseMeasure`. -/
theorem whiteNoiseMeasure_def :
    whiteNoiseMeasure = Measure.infinitePi (fun _ : ℕ ↦ stdComplexGaussianMeasure) := by rfl

/-- `whiteNoiseMeasure` is a probability measure on `ℕ → ℂ`. -/
instance isProbabilityMeasure_whiteNoiseMeasure : IsProbabilityMeasure whiteNoiseMeasure := by
  rw [whiteNoiseMeasure_def]; infer_instance

/-- Coordinates `a ↦ a k` under `whiteNoiseMeasure` are mutually independent. -/
theorem iIndepFun_eval_whiteNoiseMeasure :
    iIndepFun (fun k (a : ℕ → ℂ) ↦ a k) whiteNoiseMeasure :=
  TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ stdComplexGaussianMeasure)

/-- Each coordinate `a ↦ a k` under `whiteNoiseMeasure` has law `stdComplexGaussianMeasure`. -/
theorem hasLaw_eval_whiteNoiseMeasure (k : ℕ) :
    HasLaw (fun a : ℕ → ℂ ↦ a k) stdComplexGaussianMeasure whiteNoiseMeasure :=
  ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

/-- Each squared modulus `a ↦ ‖a k‖ ^ 2` under `whiteNoiseMeasure` has law `expMeasure 1`. -/
theorem hasLaw_norm_sq_eval_whiteNoiseMeasure (k : ℕ) :
    HasLaw (fun a : ℕ → ℂ ↦ ‖a k‖ ^ 2) (expMeasure 1) whiteNoiseMeasure := by
  simpa only [one_mul, inv_one] using
    hasLaw_mul_norm_sq_of_stdComplexGaussian (hasLaw_eval_whiteNoiseMeasure k) one_pos

/-- Predicate asserting polynomial growth `‖a k‖ ≤ C * (k + 1) ^ N` for a complex sequence `a`. -/
def IsTemperedSeq (a : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ k : ℕ, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N

/-- Unapplied definitional equality for `IsTemperedSeq`. -/
theorem isTemperedSeq_def :
    IsTemperedSeq = fun a ↦ ∃ C : ℝ, ∃ N : ℕ, ∀ k : ℕ, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N := by rfl

/-- Characterization of `IsTemperedSeq`. -/
@[simp, grind =]
theorem isTemperedSeq_iff {a : ℕ → ℂ} :
    IsTemperedSeq a ↔ ∃ C : ℝ, ∃ N : ℕ, ∀ k : ℕ, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N := by rfl

/-- Any constant complex sequence is tempered. -/
theorem isTemperedSeq_const (c : ℂ) : IsTemperedSeq (fun _ : ℕ ↦ c) :=
  ⟨‖c‖, 0, fun k ↦ by simp⟩

/-- The zero sequence is tempered. -/
theorem isTemperedSeq_zero : IsTemperedSeq (0 : ℕ → ℂ) :=
  isTemperedSeq_const 0

/-- Sum of two tempered sequences is tempered. -/
theorem IsTemperedSeq.add {a b : ℕ → ℂ} (ha : IsTemperedSeq a) (hb : IsTemperedSeq b) :
    IsTemperedSeq (a + b) := by
  rcases ha with ⟨C₁, N₁, h₁⟩; rcases hb with ⟨C₂, N₂, h₂⟩
  refine ⟨max C₁ 0 + max C₂ 0, max N₁ N₂, fun k ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp₁ : ((k : ℝ) + 1) ^ N₁ ≤ ((k : ℝ) + 1) ^ max N₁ N₂ :=
    pow_le_pow_right₀ hk1 (le_max_left _ _)
  have hp₂ : ((k : ℝ) + 1) ^ N₂ ≤ ((k : ℝ) + 1) ^ max N₁ N₂ :=
    pow_le_pow_right₀ hk1 (le_max_right _ _)
  have ha_le : ‖a k‖ ≤ max C₁ 0 * ((k : ℝ) + 1) ^ max N₁ N₂ :=
    (h₁ k).trans (mul_le_mul (le_max_left _ _) hp₁ (by positivity) (le_max_right _ _))
  have hb_le : ‖b k‖ ≤ max C₂ 0 * ((k : ℝ) + 1) ^ max N₁ N₂ :=
    (h₂ k).trans (mul_le_mul (le_max_left _ _) hp₂ (by positivity) (le_max_right _ _))
  calc ‖(a + b) k‖ ≤ ‖a k‖ + ‖b k‖ := norm_add_le _ _
    _ ≤ (max C₁ 0 + max C₂ 0) * ((k : ℝ) + 1) ^ max N₁ N₂ := by linarith

/-- Scalar multiple of a tempered sequence is tempered. -/
theorem IsTemperedSeq.smul (c : ℂ) {a : ℕ → ℂ} (ha : IsTemperedSeq a) :
    IsTemperedSeq (c • a) := by
  rcases ha with ⟨C, N, h⟩
  refine ⟨‖c‖ * max C 0, N, fun k ↦ ?_⟩
  calc ‖(c • a) k‖ = ‖c‖ * ‖a k‖ := by simp
    _ ≤ ‖c‖ * (max C 0 * ((k : ℝ) + 1) ^ N) :=
        mul_le_mul_of_nonneg_left ((h k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity))) (norm_nonneg c)
    _ = (‖c‖ * max C 0) * ((k : ℝ) + 1) ^ N := by ring

/-- Negation of a tempered sequence is tempered. -/
theorem IsTemperedSeq.neg {a : ℕ → ℂ} (ha : IsTemperedSeq a) : IsTemperedSeq (-a) := by
  simpa using ha.smul (-1 : ℂ)

/-- The set of tempered sequences `{a : ℕ → ℂ | IsTemperedSeq a}` is Borel measurable. -/
theorem measurableSet_isTemperedSeq : MeasurableSet {a : ℕ → ℂ | IsTemperedSeq a} := by
  have heq : {a : ℕ → ℂ | IsTemperedSeq a} =
      ⋃ (M : ℕ) (N : ℕ), ⋂ k : ℕ, {a : ℕ → ℂ | ‖a k‖ ≤ (M : ℝ) * ((k : ℝ) + 1) ^ N} := by
    ext a
    simp only [mem_ofPred_eq, isTemperedSeq_iff, mem_iUnion, mem_iInter]
    exact ⟨fun ⟨C, N, h⟩ ↦ let ⟨M, hM⟩ := exists_nat_ge C
      ⟨M, N, fun k ↦ (h k).trans (mul_le_mul_of_nonneg_right hM (by positivity))⟩,
      fun ⟨M, N, h⟩ ↦ ⟨M, N, h⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
    (continuous_norm.measurable.comp (measurable_pi_apply k)) isClosed_Iic.measurableSet

/-- Almost every sequence under `whiteNoiseMeasure` is tempered (`IsTemperedSeq a`). -/
theorem ae_isTemperedSeq_whiteNoiseMeasure :
    ∀ᵐ a ∂whiteNoiseMeasure, IsTemperedSeq a := by
  let E : ℕ → Set (ℕ → ℂ) := fun k ↦ {a : ℕ → ℂ | (k : ℝ) + 1 < ‖a k‖ ^ 2}
  have hE_meas : ∀ k : ℕ, whiteNoiseMeasure (E k) = ENNReal.ofReal (Real.exp (-((k : ℝ) + 1))) :=
    fun k ↦ by
      have hlaw := hasLaw_norm_sq_eval_whiteNoiseMeasure k
      have hpre : E k = (fun a : ℕ → ℂ ↦ ‖a k‖ ^ 2) ⁻¹' Ioi ((k : ℝ) + 1) := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
        hlaw.map_eq, TauCeti.Probability.measure_Ioi_expMeasure one_pos,
        ite_eq_left (by positivity), one_mul]
  have hsum_real : Summable (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1))) := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom : Summable (fun k : ℕ ↦ Real.exp (-1) * Real.exp (-1) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-1))
    refine hgeom.congr fun k ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have htsum_ne_top : (∑' k : ℕ, whiteNoiseMeasure (E k)) ≠ ∞ := by
    simp_rw [hE_meas, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (Real.exp_pos _).le) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with a ha
  rw [eventually_atTop] at ha
  obtain ⟨K, hK⟩ := ha
  refine ⟨max 1 (Finset.sum (Finset.range K) fun k ↦ ‖a k‖), 1, fun k ↦ ?_⟩
  rw [pow_one]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hk : k < K
  · have hle : ‖a k‖ ≤ max 1 (Finset.sum (Finset.range K) fun j ↦ ‖a j‖) :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_range.mpr hk)).trans
        (le_max_right _ _)
    exact hle.trans (le_mul_of_one_le_right (by positivity) hk1)
  · have hle : ‖a k‖ ^ 2 ≤ (k : ℝ) + 1 := not_lt.mp (hK k (not_lt.mp hk))
    have hsq : ‖a k‖ ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := hle.trans (le_self_pow₀ hk1 (by norm_num))
    have hnorm_le : ‖a k‖ ≤ (k : ℝ) + 1 := by nlinarith [norm_nonneg (a k)]
    exact hnorm_le.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

/-- Almost every sequence under `whiteNoiseMeasure` fails to be square-summable, formalizing that
complex white noise almost surely does not lie in `L²(ℝ, ℂ)`. -/
theorem ae_not_summable_norm_sq_whiteNoiseMeasure :
    ∀ᵐ a ∂whiteNoiseMeasure, ¬ Summable (fun k : ℕ ↦ ‖a k‖ ^ 2) := by
  let S : ℕ → Set (ℕ → ℂ) := fun k ↦ {a : ℕ → ℂ | 1 < ‖a k‖ ^ 2}
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
    (measurable_norm.comp (measurable_pi_apply k)).pow_const 2 isOpen_Ioi.measurableSet
  have hS_indep : iIndepSet S whiteNoiseMeasure := by
    rw [iIndepSet_iff_meas_biInter hS_meas]
    intro T
    have hpre : ∀ k, S k = (fun a : ℕ → ℂ ↦ a k) ⁻¹' {z : ℂ | 1 < ‖z‖ ^ 2} := fun _ ↦ rfl
    have hset_meas : MeasurableSet {z : ℂ | 1 < ‖z‖ ^ 2} :=
      (continuous_norm.pow 2).measurable isOpen_Ioi.measurableSet
    simpa only [hpre] using
      iIndepFun_eval_whiteNoiseMeasure.measure_inter_preimage_eq_mul T fun k _ ↦ hset_meas
  have hS_prob : ∀ k : ℕ, whiteNoiseMeasure (S k) = ENNReal.ofReal (Real.exp (-1)) := fun k ↦ by
    have hlaw := hasLaw_norm_sq_eval_whiteNoiseMeasure k
    have hpre : S k = (fun a : ℕ → ℂ ↦ ‖a k‖ ^ 2) ⁻¹' Ioi (1 : ℝ) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq,
      TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left zero_le_one, mul_one]
  have hS_tsum : (∑' k : ℕ, whiteNoiseMeasure (S k)) = ∞ := by
    simp_rw [hS_prob]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos (-1))).ne'
  have hlim : whiteNoiseMeasure (limsup S atTop) = 1 :=
    measure_limsup_eq_one hS_meas hS_indep hS_tsum
  have hlim_meas : MeasurableSet (limsup S atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ hS_meas _
  have hae : ∀ᵐ a ∂whiteNoiseMeasure, a ∈ limsup S atTop := by
    rw [ae_iff]
    change whiteNoiseMeasure (limsup S atTop)ᶜ = 0
    rw [measure_compl hlim_meas (measure_ne_top _ _), hlim, measure_univ, tsub_self]
  filter_upwards [hae] with a ha hsum
  rw [mem_limsup_iff_frequently_mem] at ha
  have hle1 : ∀ᶠ k in atTop, ‖a k‖ ^ 2 ≤ (1 : ℝ) :=
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ hk.le
  exact (ha.and_eventually hle1).exists.elim fun _ ⟨hk1, hk2⟩ ↦ hk1.not_ge hk2

/-- Tempered linear pairing `∑' k, a k * φ k` representing white noise `∑ a_k h_k` evaluated on a
sequence `φ` of rapidly decaying Hermite coefficients. -/
def whiteNoisePairing (a φ : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, a k * φ k

/-- Unapplied definitional unfolding of `whiteNoisePairing`. -/
theorem whiteNoisePairing_def (a φ : ℕ → ℂ) :
    whiteNoisePairing a φ = ∑' k : ℕ, a k * φ k := by rfl

/-- Pointwise evaluation of `whiteNoisePairing`. -/
@[simp, grind =]
theorem whiteNoisePairing_apply (a φ : ℕ → ℂ) :
    whiteNoisePairing a φ = ∑' k : ℕ, a k * φ k := by rfl

/-- If `a` is tempered and `φ` decays faster than every polynomial `(k + 1) ^ N`, then the
pairing series `k ↦ a k * φ k` is summable. -/
theorem summable_whiteNoisePairing_of_isTemperedSeq {a φ : ℕ → ℂ} (ha : IsTemperedSeq a)
    (hφ : ∀ N : ℕ, Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖φ k‖)) :
    Summable (fun k : ℕ ↦ a k * φ k) := by
  rcases ha with ⟨C, N, hC⟩
  refine Summable.of_norm_bounded ((hφ N).mul_left (max C 0)) fun k ↦ ?_
  rw [norm_mul]
  calc ‖a k‖ * ‖φ k‖ ≤ (max C 0 * ((k : ℝ) + 1) ^ N) * ‖φ k‖ :=
        mul_le_mul_of_nonneg_right
          ((hC k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          (norm_nonneg _)
    _ = max C 0 * (((k : ℝ) + 1) ^ N * ‖φ k‖) := by ring

/-! ### 2. Gaussian Entire Function, Chern Critical Field, and White-Noise STFT -/

/-- Planar Gaussian Entire Function `F(z) = ∑' k, a_k z^k / √(k!)` associated with complex
coefficient sequence `a : ℕ → ℂ`. -/
def gef (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, a k * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `gef`. -/
theorem gef_def (a : ℕ → ℂ) :
    gef a = fun z ↦ ∑' k : ℕ, a k * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `gef`. -/
@[simp, grind =]
theorem gef_apply (a : ℕ → ℂ) (z : ℂ) :
    gef a z = ∑' k : ℕ, a k * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Chern critical field `F₁(z) = ∑' k, a_k (k z^{k-1} - conj z * z^k) / √(k!)` associated with
complex coefficient sequence `a : ℕ → ℂ`. -/
def chernCritFun (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, a k * (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) /
    ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))

/-- Unapplied definitional unfolding of `chernCritFun`. -/
theorem chernCritFun_def (a : ℕ → ℂ) :
    chernCritFun a = fun z ↦ ∑' k : ℕ, a k * (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `chernCritFun`. -/
@[simp, grind =]
theorem chernCritFun_apply (a : ℕ → ℂ) (z : ℂ) :
    chernCritFun a z = ∑' k : ℕ, a k * (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by rfl

/-- Formal STFT of white noise `∑' k, a_k * V_g h_k (x, ξ)` with window `g ∈ L²(ℝ, ℂ)`. -/
def whiteNoiseStft (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) (x ξ : ℝ) : ℂ :=
  ∑' k : ℕ, a k * Gabor.stft g (hermiteFunLp k) x ξ

/-- Unapplied definitional unfolding of `whiteNoiseStft`. -/
theorem whiteNoiseStft_def (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) :
    whiteNoiseStft g a = fun x ξ ↦ ∑' k : ℕ, a k * Gabor.stft g (hermiteFunLp k) x ξ := by rfl

/-- Pointwise evaluation of `whiteNoiseStft`. -/
@[simp, grind =]
theorem whiteNoiseStft_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) (x ξ : ℝ) :
    whiteNoiseStft g a x ξ = ∑' k : ℕ, a k * Gabor.stft g (hermiteFunLp k) x ξ := by rfl

/-- White-noise spectrogram `‖V_g W (conj z / √π)‖²` evaluated at `z ∈ ℂ`. -/
def whiteNoiseSpectrogram (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) (z : ℂ) : ℝ :=
  ‖whiteNoiseStft g a (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)‖ ^ 2

/-- Unapplied definitional unfolding of `whiteNoiseSpectrogram`. -/
theorem whiteNoiseSpectrogram_def (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) :
    whiteNoiseSpectrogram g a = fun z ↦
      ‖whiteNoiseStft g a (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `whiteNoiseSpectrogram`. -/
@[simp, grind =]
theorem whiteNoiseSpectrogram_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (a : ℕ → ℂ) (z : ℂ) :
    whiteNoiseSpectrogram g a z =
      ‖whiteNoiseStft g a (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)‖ ^ 2 := by rfl

/-! ### 3. Convergence, Analyticity, Smoothness, Derivatives, and Measurability -/

/-- Super-polynomial factorial summability `∑' k, (k + 1) ^ N * R ^ k / √(k!) < ∞` for every
`N : ℕ` and `R : ℝ` with `0 ≤ R`. -/
theorem summable_pow_mul_pow_div_sqrt_factorial (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
  by_cases hR0 : R = 0
  · subst hR0; rw [← summable_nat_add_iff (k := 1)]
    exact summable_zero.congr fun n ↦ by simp [zero_pow (Nat.succ_ne_zero n)]
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ N * R ^ k / Real.sqrt (k.factorial : ℝ)
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by dsimp only [u]; positivity
  refine summable_of_ratio_test_tendsto_lt_one (l := (0 : ℝ)) zero_lt_one
    (Eventually.of_forall fun k ↦ (hu_pos k).ne') ?_
  have hratio : (fun k : ℕ ↦ ‖u (k + 1)‖ / ‖u k‖) =
      fun k : ℕ ↦ ((1 + ((k : ℝ) + 1)⁻¹) ^ N * R) * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    funext k
    rw [Real.norm_of_nonneg (hu_pos (k + 1)).le, Real.norm_of_nonneg (hu_pos k).le]
    dsimp only [u]
    have hfac : Real.sqrt (((k + 1).factorial : ℕ) : ℝ) =
        Real.sqrt ((k : ℝ) + 1) * Real.sqrt (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul (by positivity)]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hsf : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
    have hsk1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hinc : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) * (1 + ((k : ℝ) + 1)⁻¹) := by
      push_cast; field_simp [hk1]
    rw [hfac, hinc, mul_pow, pow_succ]
    field_simp [hk1, hsf, hsk1]
  have hlim_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_pow : Tendsto (fun k : ℕ ↦ (1 + ((k : ℝ) + 1)⁻¹) ^ N * R) atTop (𝓝 R) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hlim_inv).pow N).mul_const R
  have hlim_sqrt : Tendsto (fun k : ℕ ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.mpr fun B ↦ ?_)
    refine ⟨Nat.ceil (max B 0 ^ 2), fun k hk ↦ ?_⟩
    have hle : max B 0 ^ 2 ≤ (k : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk.trans (Nat.le_succ k))
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hle)
  rw [hratio]; simpa using hlim_pow.mul hlim_sqrt

private lemma gef_term_norm_le {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ k : ℕ, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (k : ℕ) :
    ‖a k * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)‖ ≤
      max C 0 * (((k : ℝ) + 1) ^ N * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
  have hsf : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsf.le]
  have h1 : ‖a k‖ ≤ max C 0 * ((k : ℝ) + 1) ^ N :=
    (ha k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : ‖z‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) hz k
  calc ‖a k‖ * ‖z‖ ^ k / Real.sqrt (k.factorial : ℝ)
      ≤ (max C 0 * ((k : ℝ) + 1) ^ N) * R ^ k / Real.sqrt (k.factorial : ℝ) := by gcongr
    _ = max C 0 * (((k : ℝ) + 1) ^ N * R ^ k / Real.sqrt (k.factorial : ℝ)) := by ring

private lemma gef_deriv_term_norm_le {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ k : ℕ, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    (k : ℕ) :
    ‖a k * ((k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))‖ ≤
      max C 0 * (((k : ℝ) + 1) ^ (N + 1) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
  have hsf : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hsf.le]
  have h1 : ‖a k‖ ≤ max C 0 * ((k : ℝ) + 1) ^ N :=
    (ha k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : ‖z‖ ^ (k - 1) ≤ R ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hz (k - 1)).trans (pow_le_pow_right₀ hR (Nat.sub_le k 1))
  have h3 : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  calc ‖a k‖ * ((k : ℝ) * ‖z‖ ^ (k - 1) / Real.sqrt (k.factorial : ℝ))
      ≤ (max C 0 * ((k : ℝ) + 1) ^ N) * (((k : ℝ) + 1) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
        gcongr
    _ = max C 0 * (((k : ℝ) + 1) ^ (N + 1) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
        rw [pow_succ]; ring

private lemma gef_deriv2_term_norm_le {a : ℕ → ℂ} {C : ℝ} {N : ℕ}
    (ha : ∀ k : ℕ, ‖a k‖ ≤ C * ((k : ℝ) + 1) ^ N) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    (k : ℕ) :
    ‖a k * ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))‖ ≤
      max C 0 * (((k : ℝ) + 1) ^ (N + 2) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
  have hsf : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hsf.le]
  have h1 : ‖a k‖ ≤ max C 0 * ((k : ℝ) + 1) ^ N :=
    (ha k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hk_sub : ‖(k : ℂ) - 1‖ ≤ (k : ℝ) + 1 := by
    calc ‖(k : ℂ) - 1‖ ≤ ‖(k : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = (k : ℝ) + 1 := by simp
  have h2 : ‖z‖ ^ (k - 2) ≤ R ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hz (k - 2)).trans (pow_le_pow_right₀ hR (Nat.sub_le k 2))
  have h3 : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  calc ‖a k‖ * ((k : ℝ) * ‖(k : ℂ) - 1‖ * ‖z‖ ^ (k - 2) / Real.sqrt (k.factorial : ℝ))
      ≤ (max C 0 * ((k : ℝ) + 1) ^ N) *
          (((k : ℝ) + 1) * ((k : ℝ) + 1) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
        gcongr
    _ = max C 0 * (((k : ℝ) + 1) ^ (N + 2) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by
        rw [pow_succ, pow_succ]; ring

/-- Summability of the `gef` series for every tempered sequence `a` and point `z : ℂ`. -/
theorem summable_gef_term {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    Summable (fun k : ℕ ↦ a k * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by
  rcases ha with ⟨C, N, hC⟩
  exact Summable.of_norm_bounded
    ((summable_pow_mul_pow_div_sqrt_factorial N (norm_nonneg z)).mul_left (max C 0))
    (fun k ↦ gef_term_norm_le hC le_rfl k)

/-- Summability of the termwise first-derivative series of `gef a` for tempered `a`. -/
theorem summable_gef_deriv_term {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    Summable (fun k : ℕ ↦
      a k * ((k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) := by
  rcases ha with ⟨C, N, hC⟩
  let R : ℝ := ‖z‖ + 1
  have hR : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg z]
  exact Summable.of_norm_bounded
    ((summable_pow_mul_pow_div_sqrt_factorial (N + 1) (zero_le_one.trans hR)).mul_left (max C 0))
    (fun k ↦ gef_deriv_term_norm_le hC hR (by dsimp only [R]; linarith) k)

/-- Summability of the termwise second-derivative series of `gef a` for tempered `a`. -/
theorem summable_gef_deriv2_term {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    Summable (fun k : ℕ ↦
      a k * ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) := by
  rcases ha with ⟨C, N, hC⟩
  let R : ℝ := ‖z‖ + 1
  have hR : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg z]
  exact Summable.of_norm_bounded
    ((summable_pow_mul_pow_div_sqrt_factorial (N + 2) (zero_le_one.trans hR)).mul_left (max C 0))
    (fun k ↦ gef_deriv2_term_norm_le hC hR (by dsimp only [R]; linarith) k)

/-- Summability of the `chernCritFun` series for every tempered sequence `a` and point `z : ℂ`. -/
theorem summable_chernCritFun_term {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    Summable (fun k : ℕ ↦ a k * (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) :=
  ((summable_gef_deriv_term ha z).sub ((summable_gef_term ha z).mul_left (conj z))).congr
    fun _ ↦ by ring

/-- Power-series expansion of `gef a` at `0` with infinite radius of convergence `⊤` for every
tempered sequence `a`. -/
theorem hasFPowerSeriesOnBall_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) :
    HasFPowerSeriesOnBall (gef a)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦
        a k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    fun k ↦ a k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    refine (summable_gef_term ha (r : ℂ)).norm.congr fun k ↦ ?_
    simp [norm_pow, div_mul_eq_mul_div]
  refine ⟨hrad ▸ le_rfl, ENNReal.zero_lt_top, fun {z} _ ↦ ?_⟩
  rw [zero_add, gef_apply]
  refine (summable_gef_term ha z).hasSum.congr_fun fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

/-- Termwise first derivative `HasDerivAt` for `gef a` on a tempered sequence `a`. -/
theorem hasDerivAt_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    HasDerivAt (gef a)
      (∑' k : ℕ, a k * ((k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) z := by
  rcases ha with ⟨C, N, hC⟩
  let R : ℝ := ‖z‖ + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let u : ℕ → ℝ := fun k ↦ max C 0 * (((k : ℝ) + 1) ^ (N + 1) * R ^ k / Real.sqrt (k.factorial : ℝ))
  have hu : Summable u :=
    (summable_pow_mul_pow_div_sqrt_factorial (N + 1) hR0.le).mul_left (max C 0)
  have hg : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
      HasDerivAt (fun ζ : ℂ ↦ a k * ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
        (a k * ((k : ℂ) * w ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) w :=
    fun k w _ ↦ by
      have hd := ((hasDerivAt_pow k w).const_mul (a k)).div_const
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)
      convert hd using 1; ring
  have hg' : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
      ‖a k * ((k : ℂ) * w ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))‖ ≤ u k :=
    fun k w hw ↦ gef_deriv_term_norm_le hC hR1 (mem_ball_zero_iff.mp hw).le k
  have hres := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR0)
    (summable_gef_term ⟨C, N, hC⟩ 0) (mem_ball_zero_iff.mpr (lt_add_one ‖z‖))
  simpa only [gef_def] using hres

/-- Entire complex differentiability of `gef a` for every tempered sequence `a`. -/
theorem differentiable_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) : Differentiable ℂ (gef a) :=
  fun z ↦ (hasDerivAt_gef ha z).differentiableAt

/-- Locally uniform differentiability of `gef a` on open balls for tempered `a`. -/
theorem differentiableOn_gef_ball {a : ℕ → ℂ} (ha : IsTemperedSeq a) (c : ℂ) (r : ℝ) :
    DifferentiableOn ℂ (gef a) (Metric.ball c r) :=
  (differentiable_gef ha).differentiableOn

/-- Real smoothness `ContDiff ℝ (⊤ : ℕ∞)` of `gef a` for every tempered sequence `a`. -/
theorem contDiff_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) :
    ContDiff ℝ (⊤ : ℕ∞) (gef a) :=
  ((differentiable_gef ha).contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ

/-- Termwise first derivative formula for `gef a` on a tempered sequence `a`. -/
theorem deriv_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    deriv (gef a) z =
      ∑' k : ℕ, a k * ((k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) :=
  (hasDerivAt_gef ha z).deriv

private lemma hasDerivAt_natCast_mul_pow_sub_one (k : ℕ) (w : ℂ) :
    HasDerivAt (fun ζ : ℂ ↦ (k : ℂ) * ζ ^ (k - 1))
      ((k : ℂ) * ((k : ℂ) - 1) * w ^ (k - 2)) w := by
  cases k with
  | zero => simp [hasDerivAt_const]
  | succ m =>
    cases m with
    | zero => simp [hasDerivAt_const]
    | succ n =>
      refine ((hasDerivAt_pow (n + 1) w).const_mul ((n + 2 : ℕ) : ℂ)).congr_deriv ?_
      change ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) * w ^ n) =
        ((n + 2 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) - 1) * w ^ n
      push_cast; ring

/-- Termwise second derivative `HasDerivAt` for `deriv (gef a)` on a tempered sequence `a`. -/
theorem hasDerivAt_deriv_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    HasDerivAt (deriv (gef a))
      (∑' k : ℕ, a k * ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) z := by
  rcases ha with ⟨C, N, hC⟩
  let R : ℝ := ‖z‖ + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let u : ℕ → ℝ := fun k ↦ max C 0 * (((k : ℝ) + 1) ^ (N + 2) * R ^ k / Real.sqrt (k.factorial : ℝ))
  have hu : Summable u :=
    (summable_pow_mul_pow_div_sqrt_factorial (N + 2) hR0.le).mul_left (max C 0)
  have hg : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
      HasDerivAt (fun ζ : ℂ ↦
          a k * ((k : ℂ) * ζ ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)))
        (a k * ((k : ℂ) * ((k : ℂ) - 1) * w ^ (k - 2) /
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) w := fun k w _ ↦ by
    have hd := ((hasDerivAt_natCast_mul_pow_sub_one k w).div_const
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)).const_mul (a k)
    convert hd using 1
  have hg' : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
      ‖a k * ((k : ℂ) * ((k : ℂ) - 1) * w ^ (k - 2) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))‖ ≤ u k :=
    fun k w hw ↦ gef_deriv2_term_norm_le hC hR1 (mem_ball_zero_iff.mp hw).le k
  have hres := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR0)
    (summable_gef_deriv_term ⟨C, N, hC⟩ 0) (mem_ball_zero_iff.mpr (lt_add_one ‖z‖))
  have hfun : deriv (gef a) = fun w ↦
      ∑' k : ℕ, a k * ((k : ℂ) * w ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) :=
    funext (deriv_gef ⟨C, N, hC⟩)
  rwa [← hfun] at hres

/-- Termwise second derivative formula for `gef a` on a tempered sequence `a`. -/
theorem deriv_deriv_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    deriv (deriv (gef a)) z =
      ∑' k : ℕ, a k * ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) :=
  (hasDerivAt_deriv_gef ha z).deriv

/-- Chern raising operator applied to `gef a` equals `chernCritFun a` for every tempered
sequence `a`. -/
theorem chernRaise_gef_eq_chernCritFun {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    chernRaise (gef a) z = chernCritFun a z := by
  rw [chernRaise_of_differentiableAt (differentiable_gef ha z), deriv_gef ha z, gef_apply,
    ← tsum_mul_left, ← (summable_gef_deriv_term ha z).tsum_sub
      ((summable_gef_term ha z).mul_left (conj z)), chernCritFun_apply]
  refine tsum_congr fun k ↦ ?_; ring

/-- Real smoothness `ContDiff ℝ (⊤ : ℕ∞)` of `chernRaise (gef a)` for tempered `a`. -/
theorem contDiff_chernRaise_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) :
    ContDiff ℝ (⊤ : ℕ∞) (chernRaise (gef a)) :=
  contDiff_chernRaise (differentiable_gef ha)

/-- Real smoothness `ContDiff ℝ (⊤ : ℕ∞)` of `chernRaise (chernRaise (gef a))` for tempered `a`. -/
theorem contDiff_chernRaise_chernRaise_gef {a : ℕ → ℂ} (ha : IsTemperedSeq a) :
    ContDiff ℝ (⊤ : ℕ∞) (chernRaise (chernRaise (gef a))) := by
  have hF := differentiable_gef ha
  rw [show chernRaise (chernRaise (gef a)) =
      fun z ↦ deriv (deriv (gef a)) z - 2 * conj z * deriv (gef a) z + conj z ^ 2 * gef a z from
    funext fun z ↦ chernRaise_chernRaise_of_differentiable hF z]
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (gef a) := contDiff_gef ha
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv (gef a)) :=
    (hF.deriv.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (gef a))) :=
    (hF.deriv.deriv.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ conj z) := Complex.conjCLE.contDiff
  exact (h2.sub ((contDiff_const.mul hc).mul h1)).add ((hc.pow 2).mul h0)

/-! #### Measurability (Pointwise, Carathéodory, and Joint) -/

private lemma measurable_tsum_complex {α : Type*} [MeasurableSpace α] {u : ℕ → α → ℂ}
    (hu : ∀ k : ℕ, Measurable (u k)) :
    Measurable (fun x : α ↦ ∑' k : ℕ, u k x) := by
  classical
  let S : Set α := {x : α | Summable (fun k : ℕ ↦ u k x)}
  have hS : MeasurableSet S := by
    have heq : S = ⋃ M : ℕ, ⋂ N : ℕ, {x : α | ∑ k ∈ Finset.range N, ‖u k x‖ ≤ (M : ℝ)} := by
      ext x; simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]; rw [← summable_norm_iff]
      refine ⟨fun hx ↦ let ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, ‖u k x‖)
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

private noncomputable def dyadicPt (n : ℕ) (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) / (2 : ℝ) ^ n, (p.2 : ℝ) / (2 : ℝ) ^ n⟩

private noncomputable def dyadicIdx (n : ℕ) (z : ℂ) : ℤ × ℤ :=
  (Int.floor ((2 : ℝ) ^ n * z.re), Int.floor ((2 : ℝ) ^ n * z.im))

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable' fun m ↦ by
    have heq : (Int.floor : ℝ → ℤ) ⁻¹' {m} = Ico (m : ℝ) ((m : ℝ) + 1) := by ext x; simp
    rw [heq]; exact measurableSet_Ico

/-- Carathéodory joint measurability: if `f : α → ℂ → ℂ` is continuous in `z : ℂ` for every
`a : α` and measurable in `a : α` for every `z : ℂ`, then `(a, z) ↦ f a z` is jointly
measurable. -/
theorem measurable_uncurry_of_continuous_of_measurable {α : Type*} [MeasurableSpace α]
    {f : α → ℂ → ℂ} (hcont : ∀ a : α, Continuous (f a))
    (hmeas : ∀ z : ℂ, Measurable (fun a : α ↦ f a z)) :
    Measurable (fun p : α × ℂ ↦ f p.1 p.2) := by
  let approx : ℕ → α × ℂ → ℂ := fun n p ↦ f p.1 (dyadicPt n (dyadicIdx n p.2))
  have hidx_meas : ∀ n : ℕ, Measurable (dyadicIdx n) := fun n ↦
    (measurable_int_floor.comp (measurable_const.mul Complex.measurable_re)).prodMk
      (measurable_int_floor.comp (measurable_const.mul Complex.measurable_im))
  have happrox_meas : ∀ n : ℕ, Measurable (approx n) := fun n s hs ↦ by
    have heq : approx n ⁻¹' s =
        ⋃ q : ℤ × ℤ, ((fun a : α ↦ f a (dyadicPt n q)) ⁻¹' s) ×ˢ (dyadicIdx n ⁻¹' {q}) := by
      ext ⟨a, z⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff, approx]
      exact ⟨fun h ↦ ⟨dyadicIdx n z, h, rfl⟩, fun ⟨_, ha, hq⟩ ↦ hq ▸ ha⟩
    rw [heq]
    exact MeasurableSet.iUnion fun q ↦
      ((hmeas (dyadicPt n q)) hs).prod ((hidx_meas n) (measurableSet_singleton q))
  have hpow_inv : Tendsto (fun n : ℕ ↦ 2 * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).const_mul 2).congr (fun n ↦ by rw [inv_pow])
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ⟨a, z⟩ ↦ ?_)
  refine (hcont a).continuousAt.tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow_inv))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hbound : ∀ t : ℝ,
      |(Int.floor ((2 : ℝ) ^ n * t) : ℝ) / (2 : ℝ) ^ n - t| ≤ ((2 : ℝ) ^ n)⁻¹ := fun t ↦ by
    have hdiv : (Int.floor ((2 : ℝ) ^ n * t) : ℝ) / (2 : ℝ) ^ n - t =
        ((Int.floor ((2 : ℝ) ^ n * t) : ℝ) - (2 : ℝ) ^ n * t) / (2 : ℝ) ^ n := by
      field_simp [h2pos.ne']
    have hfl := Int.floor_le ((2 : ℝ) ^ n * t)
    have hlt := Int.lt_floor_add_one ((2 : ℝ) ^ n * t)
    rw [hdiv, abs_div, abs_of_pos h2pos, div_le_iff₀ h2pos, inv_mul_cancel₀ h2pos.ne', abs_le]
    constructor <;> linarith
  calc ‖dyadicPt n (dyadicIdx n z) - z‖
      ≤ |(dyadicPt n (dyadicIdx n z) - z).re| + |(dyadicPt n (dyadicIdx n z) - z).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ((2 : ℝ) ^ n)⁻¹ + ((2 : ℝ) ^ n)⁻¹ := add_le_add (hbound z.re) (hbound z.im)
    _ = 2 * ((2 : ℝ) ^ n)⁻¹ := by ring

/-- Measurability of `a ↦ whiteNoisePairing a φ` for any fixed sequence `φ : ℕ → ℂ`. -/
theorem measurable_whiteNoisePairing (φ : ℕ → ℂ) :
    Measurable (fun a : ℕ → ℂ ↦ whiteNoisePairing a φ) := by
  simp_rw [whiteNoisePairing_apply]
  exact measurable_tsum_complex fun k ↦ (measurable_pi_apply k).mul measurable_const

/-- Joint measurability of `(a, z) ↦ gef a z` on `(ℕ → ℂ) × ℂ`. -/
theorem measurable_gef_prod : Measurable (fun p : (ℕ → ℂ) × ℂ ↦ gef p.1 p.2) := by
  simp_rw [gef_apply]
  exact measurable_tsum_complex fun k ↦
    (((measurable_pi_apply k).comp measurable_fst).mul (measurable_snd.pow_const k)).div
      measurable_const

/-- Pointwise measurability of `a ↦ gef a z` for every `z : ℂ`. -/
theorem measurable_gef (z : ℂ) : Measurable (fun a : ℕ → ℂ ↦ gef a z) :=
  measurable_gef_prod.comp (measurable_id.prodMk measurable_const)

/-- Joint measurability of `(a, z) ↦ chernCritFun a z` on `(ℕ → ℂ) × ℂ`. -/
theorem measurable_chernCritFun_prod :
    Measurable (fun p : (ℕ → ℂ) × ℂ ↦ chernCritFun p.1 p.2) := by
  simp_rw [chernCritFun_apply]
  exact measurable_tsum_complex fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).mul
      (((measurable_const.mul (measurable_snd.pow_const (k - 1))).sub
        ((Complex.continuous_conj.measurable.comp measurable_snd).mul
          (measurable_snd.pow_const k))).div measurable_const)

/-- Pointwise measurability of `a ↦ chernCritFun a z` for every `z : ℂ`. -/
theorem measurable_chernCritFun (z : ℂ) : Measurable (fun a : ℕ → ℂ ↦ chernCritFun a z) :=
  measurable_chernCritFun_prod.comp (measurable_id.prodMk measurable_const)

/-- Joint measurability of `(a, (x, ξ)) ↦ whiteNoiseStft g a x ξ` on `(ℕ → ℂ) × (ℝ × ℝ)`. -/
theorem measurable_whiteNoiseStft_prod (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Measurable (fun p : (ℕ → ℂ) × (ℝ × ℝ) ↦ whiteNoiseStft g p.1 p.2.1 p.2.2) := by
  simp_rw [whiteNoiseStft_apply]
  exact measurable_tsum_complex fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).mul
      ((Gabor.continuous_stft g (hermiteFunLp k)).measurable.comp measurable_snd)

/-- Pointwise measurability of `a ↦ whiteNoiseStft g a x ξ`. -/
theorem measurable_whiteNoiseStft (g : Lp ℂ 2 (volume : Measure ℝ)) (x ξ : ℝ) :
    Measurable (fun a : ℕ → ℂ ↦ whiteNoiseStft g a x ξ) :=
  (measurable_whiteNoiseStft_prod g).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : ℕ → ℂ ↦ (x, ξ)))

/-- Joint measurability of `(a, z) ↦ whiteNoiseSpectrogram g a z` on `(ℕ → ℂ) × ℂ`. -/
theorem measurable_whiteNoiseSpectrogram_prod (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Measurable (fun p : (ℕ → ℂ) × ℂ ↦ whiteNoiseSpectrogram g p.1 p.2) := by
  simp_rw [whiteNoiseSpectrogram_apply]
  let hcoord : ℂ → ℝ × ℝ := fun z ↦ (z.re / Real.sqrt Real.pi, -z.im / Real.sqrt Real.pi)
  have hhcoord : Measurable hcoord :=
    (Complex.measurable_re.div measurable_const).prodMk
      (Complex.measurable_im.neg.div measurable_const)
  exact ((measurable_whiteNoiseStft_prod g).comp
    (measurable_fst.prodMk (hhcoord.comp measurable_snd))).norm.pow_const 2

/-- Pointwise measurability of `a ↦ whiteNoiseSpectrogram g a z`. -/
theorem measurable_whiteNoiseSpectrogram (g : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Measurable (fun a : ℕ → ℂ ↦ whiteNoiseSpectrogram g a z) :=
  (measurable_whiteNoiseSpectrogram_prod g).comp (measurable_id.prodMk measurable_const)

private lemma measurable_gefDerivSeries_prod :
    Measurable (fun p : (ℕ → ℂ) × ℂ ↦
      ∑' k : ℕ, p.1 k * ((k : ℂ) * p.2 ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) :=
  measurable_tsum_complex fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).mul
      ((measurable_const.mul (measurable_snd.pow_const (k - 1))).div measurable_const)

private lemma measurable_gefDeriv2Series_prod :
    Measurable (fun p : (ℕ → ℂ) × ℂ ↦
      ∑' k : ℕ, p.1 k * ((k : ℂ) * ((k : ℂ) - 1) * p.2 ^ (k - 2) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) :=
  measurable_tsum_complex fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).mul
      ((measurable_const.mul (measurable_snd.pow_const (k - 2))).div measurable_const)

/-- Joint measurability of `(a, z) ↦ deriv (gef a.1) z` on tempered sequences. -/
theorem measurable_deriv_gef_subtype_prod :
    Measurable (fun p : {a : ℕ → ℂ // IsTemperedSeq a} × ℂ ↦ deriv (gef p.1.1) p.2) := by
  rw [show (fun p : {a : ℕ → ℂ // IsTemperedSeq a} × ℂ ↦ deriv (gef p.1.1) p.2) =
      fun p ↦ ∑' k : ℕ, p.1.1 k * ((k : ℂ) * p.2 ^ (k - 1) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) from funext fun p ↦ deriv_gef p.1.2 p.2]
  exact measurable_gefDerivSeries_prod.comp (measurable_subtype_coe.prodMap measurable_id)

/-- Pointwise measurability of `a ↦ deriv (gef a.1) z` on tempered sequences. -/
theorem measurable_deriv_gef_subtype (z : ℂ) :
    Measurable (fun a : {a : ℕ → ℂ // IsTemperedSeq a} ↦ deriv (gef a.1) z) :=
  measurable_deriv_gef_subtype_prod.comp (measurable_id.prodMk measurable_const)

/-- Joint measurability of `(a, z) ↦ deriv (deriv (gef a.1)) z` on tempered sequences. -/
theorem measurable_deriv_deriv_gef_subtype_prod :
    Measurable (fun p : {a : ℕ → ℂ // IsTemperedSeq a} × ℂ ↦ deriv (deriv (gef p.1.1)) p.2) := by
  rw [show (fun p : {a : ℕ → ℂ // IsTemperedSeq a} × ℂ ↦ deriv (deriv (gef p.1.1)) p.2) =
      fun p ↦ ∑' k : ℕ, p.1.1 k * ((k : ℂ) * ((k : ℂ) - 1) * p.2 ^ (k - 2) /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) from
    funext fun p ↦ deriv_deriv_gef p.1.2 p.2]
  exact measurable_gefDeriv2Series_prod.comp (measurable_subtype_coe.prodMap measurable_id)

/-- Pointwise measurability of `a ↦ deriv (deriv (gef a.1)) z` on tempered sequences. -/
theorem measurable_deriv_deriv_gef_subtype (z : ℂ) :
    Measurable (fun a : {a : ℕ → ℂ // IsTemperedSeq a} ↦ deriv (deriv (gef a.1)) z) :=
  measurable_deriv_deriv_gef_subtype_prod.comp (measurable_id.prodMk measurable_const)

/-- Joint measurability of `(a, z) ↦ chernRaise (gef a.1) z` on tempered sequences. -/
theorem measurable_chernRaise_gef_subtype_prod :
    Measurable (fun p : {a : ℕ → ℂ // IsTemperedSeq a} × ℂ ↦ chernRaise (gef p.1.1) p.2) := by
  rw [show (fun p : {a : ℕ → ℂ // IsTemperedSeq a} × ℂ ↦ chernRaise (gef p.1.1) p.2) =
      fun p ↦ chernCritFun p.1.1 p.2 from funext fun p ↦ chernRaise_gef_eq_chernCritFun p.1.2 p.2]
  exact measurable_chernCritFun_prod.comp (measurable_subtype_coe.prodMap measurable_id)

/-- Pointwise measurability of `a ↦ chernRaise (gef a.1) z` on tempered sequences. -/
theorem measurable_chernRaise_gef_subtype (z : ℂ) :
    Measurable (fun a : {a : ℕ → ℂ // IsTemperedSeq a} ↦ chernRaise (gef a.1) z) :=
  measurable_chernRaise_gef_subtype_prod.comp (measurable_id.prodMk measurable_const)

/-- Joint measurability of `(a, z) ↦ chernRaise (chernRaise (gef a.1)) z` on tempered sequences. -/
theorem measurable_chernRaise_chernRaise_gef_subtype_prod :
    Measurable (fun p : {a : ℕ → ℂ // IsTemperedSeq a} × ℂ ↦
      chernRaise (chernRaise (gef p.1.1)) p.2) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun a ↦ (contDiff_chernRaise_chernRaise_gef a.2).continuous)
    fun z ↦ by
      rw [show (fun a : {a : ℕ → ℂ // IsTemperedSeq a} ↦
            chernRaise (chernRaise (gef a.1)) z) =
          fun a ↦ deriv (deriv (gef a.1)) z - 2 * conj z * deriv (gef a.1) z +
            conj z ^ 2 * gef a.1 z from
        funext fun a ↦ chernRaise_chernRaise_of_differentiable (differentiable_gef a.2) z]
      exact ((measurable_deriv_deriv_gef_subtype z).sub
        (measurable_const.mul (measurable_deriv_gef_subtype z))).add
        (measurable_const.mul ((measurable_gef z).comp measurable_subtype_coe))

/-- Pointwise measurability of `a ↦ chernRaise (chernRaise (gef a.1)) z` on tempered sequences. -/
theorem measurable_chernRaise_chernRaise_gef_subtype (z : ℂ) :
    Measurable (fun a : {a : ℕ → ℂ // IsTemperedSeq a} ↦
      chernRaise (chernRaise (gef a.1)) z) :=
  measurable_chernRaise_chernRaise_gef_subtype_prod.comp (measurable_id.prodMk measurable_const)

private lemma ae_isTemperedSeq_prod {μ : Measure ℂ} [SFinite μ] :
    ∀ᵐ p ∂whiteNoiseMeasure.prod μ, IsTemperedSeq p.1 := by
  have hprod : ∀ᵐ p ∂whiteNoiseMeasure.prod μ,
      p ∈ {a : ℕ → ℂ | IsTemperedSeq a} ×ˢ (univ : Set ℂ) :=
    (Measure.ae_prod_iff_ae_ae (μ := whiteNoiseMeasure) (ν := μ)
      (measurableSet_isTemperedSeq.prod MeasurableSet.univ)).2
      (ae_isTemperedSeq_whiteNoiseMeasure.mono fun _ ha ↦
        Eventually.of_forall fun _ ↦ ⟨ha, trivial⟩)
  exact hprod.mono fun _ h ↦ h.1

/-- `a ↦ deriv (gef a) z` is `AEMeasurable` under `whiteNoiseMeasure`. -/
theorem aemeasurable_deriv_gef (z : ℂ) :
    AEMeasurable (fun a : ℕ → ℂ ↦ deriv (gef a) z) whiteNoiseMeasure :=
  (measurable_gefDerivSeries_prod.comp (measurable_id.prodMk measurable_const)).aemeasurable.congr
    (ae_isTemperedSeq_whiteNoiseMeasure.mono fun _ ha ↦ (deriv_gef ha z).symm)

/-- `(a, z) ↦ deriv (gef a) z` is `AEMeasurable` under `whiteNoiseMeasure.prod μ`. -/
theorem aemeasurable_deriv_gef_prod {μ : Measure ℂ} [SFinite μ] :
    AEMeasurable (fun p : (ℕ → ℂ) × ℂ ↦ deriv (gef p.1) p.2) (whiteNoiseMeasure.prod μ) :=
  measurable_gefDerivSeries_prod.aemeasurable.congr
    (ae_isTemperedSeq_prod.mono fun p hp ↦ (deriv_gef hp p.2).symm)

/-- `a ↦ deriv (deriv (gef a)) z` is `AEMeasurable` under `whiteNoiseMeasure`. -/
theorem aemeasurable_deriv_deriv_gef (z : ℂ) :
    AEMeasurable (fun a : ℕ → ℂ ↦ deriv (deriv (gef a)) z) whiteNoiseMeasure :=
  (measurable_gefDeriv2Series_prod.comp (measurable_id.prodMk measurable_const)).aemeasurable.congr
    (ae_isTemperedSeq_whiteNoiseMeasure.mono fun _ ha ↦ (deriv_deriv_gef ha z).symm)

/-- `(a, z) ↦ deriv (deriv (gef a)) z` is `AEMeasurable` under `whiteNoiseMeasure.prod μ`. -/
theorem aemeasurable_deriv_deriv_gef_prod {μ : Measure ℂ} [SFinite μ] :
    AEMeasurable (fun p : (ℕ → ℂ) × ℂ ↦ deriv (deriv (gef p.1)) p.2)
      (whiteNoiseMeasure.prod μ) :=
  measurable_gefDeriv2Series_prod.aemeasurable.congr
    (ae_isTemperedSeq_prod.mono fun p hp ↦ (deriv_deriv_gef hp p.2).symm)

/-- `a ↦ chernRaise (gef a) z` is `AEMeasurable` under `whiteNoiseMeasure`. -/
theorem aemeasurable_chernRaise_gef (z : ℂ) :
    AEMeasurable (fun a : ℕ → ℂ ↦ chernRaise (gef a) z) whiteNoiseMeasure :=
  (measurable_chernCritFun z).aemeasurable.congr
    (ae_isTemperedSeq_whiteNoiseMeasure.mono fun _ ha ↦ (chernRaise_gef_eq_chernCritFun ha z).symm)

/-- `(a, z) ↦ chernRaise (gef a) z` is `AEMeasurable` under `whiteNoiseMeasure.prod μ`. -/
theorem aemeasurable_chernRaise_gef_prod {μ : Measure ℂ} [SFinite μ] :
    AEMeasurable (fun p : (ℕ → ℂ) × ℂ ↦ chernRaise (gef p.1) p.2) (whiteNoiseMeasure.prod μ) :=
  measurable_chernCritFun_prod.aemeasurable.congr
    (ae_isTemperedSeq_prod.mono fun p hp ↦ (chernRaise_gef_eq_chernCritFun hp p.2).symm)

/-- `(a, z) ↦ chernRaise (chernRaise (gef a)) z` is `AEMeasurable` under
`whiteNoiseMeasure.prod μ`. -/
theorem aemeasurable_chernRaise_chernRaise_gef_prod {μ : Measure ℂ} [SFinite μ] :
    AEMeasurable (fun p : (ℕ → ℂ) × ℂ ↦ chernRaise (chernRaise (gef p.1)) p.2)
      (whiteNoiseMeasure.prod μ) := by
  have hm : Measurable (fun p : (ℕ → ℂ) × ℂ ↦
      (∑' k : ℕ, p.1 k * ((k : ℂ) * ((k : ℂ) - 1) * p.2 ^ (k - 2) /
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) -
        2 * conj p.2 * (∑' k : ℕ, p.1 k * ((k : ℂ) * p.2 ^ (k - 1) /
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) +
        conj p.2 ^ 2 * gef p.1 p.2) :=
    (measurable_gefDeriv2Series_prod.sub
      ((measurable_const.mul (Complex.continuous_conj.measurable.comp measurable_snd)).mul
        measurable_gefDerivSeries_prod)).add
      (((Complex.continuous_conj.measurable.comp measurable_snd).pow_const 2).mul
        measurable_gef_prod)
  refine hm.aemeasurable.congr (ae_isTemperedSeq_prod.mono fun p hp ↦ ?_)
  dsimp only
  rw [chernRaise_chernRaise_of_differentiable (differentiable_gef hp) p.2,
    deriv_deriv_gef hp p.2, deriv_gef hp p.2]

/-- `a ↦ chernRaise (chernRaise (gef a)) z` is `AEMeasurable` under `whiteNoiseMeasure`. -/
theorem aemeasurable_chernRaise_chernRaise_gef (z : ℂ) :
    AEMeasurable (fun a : ℕ → ℂ ↦ chernRaise (chernRaise (gef a)) z) whiteNoiseMeasure := by
  have hm : Measurable (fun a : ℕ → ℂ ↦
      (∑' k : ℕ, a k * ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) /
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) -
        2 * conj z * (∑' k : ℕ, a k * ((k : ℂ) * z ^ (k - 1) /
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) +
        conj z ^ 2 * gef a z) :=
    ((measurable_gefDeriv2Series_prod.comp (measurable_id.prodMk measurable_const)).sub
      (measurable_const.mul
        (measurable_gefDerivSeries_prod.comp (measurable_id.prodMk measurable_const)))).add
      (measurable_const.mul (measurable_gef z))
  refine hm.aemeasurable.congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
  dsimp only
  rw [chernRaise_chernRaise_of_differentiable (differentiable_gef ha) z,
    deriv_deriv_gef ha z, deriv_gef ha z]

/-! ### 4. STFT–GEF Identifications -/

private lemma norm_chirp_gauss_mul_sq (z w : ℂ) :
    ‖Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
        ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * w‖ ^ 2 =
      ‖w‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
  have hexp_chirp : ‖Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ))‖ = 1 := by
    rw [show Complex.I * (z.re : ℂ) * (z.im : ℂ) = ((z.re * z.im : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hexp_sq : Real.exp (-‖z‖ ^ 2 / 2) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [norm_mul, norm_mul, hexp_chirp, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hexp_sq, mul_comm]

/-- White-noise STFT with the Gaussian window `hermiteFunLp 0` evaluates to the phase-modulated
Bargmann-weighted GEF `exp(i x ξ) * exp(-‖z‖² / 2) * gef a z`. -/
theorem whiteNoiseStft_hermiteFunZero_eq {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    whiteNoiseStft (hermiteFunLp 0) a (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
        ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * gef a z := by
  rw [whiteNoiseStft_apply]
  have hterm : (fun k : ℕ ↦ a k * Gabor.stft (hermiteFunLp 0) (hermiteFunLp k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)) =
      fun k : ℕ ↦ (Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
          ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ)) *
        (a k * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by
    funext k; rw [stft_hermiteFunZero_hermiteFunLp]; ring
  rw [hterm, ((summable_gef_term ha z).hasSum.mul_left _).tsum_eq, gef_apply]

/-- White-noise spectrogram with the Gaussian window `hermiteFunLp 0` equals the Bargmann-Fock
weighted modulus squared `weightedModSq (gef a) z`. -/
theorem whiteNoiseSpectrogram_hermiteFunZero_eq {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    whiteNoiseSpectrogram (hermiteFunLp 0) a z = weightedModSq (gef a) z := by
  rw [whiteNoiseSpectrogram_apply, whiteNoiseStft_hermiteFunZero_eq ha z,
    norm_chirp_gauss_mul_sq, weightedModSq_apply]

/-- White-noise STFT with the first Hermite window `hermiteFunLp 1` evaluates to the phase-modulated
Bargmann-weighted Chern field `exp(i x ξ) * exp(-‖z‖² / 2) * chernRaise (gef a) z`. -/
theorem whiteNoiseStft_hermiteFunOne_eq {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    whiteNoiseStft (hermiteFunLp 1) a (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi) =
      Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
        ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) * chernRaise (gef a) z := by
  rw [whiteNoiseStft_apply]
  have hterm : (fun k : ℕ ↦ a k * Gabor.stft (hermiteFunLp 1) (hermiteFunLp k)
        (z.re / Real.sqrt Real.pi) (-z.im / Real.sqrt Real.pi)) =
      fun k : ℕ ↦ (Complex.exp (Complex.I * (z.re : ℂ) * (z.im : ℂ)) *
          ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ)) *
        (a k * (((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) /
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) := by
    funext k; rw [stft_hermiteFunOne_hermiteFunLp]; ring
  rw [hterm, ((summable_chernCritFun_term ha z).hasSum.mul_left _).tsum_eq,
    ← chernCritFun_apply, chernRaise_gef_eq_chernCritFun ha z]

/-- White-noise spectrogram with the first Hermite window `hermiteFunLp 1` equals
`weightedModSq (chernRaise (gef a)) z`. -/
theorem whiteNoiseSpectrogram_hermiteFunOne_eq {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    whiteNoiseSpectrogram (hermiteFunLp 1) a z = weightedModSq (chernRaise (gef a)) z := by
  rw [whiteNoiseSpectrogram_apply, whiteNoiseStft_hermiteFunOne_eq ha z,
    norm_chirp_gauss_mul_sq, weightedModSq_apply]

end Papers.arxiv_2210_06721
