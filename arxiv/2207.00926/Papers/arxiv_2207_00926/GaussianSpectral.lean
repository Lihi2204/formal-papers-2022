module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments

import PaperLib.Probability.Concentration.GaussianHolder
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Centered Indicators, Hermite Moments, and Perturbed Covariance Spectral Bounds

This module provides the one-dimensional Hermite moment identities and matrix spectral estimates
supporting the multivariate Gaussian perturbation expansion (`GaussianPerturbation`)
and third- and fourth-order cumulant estimates (`Lemmas 3–4` / `\label{lem-6}`, `\label{lem-5}`
of `Supp.tex`) for `arXiv:2207.00926v1`:

1. **Centered rejection indicators (`centeredInd`)**: measurability, uniform `[-1, 1]` / `[0, 1]`
   bounds, zero mean under `gaussianReal 0 1`, exact Hermite orthogonality
   `∫ x, centeredInd t m x * gHermite k x ∂gaussianReal 0 1 = Ccoef t m k - Ccoef (2 - t) m k`
   for all `k ≥ 1`, and monomial moments up to degree 3.
2. **Spectral and inverse bounds for `perturbMat A r = 1 + r • A`**: uniform Rayleigh-quotient
   enclosure `(1 / 4) (v ⬝ᵥ v) ≤ v ⬝ᵥ (perturbMat A r *ᵥ v) ≤ (7 / 4) (v ⬝ᵥ v)` for
   symmetric `A` with row sums `≤ 3 / 4` (in particular `d ≤ 4` and `|A a b| ≤ 1 / 8`),
   positive definiteness, eigenvalue/determinant lower bound `(1 / 256) ≤ (perturbMat A r).det`,
   inverse quadratic bounds `(4 / 7) (z ⬝ᵥ z) ≤ z ⬝ᵥ (K *ᵥ z)` and
   `(K *ᵥ z) ⬝ᵥ (K *ᵥ z) ≤ 16 (z ⬝ᵥ z)`, Frobenius-norm power bounds for `(K * A)^k`, and trace
   estimates.

## Main declarations

- `Papers.arxiv_2207_00926.centeredInd`: centered test indicator under `gaussianReal 0 1`.
- `Papers.arxiv_2207_00926.integral_centeredInd_eq_zero`,
  `Papers.arxiv_2207_00926.integral_centeredInd_mul_gHermite`.
- `Papers.arxiv_2207_00926.perturbMat`, `Papers.arxiv_2207_00926.frobSq`: perturbed
  correlation family `1 + r • A` and squared Frobenius norm.
- `Papers.arxiv_2207_00926.perturbMat_posDef`, `Papers.arxiv_2207_00926.det_perturbMat_ge`,
  `Papers.arxiv_2207_00926.inv_perturbMat_quad_ge`,
  `Papers.arxiv_2207_00926.inv_perturbMat_mulVec_normSq_le`,
  `Papers.arxiv_2207_00926.frobSq_inv_perturbMat_mul_pow_le`,
  `Papers.arxiv_2207_00926.abs_trace_inv_perturbMat_mul_pow_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2207_00926

/-! ### Centered Rejection Indicators and 1D Hermite / Monomial Moments -/

section CenteredIndicatorMoments

/-- Centered rejection indicator under standard normal noise:
`1(|x + m| > |z_{t/2}|) - xiFun t m`. -/
def centeredInd (t m x : ℝ) : ℝ :=
  (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) - xiFun t m

/-- Definitional equality for `centeredInd`. -/
theorem centeredInd_def (t m x : ℝ) :
    centeredInd t m x = (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) - xiFun t m :=
  rfl

/-- Measurability of `centeredInd t m`. -/
@[fun_prop]
theorem measurable_centeredInd (t m : ℝ) : Measurable (centeredInd t m) :=
  (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    measurable_const measurable_const).sub measurable_const

/-- For `t ∈ (0, 1)`, `|centeredInd t m x| ≤ 1` for all `m, x : ℝ`. -/
theorem abs_centeredInd_le_one {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m x : ℝ) :
    |centeredInd t m x| ≤ 1 := by
  have h1 : 0 ≤ (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) ∧
      (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> constructor <;> norm_num
  have h2 : 0 ≤ xiFun t m ∧ xiFun t m ≤ 1 :=
    ⟨(xiFun_pos t m).le, (xiFun_lt_one ht m).le⟩
  rw [centeredInd_def, abs_le]
  constructor <;> linarith

/-- General absolute bound `|centeredInd t m x| ≤ 3` independent of `t`. -/
private lemma abs_centeredInd_le_three (t m x : ℝ) : |centeredInd t m x| ≤ 3 := by
  have h1 : |if |zQuantile t| < |x + m| then (1 : ℝ) else 0| ≤ 1 := by
    split_ifs <;> norm_num
  have h2 : |xiFun t m| ≤ 2 := by
    rw [xiFun_def]
    have c1 := cdf_nonneg (gaussianReal 0 1) (zQuantile t + m)
    have c2 := cdf_le_one (gaussianReal 0 1) (zQuantile t + m)
    have c3 := cdf_nonneg (gaussianReal 0 1) (zQuantile t - m)
    have c4 := cdf_le_one (gaussianReal 0 1) (zQuantile t - m)
    rw [abs_le]
    constructor <;> linarith [phiCdf_def (zQuantile t + m), phiCdf_def (zQuantile t - m)]
  exact (abs_sub _ _).trans (by linarith)

/-- `centeredInd t m · * gHermite k ·` is integrable under `gaussianReal 0 1`. -/
theorem integrable_centeredInd_mul_gHermite (t m : ℝ) (k : ℕ) :
    Integrable (fun x => centeredInd t m x * gHermite k x) (gaussianReal 0 1) := by
  have hint : Integrable (fun x => 3 * |gHermite k x|) (gaussianReal 0 1) :=
    (integrable_gHermite_gaussianReal k).abs.const_mul 3
  refine hint.mono' ((measurable_centeredInd t m).mul
    (contDiff_gHermite k (n := 0)).continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_centeredInd_le_three t m x) (abs_nonneg _)

/-- `centeredInd t m ·` is integrable under `gaussianReal 0 1`. -/
theorem integrable_centeredInd (t m : ℝ) :
    Integrable (centeredInd t m) (gaussianReal 0 1) := by
  simpa [gHermite_zero] using integrable_centeredInd_mul_gHermite t m 0

/-- Under `gaussianReal 0 1`, `centeredInd t m` has mean zero for `t ∈ (0, 1)`. -/
theorem integral_centeredInd_eq_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : ℝ) :
    ∫ x, centeredInd t m x ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => x + m) = gaussianReal m 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_add_const (μ := 0) (v := 1) m
  have hmeas : Measurable (fun x : ℝ => if |zQuantile t| < |x| then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const
  have hint_ind : ∫ x, (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) ∂gaussianReal 0 1 =
      xiFun t m := by
    have hcomp : ∫ x, (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) ∂gaussianReal 0 1 =
        ∫ y, (if |zQuantile t| < |y| then (1 : ℝ) else 0) ∂gaussianReal m 1 := by
      rw [← hmap, integral_map (by fun_prop) hmeas.aestronglyMeasurable]
    rw [hcomp]
    have _hnull := nullSingletonClass_gaussianReal (μ := m) one_ne_zero
    have hz : zQuantile t < 0 := zQuantile_lt_zero ht
    set c : ℝ := -zQuantile t
    have hset : {x : ℝ | |zQuantile t| < |x|} = Set.Iio (-c) ∪ Set.Ioi c := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, abs_of_neg hz, lt_abs,
        c]
      constructor
      · rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith)]
      · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl h]
    have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2, neg_pos.mpr hz]
    have hfun : (fun x : ℝ => if |zQuantile t| < |x| then (1 : ℝ) else 0) =
        {x : ℝ | |zQuantile t| < |x|}.indicator 1 := by
      ext x; simp [Set.indicator_apply]
    rw [hfun, integral_indicator_one (measurableSet_lt measurable_const continuous_abs.measurable),
      hset, measureReal_union hdisj measurableSet_Ioi]
    have hIio : (gaussianReal m 1).real (Set.Iio (-c)) = phiCdf (zQuantile t - m) := by
      rw [measureReal_congr (Iio_ae_eq_Iic (a := -c)), ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m one_ne_zero (-c)]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one, c, neg_neg, phiCdf_def]
    have hIoi : (gaussianReal m 1).real (Set.Ioi c) = phiCdf (zQuantile t + m) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m one_ne_zero c, phiCdf_def]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one, c]
      congr 2; ring
    rw [hIio, hIoi, xiFun_def, add_comm]
  have hi1 : Integrable (fun x : ℝ => if |zQuantile t| < |x + m| then (1 : ℝ) else 0)
      (gaussianReal 0 1) :=
    Integrable.of_bound (hmeas.comp (measurable_id.add_const m)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  simp_rw [centeredInd_def]
  rw [integral_sub hi1 (integrable_const _), hint_ind, integral_const, probReal_univ, one_smul,
    sub_self]

/-- Helper antiderivative `G n x = -phiPdf x * gHermite n x`, satisfying
`G' n = phiPdf * gHermite (n + 1)`. -/
private def hermiteAnti (n : ℕ) (x : ℝ) : ℝ :=
  -phiPdf x * gHermite n x

private lemma hasDerivAt_hermiteAnti (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteAnti n) (phiPdf x * gHermite (n + 1) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -phiPdf y) (x * phiPdf x) x :=
    ((hasDerivAt_phiPdf x).fun_neg).congr_deriv (by ring)
  have h2 := hasDerivAt_gHermite n x
  refine (h1.mul h2).congr_deriv ?_
  rw [gHermite_succ]
  ring

private lemma tendsto_hermiteAnti_atTop (n : ℕ) :
    Tendsto (hermiteAnti n) atTop (𝓝 0) := by
  have hpow : ∀ j : ℕ, Tendsto (fun x : ℝ => x ^ j * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    intro j
    have hbound : ∀ x : ℝ, 1 ≤ x →
        ‖x ^ j * Real.exp (-(x ^ 2 / 2))‖ ≤
          ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ)) * (x⁻¹) := fun x hx => by
      have hx_pos : 0 < x := by linarith
      have hexp := Real.pow_div_factorial_le_exp (x := x ^ 2 / 2) (by positivity) (j + 1)
      have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := Nat.cast_pos.mpr (j + 1).factorial_pos
      have h1 : (x ^ 2 / 2) ^ (j + 1) * Real.exp (-(x ^ 2 / 2)) ≤ ((j + 1).factorial : ℝ) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have := mul_le_mul_of_nonneg_right hexp hfac_pos.le
        rw [div_mul_cancel₀ _ hfac_pos.ne'] at this
        linarith
      have hpow_le : x ^ (j + 1) ≤ (x ^ 2) ^ (j + 1) :=
        pow_le_pow_left₀ hx_pos.le (by nlinarith) (j + 1)
      have h2 : x ^ (j + 1) * Real.exp (-(x ^ 2 / 2)) ≤
          (2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ) := by
        calc x ^ (j + 1) * Real.exp (-(x ^ 2 / 2))
            ≤ (x ^ 2) ^ (j + 1) * Real.exp (-(x ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
          _ = (2 : ℝ) ^ (j + 1) * ((x ^ 2 / 2) ^ (j + 1) * Real.exp (-(x ^ 2 / 2))) := by
              rw [div_pow]; field_simp
          _ ≤ (2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx_pos, abs_of_pos (Real.exp_pos _)]
      calc x ^ j * Real.exp (-(x ^ 2 / 2))
          = (x ^ j * (x * x⁻¹)) * Real.exp (-(x ^ 2 / 2)) := by
            rw [mul_inv_cancel₀ hx_pos.ne', mul_one]
        _ = (x ^ (j + 1) * Real.exp (-(x ^ 2 / 2))) * x⁻¹ := by rw [pow_succ]; ring
        _ ≤ ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ)) * x⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hx_pos.le)
    have hlim : Tendsto (fun x : ℝ =>
        ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ)) * x⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
        ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg (by linarith) j) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      calc x ^ j * Real.exp (-(x ^ 2 / 2))
          ≤ |x ^ j * Real.exp (-(x ^ 2 / 2))| := le_abs_self _
        _ = ‖x ^ j * Real.exp (-(x ^ 2 / 2))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ)) * x⁻¹ := hbound x hx
  have haeval : ∀ x : ℝ, hermiteAnti n x =
      -((Real.sqrt (2 * Real.pi))⁻¹ *
        ∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
          ((Polynomial.hermite n).coeff j : ℝ) * (x ^ j * Real.exp (-(x ^ 2 / 2)))) := by
    intro x
    rw [hermiteAnti, phiPdf_eq, gHermite_def, Polynomial.aeval_eq_sum_range]
    simp only [Algebra.smul_def, eq_intCast]
    rw [neg_mul, mul_assoc]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
      ((Polynomial.hermite n).coeff j : ℝ) * (x ^ j * Real.exp (-(x ^ 2 / 2)))) atTop (𝓝 0) :=
    Finset.induction_on (Finset.range ((Polynomial.hermite n).natDegree + 1))
      (by simp) fun j s hjs ih => by
        simpa [Finset.sum_insert hjs] using ((hpow j).const_mul _).add ih
  simpa [funext haeval] using (hsum.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)).neg

private lemma tendsto_hermiteAnti_atBot (n : ℕ) :
    Tendsto (hermiteAnti n) atBot (𝓝 0) := by
  have h := ((tendsto_hermiteAnti_atTop n).comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ n)
  refine (by simpa using h : Tendsto (fun x => (-1 : ℝ) ^ n * hermiteAnti n (-x)) atBot (𝓝 0)).congr
    fun x => ?_
  simp only [hermiteAnti, phiPdf_neg, gHermite_neg]
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-phiPdf x * gHermite n x) * hpow

/-- Exact Hermite moment of `centeredInd t m` under `gaussianReal 0 1` for every `k ≥ 1`:
`∫ x, centeredInd t m x * gHermite k x ∂gaussianReal 0 1 = Ccoef t m k - Ccoef (2 - t) m k`. -/
theorem integral_centeredInd_mul_gHermite {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, centeredInd t m x * gHermite k x ∂gaussianReal 0 1 =
      Ccoef t m k - Ccoef (2 - t) m k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz : zQuantile t < 0 := zQuantile_lt_zero ht
  have habs_z : |zQuantile t| = -zQuantile t := abs_of_neg hz
  let a : ℝ := zQuantile t - m
  let b : ℝ := -zQuantile t - m
  have hab : a < b := by dsimp [a, b]; linarith
  have hsplit_ind : ∀ x : ℝ, (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) =
      (Iio a).indicator 1 x + (Ioi b).indicator 1 x := fun x => by
    have hiff : |zQuantile t| < |x + m| ↔ x < a ∨ b < x := by
      rw [habs_z, lt_abs]
      have h1 : -zQuantile t < -(x + m) ↔ x < a := by
        dsimp [a]; constructor <;> intro h <;> linarith
      have h2 : -zQuantile t < x + m ↔ b < x := by
        dsimp [b]; constructor <;> intro h <;> linarith
      rw [h1, h2, or_comm]
    by_cases h1 : x < a
    · have h2 : ¬ b < x := fun h => h.not_gt (h1.trans hab)
      simp [hiff.mpr (Or.inl h1), h1, h2]
    · by_cases h2 : b < x
      · simp [hiff.mpr (Or.inr h2), h1, h2]
      · have hnot : ¬ (|zQuantile t| < |x + m|) := fun h => by
          rcases hiff.mp h with h' | h' <;> contradiction
        simp [hnot, h1, h2]
  have hind_mul_int : Integrable (fun x : ℝ => phiPdf x * gHermite (n + 1) x) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp (integrable_gHermite_gaussianReal (n + 1))
    simpa [phiPdf_def, smul_eq_mul] using h
  have hsub_zero : ∫ x, xiFun t m * gHermite (n + 1) x ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_gHermite_gaussianReal (Nat.succ_pos n), mul_zero]
  have hi1 : Integrable (fun x => (if |zQuantile t| < |x + m| then (1 : ℝ) else 0) *
      gHermite (n + 1) x) (gaussianReal 0 1) := by
    have hmeas : Measurable (fun x : ℝ => if |zQuantile t| < |x + m| then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        measurable_const measurable_const
    refine (integrable_gHermite_gaussianReal (n + 1)).abs.mono'
      (hmeas.mul (contDiff_gHermite (n + 1) (n := 0)).continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb : |if |zQuantile t| < |x + m| then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hi2 : Integrable (fun x => xiFun t m * gHermite (n + 1) x) (gaussianReal 0 1) :=
    (integrable_gHermite_gaussianReal (n + 1)).const_mul _
  simp_rw [centeredInd_def, sub_mul]
  rw [integral_sub hi1 hi2, hsub_zero, sub_zero,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq_sum : (fun x : ℝ => gaussianPDFReal 0 1 x •
        ((if |zQuantile t| < |x + m| then (1 : ℝ) else 0) * gHermite (n + 1) x)) =
      fun x : ℝ => (Iio a).indicator (fun y => phiPdf y * gHermite (n + 1) y) x +
        (Ioi b).indicator (fun y => phiPdf y * gHermite (n + 1) y) x := by
    ext x
    rw [hsplit_ind x, smul_eq_mul, ← phiPdf_def]
    by_cases hx1 : x ∈ Iio a <;> by_cases hx2 : x ∈ Ioi b
    · exfalso; exact absurd (hx1.trans_le (hab.le.trans hx2.le)) (lt_irrefl x)
    · simp only [hx1, hx2, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        Pi.one_apply, add_zero, one_mul, mul_comm (phiPdf x)]
    · simp only [hx1, hx2, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        Pi.one_apply, zero_add, one_mul, mul_comm (phiPdf x)]
    · simp [hx1, hx2]
  rw [heq_sum, integral_add (hind_mul_int.indicator measurableSet_Iio)
      (hind_mul_int.indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi]
  have hint_left : ∫ x in Iio a, phiPdf x * gHermite (n + 1) x = hermiteAnti n a := by
    rw [← integral_Iic_eq_integral_Iio]
    simpa [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' (a := a)
      (fun y _ => hasDerivAt_hermiteAnti n y) hind_mul_int.integrableOn
      (tendsto_hermiteAnti_atBot n)
  have hint_right : ∫ x in Ioi b, phiPdf x * gHermite (n + 1) x = -hermiteAnti n b := by
    simpa [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := b)
      (fun y _ => hasDerivAt_hermiteAnti n y) hind_mul_int.integrableOn
      (tendsto_hermiteAnti_atTop n)
  rw [hint_left, hint_right, hermiteAnti, hermiteAnti, Ccoef_succ, Ccoef_succ]
  have hq2 : (gaussianReal 0 1).quantile ((2 - t) / 2) = -zQuantile t := by
    rw [show (2 - t) / 2 = 1 - t / 2 by ring]
    exact quantile_gaussianReal_zero_one_one_sub ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [a, b, ← zQuantile_def, ← phiPdf_def, hq2]
  ring

/-- First monomial moment:
`∫ x, centeredInd t m x * x ∂gaussianReal 0 1 = Ccoef t m 1 - Ccoef (2 - t) m 1`. -/
theorem integral_centeredInd_mul_id {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : ℝ) :
    ∫ x, centeredInd t m x * x ∂gaussianReal 0 1 = Ccoef t m 1 - Ccoef (2 - t) m 1 := by
  simpa [gHermite_one] using integral_centeredInd_mul_gHermite ht m (k := 1) le_rfl

/-- Second monomial moment:
`∫ x, centeredInd t m x * x ^ 2 ∂gaussianReal 0 1 = Ccoef t m 2 - Ccoef (2 - t) m 2`. -/
theorem integral_centeredInd_mul_sq {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : ℝ) :
    ∫ x, centeredInd t m x * x ^ 2 ∂gaussianReal 0 1 = Ccoef t m 2 - Ccoef (2 - t) m 2 := by
  have heq : (fun x : ℝ => centeredInd t m x * x ^ 2) =
      fun x => centeredInd t m x * gHermite 2 x + centeredInd t m x := by
    ext x; rw [gHermite_two]; ring
  rw [heq, integral_add (integrable_centeredInd_mul_gHermite t m 2) (integrable_centeredInd t m),
    integral_centeredInd_eq_zero ht m, add_zero]
  exact integral_centeredInd_mul_gHermite ht m (k := 2) (by decide)

/-- Third monomial moment:
`∫ x, centeredInd t m x * x ^ 3 ∂gaussianReal 0 1 = (Ccoef t m 3 - Ccoef (2 - t) m 3) +
3 * (Ccoef t m 1 - Ccoef (2 - t) m 1)`. -/
theorem integral_centeredInd_mul_cube {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : ℝ) :
    ∫ x, centeredInd t m x * x ^ 3 ∂gaussianReal 0 1 =
      (Ccoef t m 3 - Ccoef (2 - t) m 3) + 3 * (Ccoef t m 1 - Ccoef (2 - t) m 1) := by
  have heq : (fun x : ℝ => centeredInd t m x * x ^ 3) =
      fun x => centeredInd t m x * gHermite 3 x + 3 * (centeredInd t m x * gHermite 1 x) := by
    ext x; rw [gHermite_three, gHermite_one]; ring
  rw [heq, integral_add (integrable_centeredInd_mul_gHermite t m 3)
      ((integrable_centeredInd_mul_gHermite t m 1).const_mul 3),
    integral_const_mul,
    integral_centeredInd_mul_gHermite ht m (k := 3) (by decide),
    integral_centeredInd_mul_gHermite ht m (k := 1) le_rfl]

/-- Uniform bound on `|Ccoef t m k - Ccoef (2 - t) m k|` for `k ≥ 1`, independent of `t` and `m`. -/
theorem abs_Ccoef_diff_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t m : ℝ, |Ccoef t m k - Ccoef (2 - t) m k| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := abs_Ccoef_succ_le hk
  refine ⟨2 * M, by positivity, fun t m => ?_⟩
  exact (abs_sub _ _).trans ((add_le_add (hM t m) (hM (2 - t) m)).trans_eq (two_mul M).symm)

end CenteredIndicatorMoments

/-! ### Spectral, Inverse, Determinant, and Frobenius Bounds for Perturbed Correlation Matrices -/

section PerturbMatSpectral

variable {d : ℕ}

/-- Linear correlation-perturbation family `1 + r • A`. -/
def perturbMat (A : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + r • A

/-- Definitional equality for `perturbMat`. -/
theorem perturbMat_def (A : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    perturbMat A r = 1 + r • A :=
  rfl

/-- At `r = 0`, `perturbMat A 0 = 1`. -/
@[simp]
theorem perturbMat_zero (A : Matrix (Fin d) (Fin d) ℝ) : perturbMat A 0 = 1 := by
  simp [perturbMat]

/-- Squared Frobenius norm `∑ a, ∑ b, M a b ^ 2` of a real `d × d` matrix. -/
def frobSq (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ a, ∑ b, M a b ^ 2

/-- Definitional equality for `frobSq`. -/
theorem frobSq_def (M : Matrix (Fin d) (Fin d) ℝ) :
    frobSq M = ∑ a, ∑ b, M a b ^ 2 :=
  rfl

/-- `0 ≤ frobSq M`. -/
theorem frobSq_nonneg (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Entry-sum bound `∑ b, |A a b| ≤ 3 / 4` from `d ≤ 4`, `A a a = 0`, and `|A a b| ≤ 1 / 8`. -/
theorem rowSum_le_three_fourths (hd : d ≤ 4) {A : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ a, A a a = 0) (hentry : ∀ a b, |A a b| ≤ 1 / 8) (a : Fin d) :
    ∑ b, |A a b| ≤ 3 / 4 := by
  have h1 : ∀ b : Fin d, |A a b| ≤ if b = a then 0 else (1 / 8 : ℝ) := fun b => by
    split_ifs with hb
    · subst hb; simp [hdiag]
    · exact hentry a b
  calc ∑ b, |A a b|
      ≤ ∑ b : Fin d, if b = a then (0 : ℝ) else 1 / 8 := Finset.sum_le_sum fun b _ => h1 b
    _ ≤ ∑ _b : Fin d, (1 / 8 : ℝ) := Finset.sum_le_sum fun b _ => by split_ifs <;> norm_num
    _ = (d : ℝ) * (1 / 8 : ℝ) := by simp
    _ ≤ 4 * (1 / 8 : ℝ) := by
      have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
      linarith
    _ ≤ 3 / 4 := by norm_num

/-- `perturbMat A r` is Hermitian whenever `A` is Hermitian. -/
theorem perturbMat_isHermitian {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (r : ℝ) :
    (perturbMat A r).IsHermitian :=
  Matrix.isHermitian_one.add (Matrix.IsHermitian.smul hA (isSelfAdjoint_iff.mpr (star_trivial r)))

/-- Rayleigh-quotient enclosure for `perturbMat A r` when `A.IsHermitian`,
`∀ a, ∑ b, |A a b| ≤ 3 / 4`, and `r ∈ [-1, 1]`:
`(1 / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (perturbMat A r *ᵥ v) ≤ (7 / 4) * (v ⬝ᵥ v)`. -/
theorem perturbMat_rayleigh_bounds {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (v : Fin d → ℝ) :
    (1 / 4 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (perturbMat A r *ᵥ v) ∧
      v ⬝ᵥ (perturbMat A r *ᵥ v) ≤ (7 / 4 : ℝ) * (v ⬝ᵥ v) := by
  have hr_abs : |r| ≤ 1 := abs_le.mpr hr
  have hrow_r : ∀ a, ∑ b, |(r • A) a b| ≤ 3 / 4 := fun a => by
    calc ∑ b, |(r • A) a b| = |r| * ∑ b, |A a b| := by
          simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
      _ ≤ 1 * (3 / 4 : ℝ) :=
          mul_le_mul hr_abs (hrow a) (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
      _ = 3 / 4 := one_mul _
  have hrow_nr : ∀ a, ∑ b, |((-r) • A) a b| ≤ 3 / 4 := fun a => by
    simpa [neg_smul, abs_neg] using hrow_r a
  have hpos1 := Matrix.posSemidef_smul_one_sub_of_rowSum_le
    (Matrix.IsHermitian.smul hA (isSelfAdjoint_iff.mpr (star_trivial r))) hrow_r
  have hpos2 := Matrix.posSemidef_smul_one_sub_of_rowSum_le
    (Matrix.IsHermitian.smul hA (isSelfAdjoint_iff.mpr (star_trivial (-r)))) hrow_nr
  have hq1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos1).2 v
  have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos2).2 v
  simp only [star_trivial] at hq1 hq2
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hq1 hq2
  rw [perturbMat_def, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
  rw [neg_smul, Matrix.neg_mulVec, dotProduct_neg] at hq2
  constructor <;> linarith

/-- `perturbMat A r` is positive definite for `r ∈ [-1, 1]`. -/
theorem perturbMat_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    (perturbMat A r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (perturbMat_isHermitian hA r) fun v hv => ?_
  have hv_ne : ∃ a, v a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨a₀, ha₀⟩ := hv_ne
  have hvv : 0 < v ⬝ᵥ v := by
    rw [dotProduct]
    exact Finset.sum_pos' (fun a _ => mul_self_nonneg (v a))
      ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩
  exact lt_of_lt_of_le (mul_pos (by norm_num) hvv)
    (perturbMat_rayleigh_bounds hA hrow hr v).1

/-- For `d ≤ 4`, `(1 / 256 : ℝ) ≤ (perturbMat A r).det` for `r ∈ [-1, 1]`. -/
theorem det_perturbMat_ge (hd : d ≤ 4) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 256 : ℝ) ≤ (perturbMat A r).det := by
  have hS := perturbMat_isHermitian hA r
  have heig : ∀ i : Fin d, (1 / 4 : ℝ) ≤ hS.eigenvalues i := fun i => by
    rw [hS.eigenvalues_eq i]
    have hv_norm : (hS.eigenvectorBasis i : Fin d → ℝ) ⬝ᵥ
        (hS.eigenvectorBasis i : Fin d → ℝ) = 1 := by
      have hn : ‖hS.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hS.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hn
      simpa [dotProduct, sq] using hn
    have hlow := (perturbMat_rayleigh_bounds hA hrow hr (hS.eigenvectorBasis i)).1
    rw [hv_norm, mul_one] at hlow
    simpa only [star_trivial, RCLike.re_to_real] using hlow
  have hprod : (1 / 4 : ℝ) ^ d ≤ ∏ i : Fin d, hS.eigenvalues i := by
    calc (1 / 4 : ℝ) ^ d = ∏ _i : Fin d, (1 / 4 : ℝ) := by simp
      _ ≤ ∏ i : Fin d, hS.eigenvalues i :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => heig i
  have hpow : (1 / 256 : ℝ) ≤ (1 / 4 : ℝ) ^ d := by
    calc (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ 4 := by norm_num
      _ ≤ (1 / 4 : ℝ) ^ d := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  rw [hS.det_eq_prod_eigenvalues]
  exact hpow.trans hprod

/-- Inverse norm-squared bound:
`((perturbMat A r)⁻¹ *ᵥ z) ⬝ᵥ ((perturbMat A r)⁻¹ *ᵥ z) ≤ 16 * (z ⬝ᵥ z)`. -/
theorem inv_perturbMat_mulVec_normSq_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (z : Fin d → ℝ) :
    ((perturbMat A r)⁻¹ *ᵥ z) ⬝ᵥ ((perturbMat A r)⁻¹ *ᵥ z) ≤ 16 * (z ⬝ᵥ z) := by
  set S := perturbMat A r
  set K := S⁻¹
  set w := K *ᵥ z
  have hS_pd := perturbMat_posDef hA hrow hr
  have hunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hSw : S *ᵥ w = z := by
    rw [show w = K *ᵥ z from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit,
      Matrix.one_mulVec]
  have hlow : (1 / 4 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ z := by
    have h := (perturbMat_rayleigh_bounds hA hrow hr w).1
    rwa [hSw] at h
  have hcs : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ w) * (z ⬝ᵥ z) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w z
  have hww_nn : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hzz_nn : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases hww_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; linarith
  · have hsq : (1 / 16 : ℝ) * (w ⬝ᵥ w) ^ 2 ≤ (w ⬝ᵥ z) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlow 2
      linarith
    have hmul : (w ⬝ᵥ w) * (w ⬝ᵥ w) ≤ (w ⬝ᵥ w) * (16 * (z ⬝ᵥ z)) := by linarith
    exact (mul_le_mul_iff_right₀ hpos).mp hmul

/-- Inverse quadratic lower bound: `(4 / 7 : ℝ) * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((perturbMat A r)⁻¹ *ᵥ z)`. -/
theorem inv_perturbMat_quad_ge {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (z : Fin d → ℝ) :
    (4 / 7 : ℝ) * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((perturbMat A r)⁻¹ *ᵥ z) := by
  set S := perturbMat A r
  set K := S⁻¹
  set w := K *ᵥ z
  have hS_pd := perturbMat_posDef hA hrow hr
  have hunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hSw : S *ᵥ w = z := by
    rw [show w = K *ᵥ z from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit,
      Matrix.one_mulVec]
  have hS_symm := perturbMat_isHermitian hA r
  have hwSz : w ⬝ᵥ (S *ᵥ z) = z ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Sᵀ = S from by simpa using hS_symm.eq, hSw]
  have hnonneg : 0 ≤ (w - (4 / 7 : ℝ) • z) ⬝ᵥ (S *ᵥ (w - (4 / 7 : ℝ) • z)) :=
    (perturbMat_rayleigh_bounds hA hrow hr (w - (4 / 7 : ℝ) • z)).1.trans'
      (mul_nonneg (by norm_num) (by
        simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  have hexp : (w - (4 / 7 : ℝ) • z) ⬝ᵥ (S *ᵥ (w - (4 / 7 : ℝ) • z)) =
      z ⬝ᵥ w - (8 / 7 : ℝ) * (z ⬝ᵥ z) + (16 / 49 : ℝ) * (z ⬝ᵥ (S *ᵥ z)) := by
    simp_rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hSw, hwSz, dotProduct_comm w z]
    ring
  have hup := (perturbMat_rayleigh_bounds hA hrow hr z).2
  linarith

/-- Matrix-vector norm bound via `frobSq`: `(M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ frobSq M * (v ⬝ᵥ v)`. -/
theorem mulVec_normSq_le_frobSq (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ frobSq M * (v ⬝ᵥ v) := by
  simp only [dotProduct, frobSq_def]
  calc ∑ a : Fin d, (M *ᵥ v) a * (M *ᵥ v) a
      = ∑ a : Fin d, (∑ b, M a b * v b) ^ 2 :=
        Finset.sum_congr rfl fun a _ => (sq ((M *ᵥ v) a)).symm
    _ ≤ ∑ a : Fin d, (∑ b, M a b ^ 2) * (∑ b, v b ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M a) v
    _ = (∑ a : Fin d, ∑ b, M a b ^ 2) * (∑ b, v b * v b) := by
        rw [← Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun b _ => sq (v b)

/-- Submultiplicativity of `frobSq`: `frobSq (M * N) ≤ frobSq M * frobSq N`. -/
theorem frobSq_mul_le (M N : Matrix (Fin d) (Fin d) ℝ) :
    frobSq (M * N) ≤ frobSq M * frobSq N := by
  have hcol : ∀ c : Fin d, (∑ a : Fin d, (M * N) a c ^ 2) ≤
      frobSq M * ∑ b : Fin d, N b c ^ 2 := fun c => by
    have hv := mulVec_normSq_le_frobSq M (fun b => N b c)
    have hlhs : (M *ᵥ fun b => N b c) ⬝ᵥ (M *ᵥ fun b => N b c) =
        ∑ a : Fin d, (M * N) a c ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => (sq _).symm
    have hrhs : (fun b : Fin d => N b c) ⬝ᵥ (fun b : Fin d => N b c) =
        ∑ b : Fin d, N b c ^ 2 := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun b _ => (sq _).symm
    rwa [hlhs, hrhs] at hv
  calc frobSq (M * N) = ∑ c : Fin d, ∑ a : Fin d, (M * N) a c ^ 2 := Finset.sum_comm
    _ ≤ ∑ c : Fin d, frobSq M * ∑ b : Fin d, N b c ^ 2 :=
        Finset.sum_le_sum fun c _ => hcol c
    _ = frobSq M * ∑ c : Fin d, ∑ b : Fin d, N b c ^ 2 := by rw [← Finset.mul_sum]
    _ = frobSq M * frobSq N := by
        congr 1
        exact Finset.sum_comm

/-- Squared trace bound: `(M.trace) ^ 2 ≤ d * frobSq M`. -/
theorem sq_trace_le_frobSq (M : Matrix (Fin d) (Fin d) ℝ) :
    M.trace ^ 2 ≤ (d : ℝ) * frobSq M := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun a => M a a)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hdiag : ∑ a : Fin d, M a a ^ 2 ≤ frobSq M := by
    rw [frobSq_def]
    refine Finset.sum_le_sum fun a _ => ?_
    exact Finset.single_le_sum (fun b _ => sq_nonneg (M a b)) (Finset.mem_univ a)
  calc M.trace ^ 2 = (∑ a : Fin d, M a a) ^ 2 := rfl
    _ ≤ (d : ℝ) * ∑ a : Fin d, M a a ^ 2 := hcs
    _ ≤ (d : ℝ) * frobSq M := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d)

/-- Column-wise Frobenius amplification bound for left multiplication by `(perturbMat A r)⁻¹`:
`frobSq ((perturbMat A r)⁻¹ * M) ≤ 16 * frobSq M`. -/
theorem frobSq_inv_perturbMat_mul_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    frobSq ((perturbMat A r)⁻¹ * M) ≤ 16 * frobSq M := by
  have hcol : ∀ c : Fin d, (∑ a : Fin d, ((perturbMat A r)⁻¹ * M) a c ^ 2) ≤
      16 * ∑ b : Fin d, M b c ^ 2 := fun c => by
    have hv := inv_perturbMat_mulVec_normSq_le hA hrow hr (fun b => M b c)
    have hlhs : ((perturbMat A r)⁻¹ *ᵥ fun b => M b c) ⬝ᵥ
        ((perturbMat A r)⁻¹ *ᵥ fun b => M b c) =
        ∑ a : Fin d, ((perturbMat A r)⁻¹ * M) a c ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => (sq _).symm
    have hrhs : (fun b : Fin d => M b c) ⬝ᵥ (fun b : Fin d => M b c) =
        ∑ b : Fin d, M b c ^ 2 := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun b _ => (sq _).symm
    rwa [hlhs, hrhs] at hv
  calc frobSq ((perturbMat A r)⁻¹ * M)
      = ∑ c : Fin d, ∑ a : Fin d, ((perturbMat A r)⁻¹ * M) a c ^ 2 := Finset.sum_comm
    _ ≤ ∑ c : Fin d, 16 * ∑ b : Fin d, M b c ^ 2 := Finset.sum_le_sum fun c _ => hcol c
    _ = 16 * ∑ c : Fin d, ∑ b : Fin d, M b c ^ 2 := by rw [← Finset.mul_sum]
    _ = 16 * frobSq M := by congr 1; exact Finset.sum_comm

/-- Frobenius bound for powers `((perturbMat A r)⁻¹ * A) ^ k` (`1 ≤ k`). -/
theorem frobSq_inv_perturbMat_mul_pow_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    frobSq (((perturbMat A r)⁻¹ * A) ^ k) ≤ (16 * frobSq A) ^ k * max 1 (d : ℝ) := by
  induction k with
  | zero =>
    have hf1 : frobSq (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) := by
      rw [frobSq_def]
      have hrow1 : ∀ a : Fin d, (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) a b ^ 2) = 1 :=
        fun a => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba.symm]
          · simp
      simp [hrow1]
    rw [pow_zero, pow_zero, one_mul, hf1]
    exact le_max_right 1 (d : ℝ)
  | succ m ih =>
    have hm_nn : 0 ≤ frobSq (((perturbMat A r)⁻¹ * A) ^ m) := frobSq_nonneg _
    have hKA : frobSq ((perturbMat A r)⁻¹ * A) ≤ 16 * frobSq A :=
      frobSq_inv_perturbMat_mul_le hA hrow hr A
    calc frobSq (((perturbMat A r)⁻¹ * A) ^ (m + 1))
        = frobSq (((perturbMat A r)⁻¹ * A) ^ m * ((perturbMat A r)⁻¹ * A)) := by rw [pow_succ]
      _ ≤ frobSq (((perturbMat A r)⁻¹ * A) ^ m) * frobSq ((perturbMat A r)⁻¹ * A) :=
          frobSq_mul_le _ _
      _ ≤ ((16 * frobSq A) ^ m * max 1 (d : ℝ)) * (16 * frobSq A) :=
          mul_le_mul ih hKA (frobSq_nonneg _)
            (mul_nonneg (pow_nonneg (by positivity [frobSq_nonneg A]) m) (by positivity))
      _ = (16 * frobSq A) ^ (m + 1) * max 1 (d : ℝ) := by rw [pow_succ]; ring

/-- Direct Frobenius bound for `1 ≤ k` without the `d` factor:
`frobSq (((perturbMat A r)⁻¹ * A) ^ k) ≤ (16 * frobSq A) ^ k`. -/
theorem frobSq_inv_perturbMat_mul_pow_le_of_pos {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {k : ℕ}
    (hk : 1 ≤ k) :
    frobSq (((perturbMat A r)⁻¹ * A) ^ k) ≤ (16 * frobSq A) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using frobSq_inv_perturbMat_mul_le hA hrow hr A
  | succ m ih =>
    have ih' := ih (Nat.le_add_left 1 m)
    calc frobSq (((perturbMat A r)⁻¹ * A) ^ (m + 1 + 1))
        = frobSq (((perturbMat A r)⁻¹ * A) ^ (m + 1) * ((perturbMat A r)⁻¹ * A)) := by
          rw [pow_succ]
      _ ≤ frobSq (((perturbMat A r)⁻¹ * A) ^ (m + 1)) * frobSq ((perturbMat A r)⁻¹ * A) :=
          frobSq_mul_le _ _
      _ ≤ (16 * frobSq A) ^ (m + 1) * (16 * frobSq A) :=
          mul_le_mul ih' (frobSq_inv_perturbMat_mul_le hA hrow hr A) (frobSq_nonneg _)
            (pow_nonneg (mul_nonneg (by norm_num) (frobSq_nonneg A)) _)
      _ = (16 * frobSq A) ^ (m + 1 + 1) := by rw [pow_succ _ (m + 1)]

/-- Trace bound for `1 ≤ k`:
`|(((perturbMat A r)⁻¹ * A) ^ k).trace| ≤ Real.sqrt d * (4 * Real.sqrt (frobSq A)) ^ k`. -/
theorem abs_trace_inv_perturbMat_mul_pow_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {k : ℕ}
    (hk : 1 ≤ k) :
    |(((perturbMat A r)⁻¹ * A) ^ k).trace| ≤
      Real.sqrt d * (4 * Real.sqrt (frobSq A)) ^ k := by
  set M := ((perturbMat A r)⁻¹ * A) ^ k
  have htr : M.trace ^ 2 ≤ (d : ℝ) * (16 * frobSq A) ^ k :=
    (sq_trace_le_frobSq M).trans
      (mul_le_mul_of_nonneg_left (frobSq_inv_perturbMat_mul_pow_le_of_pos hA hrow hr hk)
        (Nat.cast_nonneg d))
  have hrhs : (d : ℝ) * (16 * frobSq A) ^ k =
      (Real.sqrt d * (4 * Real.sqrt (frobSq A)) ^ k) ^ 2 := by
    conv_rhs =>
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← pow_mul, mul_comm k 2, pow_mul, mul_pow,
        Real.sq_sqrt (frobSq_nonneg A)]
    norm_num
  rw [hrhs] at htr
  exact abs_le.mpr (abs_le_of_sq_le_sq' htr (by positivity))

/-- Quadratic form bound for `((perturbMat A r)⁻¹ * A) ^ k * (perturbMat A r)⁻¹`:
`|z ⬝ᵥ ((((perturbMat A r)⁻¹ * A) ^ k * (perturbMat A r)⁻¹) *ᵥ z)| ≤
4 * (4 * Real.sqrt (frobSq A)) ^ k * (z ⬝ᵥ z)`. -/
theorem abs_quad_inv_perturbMat_mul_pow_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {k : ℕ}
    (hk : 1 ≤ k) (z : Fin d → ℝ) :
    |z ⬝ᵥ ((((perturbMat A r)⁻¹ * A) ^ k * (perturbMat A r)⁻¹) *ᵥ z)| ≤
      4 * (4 * Real.sqrt (frobSq A)) ^ k * (z ⬝ᵥ z) := by
  set K := (perturbMat A r)⁻¹
  set M := (K * A) ^ k
  set w := M *ᵥ (K *ᵥ z)
  have hmul : (M * K) *ᵥ z = w := (Matrix.mulVec_mulVec z M K).symm
  have hcs : (z ⬝ᵥ w) ^ 2 ≤ (z ⬝ᵥ z) * (w ⬝ᵥ w) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z w
  have hw_le : w ⬝ᵥ w ≤ 16 * (16 * frobSq A) ^ k * (z ⬝ᵥ z) := by
    calc w ⬝ᵥ w ≤ frobSq M * ((K *ᵥ z) ⬝ᵥ (K *ᵥ z)) := mulVec_normSq_le_frobSq M (K *ᵥ z)
      _ ≤ (16 * frobSq A) ^ k * (16 * (z ⬝ᵥ z)) :=
          mul_le_mul (frobSq_inv_perturbMat_mul_pow_le_of_pos hA hrow hr hk)
            (inv_perturbMat_mulVec_normSq_le hA hrow hr z)
            (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (pow_nonneg (mul_nonneg (by norm_num) (frobSq_nonneg A)) k)
      _ = 16 * (16 * frobSq A) ^ k * (z ⬝ᵥ z) := by ring
  have hzz_nn : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsq : (z ⬝ᵥ w) ^ 2 ≤ (4 * (4 * Real.sqrt (frobSq A)) ^ k * (z ⬝ᵥ z)) ^ 2 := by
    have hrhs : 16 * (16 * frobSq A) ^ k * (z ⬝ᵥ z) ^ 2 =
        (4 * (4 * Real.sqrt (frobSq A)) ^ k * (z ⬝ᵥ z)) ^ 2 := by
      conv_rhs =>
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, mul_pow,
          Real.sq_sqrt (frobSq_nonneg A)]
      norm_num
    rw [← hrhs]
    calc (z ⬝ᵥ w) ^ 2 ≤ (z ⬝ᵥ z) * (w ⬝ᵥ w) := hcs
      _ ≤ (z ⬝ᵥ z) * (16 * (16 * frobSq A) ^ k * (z ⬝ᵥ z)) :=
          mul_le_mul_of_nonneg_left hw_le hzz_nn
      _ = 16 * (16 * frobSq A) ^ k * (z ⬝ᵥ z) ^ 2 := by ring
  rw [hmul]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- For `d ≤ 4`, `frobSq A ^ 2 ≤ 16 * ∑ a, ∑ b, A a b ^ 4`. -/
theorem frobSq_sq_le_sum_pow_four (hd : d ≤ 4) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobSq A ^ 2 ≤ 16 * ∑ a, ∑ b, A a b ^ 4 := by
  let S : ℝ := ∑ a : Fin d, ∑ b : Fin d, A a b ^ 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun _ => (1 : ℝ)) (fun p => A p.1 p.2 ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one] at hcs
  have hsum1 : ∑ p : Fin d × Fin d, A p.1 p.2 ^ 2 = frobSq A := by
    rw [frobSq_def, Fintype.sum_prod_type]
  have hsum2 : ∑ p : Fin d × Fin d, (A p.1 p.2 ^ 2) ^ 2 = ∑ a, ∑ b, A a b ^ 4 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hd_le : (d : ℝ) * (d : ℝ) ≤ 16 := by
    have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
    nlinarith
  rw [hsum1, hsum2] at hcs
  calc frobSq A ^ 2 ≤ ((d : ℝ) * (d : ℝ)) * ∑ a, ∑ b, A a b ^ 4 := hcs
    _ ≤ 16 * ∑ a, ∑ b, A a b ^ 4 :=
        mul_le_mul_of_nonneg_right hd_le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

end PerturbMatSpectral

end Papers.arxiv_2207_00926

end
