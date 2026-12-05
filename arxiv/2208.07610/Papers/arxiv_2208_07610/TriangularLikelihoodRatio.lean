module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Papers.arxiv_2208_07610.LowerTriangular

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Maximal-Invariant Likelihood Ratios for the Lower-Triangular Gaussian Model

This module formalizes the maximal-invariant marginal densities, likelihood-ratio formulas, and
Bartlett product factorizations for the multivariate Gaussian testing model invariant under the
positive-diagonal lower-triangular group `LT⁺(d)` (`TauCeti.PosDiagLowerTriangular d`), covering
Section 6.1 and Appendix A of Pérez-Ortiz, Lardy, de Heide, and Grünwald (arXiv:2208.07610):

1. **Marginal density of `M = T⁻¹ *ᵥ X` (`map_triangularMaxInv_eq_withDensity`)**:
   for independent `X ~ N(γ, I_d)` (`isotropicGaussian γ`) and `T ~ bartlettLaw d m`
   (`(d : ℝ) - 1 < m`, so `T * Tᵀ ~ W(m, I_d)`), the pushforward law of `M = T⁻¹ *ᵥ X` has
   Lebesgue density `triangularMaxInvDensityENNReal γ m`, which evaluates in closed form via
   the right-Haar modular factor of the Cholesky factor `A = choleskyOneAddOuter M` of `I + M Mᵀ`
   (`triangularMaxInvDensityENNReal_eq`, `triangularMaxInvDensityENNReal_zero`).
2. **Likelihood-ratio formulas (`triangularMaxInv_likelihoodRatio`,
   `sampleMaxInv_likelihoodRatio`)**: the real-valued density ratio
   `p_{γ, m}^M(M) / p_{0, m}^M(M)` equals
   `exp(-‖γ‖² / 2) * ∫ T, exp ⟪γ, T (A⁻¹ M)⟫ ∂(bartlettLaw d (m + 1))`, and specializing to
   `γ = √n • δ` and `m = n - 1` under `(d : ℝ) < n` yields the rescaled Bartlett formula in terms
   of `scaledBartlettLaw d n`.
3. **Bartlett coordinate factorization (`bartlett_exp_inner_eq_prod`, `offDiag_mgf_eq_exp`,
   `integrable_exp_bartlettCoordinateMeasure`, `integrable_exp_inner_bartlettLaw`)**:
   exponential inner-product expectations under `bartlettLaw d n` factor over the `d(d + 1)/2`
   independent coordinates of `lowerTriangle d`, with Gaussian moment-generating function
   `exp(a² / 2)` on strictly lower-triangular entries.
4. **Sharp sample-size threshold and intended-domain witnesses**:
   `not_posDef_unbiasedSampleCov_of_le`, `no_cholesky_unbiasedSampleCov_of_le`, and
   `witness_unbiasedSampleCov_dim_two_no_cholesky` show that for `1 ≤ d` and `n ≤ d` (in
   particular at `n = d`), the unbiased empirical covariance matrix is never positive definite and
   admits no `LT⁺(d)` Cholesky decomposition; `witness_ltPos_dim_two` instantiates the group and
   likelihood-ratio formulas on `LT⁺(2)`.

## Main declarations

* `Papers.«arxiv-2208.07610».triangularMaxInvDensityENNReal`,
  `Papers.«arxiv-2208.07610».triangularMaxInvDensity`,
  `Papers.«arxiv-2208.07610».isotropicGaussian`.
* `Papers.«arxiv-2208.07610».map_triangularMaxInv_eq_withDensity`,
  `Papers.«arxiv-2208.07610».triangularMaxInvDensityENNReal_eq`,
  `Papers.«arxiv-2208.07610».triangularMaxInvDensityENNReal_zero`,
  `Papers.«arxiv-2208.07610».triangularMaxInvDensityENNReal_div`.
* `Papers.«arxiv-2208.07610».bartlett_exp_inner_eq_prod`,
  `Papers.«arxiv-2208.07610».offDiag_mgf_eq_exp`,
  `Papers.«arxiv-2208.07610».bartlettCoordinateMeasure_mgf_of_ne`,
  `Papers.«arxiv-2208.07610».integrable_exp_bartlettCoordinateMeasure`,
  `Papers.«arxiv-2208.07610».integrable_exp_inner_bartlettLaw`.
* `Papers.«arxiv-2208.07610».triangularMaxInv_likelihoodRatio`,
  `Papers.«arxiv-2208.07610».sampleMaxInv_likelihoodRatio`.
* `Papers.«arxiv-2208.07610».sampleMeanVec`, `Papers.«arxiv-2208.07610».unbiasedSampleCov`,
  `Papers.«arxiv-2208.07610».not_posDef_unbiasedSampleCov_of_le`,
  `Papers.«arxiv-2208.07610».no_cholesky_unbiasedSampleCov_of_le`,
  `Papers.«arxiv-2208.07610».witness_unbiasedSampleCov_dim_two_no_cholesky`,
  `Papers.«arxiv-2208.07610».witness_ltPos_dim_two`.

## Source correspondence

* `HaarPaper.tex`:
  - `sec:lower_triang`, `eq:lr_lower_triang`:
    `sampleMaxInv_likelihoodRatio`,
    `sampleMeanVec`, `unbiasedSampleCov`,
    `not_posDef_unbiasedSampleCov_of_le`,
    `no_cholesky_unbiasedSampleCov_of_le`,
    `witness_unbiasedSampleCov_dim_two_no_cholesky`.
  - `sec:deriv-likel-ratios`, `prop:triangular_maxinv_distr`:
    `triangularMaxInvDensityENNReal`,
    `triangularMaxInvDensity`,
    `isotropicGaussian`,
    `map_triangularMaxInv_eq_withDensity`,
    `triangularMaxInvDensityENNReal_eq`,
    `triangularMaxInvDensityENNReal_zero`,
    `triangularMaxInvDensityENNReal_div`,
    `triangularMaxInv_likelihoodRatio`,
    `witness_ltPos_dim_two`.
  - Numerical computation remark (`sec:deriv-likel-ratios`, Bartlett product and off-diagonal MGF):
    `bartlett_exp_inner_eq_prod`,
    `offDiag_mgf_eq_exp`,
    `bartlettCoordinateMeasure_mgf_of_ne`,
    `integrable_exp_bartlettCoordinateMeasure`,
    `integrable_exp_inner_bartlettLaw`.

## Formalization notes

* In `HaarPaper.tex` (`arXiv:2208.07610`, Section 6.1 `sec:lower_triang`, line 1501, and Lemma
  `eq:lr_lower_triang`, lines 1518–1541), the prose states that for `n ≥ d` one can form the
  Cholesky decomposition `V̄_n = L_n L_nᵀ` of the unbiased empirical covariance matrix `V̄_n` and
  apply `prop:triangular_maxinv_distr` with `m = n - 1`. While `n ≥ d` suffices for generic full
  rank of the uncentered data matrix `X^n` (line 1491), centering removes one degree of freedom:
  for every `1 ≤ d`, `n ≤ d`, and sample `X : Fin n → Fin d → ℝ`, `V̄_n` is singular and not
  positive definite (`not_posDef_unbiasedSampleCov_of_le`) and admits no Cholesky factorization in
  `LT⁺(d)` (`no_cholesky_unbiasedSampleCov_of_le`, instantiated at `n = d = 2` on a full-rank
  `2 × 2` sample with `n - 1 = 1 > 0` in `witness_unbiasedSampleCov_dim_two_no_cholesky`), and
  `m = d - 1` lies outside the nonsingular Wishart domain `(d : ℝ) - 1 < m`. Our
  `sampleMaxInv_likelihoodRatio` uses the sharp condition `(d : ℝ) < n` (`n ≥ d + 1` for integer
  sample sizes).
* Minor typographical slips that do not affect the formalized statements: Section 6.1 prints
  `(2π)^n` for `(2π)^{nd/2}` in line 1469 and `Ȳ_n` for `X̄_n` in lines 1504 and 1520; in the proof
  of `prop:triangular_maxinv_distr` (`HaarPaper.tex`, lines 2254, 2290, 2335, 2343), intermediate
  displays print `Γ_d(n/2)` for `Γ_d(m/2)`, omit `2^d` on one line before restoring it, and print
  `dν(A⁻¹)` for `dν(T A⁻¹)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix

namespace Papers.arxiv_2208_07610

/-! ### Part 1: Marginal Density and Likelihood Ratios of the Maximal Invariant -/

section LikelihoodRatios

variable {d : ℕ}

/-- The marginal Lebesgue density `p_{γ, m}^M(M)` of `M = T⁻¹ *ᵥ X` for independent
`X ~ N(γ, I_d)` and `W = T * Tᵀ ~ W(m, I_d)`, in `ℝ≥0∞` form. -/
def triangularMaxInvDensityENNReal (γ : Fin d → ℝ) (m : ℝ) (M : Fin d → ℝ) : ℝ≥0∞ :=
  let K : ℝ :=
    (2 * π) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) * multivariateGamma d (m / 2)
  ∫⁻ x, ENNReal.ofReal
      ((2 : ℝ) ^ d / K * (lowerTriangleMatrix d x).det ^ (m + 1) *
        Real.exp (-(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2 -
          (∑ i : Fin d, ((lowerTriangleMatrix d x *ᵥ M) i - γ i) ^ 2) / 2))
    ∂ltPosLeftHaar d

theorem triangularMaxInvDensityENNReal_def (γ : Fin d → ℝ) (m : ℝ) (M : Fin d → ℝ) :
    triangularMaxInvDensityENNReal γ m M =
      ∫⁻ x, ENNReal.ofReal
          ((2 : ℝ) ^ d /
              ((2 * π) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) *
                multivariateGamma d (m / 2)) *
            (lowerTriangleMatrix d x).det ^ (m + 1) *
            Real.exp (-(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2 -
              (∑ i : Fin d, ((lowerTriangleMatrix d x *ᵥ M) i - γ i) ^ 2) / 2))
        ∂ltPosLeftHaar d := by
  rfl

/-- Real-valued marginal Lebesgue density `p_{γ, m}^M(M)` of `M = T⁻¹ *ᵥ X` for independent
`X ~ N(γ, I_d)` and `W = T * Tᵀ ~ W(m, I_d)`. -/
def triangularMaxInvDensity (γ : Fin d → ℝ) (m : ℝ) (M : Fin d → ℝ) : ℝ :=
  (triangularMaxInvDensityENNReal γ m M).toReal

theorem triangularMaxInvDensity_def (γ : Fin d → ℝ) (m : ℝ) :
    triangularMaxInvDensity γ m = fun M ↦ (triangularMaxInvDensityENNReal γ m M).toReal := by
  rfl

@[simp, grind =]
theorem triangularMaxInvDensity_apply (γ : Fin d → ℝ) (m : ℝ) (M : Fin d → ℝ) :
    triangularMaxInvDensity γ m M = (triangularMaxInvDensityENNReal γ m M).toReal := by
  rfl

/-- The isotropic Gaussian law `N(γ, I_d)` on `Fin d → ℝ`, defined as Lebesgue measure weighted
by `(2π)^{-d/2} * exp(-‖X - γ‖² / 2)`. -/
def isotropicGaussian (γ : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  volume.withDensity fun x ↦
    ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ i : Fin d, (x i - γ i) ^ 2) / 2))

theorem isotropicGaussian_def (γ : Fin d → ℝ) :
    isotropicGaussian γ =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) *
          Real.exp (-(∑ i : Fin d, (x i - γ i) ^ 2) / 2)) := by
  rfl

@[simp, grind =]
theorem isotropicGaussian_apply (γ : Fin d → ℝ) {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
    isotropicGaussian γ s =
      ∫⁻ x in s, ENNReal.ofReal
        ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ i : Fin d, (x i - γ i) ^ 2) / 2)) ∂volume := by
  rw [isotropicGaussian_def, withDensity_apply _ hs]

/-- Exact pushforward density of `M = T⁻¹ *ᵥ X`: if `X` has law `isotropicGaussian γ` and `T`
independently has law `bartlettLaw d m` with `(d : ℝ) - 1 < m`, then `(X, T) ↦ T⁻¹ *ᵥ X` has
density `triangularMaxInvDensityENNReal γ m` with respect to Lebesgue measure on `Fin d → ℝ`. -/
theorem map_triangularMaxInv_eq_withDensity (γ : Fin d → ℝ) {m : ℝ} (hm : (d : ℝ) - 1 < m) :
    ((isotropicGaussian γ).prod (bartlettLaw d m)).map
        (fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
          (lowerTriangleMatrix d p.2)⁻¹ *ᵥ p.1) =
      volume.withDensity (triangularMaxInvDensityENNReal γ m) := by
  have hmeas_map : Measurable (fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
      (lowerTriangleMatrix d p.2)⁻¹ *ᵥ p.1) := by
    have hinv : Measurable (fun x : lowerTriangle d → ℝ ↦ (lowerTriangleMatrix d x)⁻¹) := by
      have : (fun x : lowerTriangle d → ℝ ↦ (lowerTriangleMatrix d x)⁻¹) =
          fun x ↦ (lowerTriangleMatrix d x).det⁻¹ • (lowerTriangleMatrix d x).adjugate := by
        funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [this]
      exact (continuous_lowerTriangleMatrix.matrix_det.measurable.inv).smul
        continuous_lowerTriangleMatrix.matrix_adjugate.measurable
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hinv.comp measurable_snd))).mul
        ((measurable_pi_apply j).comp measurable_fst)
  have hG_meas : Measurable (fun x : Fin d → ℝ ↦
      ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, (x i - γ i) ^ 2) / 2))) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Measurable.exp ?_))
    refine (Measurable.neg ?_).div_const 2
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).pow_const 2
  have hF_meas : Measurable (fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
      ENNReal.ofReal ((2 : ℝ) ^ d /
          ((2 * π) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) * multivariateGamma d (m / 2)) *
        (lowerTriangleMatrix d p.2).det ^ (m + 1) *
        Real.exp (-(lowerTriangleMatrix d p.2 * (lowerTriangleMatrix d p.2)ᵀ).trace / 2 -
          (∑ i : Fin d, ((lowerTriangleMatrix d p.2 *ᵥ p.1) i - γ i) ^ 2) / 2))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hdet : Measurable fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
        (lowerTriangleMatrix d p.2).det ^ (m + 1) :=
      ((continuous_lowerTriangleMatrix.comp continuous_snd).matrix_det.measurable).pow_const (m + 1)
    have htr : Measurable fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
        -(lowerTriangleMatrix d p.2 * (lowerTriangleMatrix d p.2)ᵀ).trace / 2 :=
      (((continuous_lowerTriangleMatrix.comp continuous_snd).matrix_mul
        (continuous_lowerTriangleMatrix.comp continuous_snd).matrix_transpose).matrix_trace.neg
        |>.div_const 2).measurable
    have hvec : Measurable fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
        (∑ i : Fin d, ((lowerTriangleMatrix d p.2 *ᵥ p.1) i - γ i) ^ 2) / 2 := by
      refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const 2
      have hi : Measurable fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
          (lowerTriangleMatrix d p.2 *ᵥ p.1) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ ↦
          ((continuous_lowerTriangleMatrix.comp continuous_snd).matrix_elem i j).measurable.mul
            ((measurable_pi_apply j).comp measurable_fst)
      exact (hi.sub measurable_const).pow_const 2
    exact (measurable_const.mul hdet).mul (htr.sub hvec).exp
  ext s hs
  rw [Measure.map_apply hmeas_map hs, withDensity_apply _ hs,
    bartlettLaw_eq_withDensity_ltPosLeftHaar hm, isotropicGaussian_def,
    prod_withDensity hG_meas (measurable_bartlettHaarDensity d m),
    withDensity_apply _ (hmeas_map hs), ← lintegral_indicator (hmeas_map hs),
    lintegral_prod_symm _ ?_]
  swap
  · exact (((hG_meas.comp measurable_fst).mul
      ((measurable_bartlettHaarDensity d m).comp measurable_snd)).indicator
      (hmeas_map hs)).aemeasurable
  rw [← lintegral_indicator hs]
  have hrhs : ∫⁻ M, s.indicator (triangularMaxInvDensityENNReal γ m) M ∂volume =
      ∫⁻ t, ∫⁻ M, (s.indicator fun M' ↦
        ENNReal.ofReal ((2 : ℝ) ^ d /
            ((2 * π) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) *
              multivariateGamma d (m / 2)) *
          (lowerTriangleMatrix d t).det ^ (m + 1) *
          Real.exp (-(lowerTriangleMatrix d t * (lowerTriangleMatrix d t)ᵀ).trace / 2 -
            (∑ i : Fin d, ((lowerTriangleMatrix d t *ᵥ M') i - γ i) ^ 2) / 2))) M ∂volume
      ∂ltPosLeftHaar d := by
    have hsplit : ∀ M : Fin d → ℝ,
        s.indicator (triangularMaxInvDensityENNReal γ m) M =
          ∫⁻ t, (s ×ˢ Set.univ).indicator (fun p : (Fin d → ℝ) × (lowerTriangle d → ℝ) ↦
            ENNReal.ofReal ((2 : ℝ) ^ d /
                ((2 * π) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) *
                  multivariateGamma d (m / 2)) *
              (lowerTriangleMatrix d p.2).det ^ (m + 1) *
              Real.exp (-(lowerTriangleMatrix d p.2 * (lowerTriangleMatrix d p.2)ᵀ).trace / 2 -
                (∑ i : Fin d, ((lowerTriangleMatrix d p.2 *ᵥ p.1) i - γ i) ^ 2) / 2))) (M, t)
          ∂ltPosLeftHaar d := by
      intro M
      by_cases hM : M ∈ s
      · rw [Set.indicator_of_mem hM, triangularMaxInvDensityENNReal_def]
        refine lintegral_congr fun t ↦ ?_
        rw [Set.indicator_of_mem (show (M, t) ∈ s ×ˢ Set.univ from ⟨hM, Set.mem_univ t⟩)]
      · rw [Set.indicator_of_notMem hM]
        symm
        refine lintegral_eq_zero_iff (hF_meas.indicator (hs.prod MeasurableSet.univ) |>.comp
          (measurable_prodMk_left (x := M))) |>.mpr (.of_forall fun t ↦ ?_)
        simp only [Function.comp_apply, Pi.zero_apply]
        rw [Set.indicator_of_notMem (show (M, t) ∉ s ×ˢ Set.univ from fun h ↦ hM h.1)]
    simp_rw [hsplit]
    rw [← lintegral_prod _ (hF_meas.indicator (hs.prod MeasurableSet.univ)).aemeasurable,
      lintegral_prod_symm _ (hF_meas.indicator (hs.prod MeasurableSet.univ)).aemeasurable]
    refine lintegral_congr fun t ↦ lintegral_congr fun M ↦ ?_
    by_cases hM : M ∈ s
    · rw [Set.indicator_of_mem (show (M, t) ∈ s ×ˢ Set.univ from ⟨hM, Set.mem_univ t⟩),
        Set.indicator_of_mem hM]
    · rw [Set.indicator_of_notMem (show (M, t) ∉ s ×ˢ Set.univ from fun h ↦ hM h.1),
        Set.indicator_of_notMem hM]
  rw [hrhs]
  -- Compare the inner `X` and `M` integrals for `ltPosLeftHaar d`-a.e. `t`.
  have hae_pos : ∀ᵐ t ∂ltPosLeftHaar d, t ∈ posDiagLowerRegion d := by
    rw [ltPosLeftHaar_def]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_posDiagLowerRegion d))
  refine lintegral_congr_ae ?_
  filter_upwards [hae_pos] with t ht
  set T : Matrix (Fin d) (Fin d) ℝ := lowerTriangleMatrix d t
  have hT_pos : ∀ i : Fin d, 0 < t ⟨(i, i), le_rfl⟩ := (mem_posDiagLowerRegion d).mp ht
  have hT_det_pos : 0 < T.det := by
    rw [det_lowerTriangleMatrix]; exact Finset.prod_pos fun i _ ↦ hT_pos i
  have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT_det_pos.ne'
  let fT : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' T
  have hfT_det : LinearMap.det fT = T.det := LinearMap.det_toLin' T
  have hmap_vol : (volume : Measure (Fin d → ℝ)).map fT = ENNReal.ofReal |(T.det)⁻¹| • volume := by
    rw [← hfT_det]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hfT_det ▸ hT_det_pos.ne')
  have hΓm_pos : 0 < multivariateGamma d (m / 2) := multivariateGamma_pos (by linarith)
  have hsub : ∫⁻ M, (s.indicator fun M' ↦
        ENNReal.ofReal ((2 : ℝ) ^ d /
            ((2 * π) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) *
              multivariateGamma d (m / 2)) *
          T.det ^ (m + 1) *
          Real.exp (-(T * Tᵀ).trace / 2 -
            (∑ i : Fin d, ((T *ᵥ M') i - γ i) ^ 2) / 2))) M ∂volume =
      ENNReal.ofReal T.det * ∫⁻ M, (s.indicator fun M' ↦
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) *
          Real.exp (-(∑ i : Fin d, ((T *ᵥ M') i - γ i) ^ 2) / 2)) *
        bartlettHaarDensity d m t) M ∂volume := by
    rw [← lintegral_const_mul _ (by
      refine Measurable.indicator ?_ hs
      exact (hG_meas.comp (fT.continuous_of_finiteDimensional.measurable)).mul measurable_const)]
    refine lintegral_congr fun M ↦ ?_
    by_cases hM : M ∈ s
    · rw [Set.indicator_of_mem hM, Set.indicator_of_mem hM, bartlettHaarDensity_def]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hT_det_pos.le]
      congr 1
      have hneg : (2 * π) ^ (-(d : ℝ) / 2) = ((2 * π) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg (by positivity)]; congr 1; ring
      have hdet_add : T.det ^ (m + 1) = T.det * T.det ^ m := by
        rw [Real.rpow_add hT_det_pos, Real.rpow_one, mul_comm]
      rw [hneg, hdet_add, sub_eq_add_neg, Real.exp_add]
      have h1 : (2 * π) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h2 : (2 : ℝ) ^ (m * (d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      dsimp only [T]
      rw [neg_div]
      field_simp [h1, h2, hΓm_pos.ne']
    · simp [Set.indicator_of_notMem hM]
  rw [hsub]
  let g : (Fin d → ℝ) → ℝ≥0∞ := ((fun x ↦ T⁻¹ *ᵥ x) ⁻¹' s).indicator fun x ↦
    ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ i : Fin d, (x i - γ i) ^ 2) / 2)) *
      bartlettHaarDensity d m t
  have hg_meas : Measurable g := by
    have hpre : MeasurableSet ((fun x ↦ T⁻¹ *ᵥ x) ⁻¹' s) :=
      ((Matrix.toLin' T⁻¹).continuous_of_finiteDimensional.measurable) hs
    exact (hG_meas.mul measurable_const).indicator hpre
  have hlint_map : ∫⁻ X, g X ∂((volume : Measure (Fin d → ℝ)).map fT) =
      ∫⁻ M, g (fT M) ∂volume :=
    lintegral_map hg_meas fT.continuous_of_finiteDimensional.measurable
  have hcomp_g : ∀ M : Fin d → ℝ, g (fT M) = (s.indicator fun M' ↦
      ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, ((T *ᵥ M') i - γ i) ^ 2) / 2)) *
      bartlettHaarDensity d m t) M := by
    intro M
    have hcancel : T⁻¹ *ᵥ fT M = M := by
      change T⁻¹ *ᵥ (T *ᵥ M) = M
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hT_unit, Matrix.one_mulVec]
    dsimp only [g]
    by_cases hM : M ∈ s
    · rw [Set.indicator_of_mem
          (show fT M ∈ (fun x ↦ T⁻¹ *ᵥ x) ⁻¹' s by rw [Set.mem_preimage, hcancel]; exact hM),
        Set.indicator_of_mem hM]
      rfl
    · rw [Set.indicator_of_notMem
          (show fT M ∉ (fun x ↦ T⁻¹ *ᵥ x) ⁻¹' s by rw [Set.mem_preimage, hcancel]; exact hM),
        Set.indicator_of_notMem hM]
  have hcancel_factor : ENNReal.ofReal T.det * ∫⁻ M, g (fT M) ∂volume = ∫⁻ X, g X ∂volume := by
    rw [← hlint_map, hmap_vol, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      abs_of_pos (inv_pos.mpr hT_det_pos), ← ENNReal.ofReal_mul hT_det_pos.le,
      mul_inv_cancel₀ hT_det_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [← (lintegral_congr hcomp_g), hcancel_factor]
  refine lintegral_congr fun X ↦ ?_
  dsimp only [g]
  let fInv : (Fin d → ℝ) × (lowerTriangle d → ℝ) → Fin d → ℝ :=
    fun p ↦ (lowerTriangleMatrix d p.2)⁻¹ *ᵥ p.1
  by_cases hX : T⁻¹ *ᵥ X ∈ s
  · rw [Set.indicator_of_mem (show (X, t) ∈ fInv ⁻¹' s from hX),
      Set.indicator_of_mem (show X ∈ (fun x ↦ T⁻¹ *ᵥ x) ⁻¹' s from hX)]
  · rw [Set.indicator_of_notMem (show (X, t) ∉ fInv ⁻¹' s from hX),
      Set.indicator_of_notMem (show X ∉ (fun x ↦ T⁻¹ *ᵥ x) ⁻¹' s from hX)]

/-- Exact closed form of `triangularMaxInvDensityENNReal γ m M` in terms of `bartlettLaw d (m + 1)`
and `A = choleskyOneAddOuter M` for `(d : ℝ) - 1 < m`. -/
theorem triangularMaxInvDensityENNReal_eq (γ : Fin d → ℝ) {m : ℝ} (hm : (d : ℝ) - 1 < m)
    (M : Fin d → ℝ) :
    triangularMaxInvDensityENNReal γ m M =
      ENNReal.ofReal
        (multivariateGamma d ((m + 1) / 2) / (π ^ ((d : ℝ) / 2) * multivariateGamma d (m / 2)) *
          (ltPosModularFactor (choleskyOneAddOuter M) /
            ((choleskyOneAddOuter M).1.det) ^ (m + 1)) *
          Real.exp (-(∑ i : Fin d, γ i ^ 2) / 2)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp
            (dotProduct γ (lowerTriangleMatrix d x *ᵥ ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M))))
          ∂bartlettLaw d (m + 1) := by
  set A := choleskyOneAddOuter M
  have hA_det_pos : 0 < A.1.det := det_pos_ltPos A
  have hA_mod_pos : 0 < ltPosModularFactor A := ltPosModularFactor_pos A
  have hm1 : (d : ℝ) - 1 < m + 1 := by linarith
  have hΓm_pos : 0 < multivariateGamma d (m / 2) := multivariateGamma_pos (by linarith)
  have hΓm1_pos : 0 < multivariateGamma d ((m + 1) / 2) := multivariateGamma_pos (by linarith)
  have hexp_id : ∀ x : lowerTriangle d → ℝ,
      -(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2 -
        (∑ i : Fin d, ((lowerTriangleMatrix d x *ᵥ M) i - γ i) ^ 2) / 2 =
      -(∑ i : Fin d, γ i ^ 2) / 2 +
        (-((lowerTriangleMatrix d x * A.1) * (lowerTriangleMatrix d x * A.1)ᵀ).trace / 2 +
          dotProduct γ (lowerTriangleMatrix d x *ᵥ M)) := by
    intro x
    set T := lowerTriangleMatrix d x
    have hTA : (T * A.1) * (T * A.1)ᵀ = T * Tᵀ + T * Matrix.vecMulVec M M * Tᵀ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc T A.1 A.1ᵀ,
        choleskyOneAddOuter_mul_transpose M, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    have htr_outer : (T * Matrix.vecMulVec M M * Tᵀ).trace =
        ∑ i : Fin d, (T *ᵥ M) i ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have htr : ((T * A.1) * (T * A.1)ᵀ).trace =
        (T * Tᵀ).trace + ∑ i : Fin d, (T *ᵥ M) i ^ 2 := by
      rw [hTA, Matrix.trace_add, htr_outer]
    have hsq : ∑ i : Fin d, ((T *ᵥ M) i - γ i) ^ 2 =
        (∑ i : Fin d, (T *ᵥ M) i ^ 2) - 2 * dotProduct γ (T *ᵥ M) + ∑ i : Fin d, γ i ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct,
        Finset.mul_sum]
      have hcross : ∑ i : Fin d, 2 * (T *ᵥ M) i * γ i = ∑ i : Fin d, 2 * (γ i * (T *ᵥ M) i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcross]
    rw [htr, hsq]
    ring
  let K : ℝ :=
    (2 * π) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) * multivariateGamma d (m / 2)
  have hmeas_f : Measurable fun x : lowerTriangle d → ℝ ↦
      ENNReal.ofReal ((2 : ℝ) ^ d / K * (lowerTriangleMatrix d x).det ^ (m + 1) *
        Real.exp (-(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2 -
          (∑ i : Fin d, ((lowerTriangleMatrix d x *ᵥ M) i - γ i) ^ 2) / 2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hdet : Measurable fun x : lowerTriangle d → ℝ ↦
        (lowerTriangleMatrix d x).det ^ (m + 1) :=
      (continuous_lowerTriangleMatrix.matrix_det.measurable).pow_const (m + 1)
    have htr : Measurable fun x : lowerTriangle d → ℝ ↦
        -(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2 :=
      ((continuous_lowerTriangleMatrix.matrix_mul
        continuous_lowerTriangleMatrix.matrix_transpose).matrix_trace.neg.div_const 2).measurable
    have hvec : Measurable fun x : lowerTriangle d → ℝ ↦
        (∑ i : Fin d, ((lowerTriangleMatrix d x *ᵥ M) i - γ i) ^ 2) / 2 := by
      refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const 2
      have hi : Measurable fun x : lowerTriangle d → ℝ ↦ (lowerTriangleMatrix d x *ᵥ M) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ ↦
          (continuous_lowerTriangleMatrix.matrix_elem i j).measurable.mul measurable_const
      exact (hi.sub measurable_const).pow_const 2
    exact (measurable_const.mul hdet).mul (htr.sub hvec).exp
  have hmeas_exp : Measurable fun x : lowerTriangle d → ℝ ↦
      ENNReal.ofReal (Real.exp
        (dotProduct γ (lowerTriangleMatrix d x *ᵥ (A⁻¹.1 *ᵥ M)))) :=
    ENNReal.measurable_ofReal.comp <| Measurable.exp <| by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦
          (continuous_lowerTriangleMatrix.matrix_elem i j).measurable.mul measurable_const)
  rw [triangularMaxInvDensityENNReal_def, lintegral_ltPosLeftHaar_rightMul_inv A hmeas_f,
    bartlettLaw_eq_withDensity_ltPosLeftHaar hm1, lintegral_withDensity_eq_lintegral_mul _
      (measurable_bartlettHaarDensity d (m + 1)) hmeas_exp,
    ← lintegral_const_mul _ ((measurable_bartlettHaarDensity d (m + 1)).mul hmeas_exp),
    ← lintegral_const_mul _ ?_]
  · rw [ltPosLeftHaar_def,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ltPosLeftHaarWeight d) ?_,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ltPosLeftHaarWeight d) ?_]
    · refine setLIntegral_congr_fun (measurableSet_posDiagLowerRegion d) fun x hx ↦ ?_
      have hpos : ∀ i : Fin d, 0 < x ⟨(i, i), le_rfl⟩ := (mem_posDiagLowerRegion d).mp hx
      have hx_det_pos : 0 < (lowerTriangleMatrix d x).det := by
        rw [det_lowerTriangleMatrix]; exact Finset.prod_pos fun i _ ↦ hpos i
      have hTAinv : lowerTriangleMatrix d (ltPosRightMulLinear A⁻¹ x) * A.1 =
          lowerTriangleMatrix d x := by
        rw [lowerTriangleMatrix_ltPosRightMulLinear, Matrix.mul_assoc, ← coe_mul_ltPos,
          inv_mul_cancel, coe_one_ltPos, Matrix.mul_one]
      have hdet_TAinv : (lowerTriangleMatrix d (ltPosRightMulLinear A⁻¹ x)).det =
          (lowerTriangleMatrix d x).det / A.1.det := by
        rw [lowerTriangleMatrix_ltPosRightMulLinear, Matrix.det_mul, coe_inv_ltPos,
          Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]
      have hmulVec_TAinv : lowerTriangleMatrix d (ltPosRightMulLinear A⁻¹ x) *ᵥ M =
          lowerTriangleMatrix d x *ᵥ (A⁻¹.1 *ᵥ M) := by
        rw [lowerTriangleMatrix_ltPosRightMulLinear, Matrix.mulVec_mulVec]
      simp only [Pi.mul_apply, bartlettHaarDensity_def]
      rw [hexp_id, hTAinv, hdet_TAinv, hmulVec_TAinv,
        Real.div_rpow hx_det_pos.le hA_det_pos.le,
        Real.exp_add, Real.exp_add,
        ← ENNReal.ofReal_mul (ltPosModularFactor_pos A).le,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h2pi : (2 * π) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) :=
        Real.mul_rpow two_pos.le pi_pos.le
      have h2pow : (2 : ℝ) ^ ((m + 1) * (d : ℝ) / 2) =
          (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (m * (d : ℝ) / 2) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      dsimp only [K]
      rw [h2pi, h2pow]
      have hne1 : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have hne2 : (2 : ℝ) ^ (m * (d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have hne3 : π ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
      have hne4 : A.1.det ^ (m + 1) ≠ 0 := (Real.rpow_pos_of_pos hA_det_pos _).ne'
      field_simp [hne1, hne2, hne3, hne4, hΓm_pos.ne', hΓm1_pos.ne']
    · exact measurable_const.mul ((measurable_bartlettHaarDensity d (m + 1)).mul hmeas_exp)
    · exact measurable_const.mul (hmeas_f.comp
        (ltPosRightMulLinear A⁻¹).continuous_of_finiteDimensional.measurable)
  · exact hmeas_f.comp (ltPosRightMulLinear A⁻¹).continuous_of_finiteDimensional.measurable

/-- Closed form of the null marginal density `triangularMaxInvDensityENNReal 0 m M` for
`(d : ℝ) - 1 < m`. -/
theorem triangularMaxInvDensityENNReal_zero {m : ℝ} (hm : (d : ℝ) - 1 < m) (M : Fin d → ℝ) :
    triangularMaxInvDensityENNReal 0 m M =
      ENNReal.ofReal
        (multivariateGamma d ((m + 1) / 2) / (π ^ ((d : ℝ) / 2) * multivariateGamma d (m / 2)) *
          (ltPosModularFactor (choleskyOneAddOuter M) /
            ((choleskyOneAddOuter M).1.det) ^ (m + 1))) := by
  have hm1 : (d : ℝ) - 1 < m + 1 := by linarith
  have hprob : IsProbabilityMeasure (bartlettLaw d (m + 1)) := isProbabilityMeasure_bartlettLaw hm1
  rw [triangularMaxInvDensityENNReal_eq 0 hm M]
  simp only [Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, neg_zero, zero_div,
    Real.exp_zero, mul_one, zero_dotProduct, ENNReal.ofReal_one, lintegral_const,
    @measure_univ _ _ _ hprob]

/-- Extended-nonnegative likelihood ratio of `M = T⁻¹ *ᵥ X` under `γ` versus `0` for
`(d : ℝ) - 1 < m`: the ratio equals
`exp(-‖γ‖² / 2) * ∫⁻ T, exp(⟪γ, T (A⁻¹ M)⟫) ∂(bartlettLaw d (m + 1))`, where `A * Aᵀ = I + M Mᵀ`. -/
theorem triangularMaxInvDensityENNReal_div (γ : Fin d → ℝ) {m : ℝ} (hm : (d : ℝ) - 1 < m)
    (M : Fin d → ℝ) :
    triangularMaxInvDensityENNReal γ m M / triangularMaxInvDensityENNReal 0 m M =
      ENNReal.ofReal (Real.exp (-(∑ i : Fin d, γ i ^ 2) / 2)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp
            (dotProduct γ (lowerTriangleMatrix d x *ᵥ ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M))))
          ∂bartlettLaw d (m + 1) := by
  have h0 := triangularMaxInvDensityENNReal_zero hm M
  have hγ := triangularMaxInvDensityENNReal_eq γ hm M
  set C : ℝ := multivariateGamma d ((m + 1) / 2) /
      (π ^ ((d : ℝ) / 2) * multivariateGamma d (m / 2)) *
    (ltPosModularFactor (choleskyOneAddOuter M) /
      ((choleskyOneAddOuter M).1.det) ^ (m + 1))
  have hC_pos : 0 < C := by
    have h1 : 0 < multivariateGamma d ((m + 1) / 2) := multivariateGamma_pos (by linarith)
    have h2 : 0 < multivariateGamma d (m / 2) := multivariateGamma_pos (by linarith)
    have h3 : 0 < ltPosModularFactor (choleskyOneAddOuter M) := ltPosModularFactor_pos _
    have h4 : 0 < (choleskyOneAddOuter M).1.det := det_pos_ltPos _
    positivity
  have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
  have hC_neTop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hγ, h0, ENNReal.ofReal_mul hC_pos.le, div_eq_mul_inv, mul_right_comm,
    mul_right_comm (ENNReal.ofReal C), ENNReal.mul_inv_cancel hC_ne0 hC_neTop, one_mul]

private lemma dotProduct_lowerTriangleMatrix_mulVec (x y : Fin d → ℝ) (t : lowerTriangle d → ℝ) :
    dotProduct x (lowerTriangleMatrix d t *ᵥ y) =
      ∑ ij : lowerTriangle d, x ij.1.1 * y ij.1.2 * t ij := by
  classical
  have hzero : ∀ q : Fin d × Fin d, x q.1 * (lowerTriangleMatrix d t q.1 q.2 * y q.2) =
      if h : q.2 ≤ q.1 then x q.1 * y q.2 * t ⟨q, h⟩ else 0 := by
    rintro ⟨i, j⟩
    by_cases h : j ≤ i
    · simp only [h, ↓reduceDIte, lowerTriangleMatrix_apply_of_le t h]; ring
    · simp [h, lowerTriangleMatrix_apply_of_lt t (not_le.mp h)]
  calc dotProduct x (lowerTriangleMatrix d t *ᵥ y)
      = ∑ q : Fin d × Fin d, x q.1 * (lowerTriangleMatrix d t q.1 q.2 * y q.2) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    _ = ∑ q : Fin d × Fin d, if h : q.2 ≤ q.1 then x q.1 * y q.2 * t ⟨q, h⟩ else 0 :=
        Finset.sum_congr rfl fun q _ ↦ hzero q
    _ = ∑ q ∈ {q : Fin d × Fin d | q.2 ≤ q.1},
          if h : q.2 ≤ q.1 then x q.1 * y q.2 * t ⟨q, h⟩ else 0 :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq ↦ by simp_all).symm
    _ = ∑ ij : lowerTriangle d, x ij.1.1 * y ij.1.2 * t ij := by
        rw [Finset.sum_subtype (p := fun q : Fin d × Fin d ↦ q.2 ≤ q.1) _ (fun q ↦ by simp)
          fun q ↦ if h : q.2 ≤ q.1 then x q.1 * y q.2 * t ⟨q, h⟩ else 0]
        exact Finset.sum_congr rfl fun ij _ ↦ dite_eq_left ij.2

/-- Product factorization of the Bartlett exponential expectation over `lowerTriangle d`:
for any `n : ℝ` and `x, y : Fin d → ℝ`,
`∫ T, exp ⟪x, T *ᵥ y⟫ ∂(bartlettLaw d n) = ∏ ij, ∫ s, exp (x ij.1.1 * y ij.1.2 * s) ∂μ_{n, ij}`. -/
theorem bartlett_exp_inner_eq_prod (n : ℝ) (x y : Fin d → ℝ) :
    ∫ t, Real.exp (dotProduct x (lowerTriangleMatrix d t *ᵥ y)) ∂bartlettLaw d n =
      ∏ ij : lowerTriangle d,
        ∫ s, Real.exp (x ij.1.1 * y ij.1.2 * s) ∂bartlettCoordinateMeasure (p := d) n ij := by
  simp_rw [dotProduct_lowerTriangleMatrix_mulVec, Real.exp_sum]
  rw [bartlettLaw_def]
  exact integral_fintype_prod_eq_prod
    (fun (ij : lowerTriangle d) (s : ℝ) ↦ Real.exp (x ij.1.1 * y ij.1.2 * s))

/-- Moment-generating function of the standard Gaussian law `N(0, 1)` governing off-diagonal
Bartlett coordinates: `∫ t, exp(a * t) ∂(gaussianReal 0 1) = exp(a ^ 2 / 2)`. -/
theorem offDiag_mgf_eq_exp (a : ℝ) :
    ∫ t, Real.exp (a * t) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf] using h

/-- Moment-generating function of a strictly lower-triangular Bartlett coordinate
(`ij.1.1 ≠ ij.1.2`):
`∫ t, exp(a * t) ∂(bartlettCoordinateMeasure n ij) = exp(a ^ 2 / 2)`. -/
theorem bartlettCoordinateMeasure_mgf_of_ne (n : ℝ) {ij : lowerTriangle d}
    (h : ij.1.1 ≠ ij.1.2) (a : ℝ) :
    ∫ t, Real.exp (a * t) ∂bartlettCoordinateMeasure (p := d) n ij = Real.exp (a ^ 2 / 2) := by
  rw [bartlettCoordinateMeasure_of_ne n h, offDiag_mgf_eq_exp]

/-- Integrability of `t ↦ exp(a * t)` against each Bartlett coordinate measure when
`(d : ℝ) - 1 < n`. -/
theorem integrable_exp_bartlettCoordinateMeasure {n : ℝ} (hn : (d : ℝ) - 1 < n)
    (ij : lowerTriangle d) (a : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (a * t)) (bartlettCoordinateMeasure (p := d) n ij) := by
  by_cases h : ij.1.1 = ij.1.2
  · rw [bartlettCoordinateMeasure_of_eq n h]
    have hk : 0 < n - (ij.1.1 : ℝ) := by
      have hi : (ij.1.1.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ij.1.1.2
      linarith
    rw [integrable_withDensity_iff (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    set c : ℝ := (2 : ℝ) ^ (1 - (n - ij.1.1) / 2) / Real.Gamma ((n - ij.1.1) / 2)
    have hΓ : 0 < Real.Gamma ((n - ij.1.1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ (c * Real.exp (a ^ 2)) * (t ^ (n - ij.1.1 - 1) * Real.exp (-t ^ 2 / 4)))
        (Ioi 0) := by
      refine Integrable.const_mul ?_ _
      have hbase := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (n - ij.1.1) / 2)
        (r := 1 / 4) (half_pos hk) (by norm_num)
      rw [← integrableOn_Ioi_comp_rpow_iff _ (p := 2) (by norm_num)] at hbase
      refine (hbase.const_mul (1 / 2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      simp only [smul_eq_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      rw [← Real.rpow_mul ht.le, Real.rpow_two]
      have hpow : t ^ ((2 : ℝ) - 1) * t ^ ((2 : ℝ) * ((n - ij.1.1) / 2 - 1)) =
          t ^ (n - ij.1.1 - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have he : -((1 / 4 : ℝ) * t ^ 2) = -t ^ 2 / 4 := by ring
      rw [he]
      calc (1 / 2 : ℝ) * (2 * t ^ ((2 : ℝ) - 1) * (t ^ ((2 : ℝ) * ((n - ij.1.1) / 2 - 1)) *
              Real.exp (-t ^ 2 / 4)))
          = (t ^ ((2 : ℝ) - 1) * t ^ ((2 : ℝ) * ((n - ij.1.1) / 2 - 1))) *
              Real.exp (-t ^ 2 / 4) := by ring
        _ = t ^ (n - ij.1.1 - 1) * Real.exp (-t ^ 2 / 4) := by rw [hpow]
    refine hdom_int.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine (Measurable.exp (measurable_const.mul measurable_id)).mul ?_
      exact ENNReal.measurable_toReal.comp <| ENNReal.measurable_ofReal.comp <|
        (measurable_const.mul (measurable_id.pow_const _)).mul
          (Measurable.exp ((measurable_id.pow_const 2).neg.div_const 2))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hdens_nn : 0 ≤ c * t ^ (n - ij.1.1 - 1) * Real.exp (-t ^ 2 / 2) := by positivity
      rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hdens_nn,
        abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hdens_nn)]
      have hquad : a * t + (-t ^ 2 / 2) ≤ a ^ 2 + (-t ^ 2 / 4) := by
        nlinarith [sq_nonneg (t / 2 - a)]
      calc Real.exp (a * t) * (c * t ^ (n - ij.1.1 - 1) * Real.exp (-t ^ 2 / 2))
          = c * t ^ (n - ij.1.1 - 1) * Real.exp (a * t + (-t ^ 2 / 2)) := by
            rw [Real.exp_add]; ring
        _ ≤ c * t ^ (n - ij.1.1 - 1) * Real.exp (a ^ 2 + (-t ^ 2 / 4)) := by
            gcongr
        _ = (c * Real.exp (a ^ 2)) * (t ^ (n - ij.1.1 - 1) * Real.exp (-t ^ 2 / 4)) := by
            rw [Real.exp_add]; ring
  · rw [bartlettCoordinateMeasure_of_ne n h]
    exact integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a

/-- Integrability of `T ↦ exp ⟪x, T *ᵥ y⟫` against `bartlettLaw d n` for `(d : ℝ) - 1 < n`. -/
theorem integrable_exp_inner_bartlettLaw {n : ℝ} (hn : (d : ℝ) - 1 < n) (x y : Fin d → ℝ) :
    Integrable (fun t ↦ Real.exp (dotProduct x (lowerTriangleMatrix d t *ᵥ y)))
      (bartlettLaw d n) := by
  have hdot : ∀ t : lowerTriangle d → ℝ,
      Real.exp (dotProduct x (lowerTriangleMatrix d t *ᵥ y)) =
        ∏ ij : lowerTriangle d, Real.exp (x ij.1.1 * y ij.1.2 * t ij) := fun t ↦ by
    rw [dotProduct_lowerTriangleMatrix_mulVec, Real.exp_sum]
  simp_rw [hdot]
  rw [bartlettLaw_def]
  exact Integrable.fintype_prod fun ij ↦
    integrable_exp_bartlettCoordinateMeasure hn ij (x ij.1.1 * y ij.1.2)

/-- Real-valued likelihood ratio of `M = T⁻¹ *ᵥ X` under `γ` versus `0`:
for `(d : ℝ) - 1 < m`, `γ, M : Fin d → ℝ`, and `A = choleskyOneAddOuter M`,
`p_{γ, m}^M(M) / p_{0, m}^M(M) = exp(-‖γ‖² / 2) * ∫ T, exp ⟪γ, T (A⁻¹ M)⟫ ∂(bartlettLaw d (m + 1))`.
-/
theorem triangularMaxInv_likelihoodRatio (γ : Fin d → ℝ) {m : ℝ} (hm : (d : ℝ) - 1 < m)
    (M : Fin d → ℝ) :
    triangularMaxInvDensity γ m M / triangularMaxInvDensity 0 m M =
      Real.exp (-(∑ i : Fin d, γ i ^ 2) / 2) *
        ∫ t, Real.exp (dotProduct γ
          (lowerTriangleMatrix d t *ᵥ ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M)))
          ∂bartlettLaw d (m + 1) := by
  have hm1 : (d : ℝ) - 1 < m + 1 := by linarith
  have hint := integrable_exp_inner_bartlettLaw hm1 γ ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M)
  have hlint_eq : (∫⁻ t, ENNReal.ofReal (Real.exp (dotProduct γ
        (lowerTriangleMatrix d t *ᵥ ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M))))
      ∂bartlettLaw d (m + 1)) =
      ENNReal.ofReal (∫ t, Real.exp (dotProduct γ
        (lowerTriangleMatrix d t *ᵥ ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M)))
      ∂bartlettLaw d (m + 1)) :=
    (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Real.exp_nonneg _)).symm
  have hdiv := triangularMaxInvDensityENNReal_div γ hm M
  rw [hlint_eq, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hdiv
  have hdiv_toReal := congrArg ENNReal.toReal hdiv
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal
    (mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ Real.exp_nonneg _))] at hdiv_toReal
  exact hdiv_toReal

/-- Rescaled sample-statistic likelihood ratio: setting `γ = √n • δ` and `m = n - 1` under
`(d : ℝ) < n` and transporting `bartlettLaw d n` to `scaledBartlettLaw d n` via `T̃ = (√n)⁻¹ • T`
yields
`p_{√n • δ, n - 1}^M(M) / p_{0, n - 1}^M(M) =
  exp(-(n / 2) * ‖δ‖²) * ∫ T̃, exp(n * ⟪δ, T̃ (A⁻¹ M)⟫) ∂(scaledBartlettLaw d n)`. -/
theorem sampleMaxInv_likelihoodRatio (δ : Fin d → ℝ) {n : ℝ} (hn : (d : ℝ) < n)
    (M : Fin d → ℝ) :
    triangularMaxInvDensity (Real.sqrt n • δ) (n - 1) M /
        triangularMaxInvDensity 0 (n - 1) M =
      Real.exp (-(n / 2) * ∑ i : Fin d, δ i ^ 2) *
        ∫ t, Real.exp (n * dotProduct δ
          (lowerTriangleMatrix d t *ᵥ ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M)))
          ∂scaledBartlettLaw d n := by
  have hn_pos : 0 < n := lt_of_le_of_lt d.cast_nonneg hn
  have hm : (d : ℝ) - 1 < n - 1 := by linarith
  have hprop := triangularMaxInv_likelihoodRatio (Real.sqrt n • δ) hm M
  rw [show n - 1 + 1 = n by ring] at hprop
  rw [hprop]
  congr 1
  · congr 1
    have hnorm : ∑ i : Fin d, (Real.sqrt n • δ) i ^ 2 = n * ∑ i : Fin d, δ i ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hn_pos.le, ← Finset.mul_sum]
    rw [hnorm]; ring
  · rw [scaledBartlettLaw_def, integral_map (by fun_prop) ?_]
    · refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      congr 1
      rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsq : n * (Real.sqrt n)⁻¹ = Real.sqrt n := by
        rw [mul_inv_eq_iff_eq_mul₀ hsqrt_ne, Real.mul_self_sqrt hn_pos.le]
      rw [← mul_assoc, hsq]
    · refine Measurable.aestronglyMeasurable <| Measurable.exp <| measurable_const.mul ?_
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦
          (continuous_lowerTriangleMatrix.matrix_elem i j).measurable.mul measurable_const)

end LikelihoodRatios

/-! ### Part 2: Sharp Sample-Size Threshold (`n > d`) and Intended-Domain Witnesses -/

section SampleCovarianceAndWitnesses

variable {n d : ℕ}

/-- Sample mean vector `(n : ℝ)⁻¹ • ∑ k : Fin n, X k` of `n` observations in `ℝ^d`. -/
def sampleMeanVec (X : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ k : Fin n, X k

theorem sampleMeanVec_def (X : Fin n → Fin d → ℝ) :
    sampleMeanVec X = (n : ℝ)⁻¹ • ∑ k : Fin n, X k := by
  rfl

@[simp, grind =]
theorem sampleMeanVec_apply (X : Fin n → Fin d → ℝ) (i : Fin d) :
    sampleMeanVec X i = (n : ℝ)⁻¹ * ∑ k : Fin n, X k i := by
  simp [sampleMeanVec, Finset.sum_apply]

/-- Unbiased empirical covariance matrix
`((n : ℝ) - 1)⁻¹ • ∑ k : Fin n, (X k - sampleMeanVec X) (X k - sampleMeanVec X)ᵀ` of `n`
observations in `ℝ^d`. -/
def unbiasedSampleCov (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ) - 1)⁻¹ •
    ∑ k : Fin n, Matrix.vecMulVec (X k - sampleMeanVec X) (X k - sampleMeanVec X)

theorem unbiasedSampleCov_def (X : Fin n → Fin d → ℝ) :
    unbiasedSampleCov X =
      ((n : ℝ) - 1)⁻¹ •
        ∑ k : Fin n, Matrix.vecMulVec (X k - sampleMeanVec X) (X k - sampleMeanVec X) := by
  rfl

/-- For `1 ≤ d` and `n ≤ d` (in particular at `n = d`), the unbiased empirical covariance matrix
`unbiasedSampleCov X` is never positive definite for any sample `X : Fin n → Fin d → ℝ`, because
the centered deviations `X k - sampleMeanVec X` sum to zero and therefore span a subspace of
dimension at most `n - 1 < d`. -/
theorem not_posDef_unbiasedSampleCov_of_le (hd : 1 ≤ d) (hn : n ≤ d)
    (X : Fin n → Fin d → ℝ) :
    ¬ (unbiasedSampleCov X).PosDef := by
  intro hpd
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hpd
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · let v : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
    have hv_ne : v ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
    have hv_pos := hpd.2 hv_ne
    simp [unbiasedSampleCov] at hv_pos
  · let Y : Fin n → Fin d → ℝ := fun k ↦ X k - sampleMeanVec X
    have hsum_Y : ∑ k : Fin n, Y k = 0 := by
      ext i
      simp only [Y, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, sampleMeanVec_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
    let F : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun v k ↦ dotProduct (Y k) v
        map_add' := fun u v ↦ by ext k; simp [dotProduct_add]
        map_smul' := fun c v ↦ by ext k; simp [dotProduct_smul] }
    let S : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ k : Fin n, w k
        map_add' := fun u v ↦ Finset.sum_add_distrib
        map_smul' := fun c w ↦ by simp [Finset.mul_sum] }
    have hrange_le : LinearMap.range F ≤ LinearMap.ker S := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ k : Fin n, dotProduct (Y k) v = 0
      rw [← sum_dotProduct, hsum_Y, zero_dotProduct]
    have hker_ne_top : LinearMap.ker S ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single ⟨0, hn_pos⟩ (1 : ℝ) : Fin n → ℝ) ∈ LinearMap.ker S := by
        rw [htop]; trivial
      rw [LinearMap.mem_ker] at hmem
      change ∑ k : Fin n, (Pi.single ⟨0, hn_pos⟩ (1 : ℝ) : Fin n → ℝ) k = 0 at hmem
      simp at hmem
    have hlt_n : Module.finrank ℝ (LinearMap.range F) < n := by
      calc Module.finrank ℝ (LinearMap.range F)
          ≤ Module.finrank ℝ (LinearMap.ker S) := Submodule.finrank_mono hrange_le
        _ < Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_lt hker_ne_top
        _ = n := Module.finrank_fin_fun ℝ
    have hker_ne_bot : LinearMap.ker F ≠ ⊥ := fun hbot ↦ by
      have heq := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hbot)
      rw [Module.finrank_fin_fun ℝ] at heq
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hvF : ∀ k : Fin n, dotProduct (Y k) v = 0 := fun k ↦
      congrFun (LinearMap.mem_ker.mp hv_mem) k
    have hquad_zero : dotProduct (star v) (unbiasedSampleCov X *ᵥ v) = 0 := by
      simp only [star_trivial, unbiasedSampleCov_def, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
      have hterm : ∀ k : Fin n, dotProduct v (Matrix.vecMulVec (Y k) (Y k) *ᵥ v) = 0 := fun k ↦ by
        have hcalc : dotProduct v (Matrix.vecMulVec (Y k) (Y k) *ᵥ v) =
            (dotProduct (Y k) v) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hcalc, hvF k, sq, mul_zero]
      simp [Y, hterm]
    exact (hpd.2 hv_ne).ne' hquad_zero

/-- For `1 ≤ d` and `n ≤ d`, the unbiased empirical covariance matrix `unbiasedSampleCov X` admits
no Cholesky factorization `L * Lᵀ` with `L ∈ LT⁺(d)` (`PosDiagLowerTriangular d`). -/
theorem no_cholesky_unbiasedSampleCov_of_le (hd : 1 ≤ d) (hn : n ≤ d)
    (X : Fin n → Fin d → ℝ) :
    ¬ ∃ L : PosDiagLowerTriangular d, L.1 * L.1ᵀ = unbiasedSampleCov X := by
  rintro ⟨L, hL⟩
  have hpd : (L.1 * L.1ᵀ).PosDef := choleskyReconstruction_coe L ▸ (choleskyReconstruction L).2
  rw [hL] at hpd
  exact not_posDef_unbiasedSampleCov_of_le hd hn X hpd

/-- Concrete counterexample at `n = d = 2`: the standard basis observations `X 0 = (1, 0)` and
`X 1 = (0, 1)` form a full-rank `2 × 2` sample matrix (`det = 1 ≠ 0`) with positive denominator
`(2 : ℝ) - 1 = 1 > 0`, yet `unbiasedSampleCov X` is not positive definite and admits no Cholesky
decomposition in `LT⁺(2)`. -/
theorem witness_unbiasedSampleCov_dim_two_no_cholesky :
    ∃ X : Fin 2 → Fin 2 → ℝ,
      0 < ((2 : ℝ) - 1) ∧
      (Matrix.of X).det ≠ 0 ∧
      ¬ (unbiasedSampleCov X).PosDef ∧
      ¬ ∃ L : PosDiagLowerTriangular 2, L.1 * L.1ᵀ = unbiasedSampleCov X := by
  let X : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  refine ⟨X, by norm_num, ?_,
    not_posDef_unbiasedSampleCov_of_le (by decide) le_rfl X,
    no_cholesky_unbiasedSampleCov_of_le (by decide) le_rfl X⟩
  simp [X, Matrix.det_fin_two]

/-- Non-vacuity witness on `LT⁺(2)` and nonzero `δ, M ∈ ℝ²`, verifying non-abelianity of
`LT⁺(2)`, positive modular factor, and non-trivial evaluation of both
`triangularMaxInv_likelihoodRatio` (`m = 2`) and `sampleMaxInv_likelihoodRatio` (`n = 3 > 2 = d`).
-/
theorem witness_ltPos_dim_two :
    ∃ (A B : PosDiagLowerTriangular 2), A * B ≠ B * A ∧
      0 < ltPosModularFactor A ∧
      triangularMaxInvDensity (![(1 : ℝ), 0]) (2 : ℝ) (![(1 : ℝ), 0]) /
        triangularMaxInvDensity 0 (2 : ℝ) (![(1 : ℝ), 0]) =
      Real.exp (-(1 / 2 : ℝ)) *
        ∫ t, Real.exp (dotProduct (![(1 : ℝ), 0])
          (lowerTriangleMatrix 2 t *ᵥ ((choleskyOneAddOuter (![(1 : ℝ), 0]))⁻¹.1 *ᵥ
            (![(1 : ℝ), 0])))) ∂bartlettLaw 2 3 ∧
      triangularMaxInvDensity (Real.sqrt 3 • ![(1 : ℝ), 0]) ((3 : ℝ) - 1) (![(1 : ℝ), 0]) /
        triangularMaxInvDensity 0 ((3 : ℝ) - 1) (![(1 : ℝ), 0]) =
      Real.exp (-(3 / 2 : ℝ)) *
        ∫ t, Real.exp (3 * dotProduct (![(1 : ℝ), 0])
          (lowerTriangleMatrix 2 t *ᵥ ((choleskyOneAddOuter (![(1 : ℝ), 0]))⁻¹.1 *ᵥ
            (![(1 : ℝ), 0])))) ∂scaledBartlettLaw 2 3 := by
  let A : PosDiagLowerTriangular 2 :=
    ⟨Matrix.of ![![2, 0], ![1, 1]], by
      intro i j (hij : i < j); fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> norm_num⟩
  let B : PosDiagLowerTriangular 2 :=
    ⟨Matrix.of ![![1, 0], ![1, 1]], by
      intro i j (hij : i < j); fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> norm_num⟩
  refine ⟨A, B, ?_, ltPosModularFactor_pos A, ?_, ?_⟩
  · intro h
    have h10 := congrArg (fun M : PosDiagLowerTriangular 2 ↦ M.1 1 0) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h10
  · have hlr := triangularMaxInv_likelihoodRatio (![(1 : ℝ), 0]) (m := 2) (by norm_num)
      (![(1 : ℝ), 0])
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at hlr
    rw [hlr]
    congr 1; congr 1; norm_num [Fin.sum_univ_two]
  · have hslr := sampleMaxInv_likelihoodRatio (![(1 : ℝ), 0]) (n := 3) (by norm_num)
      (![(1 : ℝ), 0])
    rw [hslr]
    congr 1; congr 1; norm_num [Fin.sum_univ_two]

end SampleCovarianceAndWitnesses

end Papers.arxiv_2208_07610
