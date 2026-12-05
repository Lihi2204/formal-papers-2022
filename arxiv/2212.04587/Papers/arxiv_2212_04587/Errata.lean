module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v1), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2212_04587.ComparisonExample
public import Papers.arxiv_2212_04587.ComparisonModeShift
public import Papers.arxiv_2212_04587.LinearGaussianMUD
public import Papers.arxiv_2212_04587.PcaApplications
public import Papers.arxiv_2212_04587.PcaModels

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Source Discrepancy Witnesses and Sharp Repairs (`arXiv:2212.04587`)

Formalization of statement discrepancies, counterexample witnesses on canonical measure-theoretic
and Euclidean carriers, and sharp repaired formulations for Michael Pilosov, Carlos
del-Castillo-Negrete, Tian Yu Yen, Troy Butler, and Clint Dawson, *Parameter Estimation with
Maximal Updated Densities* (`arXiv:2212.04587`, `main.tex`). All
theorems in this file depend only on the standard Lean axioms.

## Main declarations

- **Discrepancy 1 (`\label{eq:exp_r_deriv}`, Section 2.1.1, line 478)**:
  - `Papers.arxiv_2212_04587.double_counted_gaussian_integral_lt_one`: integrating
    `gaussianPDFReal 0 1` against `gaussianReal 0 1` yields `< 1` (`≠ 1`).
  - `Papers.arxiv_2212_04587.double_counted_uniform_lintegral_eq_half`: integrating
    `uniformUnitIntervalNegOneOne` against `volume.withDensity uniformUnitIntervalNegOneOne` yields
    `1 / 2 ≠ 1`, contrasted with normalization against `volume`.
  - `Papers.arxiv_2212_04587.exists_double_counted_init_integral_ne_one`: witness satisfying all
    standing DCI and predictability assumptions whose `dℙ_init`-weighted integral fails to equal
    `1`, contrasted with `lintegral_dciUpdatedDensity_eq_one` and
    `integral_toReal_dciDensityRatio_eq_one`.
- **Discrepancy 2 (`\label{sec:comparison_example}`, Section 2.2.1, lines 592–593, 631–636)**:
  - `Papers.arxiv_2212_04587.not_isPredictable_gaussian_quinticPushforwardDensity`: refutation of
    predictability on `ℝ` for the untruncated `N(0.25, 0.1^2)` density against
    `quinticPushforwardDensity`, contrasted with `isPredictable_gaussian_quinticPushforwardDensity`.
  - `Papers.arxiv_2212_04587.quintic_mode_shift_summary`: synthesis of predictability after
    truncation, refutation of `0.25^(1/5)`, and strict inequality `0.25^(1/5) < quinticMudTargetLam`
    at the unique maximizer `q_star^(1/5)`.
- **Discrepancy 3 (`\label{thm:MUD_existence_uniqueness}`, Theorem 4.1(c), line 1016)**:
  - `Papers.arxiv_2212_04587.exists_square_mudPoint_ne_inv_mulVec_y`: concrete `1 × 1` full-rank
    linear Gaussian witness showing `mudPoint ≠ A⁻¹ y` when `b ≠ 0`, contrasted with the repaired
    formula `mudPoint = A⁻¹ (y - b)` (`mudPoint_eq_inv_sub`).
- **Discrepancy 4 (`\label{sec:high-dim-linear-example}`, Section 4.5, lines 1090–1093)**:
  - `Papers.arxiv_2212_04587.mapPoint_sub_eq_woodbury`,
    `Papers.arxiv_2212_04587.mapPoint_eq_convex_comb_mudPoint_of_dim_one`: general Woodbury form
    of `mapPoint - lam₀` and sharp `m = 1` collinearity/convex-combination theorem.
  - `Papers.arxiv_2212_04587.exists_mapPoint_not_collinear_with_mudPoint`: concrete `2 × 3`
    full-rank linear Gaussian witness satisfying the spectral predictability criterion (`2 < 4`),
    with `mudPoint = (3, 9, 0)` and `mapPoint = (2, 8, 0)` not collinear with `lam₀ = 0`.
  - `Papers.arxiv_2212_04587.range_mul_transpose_eq_orthogonal_ker_mul`,
    `Papers.arxiv_2212_04587.mapPoint_sub_mem_orthogonal_ker_mul`: repaired subspace
    characterization `range (S_init * Aᵀ) = (ker (A * S_init))ᗮ` and membership of
    `mapPoint - lam₀`.
  - `Papers.arxiv_2212_04587.exists_mapPoint_not_mem_orthogonal_ker_mul`: concrete `2 × 2` witness
    showing `mapPoint - lam₀ ∉ (ker (S_init * A))ᗮ`.
- **Discrepancy 5 (`\label{sec:PCA}`, lines 1209, 1215; `\label{eq:adcirc_lambda_domain}`, line
  1379)**:
  - `Papers.arxiv_2212_04587.svd_right_factor_erratum_witness`: combining
    `exists_svd_diagonalizes_transpose_mul` and `exists_svd_V_not_diagonalizes_mul_transpose`.
  - `Papers.arxiv_2212_04587.pcaMap_eval_of_variance_noise`,
    `Papers.arxiv_2212_04587.pca_noise_variance_vs_stddev_witness`: contrasting literal
    `N(0, σ_i)` variance noise (yielding component law `N(0, 1 / 2) ≠ N(0, 1)`) against
    standard-deviation variance `σ_i^2` (yielding `N(0, 1)` via `hasLaw_pcaMap_eval`).
  - `Papers.arxiv_2212_04587.adcirc_domain_upper_endpoint_discrepancy`: verification that `±50%`
    around `0.067` gives upper endpoint `0.1005 < 0.1105` and `(0.105, 0.0025)` separates the
    intervals.

## Source correspondence

- `main.tex`:
  - Section 2.1.1 (`\label{eq:exp_r_deriv}`, line 478): Discrepancy 1.
  - Section 2.2.1 (`\label{sec:comparison_example}`, lines 592–593, 631–636): Discrepancy 2.
  - Theorem 4.1(c) (`\label{thm:MUD_existence_uniqueness}`, line 1016): Discrepancy 3.
  - Section 4.5 (`\label{sec:high-dim-linear-example}`, lines 1090–1093): Discrepancy 4.
  - Section 5 (`\label{sec:PCA}`, lines 1209, 1215) and Section 6.2
    (`\label{eq:adcirc_lambda_domain}`, line 1379): Discrepancy 5.

## Formalization notes

All five items above record concrete statement discrepancies between the compiled source text of
`arXiv:2212.04587` and the underlying mathematics, together with formal counterexamples and sharp
repaired statements.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2212_04587

noncomputable section

/-! ### Erratum 1: Double-Counted Initial Density in `\label{eq:exp_r_deriv}` (Line 478) -/

section Erratum1

private lemma gaussianPDFReal_zero_one_le_half (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  rw [gaussianPDFReal_def]
  have hexp : rexp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num)
  have hsqrt : (2 : ℝ) ≤ √(2 * π * ((1 : ℝ≥0) : ℝ)) := by
    calc
      (2 : ℝ) = √((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(2 * π * ((1 : ℝ≥0) : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [NNReal.coe_one, mul_one]
          nlinarith [Real.two_le_pi]
  have hinv : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hsqrt
  have hexp_nonneg : 0 ≤ rexp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := Real.exp_nonneg _
  nlinarith

/-- Integrating `gaussianPDFReal 0 1` against `gaussianReal 0 1` (as in the first integral of
`\label{eq:exp_r_deriv}`, line 478, with `Q = id` and `π_init = π_obs = π_pred = N(0, 1)`)
double-counts the initial density and yields a value strictly less than `1`. -/
theorem double_counted_gaussian_integral_lt_one :
    ∫ x, gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) < 1 ∧
      ∫ x, gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) ≠ 1 := by
  have hint : Integrable (gaussianPDFReal 0 1) (gaussianReal 0 1) := by
    refine Integrable.of_mem_Icc (0 : ℝ) (1 / 2) (by fun_prop) ?_
    exact ae_of_all _ fun x ↦
      ⟨gaussianPDFReal_nonneg 0 1 x, gaussianPDFReal_zero_one_le_half x⟩
  have hle : ∫ x, gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) ≤ 1 / 2 := by
    calc
      ∫ x, gaussianPDFReal 0 1 x ∂(gaussianReal 0 1)
        ≤ ∫ _ : ℝ, (1 / 2 : ℝ) ∂(gaussianReal 0 1) :=
          integral_mono hint (integrable_const (1 / 2 : ℝ)) gaussianPDFReal_zero_one_le_half
      _ = 1 / 2 := by simp
  have hlt : ∫ x, gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) < 1 := by linarith
  exact ⟨hlt, hlt.ne⟩

/-- Integrating `uniformUnitIntervalNegOneOne` against `volume.withDensity
uniformUnitIntervalNegOneOne` evaluates explicitly to `1 / 2 ≠ 1`, whereas integrating the updated
density against Lebesgue measure `volume` gives `1`. -/
theorem double_counted_uniform_lintegral_eq_half :
    ∫⁻ x, uniformUnitIntervalNegOneOne x ∂(volume.withDensity uniformUnitIntervalNegOneOne) =
        1 / 2 ∧
      ∫⁻ x, uniformUnitIntervalNegOneOne x ∂(volume.withDensity uniformUnitIntervalNegOneOne) ≠
        1 ∧
      ∫⁻ x, dciUpdatedDensity id uniformUnitIntervalNegOneOne uniformUnitIntervalNegOneOne
          uniformUnitIntervalNegOneOne x ∂(volume.withDensity uniformUnitIntervalNegOneOne) =
        1 / 2 ∧
      ∫⁻ x, dciUpdatedDensity id uniformUnitIntervalNegOneOne uniformUnitIntervalNegOneOne
          uniformUnitIntervalNegOneOne x ∂volume = 1 := by
  have hupd_eq : dciUpdatedDensity id uniformUnitIntervalNegOneOne uniformUnitIntervalNegOneOne
      uniformUnitIntervalNegOneOne = uniformUnitIntervalNegOneOne := by
    funext x
    rw [dciUpdatedDensity_apply, dciDensityRatio_apply, id_eq, uniformUnitIntervalNegOneOne_apply]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx, ENNReal.div_self (by norm_num) (by norm_num), mul_one]
    · rw [Set.indicator_of_notMem hx, zero_mul]
  have hval : ∫⁻ x, uniformUnitIntervalNegOneOne x
      ∂(volume.withDensity uniformUnitIntervalNegOneOne) = 1 / 2 := by
    rw [lintegral_withDensity_eq_lintegral_mul volume measurable_uniformUnitIntervalNegOneOne
      measurable_uniformUnitIntervalNegOneOne]
    have hmul : (uniformUnitIntervalNegOneOne * uniformUnitIntervalNegOneOne) =
        Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 4 : ℝ≥0∞)) := by
      funext x
      rw [Pi.mul_apply, uniformUnitIntervalNegOneOne_apply]
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        simp only [one_div]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hmul, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    have htwo : (1 : ℝ) - -1 = 2 := by norm_num
    rw [htwo, ENNReal.ofReal_ofNat]
    have h14 : (1 / 4 : ℝ≥0∞) = (((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
      rw [ENNReal.coe_div (by norm_num)]; rfl
    have h12 : (1 / 2 : ℝ≥0∞) = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
      rw [ENNReal.coe_div (by norm_num)]; rfl
    rw [h14, h12, show (2 : ℝ≥0∞) = (((2 : ℝ≥0) : ℝ≥0∞)) by rfl, ← ENNReal.coe_mul,
      ENNReal.coe_inj]
    norm_num
  have hne : (1 / 2 : ℝ≥0∞) ≠ 1 := by
    intro h
    have h' := congrArg ENNReal.toReal h
    norm_num at h'
  have hnorm : ∫⁻ x, dciUpdatedDensity id uniformUnitIntervalNegOneOne
      uniformUnitIntervalNegOneOne uniformUnitIntervalNegOneOne x ∂volume = 1 := by
    have hprob_uni : IsProbabilityMeasure (volume.withDensity uniformUnitIntervalNegOneOne) :=
      isProbabilityMeasure_uniformUnitIntervalNegOneOne
    refine lintegral_dciUpdatedDensity_eq_one volume volume id uniformUnitIntervalNegOneOne
      uniformUnitIntervalNegOneOne uniformUnitIntervalNegOneOne
      (volume.withDensity uniformUnitIntervalNegOneOne) measurable_id
      measurable_uniformUnitIntervalNegOneOne measurable_uniformUnitIntervalNegOneOne
      measurable_uniformUnitIntervalNegOneOne ?_ rfl ?_ ?_
    · rw [dciPredictedMeasure_def, Measure.map_id]
    · exact ae_of_all _ fun x ↦ by
        rw [uniformUnitIntervalNegOneOne_apply]
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
        · simp [hx]
        · simp [hx]
    · refine ae_of_all _ fun _ h ↦ h
  refine ⟨hval, ?_, ?_, hnorm⟩
  · rw [hval]; exact hne
  · rw [hupd_eq]; exact hval

/-- Counterexample witness for `\label{eq:exp_r_deriv}` (line 478) satisfying all standing DCI and
predictability assumptions, showing that integrating `π_update` against `dℙ_init` fails to equal
`1`, contrasted with the repaired normalizations `lintegral_dciUpdatedDensity_eq_one` and
`integral_toReal_dciDensityRatio_eq_one`. -/
theorem exists_double_counted_init_integral_ne_one :
    ∃ (μΛ μD : Measure ℝ) (Q : ℝ → ℝ) (π_init π_obs π_pred : ℝ → ℝ≥0∞) (P_obs : Measure ℝ),
      Measurable Q ∧ Measurable π_init ∧ Measurable π_obs ∧ Measurable π_pred ∧
        IsProbabilityMeasure (μΛ.withDensity π_init) ∧ IsProbabilityMeasure P_obs ∧
        dciPredictedMeasure Q (μΛ.withDensity π_init) = μD.withDensity π_pred ∧
        P_obs = μD.withDensity π_obs ∧ IsPredictable π_obs π_pred μD ∧
        ∫⁻ lam, dciUpdatedDensity Q π_init π_obs π_pred lam ∂(μΛ.withDensity π_init) ≠ 1 ∧
        ∫ lam, (dciUpdatedDensity Q π_init π_obs π_pred lam).toReal
          ∂(μΛ.withDensity π_init) < 1 ∧
        ∫ lam, (dciUpdatedDensity Q π_init π_obs π_pred lam).toReal
          ∂(μΛ.withDensity π_init) ≠ 1 ∧
        ∫⁻ lam, dciUpdatedDensity Q π_init π_obs π_pred lam ∂μΛ = 1 ∧
        ∫ q, (dciDensityRatio π_obs π_pred q).toReal
          ∂(dciPredictedMeasure Q (μΛ.withDensity π_init)) = 1 := by
  let g := gaussianPDF 0 1
  have hg_meas : Measurable g := measurable_gaussianPDF 0 1
  have hwith : volume.withDensity g = gaussianReal 0 1 :=
    (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm
  have hprob : IsProbabilityMeasure (volume.withDensity g) := by
    rw [hwith]
    infer_instance
  have hpred : dciPredictedMeasure id (volume.withDensity g) = volume.withDensity g := by
    rw [dciPredictedMeasure_def, Measure.map_id]
  have hpredict : IsPredictable g g volume :=
    (isPredictable_iff g g volume).2 ⟨1, one_pos, ae_of_all _ fun q ↦ by simp⟩
  have hupd_eq : dciUpdatedDensity id g g g = g := by
    funext x
    rw [dciUpdatedDensity_apply, dciDensityRatio_apply, id_eq]
    have hpos : g x ≠ 0 := (gaussianPDF_pos 0 one_ne_zero x).ne'
    rw [ENNReal.div_self hpos gaussianPDF_ne_top, mul_one]
  have htoReal : (fun x ↦ (dciUpdatedDensity id g g g x).toReal) = gaussianPDFReal 0 1 := by
    funext x
    rw [hupd_eq]
    exact toReal_gaussianPDF x
  have hgauss := double_counted_gaussian_integral_lt_one
  have hreal_lt : ∫ lam, (dciUpdatedDensity id g g g lam).toReal ∂(volume.withDensity g) < 1 := by
    rw [hwith, htoReal]
    exact hgauss.1
  have hlint_ne : ∫⁻ lam, dciUpdatedDensity id g g g lam ∂(volume.withDensity g) ≠ 1 := by
    intro hlint
    have hae_top : ∀ᵐ lam ∂(volume.withDensity g), dciUpdatedDensity id g g g lam ≠ ⊤ := by
      refine ae_of_all _ fun lam ↦ ?_
      rw [hupd_eq]
      exact gaussianPDF_ne_top
    have hofReal : ∫ lam, (dciUpdatedDensity id g g g lam).toReal ∂(volume.withDensity g) = 1 := by
      rw [integral_toReal
          (measurable_dciUpdatedDensity measurable_id hg_meas hg_meas hg_meas).aemeasurable
          (by filter_upwards [hae_top] with x hx; exact hx.lt_top),
        hlint, ENNReal.toReal_one]
    linarith
  have hfin : ∀ᵐ q ∂volume, g q ≠ ⊤ := ae_of_all _ fun _ ↦ gaussianPDF_ne_top
  have hnull : ∀ᵐ q ∂volume, g q = 0 → g q = 0 := ae_of_all _ fun _ h ↦ h
  exact ⟨volume, volume, id, g, g, g, gaussianReal 0 1, measurable_id, hg_meas, hg_meas,
    hg_meas, hprob, inferInstance, hpred, hwith.symm, hpredict, hlint_ne, hreal_lt, hreal_lt.ne,
    lintegral_dciUpdatedDensity_eq_one volume volume id g g g (gaussianReal 0 1) measurable_id
      hg_meas hg_meas hg_meas hpred hwith.symm hfin hnull,
    integral_toReal_dciDensityRatio_eq_one volume volume id g g g (gaussianReal 0 1) hg_meas
      hg_meas hpred hwith.symm hfin hpredict⟩

end Erratum1

/-! ### Erratum 2: Quintic Predictability & Mode Shift -/

section Erratum2

/-- Refutation of predictability on `ℝ` for lines 592–593 of `main.tex`: the untruncated
`N(0.25, 0.1^2)` density is strictly positive on `(1, ∞)` where `quinticPushforwardDensity`
vanishes identically, so `IsPredictable` fails with respect to Lebesgue measure `volume` (in
contrast to the truncated density `isPredictable_gaussian_quinticPushforwardDensity`). -/
theorem not_isPredictable_gaussian_quinticPushforwardDensity :
    ¬ IsPredictable (fun q ↦ ENNReal.ofReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) q))
        quinticPushforwardDensity volume := by
  intro hpred
  have hae := hpred.ae_eq_zero_of_eq_zero
  have hsub : Set.Ioi (1 : ℝ) ⊆
      {q : ℝ | ¬ (quinticPushforwardDensity q = 0 →
        ENNReal.ofReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) q) = 0)} := by
    intro q hq himp
    have hnot : q ∉ Set.Icc (-1 : ℝ) 1 := fun hc ↦ by linarith [hc.2, Set.mem_Ioi.1 hq]
    have hpred0 : quinticPushforwardDensity q = 0 := by
      rw [quinticPushforwardDensity_apply, ite_eq_right hnot]
    have hobs0 := himp hpred0
    have hpos : 0 < ENNReal.ofReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) q) :=
      ENNReal.ofReal_pos.2 (gaussianPDFReal_pos _ _ _ (by norm_num))
    exact hpos.ne' hobs0
  have hvol0 : volume (Set.Ioi (1 : ℝ)) = 0 := measure_mono_null hsub (ae_iff.1 hae)
  rw [Real.volume_Ioi] at hvol0
  exact ENNReal.top_ne_zero hvol0

/-- Synthesis of the mode-shift correction in `\label{sec:comparison_example}` (lines 592–593,
631–636): truncating `N(0.25, 0.1^2)` to `[-1, 1]` restores `IsPredictable`, while the Jacobian
factor `5 λ^4` shifts the unique MUD point strictly above `0.25^(1/5)` to `q_star^(1/5)`. -/
theorem quintic_mode_shift_summary :
    IsPredictable
        (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
          (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q))
        quinticPushforwardDensity volume ∧
      quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))
          ((0.25 : ℝ) ^ (1 / 5 : ℝ)) <
        quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))
          ((0.28 : ℝ) ^ (1 / 5 : ℝ)) ∧
      quinticUpdatedDensityReal
          (Set.indicator (Set.Icc (-1 : ℝ) 1) (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)))
          ((0.25 : ℝ) ^ (1 / 5 : ℝ)) <
        quinticUpdatedDensityReal
          (Set.indicator (Set.Icc (-1 : ℝ) 1) (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)))
          ((0.28 : ℝ) ^ (1 / 5 : ℝ)) ∧
      IsUniqueMudPointReal
        (fun lam : Set.Icc (-1 : ℝ) 1 ↦
          quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) lam)
        ⟨quinticMudTargetLam, quinticMudTargetLam_mem_Icc⟩ ∧
      (0.25 : ℝ) ^ (1 / 5 : ℝ) < quinticMudTargetLam ∧
      quinticMudTargetLam ≠ (0.25 : ℝ) ^ (1 / 5 : ℝ) := by
  have hsqrt : (5 : ℝ) < √(189 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hq_lt : (0.25 : ℝ) < quinticMudTargetQ := by
    rw [quinticMudTargetQ_def]
    linarith
  have hlam_lt : (0.25 : ℝ) ^ (1 / 5 : ℝ) < quinticMudTargetLam := by
    rw [quinticMudTargetLam_def]
    exact Real.rpow_lt_rpow (by norm_num) hq_lt (by norm_num)
  exact ⟨isPredictable_gaussian_quinticPushforwardDensity, quinticUpdatedDensityReal_quarter_lt,
    quinticUpdatedDensityReal_truncated_quarter_lt,
    isUniqueMudPointReal_quinticUpdatedDensityReal_Icc, hlam_lt, hlam_lt.ne'⟩

end Erratum2

/-! ### Erratum 3: Square Case in Theorem 4.1(c) (`\label{thm:MUD_existence_uniqueness}`, L1016) -/

section Erratum3

/-- Concrete `1 × 1` full-rank linear-Gaussian witness satisfying all hypotheses of
`\label{thm:MUD_existence_uniqueness}` (`A = 1`, `b = ![1]`, `y = ![2]`, `lam₀ = 0`,
`S_init = ![2]`, `S_obs = 1`), where `mudPoint = ![1] ≠ ![2] = A⁻¹ y`, contrasted with the repaired
formula `mudPoint A b lam₀ S_init y = A⁻¹.toEuclideanLin (y - b)` (`mudPoint_eq_inv_sub`). -/
theorem exists_square_mudPoint_ne_inv_mulVec_y :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (lam₀ : EuclideanSpace ℝ (Fin 1)) (S_init : Matrix (Fin 1) (Fin 1) ℝ)
      (y : EuclideanSpace ℝ (Fin 1)) (S_obs : Matrix (Fin 1) (Fin 1) ℝ),
      A = 1 ∧ b = WithLp.toLp 2 ![1] ∧ y = WithLp.toLp 2 ![2] ∧
        A.rank = 1 ∧ S_init.PosDef ∧ S_obs.PosDef ∧ (predCov A S_init - S_obs).PosDef ∧
        IsPredictable (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) volume ∧
        mudPoint A b lam₀ S_init y ≠ A⁻¹.toEuclideanLin y ∧
        mudPoint A b lam₀ S_init y = A⁻¹.toEuclideanLin (y - b) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
  let S_init : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let S_obs : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : A.rank = 1 := by simp [A]
  have hS_init : S_init.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    norm_num
  have hS_obs : S_obs.PosDef := Matrix.PosDef.one
  have hsub : (predCov A S_init - S_obs).PosDef := by
    have hpred : predCov A S_init = Matrix.diagonal ![2] := by
      simp [predCov_def, A, S_init]
    rw [hpred, show Matrix.diagonal ![(2 : ℝ)] - S_obs = Matrix.diagonal ![1] by
      ext i j; fin_cases i; fin_cases j; simp [S_obs]; norm_num, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    norm_num
  have hpredict : IsPredictable (multivariateGaussianPDF y S_obs)
      (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) volume :=
    isPredictable_multivariateGaussianPDF_of_posDef_sub y (qoiAffine A b lam₀) hS_obs
      (posDef_predCov_of_rank_eq hA hS_init) hsub
  have hrepaired : mudPoint A b lam₀ S_init y = A⁻¹.toEuclideanLin (y - b) :=
    mudPoint_eq_inv_sub hA b lam₀ hS_init y
  have hne : mudPoint A b lam₀ S_init y ≠ A⁻¹.toEuclideanLin y := by
    rw [hrepaired]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [A, b, y, Matrix.toEuclideanLin] at h0
  exact ⟨A, b, lam₀, S_init, y, S_obs, rfl, rfl, rfl, hA, hS_init, hS_obs, hsub, hpredict,
    hne, hrepaired⟩

end Erratum3

/-! ### Erratum 4: Non-Collinearity (`m ≥ 2`) & `𝒩(A Σ_init)⊥` (Section 4.5, Lines 1090–1093) -/

section Erratum4

/-- Woodbury identity for the Bayesian MAP step `mapPoint - lam₀` valid for any `A` (without
requiring `A` to have full row rank) whenever `S_init.PosDef` and `S_obs.PosDef`. -/
theorem mapPoint_sub_eq_woodbury {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    mapPoint A b lam₀ S_init y S_obs - lam₀ =
      (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹).toEuclideanLin
        (y - b - A.toEuclideanLin lam₀) := by
  have hpred_psd : (predCov A S_init).PosSemidef := by
    rw [predCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hS_init.posSemidef.mul_mul_conjTranspose_same A
  have hsum_pd : (predCov A S_init + S_obs).PosDef := hS_obs.posSemidef_add hpred_psd
  have hP_pd : (Aᵀ * S_obs⁻¹ * A + S_init⁻¹).PosDef := by
    rw [add_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hS_init.inv.woodbury_posDef hS_obs.inv A
  have hSi : S_init⁻¹ * S_init = 1 :=
    Matrix.nonsing_inv_mul S_init ((Matrix.isUnit_iff_isUnit_det S_init).mp hS_init.isUnit)
  have hsum_inv : (predCov A S_init + S_obs) * (predCov A S_init + S_obs)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hsum_pd.isUnit)
  have hleft : (Aᵀ * S_obs⁻¹ * A + S_init⁻¹) *
      (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹) = Aᵀ * S_obs⁻¹ := by
    rw [Matrix.add_mul]
    have h1 : (Aᵀ * S_obs⁻¹ * A) * (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹) =
        Aᵀ * S_obs⁻¹ * (predCov A S_init) * (predCov A S_init + S_obs)⁻¹ := by
      simp only [predCov_def, Matrix.mul_assoc]
    have h2 : S_init⁻¹ * (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹) =
        Aᵀ * S_obs⁻¹ * S_obs * (predCov A S_init + S_obs)⁻¹ := by
      have hSo : S_obs⁻¹ * S_obs = 1 :=
        Matrix.nonsing_inv_mul S_obs ((Matrix.isUnit_iff_isUnit_det S_obs).mp hS_obs.isUnit)
      calc
        S_init⁻¹ * (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹)
          = (S_init⁻¹ * S_init) * Aᵀ * (predCov A S_init + S_obs)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = Aᵀ * (S_obs⁻¹ * S_obs) * (predCov A S_init + S_obs)⁻¹ := by
            rw [hSi, Matrix.one_mul, hSo, Matrix.mul_one]
        _ = Aᵀ * S_obs⁻¹ * S_obs * (predCov A S_init + S_obs)⁻¹ := by
            simp only [Matrix.mul_assoc]
    calc
      (Aᵀ * S_obs⁻¹ * A) * (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹) +
          S_init⁻¹ * (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹)
        = Aᵀ * S_obs⁻¹ * (predCov A S_init) * (predCov A S_init + S_obs)⁻¹ +
            Aᵀ * S_obs⁻¹ * S_obs * (predCov A S_init + S_obs)⁻¹ := by rw [h1, h2]
      _ = (Aᵀ * S_obs⁻¹ * (predCov A S_init + S_obs)) * (predCov A S_init + S_obs)⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = Aᵀ * S_obs⁻¹ := by
          rw [Matrix.mul_assoc, hsum_inv, Matrix.mul_one]
  have hgain : mapCov A S_init S_obs * Aᵀ * S_obs⁻¹ =
      S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ := by
    have hdet : IsUnit (Aᵀ * S_obs⁻¹ * A + S_init⁻¹).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hP_pd.isUnit
    calc
      mapCov A S_init S_obs * Aᵀ * S_obs⁻¹
        = (Aᵀ * S_obs⁻¹ * A + S_init⁻¹)⁻¹ * (Aᵀ * S_obs⁻¹) := by
          rw [mapCov_def, Matrix.mul_assoc]
      _ = (Aᵀ * S_obs⁻¹ * A + S_init⁻¹)⁻¹ * ((Aᵀ * S_obs⁻¹ * A + S_init⁻¹) *
            (S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹)) := by rw [hleft]
      _ = S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [mapPoint_apply, add_sub_cancel_left, hgain]

/-- Sharp `m = 1` repair for lines 1091–1093: when the QoI output dimension is `m = 1`, `mapPoint`
always lies on the open segment between `lam₀` and `mudPoint` as a strict convex combination
`(1 - t) • lam₀ + t • mudPoint` with `t = Σ_pred / (Σ_pred + Σ_obs) ∈ (0, 1)`. -/
theorem mapPoint_eq_convex_comb_mudPoint_of_dim_one {p : ℕ} {A : Matrix (Fin 1) (Fin p) ℝ}
    (hA : A.rank = 1) (b : EuclideanSpace ℝ (Fin 1)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin 1)) {S_obs : Matrix (Fin 1) (Fin 1) ℝ} (hS_obs : S_obs.PosDef) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      mapPoint A b lam₀ S_init y S_obs =
        (1 - t) • lam₀ + t • mudPoint A b lam₀ S_init y := by
  have hpred_pd := posDef_predCov_of_rank_eq hA hS_init
  let aPred : ℝ := predCov A S_init 0 0
  let aObs : ℝ := S_obs 0 0
  have haPred : 0 < aPred := by
    have hdiag : predCov A S_init = Matrix.diagonal ![aPred] := by
      ext i j; fin_cases i; fin_cases j; simp [aPred]
    rw [hdiag, Matrix.posDef_diagonal_iff] at hpred_pd
    exact hpred_pd 0
  have haObs : 0 < aObs := by
    have hdiag : S_obs = Matrix.diagonal ![aObs] := by
      ext i j; fin_cases i; fin_cases j; simp [aObs]
    rw [hdiag, Matrix.posDef_diagonal_iff] at hS_obs
    exact hS_obs 0
  let t : ℝ := aPred / (aPred + aObs)
  have ht_pos : 0 < t := div_pos haPred (add_pos haPred haObs)
  have ht_lt : t < 1 := (div_lt_one (add_pos haPred haObs)).2 (by linarith)
  have hinv_rel : (predCov A S_init + S_obs)⁻¹ = t • (predCov A S_init)⁻¹ := by
    have hsum_eq : predCov A S_init + S_obs =
        (aPred + aObs) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [aPred, aObs]
    have hpred_eq : predCov A S_init = aPred • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [aPred]
    have h1 : (predCov A S_init + S_obs)⁻¹ =
        (aPred + aObs)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hsum_eq, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by linarith), one_smul]
    have h2 : (predCov A S_init)⁻¹ = aPred⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hpred_eq, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ haPred.ne', one_smul]
    rw [h1, h2, smul_smul]
    congr 1
    simp only [t]
    field_simp [haPred.ne', show aPred + aObs ≠ 0 by linarith]
  have hsub_eq : mapPoint A b lam₀ S_init y S_obs - lam₀ =
      t • (mudPoint A b lam₀ S_init y - lam₀) := by
    rw [mapPoint_sub_eq_woodbury A b lam₀ hS_init y hS_obs, mudPoint_apply,
      add_sub_cancel_left, hinv_rel, Matrix.mul_smul]
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine ⟨t, ht_pos, ht_lt, ?_⟩
  rw [eq_add_of_sub_eq hsub_eq]
  module

private lemma diag_two_eigenvalues₀_0_le {a b : ℝ} (hab : b ≤ a)
    (hD : (Matrix.diagonal ![a, b]).IsHermitian) :
    hD.eigenvalues₀ 0 ≤ a := by
  have hmem : RCLike.ofReal (hD.eigenvalues₀ 0) ∈ (Matrix.diagonal ![a, b]).charpoly.roots := by
    rw [hD.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map.2 ⟨0, Finset.mem_val.mpr (Finset.mem_univ 0), rfl⟩
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] at hmem
  · simp only [RCLike.ofReal_real_eq_id, id_eq, Multiset.mem_bind, Finset.mem_val,
      Finset.mem_univ, true_and, Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hmem
    rcases hmem with ⟨i, hi⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hi
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hi
      linarith
  · simp [Polynomial.X_sub_C_ne_zero]

private lemma le_diag_two_eigenvalues₀_1 {a b : ℝ} (hab : a ≤ b)
    (hD : (Matrix.diagonal ![a, b]).IsHermitian) :
    a ≤ hD.eigenvalues₀ ⟨1, by decide⟩ := by
  have hmem : RCLike.ofReal (hD.eigenvalues₀ ⟨1, by decide⟩) ∈
      (Matrix.diagonal ![a, b]).charpoly.roots := by
    rw [hD.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map.2 ⟨⟨1, by decide⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] at hmem
  · simp only [RCLike.ofReal_real_eq_id, id_eq, Multiset.mem_bind, Finset.mem_val,
      Finset.mem_univ, true_and, Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hmem
    rcases hmem with ⟨i, hi⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hi
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hi
      linarith
  · simp [Polynomial.X_sub_C_ne_zero]

/-- Concrete `2 × 3` full-rank linear-Gaussian witness satisfying all hypotheses of Section 4
(including the spectral predictability condition `λ_max(Σ_obs) = 2 < 4 = λ_min(Σ_pred)`), where
`mudPoint = (3, 9, 0)` and `mapPoint = (2, 8, 0)` are not collinear with `lam₀ = 0`, refuting the
general-`m` line/convex-combination claim of lines 1091–1093. -/
theorem exists_mapPoint_not_collinear_with_mudPoint :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (lam₀ : EuclideanSpace ℝ (Fin 3)) (S_init : Matrix (Fin 3) (Fin 3) ℝ)
      (y : EuclideanSpace ℝ (Fin 2)) (S_obs : Matrix (Fin 2) (Fin 2) ℝ)
      (hA : A.rank = 2) (hS_init : S_init.PosDef) (hS_obs : S_obs.PosDef),
      (predCov A S_init - S_obs).PosDef ∧
        hS_obs.isHermitian.eigenvalues₀ 0 <
          (posDef_predCov_of_rank_eq hA hS_init).isHermitian.eigenvalues₀ ⟨1, by decide⟩ ∧
        IsPredictable (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) volume ∧
        mudPoint A b lam₀ S_init y = WithLp.toLp 2 ![3, 9, 0] ∧
        mapPoint A b lam₀ S_init y S_obs = WithLp.toLp 2 ![2, 8, 0] ∧
        (¬ ∃ t : ℝ, mapPoint A b lam₀ S_init y S_obs =
          (1 - t) • lam₀ + t • mudPoint A b lam₀ S_init y) ∧
        (¬ ∃ t : ℝ, mapPoint A b lam₀ S_init y S_obs - lam₀ =
          t • (mudPoint A b lam₀ S_init y - lam₀)) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let lam₀ : EuclideanSpace ℝ (Fin 3) := 0
  let S_init : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 8, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 9]
  let S_obs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hA : A.rank = 2 := by
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective A).mpr fun u v huv ↦ by
      ext i
      fin_cases i
      · simpa [A, Matrix.vecMul, dotProduct] using congrFun huv 0
      · simpa [A, Matrix.vecMul, dotProduct] using congrFun huv 1
  have hS_init : S_init.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hS_obs : S_obs.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hpred_eq : predCov A S_init = Matrix.diagonal ![4, 8] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [predCov_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three, A, S_init]
  have hsub : (predCov A S_init - S_obs).PosDef := by
    rw [hpred_eq, show Matrix.diagonal ![(4 : ℝ), 8] - S_obs = Matrix.diagonal ![2, 7] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_obs] <;> norm_num,
      Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hpred_pd := posDef_predCov_of_rank_eq hA hS_init
  have heig : hS_obs.isHermitian.eigenvalues₀ 0 <
      hpred_pd.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
    have hobs_le : hS_obs.isHermitian.eigenvalues₀ 0 ≤ 2 :=
      diag_two_eigenvalues₀_0_le (by norm_num) hS_obs.isHermitian
    have hpred_ge : 4 ≤ hpred_pd.isHermitian.eigenvalues₀ ⟨1, by decide⟩ := by
      have hherm : (Matrix.diagonal ![(4 : ℝ), 8]).IsHermitian := by
        simp
      have hle := le_diag_two_eigenvalues₀_1 (by norm_num : (4 : ℝ) ≤ 8) hherm
      simpa [hpred_eq] using hle
    linarith
  have hpredict : IsPredictable (multivariateGaussianPDF y S_obs)
      (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) volume :=
    isPredictable_multivariateGaussianPDF_of_posDef_sub y (qoiAffine A b lam₀) hS_obs hpred_pd hsub
  have hpred_inv : (predCov A S_init)⁻¹ = Matrix.diagonal ![1 / 4, 1 / 8] := by
    rw [hpred_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmud : mudPoint A b lam₀ S_init y = WithLp.toLp 2 ![3, 9, 0] := by
    rw [mudPoint_apply, hpred_inv]
    ext i
    fin_cases i
    · simp only [A, b, lam₀, S_init, y, map_zero, sub_zero, zero_add, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, Fin.reduceEq]
      norm_num
    · simp only [A, b, lam₀, S_init, y, map_zero, sub_zero, zero_add, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.mk_one, one_ne_zero, zero_ne_one, Fin.reduceEq]
      norm_num
    · simp [A, b, lam₀, S_init, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]
  have hsum_inv : (predCov A S_init + S_obs)⁻¹ = Matrix.diagonal ![1 / 6, 1 / 9] := by
    rw [hpred_eq, show Matrix.diagonal ![(4 : ℝ), 8] + S_obs = Matrix.diagonal ![6, 9] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_obs] <;> norm_num]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmap : mapPoint A b lam₀ S_init y S_obs = WithLp.toLp 2 ![2, 8, 0] := by
    have hwood := mapPoint_sub_eq_woodbury A b lam₀ hS_init y hS_obs
    rw [show mapPoint A b lam₀ S_init y S_obs - lam₀ = mapPoint A b lam₀ S_init y S_obs by
      simp [lam₀]] at hwood
    rw [hwood, hsum_inv]
    ext i
    fin_cases i
    · simp only [A, b, lam₀, S_init, y, map_zero, sub_zero, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, Fin.reduceEq]
      norm_num
    · simp only [A, b, lam₀, S_init, y, map_zero, sub_zero, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.mk_one, one_ne_zero, zero_ne_one, Fin.reduceEq]
      norm_num
    · simp [A, b, lam₀, S_init, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]
  have hnot1 : ¬ ∃ t : ℝ, mapPoint A b lam₀ S_init y S_obs =
      (1 - t) • lam₀ + t • mudPoint A b lam₀ S_init y := by
    rintro ⟨t, ht⟩
    rw [hmap, hmud] at ht
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ht
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ht
    simp [lam₀] at h0 h1
    linarith
  have hnot2 : ¬ ∃ t : ℝ, mapPoint A b lam₀ S_init y S_obs - lam₀ =
      t • (mudPoint A b lam₀ S_init y - lam₀) := by
    rintro ⟨t, ht⟩
    apply hnot1
    refine ⟨t, ?_⟩
    rw [eq_add_of_sub_eq ht]
    module
  exact ⟨A, b, lam₀, S_init, y, S_obs, hA, hS_init, hS_obs, hsub, heig, hpredict,
    hmud, hmap, hnot1, hnot2⟩

/-- Repaired subspace identity for line 1090 of `main.tex`: for any `A ∈ ℝ^{m × p}` and positive
definite `S_init ∈ ℝ^{p × p}`, `range (S_init * Aᵀ) = (ker (A * S_init))ᗮ` (as opposed to
`𝒩(S_init A)⊥`, which is ill-typed when `m ≠ p` and wrong in general even when `m = p`). -/
theorem range_mul_transpose_eq_orthogonal_ker_mul {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef) :
    LinearMap.range (S_init * Aᵀ).toEuclideanLin =
      (LinearMap.ker (A * S_init).toEuclideanLin)ᗮ := by
  have hadj : (A * S_init).toEuclideanLin.adjoint = (S_init * Aᵀ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial A, hS_init.isHermitian.eq]
  rw [LinearMap.orthogonal_ker, hadj]

/-- Membership of the MAP step `mapPoint - lam₀` in `(ker (A * S_init))ᗮ` for all `m, p : ℕ`,
`A : Matrix (Fin m) (Fin p) ℝ`, `S_init.PosDef`, and `S_obs.PosDef` (repaired version of line
1090). -/
theorem mapPoint_sub_mem_orthogonal_ker_mul {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    mapPoint A b lam₀ S_init y S_obs - lam₀ ∈
      (LinearMap.ker (A * S_init).toEuclideanLin)ᗮ := by
  rw [← range_mul_transpose_eq_orthogonal_ker_mul A hS_init,
    mapPoint_sub_eq_woodbury A b lam₀ hS_init y hS_obs]
  refine ⟨(predCov A S_init + S_obs)⁻¹.toEuclideanLin (y - b - A.toEuclideanLin lam₀), ?_⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Concrete `2 × 2` witness refuting `mapPoint - lam₀ ∈ 𝒩(Σ_init A)⊥` (line 1090 of `main.tex`):
with `A = ![![1, 0], ![1, 0]]`, `S_init = ![![1, 1], ![1, 2]]`, `S_obs = 1`, `b = 0`, `lam₀ = 0`,
and `y = (1, 1)`, `mapPoint - lam₀ = (2/3, 2/3)` is not orthogonal to `(0, 1) ∈ ker (S_init * A)`.
-/
theorem exists_mapPoint_not_mem_orthogonal_ker_mul :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (lam₀ : EuclideanSpace ℝ (Fin 2)) (S_init : Matrix (Fin 2) (Fin 2) ℝ)
      (y : EuclideanSpace ℝ (Fin 2)) (S_obs : Matrix (Fin 2) (Fin 2) ℝ),
      S_init.PosDef ∧ S_obs.PosDef ∧
        mapPoint A b lam₀ S_init y S_obs - lam₀ ∉
          (LinearMap.ker (S_init * A).toEuclideanLin)ᗮ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let lam₀ : EuclideanSpace ℝ (Fin 2) := 0
  let S_init : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let S_obs : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hS_init : S_init.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_init]) fun x hx ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S_init,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show x 0 * (1 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
        (x 0 + x 1) ^ 2 + (x 1) ^ 2 by ring]
    by_contra hle
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hS_obs : S_obs.PosDef := Matrix.PosDef.one
  have hpred_sum_inv :
      (predCov A S_init + S_obs)⁻¹ = Matrix.of ![![2 / 3, -1 / 3], ![-1 / 3, 2 / 3]] := by
    have hsum : predCov A S_init + S_obs = Matrix.of ![![2, 1], ![1, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [predCov_apply, Matrix.mul_apply, Fin.sum_univ_two, A, S_init, S_obs] <;> norm_num
    rw [hsum]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hgain : S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ =
      Matrix.of ![![1 / 3, 1 / 3], ![1 / 3, 1 / 3]] := by
    rw [hpred_sum_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, S_init, A,
          Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have hmp : mapPoint A b lam₀ S_init y S_obs - lam₀ = WithLp.toLp 2 ![2 / 3, 2 / 3] := by
    rw [mapPoint_sub_eq_woodbury A b lam₀ hS_init y hS_obs, hgain]
    ext i
    fin_cases i <;>
      · simp only [b, lam₀, y, map_zero, sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  refine ⟨A, b, lam₀, S_init, y, S_obs, hS_init, hS_obs, ?_⟩
  intro hmem
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he1_ker : e1 ∈ LinearMap.ker (S_init * A).toEuclideanLin := by
    rw [LinearMap.mem_ker]
    ext i
    fin_cases i <;>
      simp [e1, A, S_init, Matrix.toEuclideanLin]
  have hzero : ⟪e1, mapPoint A b lam₀ S_init y S_obs - lam₀⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hmem e1 he1_ker
  rw [hmp] at hzero
  simp [e1, PiLp.inner_apply, Fin.sum_univ_two] at hzero

end Erratum4

/-! ### Erratum 5: PCA SVD Target & Noise Parameterization, ADCIRC Endpoint -/

section Erratum5

/-- Synthesis of the SVD covariance discrepancy on line 1209 of `main.tex`: the right singular
factor `V` of `X = U Σ Vᵀ` diagonalizes `Xᵀ X` (`exists_svd_diagonalizes_transpose_mul`),
whereas `V` need not diagonalize `X Xᵀ` even when `s = n = 2`
(`exists_svd_V_not_diagonalizes_mul_transpose`). -/
theorem svd_right_factor_erratum_witness :
    (∀ {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℝ),
      ∃ (V : Matrix (Fin n) (Fin n) ℝ) (svals : Fin n → ℝ),
        V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i, 0 ≤ svals i) ∧ Antitone svals ∧
          Vᵀ * (Xᵀ * X) * V = Matrix.diagonal (fun i ↦ svals i ^ 2)) ∧
      (∃ X : Matrix (Fin 2) (Fin 2) ℝ,
        ∀ (U V : Matrix (Fin 2) (Fin 2) ℝ) (svals : Fin 2 → ℝ),
          U ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
          V ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
          (∀ i, 0 ≤ svals i) →
          Antitone svals →
          X = U * Matrix.diagonal svals * Vᵀ →
          ¬ ∃ d : Fin 2 → ℝ, Vᵀ * (X * Xᵀ) * V = Matrix.diagonal d) :=
  ⟨fun X ↦ exists_svd_diagonalizes_transpose_mul X, exists_svd_V_not_diagonalizes_mul_transpose⟩

/-- If `σ = ![2]` and measurement error `ξ 0` is taken literally from `𝒩(0, σ_0) = N(0, 2)`
(line 1215 of `main.tex`), then the Z-scored unit-vector PCA component has law
`N(0, 1 / 2) ≠ N(0, 1)`, showing that `σ_i` must denote the standard deviation (variance
`σ_i^2`). -/
theorem pcaMap_eval_of_variance_noise {Λ Ω : Type*} [MeasurableSpace Ω]
    (M_eval : Λ → Fin 1 → ℝ) (lam_true : Λ) {prob : Measure Ω} {ξ : Fin 1 → Ω → ℝ}
    (hξ : HasLaw (ξ 0) (gaussianReal 0 ⟨2, by norm_num⟩) prob) :
    HasLaw (fun ω ↦ pcaMap (1 : Matrix (Fin 1) (Fin 1) ℝ) M_eval
        (fun i ↦ M_eval lam_true i + ξ i ω) ![2] lam_true 0)
        (gaussianReal 0 (1 / 2)) prob ∧
      gaussianReal 0 (1 / 2) ≠ gaussianReal 0 1 := by
  have hmul := gaussianReal_const_mul hξ (-(1 / 2 : ℝ))
  have hfun : (fun ω ↦ -(1 / 2 : ℝ) * ξ 0 ω) =
      fun ω ↦ pcaMap (1 : Matrix (Fin 1) (Fin 1) ℝ) M_eval
        (fun i ↦ M_eval lam_true i + ξ i ω) ![2] lam_true 0 := by
    ext ω
    simp [pcaMap_apply]
    ring
  have hvar : NNReal.mk ((-(1 / 2 : ℝ)) ^ 2) (sq_nonneg _) * ⟨2, by norm_num⟩ = (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_injective
    change (-(1 / 2 : ℝ)) ^ 2 * 2 = 1 / 2
    norm_num
  have hlaw : HasLaw (fun ω ↦ pcaMap (1 : Matrix (Fin 1) (Fin 1) ℝ) M_eval
      (fun i ↦ M_eval lam_true i + ξ i ω) ![2] lam_true 0) (gaussianReal 0 (1 / 2)) prob := by
    rw [hfun, mul_zero, hvar] at hmul
    exact hmul
  refine ⟨hlaw, ?_⟩
  rw [ne_eq, gaussianReal_ext_iff]
  norm_num

/-- Concrete probability-space witness on `Ω = ℝ × ℝ` contrasting literal variance noise
`ξ_var 0 ~ N(0, 2)` (giving PCA component law `N(0, 1 / 2) ≠ N(0, 1)`) against standard-deviation
noise `ξ_std 0 ~ N(0, 2^2)` (giving `N(0, 1)` via `hasLaw_pcaMap_eval`). -/
theorem pca_noise_variance_vs_stddev_witness {Λ : Type*} (M_eval : Λ → Fin 1 → ℝ)
    (lam_true : Λ) :
    ∃ (prob : Measure (ℝ × ℝ)) (ξ_var ξ_std : Fin 1 → ℝ × ℝ → ℝ),
      IsProbabilityMeasure prob ∧
        HasLaw (ξ_var 0) (gaussianReal 0 ⟨(![(2 : ℝ)] 0), by norm_num⟩) prob ∧
        HasLaw (fun ω ↦ pcaMap (1 : Matrix (Fin 1) (Fin 1) ℝ) M_eval
            (fun i ↦ M_eval lam_true i + ξ_var i ω) ![2] lam_true 0)
          (gaussianReal 0 (1 / 2)) prob ∧
        gaussianReal 0 (1 / 2) ≠ gaussianReal 0 1 ∧
        iIndepFun ξ_std prob ∧
        (∀ i, HasLaw (ξ_std i) (gaussianReal 0 ⟨(![(2 : ℝ)] i) ^ 2, sq_nonneg _⟩) prob) ∧
        HasLaw (fun ω ↦ pcaMap (1 : Matrix (Fin 1) (Fin 1) ℝ) M_eval
            (fun i ↦ M_eval lam_true i + ξ_std i ω) ![2] lam_true 0)
          (gaussianReal 0 1) prob := by
  let prob : Measure (ℝ × ℝ) := (gaussianReal 0 (2 : ℝ≥0)).prod (gaussianReal 0 (4 : ℝ≥0))
  let ξ_var : Fin 1 → ℝ × ℝ → ℝ := fun _ p ↦ p.1
  let ξ_std : Fin 1 → ℝ × ℝ → ℝ := fun _ p ↦ p.2
  have : IsProbabilityMeasure prob := by dsimp [prob]; infer_instance
  have h2 : (⟨![(2 : ℝ)] 0, by norm_num⟩ : ℝ≥0) = (2 : ℝ≥0) := by
    ext; simp
  have h2' : (⟨(2 : ℝ), by norm_num⟩ : ℝ≥0) = (2 : ℝ≥0) := by
    ext; norm_num
  have h4 : ∀ i : Fin 1, (⟨(![(2 : ℝ)] i) ^ 2, sq_nonneg _⟩ : ℝ≥0) = (4 : ℝ≥0) := fun i ↦ by
    fin_cases i; ext; norm_num
  have hvar_law : HasLaw (ξ_var 0) (gaussianReal 0 ⟨(![(2 : ℝ)] 0), by norm_num⟩) prob := by
    rw [h2]
    exact ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hstd_law : ∀ i : Fin 1,
      HasLaw (ξ_std i) (gaussianReal 0 ⟨(![(2 : ℝ)] i) ^ 2, sq_nonneg _⟩) prob := fun i ↦ by
    rw [h4 i]
    exact ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hstd_indep : iIndepFun ξ_std prob := iIndepFun.of_subsingleton
  have hvar_law' : HasLaw (ξ_var 0) (gaussianReal 0 ⟨2, by norm_num⟩) prob := by
    rw [h2']
    exact ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hwrong := pcaMap_eval_of_variance_noise M_eval lam_true hvar_law'
  have hright := hasLaw_pcaMap_eval (P := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (by simp) M_eval (σ := ![2]) (fun i ↦ by fin_cases i; norm_num) lam_true hstd_indep hstd_law 0
  exact ⟨prob, ξ_var, ξ_std, inferInstance, hvar_law, hwrong.1, hwrong.2, hstd_indep, hstd_law,
    hright⟩

/-- Verification of the endpoint discrepancy between line 1379 and `\label{eq:adcirc_lambda_domain}`
in `main.tex`: `±50%` around `(0.067, 0.0025)` gives `[0.0335, 0.1005] × [0.00125, 0.00375]`,
whereas `\label{eq:adcirc_lambda_domain}` prints `[0.0335, 0.1105] × [0.00125, 0.00375]`. -/
theorem adcirc_domain_upper_endpoint_discrepancy :
    (0.067 : ℝ) - 0.5 * 0.067 = 0.0335 ∧
      (0.067 : ℝ) + 0.5 * 0.067 = 0.1005 ∧
      (0.1005 : ℝ) < 0.1105 ∧
      (0.0025 : ℝ) - 0.5 * 0.0025 = 0.00125 ∧
      (0.0025 : ℝ) + 0.5 * 0.0025 = 0.00375 ∧
      ((0.105 : ℝ), (0.0025 : ℝ)) ∈ adcircParamDomain ∧
      (0.105 : ℝ) ∉ Set.Icc (0.067 * 0.5) (0.067 * 1.5) ∧
      adcircParamDomain ≠
        Set.Icc (0.067 * 0.5 : ℝ) (0.067 * 1.5) ×ˢ
          Set.Icc (0.0025 * 0.5) (0.0025 * 1.5) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [mem_adcircParamDomain_iff]
    norm_num
  · rw [Set.mem_Icc]
    norm_num
  · intro heq
    have hmem : ((0.105 : ℝ), (0.0025 : ℝ)) ∈ adcircParamDomain := by
      rw [mem_adcircParamDomain_iff]
      norm_num
    rw [heq, Set.mem_prod, Set.mem_Icc] at hmem
    norm_num at hmem

end Erratum5

end

end Papers.arxiv_2212_04587
