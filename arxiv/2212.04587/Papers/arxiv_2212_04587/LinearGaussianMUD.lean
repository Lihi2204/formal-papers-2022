module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v3), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04587.DataConsistent
public import Papers.arxiv_2212_04587.LinearGaussianAlgebra

import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear-Gaussian Theory of Maximal Updated Densities (`arXiv:2212.04587`)

Formalization of Section 4.1, Table 2, Section 4.3, and
Theorem 4.1 of Michael Pilosov, Carlos
del-Castillo-Negrete, Tian Yu Yen, Troy Butler, and Clint Dawson, *Parameter Estimation with
Maximal Updated Densities* (`arXiv:2212.04587`, `main.tex`). Core
definitions and Woodbury/Hua matrix identities live in `LinearGaussianDefs.lean` and
`LinearGaussianAlgebra.lean`. All results in this module rely only on standard Lean axioms.

## Main declarations

* **Bayesian posterior density and MAP comparison**:
  `Papers.arxiv_2212_04587.bayesianPosterior_unnorm_linearGaussian_eq`,
  `Papers.arxiv_2212_04587.isMudPoint_bayesianPosterior_linearGaussian_iff`.
* **Updated densities, pushforwards, and predictability**:
  `Papers.arxiv_2212_04587.dciUpdatedDensity_linearGaussian_eq`,
  `Papers.arxiv_2212_04587.dciUpdatedDensity_toReal_linearGaussian_eq`,
  `Papers.arxiv_2212_04587.dciUpdatedMeasure_linearGaussian_eq`,
  `Papers.arxiv_2212_04587.dciPredictedMeasure_linearGaussian_eq`,
  `Papers.arxiv_2212_04587.posDef_sub_of_eigenvalues₀_lt`,
  `Papers.arxiv_2212_04587.isPredictable_multivariateGaussianPDF_of_posDef_sub`.
* **Theorem 4.1 and intended-domain witness**:
  `Papers.arxiv_2212_04587.mud_existence_uniqueness`,
  `Papers.arxiv_2212_04587.mud_existence_uniqueness_of_isPredictable`,
  `Papers.arxiv_2212_04587.mud_existence_uniqueness_square`,
  `Papers.arxiv_2212_04587.exists_linearGaussianMUD_witness`.

## Source correspondence

`main.tex`: §4.1 (`\label{subsec:Motivation}`, ll. 826–899); §4.3
(`\label{subsec:unifying-perspective}`, ll. 948–1018).

## Formalization notes

In `\label{thm:MUD_existence_uniqueness}` part (c) (l. 1016): (1) the dimension hypothesis
`$d = p$` corresponds to `$m = p$` (`A ∈ ℝ^{m × p}`); (2) for `m = p`, `$A^{-1}$` denotes the
affine inverse `$A^{-1}(\mathbf{y} - b)$`, derived in App. A (l. 1500) and formalized in
`Papers.arxiv_2212_04587.mudPoint_eq_inv_sub` and
`Papers.arxiv_2212_04587.mud_existence_uniqueness_square`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### 1. Bayesian Posterior Density and Tikhonov/MAP Characterization -/

section BayesianComparison

/-- Exact closed-form product of prior and Gaussian likelihood in terms of `tikhonovFunctional`
(`\label{tab:func_comparisons}`, `main.tex:875-876`). -/
theorem bayesianPosterior_unnorm_linearGaussian_eq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    (lam : EuclideanSpace ℝ (Fin p)) :
    multivariateGaussianPDF lam₀ S_init lam *
        multivariateGaussianPDF y S_obs (qoiAffine A b lam) =
      ENNReal.ofReal
        (((2 * π) ^ (-(Fintype.card (Fin p) : ℝ) / 2) * S_init.det ^ (-(1 : ℝ) / 2)) *
          ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S_obs.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-tikhonovFunctional A b lam₀ S_init y S_obs lam / 2)) := by
  have hp : 0 ≤ multivariateGaussianPDFReal lam₀ S_init lam :=
    (multivariateGaussianPDFReal_pos hS_init.det_pos _ _).le
  have hq : 0 ≤ multivariateGaussianPDFReal y S_obs (qoiAffine A b lam) :=
    (multivariateGaussianPDFReal_pos hS_obs.det_pos _ _).le
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def, ← ENNReal.ofReal_mul hp,
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hp hq)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hS_init.det_pos.le _))
        (mul_nonneg (by positivity) (Real.rpow_nonneg hS_obs.det_pos.le _)))
        (Real.exp_pos _).le)]
  simp only [multivariateGaussianPDFReal_def, tikhonovFunctional_apply, mahalanobisForm_def]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- The unique maximizer of the unnormalized linear-Gaussian Bayesian posterior density is
`mapPoint`, i.e., the global minimizer of `tikhonovFunctional`
(`\label{tab:func_comparisons}`, `main.tex:875-876`). -/
theorem isMudPoint_bayesianPosterior_linearGaussian_iff {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam₀ : EuclideanSpace ℝ (Fin p)) {S_init : Matrix (Fin p) (Fin p) ℝ}
    (hS_init : S_init.PosDef) (y : EuclideanSpace ℝ (Fin m))
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    (lam' : EuclideanSpace ℝ (Fin p)) :
    IsMudPoint (fun lam ↦ multivariateGaussianPDF lam₀ S_init lam *
        multivariateGaussianPDF y S_obs (qoiAffine A b lam)) lam' ↔
      lam' = mapPoint A b lam₀ S_init y S_obs := by
  have hdet_init := hS_init.det_pos
  have hdet_obs := hS_obs.det_pos
  let c : ℝ :=
    ((2 * π) ^ (-(Fintype.card (Fin p) : ℝ) / 2) * S_init.det ^ (-(1 : ℝ) / 2)) *
      ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S_obs.det ^ (-(1 : ℝ) / 2))
  have hc : 0 < c := by positivity
  rw [show (fun lam ↦ multivariateGaussianPDF lam₀ S_init lam *
      multivariateGaussianPDF y S_obs (qoiAffine A b lam)) =
      fun lam ↦ ENNReal.ofReal (c * Real.exp (-tikhonovFunctional A b lam₀ S_init y S_obs lam / 2))
      from funext (bayesianPosterior_unnorm_linearGaussian_eq A b lam₀ hS_init y hS_obs),
    isMudPoint_ofReal_iff
      (f := fun lam ↦ c * Real.exp (-tikhonovFunctional A b lam₀ S_init y S_obs lam / 2))
      (mul_nonneg hc.le (Real.exp_pos _).le),
    isMudPointReal_iff]
  have hmin := isUniqueMin_tikhonovFunctional A b lam₀ hS_init y hS_obs
  refine ⟨fun hmax ↦ hmin.2 lam' fun lam ↦ ?_, fun heq lam ↦ ?_⟩
  · have hle : c * Real.exp (-tikhonovFunctional A b lam₀ S_init y S_obs lam / 2) ≤
        c * Real.exp (-tikhonovFunctional A b lam₀ S_init y S_obs lam' / 2) := hmax lam
    have hexp := Real.exp_le_exp.mp (le_of_mul_le_mul_left hle hc)
    linarith
  · subst heq
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
    linarith [hmin.1 lam]

end BayesianComparison

/-! ### 2. Linear-Gaussian Updated Density, Pushforward, and Predictability Criteria -/

section GaussianAndPredictability

private lemma posDef_det_isUnit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

private lemma inner_toEuclideanLin_symm {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin k)) : ⟪P.toEuclideanLin x, y⟫ = ⟪x, P.toEuclideanLin y⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP.eq]

private lemma matrixQuadForm_sub_left {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    matrixQuadForm (M - N) x = matrixQuadForm M x - matrixQuadForm N x := by
  simp only [matrixQuadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]

private lemma matrixQuadForm_complete_square {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.IsHermitian) (x d : EuclideanSpace ℝ (Fin k)) :
    matrixQuadForm P (x - d) =
      matrixQuadForm P x - 2 * ⟪x, P.toEuclideanLin d⟫ + matrixQuadForm P d := by
  have hsym : ⟪d, P.toEuclideanLin x⟫ = ⟪x, P.toEuclideanLin d⟫ := by
    rw [real_inner_comm]; exact inner_toEuclideanLin_symm hP x d
  rw [matrixQuadForm_def, matrixQuadForm_def, matrixQuadForm_def, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, hsym]; ring

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Exact closed-form equality for the data-consistent updated density in the linear-Gaussian
case (`dciUpdatedDensity = multivariateGaussianPDF mudPoint updatedCov`). -/
theorem dciUpdatedDensity_linearGaussian_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    dciUpdatedDensity (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
        (multivariateGaussianPDF y S_obs)
        (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) =
      multivariateGaussianPDF (mudPoint A b lam₀ S_init y) (updatedCov A S_init S_obs) := by
  have hpred := posDef_predCov_of_rank_eq hA hS_init; funext lam
  rw [dciUpdatedDensity_apply, dciDensityRatio_apply, multivariateGaussianPDF_def,
    multivariateGaussianPDF_def, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_div_of_pos (multivariateGaussianPDFReal_pos hpred.det_pos _ _),
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1; simp only [multivariateGaussianPDFReal_def, Fintype.card_fin]
  rw [← show S_init.det ^ (-(1 : ℝ) / 2) * (S_obs.det ^ (-(1 : ℝ) / 2) /
      (predCov A S_init).det ^ (-(1 : ℝ) / 2)) = (updatedCov A S_init S_obs).det ^ (-(1 : ℝ) / 2) by
      rw [det_updatedCov_eq hA hS_init S_obs, Real.div_rpow (mul_nonneg hS_init.det_pos.le
        hS_obs.det_pos.le) hpred.det_pos.le, Real.mul_rpow hS_init.det_pos.le hS_obs.det_pos.le,
        mul_div_assoc],
    ← show rexp (-⟪lam - lam₀, S_init⁻¹.toEuclideanLin (lam - lam₀)⟫ / 2) *
        (rexp (-⟪qoiAffine A b lam - y, S_obs⁻¹.toEuclideanLin (qoiAffine A b lam - y)⟫ / 2) /
          rexp (-⟪qoiAffine A b lam - qoiAffine A b lam₀, (predCov A S_init)⁻¹.toEuclideanLin
            (qoiAffine A b lam - qoiAffine A b lam₀)⟫ / 2)) =
      rexp (-⟪lam - mudPoint A b lam₀ S_init y, (updatedCov A S_init S_obs)⁻¹.toEuclideanLin
        (lam - mudPoint A b lam₀ S_init y)⟫ / 2) by
      have hdci := dciFunctional_eq_mahalanobisForm_updatedCov hA b lam₀ hS_init y hS_obs lam
      simp only [dciFunctional_apply, tikhonovFunctional_apply, mahalanobisForm_def] at hdci
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; linarith]
  field_simp [show (2 * π) ^ (-(m : ℝ) / 2) ≠ 0 by positivity]

/-- Real-valued density identity for `dciUpdatedDensity` in the linear-Gaussian case. -/
theorem dciUpdatedDensity_toReal_linearGaussian_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    (lam : EuclideanSpace ℝ (Fin p)) :
    (dciUpdatedDensity (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
        (multivariateGaussianPDF y S_obs)
        (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) lam).toReal =
      multivariateGaussianPDFReal (mudPoint A b lam₀ S_init y) (updatedCov A S_init S_obs) lam := by
  rw [dciUpdatedDensity_linearGaussian_eq hA b lam₀ hS_init y hS_obs,
    toReal_multivariateGaussianPDF]

/-- Closed form for `dciUpdatedMeasure` (`multivariateGaussian mudPoint updatedCov`). -/
theorem dciUpdatedMeasure_linearGaussian_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    dciUpdatedMeasure volume (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
        (multivariateGaussianPDF y S_obs)
        (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) =
      multivariateGaussian (mudPoint A b lam₀ S_init y) (updatedCov A S_init S_obs) := by
  rw [dciUpdatedMeasure_def, dciUpdatedDensity_linearGaussian_eq hA b lam₀ hS_init y hS_obs,
    ← multivariateGaussian_eq_withDensity (posDef_updatedCov hA hS_init hS_obs)]

/-- Predicted pushforward equals `volume.withDensity (multivariateGaussianPDF (Q λ₀) Σ_pred)`. -/
theorem dciPredictedMeasure_linearGaussian_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef) :
    dciPredictedMeasure (qoiAffine A b) (multivariateGaussian lam₀ S_init) =
      volume.withDensity (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) := by
  rw [dciPredictedMeasure_def, qoiAffine_def A b,
    TauCeti.Probability.map_affine_multivariateGaussian lam₀ hS_init.posSemidef A b]
  dsimp only
  rw [← qoiAffine_apply A b lam₀, ← predCov_def A S_init,
    multivariateGaussian_eq_withDensity (posDef_predCov_of_rank_eq hA hS_init)]

private lemma spectral_sub_smul_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (c : ℝ) : M - c • (1 : Matrix (Fin m) (Fin m) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) hM.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ hM.eigenvalues i - c) := by
  conv_lhs => rw [hM.spectral_theorem]
  rw [← map_one (Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary), ← map_smul, ← map_sub]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Spectral predictability criterion (`\label{subsec:Motivation}`, lines 847–853): if `0 < m`,
`S_obs.PosDef`, `S_pred.PosDef`, and the largest eigenvalue of `S_obs` is strictly less than the
smallest eigenvalue of `S_pred`, then `(S_pred - S_obs).PosDef`. -/
theorem posDef_sub_of_eigenvalues₀_lt {m : ℕ} (hm : 0 < m)
    {S_obs S_pred : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) (hS_pred : S_pred.PosDef)
    (heig : hS_obs.isHermitian.eigenvalues₀ ⟨0, by simpa using hm⟩ <
      hS_pred.isHermitian.eigenvalues₀ ⟨m - 1, by simpa using Nat.sub_lt hm zero_lt_one⟩) :
    (S_pred - S_obs).PosDef := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let c : ℝ := (hS_obs.isHermitian.eigenvalues₀ ⟨0, by simpa using hm⟩ +
    hS_pred.isHermitian.eigenvalues₀ ⟨m - 1, by simpa using Nat.sub_lt hm zero_lt_one⟩) / 2
  have hc_obs : hS_obs.isHermitian.eigenvalues₀ ⟨0, by simpa using hm⟩ < c := by dsimp [c]; linarith
  have hc_pred : c < hS_pred.isHermitian.eigenvalues₀
      ⟨m - 1, by simpa using Nat.sub_lt hm zero_lt_one⟩ := by dsimp [c]; linarith
  rw [show S_pred - S_obs = (S_pred - c • 1) + (c • 1 - S_obs) by abel]
  refine PosDef.add ?_ ?_
  · rw [spectral_sub_smul_eq hS_pred.isHermitian c, Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]
    intro i; have hlt : (e.symm i).1 < m := by simpa using (e.symm i).2
    exact sub_pos.mpr (lt_of_lt_of_le hc_pred (hS_pred.isHermitian.eigenvalues₀_antitone
      (show e.symm i ≤ ⟨m - 1, by simpa using Nat.sub_lt hm zero_lt_one⟩ from by
        change (e.symm i).1 ≤ m - 1; omega)))
  · rw [show c • (1 : Matrix (Fin m) (Fin m) ℝ) - S_obs = Unitary.conjStarAlgAut ℝ
        (Matrix (Fin m) (Fin m) ℝ) hS_obs.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ c - hS_obs.isHermitian.eigenvalues i) by
        rw [← neg_sub, spectral_sub_smul_eq hS_obs.isHermitian c, ← map_neg]
        congr 1; ext i j; by_cases hij : i = j <;> simp [hij], Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]
    exact fun i ↦ sub_pos.mpr (lt_of_le_of_lt
      (hS_obs.isHermitian.eigenvalues₀_antitone (Nat.zero_le _)) hc_obs)

/-- Positive definiteness of `S_pred - S_obs` implies the predictability assumption
`IsPredictable` for multivariate Gaussian densities. -/
theorem isPredictable_multivariateGaussianPDF_of_posDef_sub {m : ℕ}
    (y q₀ : EuclideanSpace ℝ (Fin m)) {S_obs S_pred : Matrix (Fin m) (Fin m) ℝ}
    (hS_obs : S_obs.PosDef) (hS_pred : S_pred.PosDef) (hsub : (S_pred - S_obs).PosDef) :
    IsPredictable (multivariateGaussianPDF y S_obs) (multivariateGaussianPDF q₀ S_pred) volume := by
  have hD := Matrix.PosDef.inv_sub_inv_posDef hS_obs hsub
  set D : Matrix (Fin m) (Fin m) ℝ := S_obs⁻¹ - S_pred⁻¹
  let Δ := y - q₀; let w := (D⁻¹ * S_obs⁻¹).toEuclideanLin Δ
  have hDw : D.toEuclideanLin w = S_obs⁻¹.toEuclideanLin Δ := by
    dsimp only [w]; rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv D (posDef_det_isUnit hD), Matrix.one_mul]
  let constExp : ℝ := (S_obs.det ^ (-(1 : ℝ) / 2) / S_pred.det ^ (-(1 : ℝ) / 2)) *
    rexp ((matrixQuadForm D w - mahalanobisForm S_obs Δ) / 2)
  have hconst_pos : 0 < constExp := mul_pos (div_pos (Real.rpow_pos_of_pos hS_obs.det_pos _)
    (Real.rpow_pos_of_pos hS_pred.det_pos _)) (Real.exp_pos _)
  refine IsPredictable.of_forall_pos (fun q ↦ multivariateGaussianPDF_pos hS_pred.det_pos q₀ q)
    (C := (⟨constExp, hconst_pos.le⟩ : ℝ≥0)) hconst_pos fun q ↦ ?_
  rw [dciDensityRatio_apply, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_div_of_pos (multivariateGaussianPDFReal_pos hS_pred.det_pos q₀ q)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
  have hquad_le : ⟪q - q₀, S_pred⁻¹.toEuclideanLin (q - q₀)⟫ -
      ⟪q - y, S_obs⁻¹.toEuclideanLin (q - y)⟫ ≤ matrixQuadForm D w - mahalanobisForm S_obs Δ := by
    let q' := q - q₀
    have hcs := matrixQuadForm_complete_square hD.isHermitian q' w; rw [hDw] at hcs
    have hobs_exp : ⟪q - y, S_obs⁻¹.toEuclideanLin (q - y)⟫ = ⟪q', S_obs⁻¹.toEuclideanLin q'⟫ -
        2 * ⟪q', S_obs⁻¹.toEuclideanLin Δ⟫ + mahalanobisForm S_obs Δ := by
      rw [show q - y = q' - Δ by simp [q', Δ], map_sub, inner_sub_left, inner_sub_right,
        inner_sub_right, show ⟪Δ, S_obs⁻¹.toEuclideanLin q'⟫ = ⟪q', S_obs⁻¹.toEuclideanLin Δ⟫ by
          rw [real_inner_comm, inner_toEuclideanLin_symm hS_obs.inv.isHermitian],
        mahalanobisForm_def]; ring
    change ⟪q', S_pred⁻¹.toEuclideanLin q'⟫ - ⟪q - y, S_obs⁻¹.toEuclideanLin (q - y)⟫ ≤
      matrixQuadForm D w - mahalanobisForm S_obs Δ
    rw [hobs_exp]; linarith [matrixQuadForm_nonneg_of_posSemidef hD.posSemidef (q' - w), hcs,
      show matrixQuadForm D q' = ⟪q', S_obs⁻¹.toEuclideanLin q'⟫ -
        ⟪q', S_pred⁻¹.toEuclideanLin q'⟫ by
        rw [matrixQuadForm_sub_left, matrixQuadForm_def, matrixQuadForm_def]]
  simp only [multivariateGaussianPDFReal_def]
  have h2pi_ne : (2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) ≠ 0 := by positivity
  rw [show ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S_obs.det ^ (-(1 : ℝ) / 2) *
        rexp (-⟪q - y, S_obs⁻¹.toEuclideanLin (q - y)⟫ / 2)) /
      ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * S_pred.det ^ (-(1 : ℝ) / 2) *
        rexp (-⟪q - q₀, S_pred⁻¹.toEuclideanLin (q - q₀)⟫ / 2)) =
      (S_obs.det ^ (-(1 : ℝ) / 2) / S_pred.det ^ (-(1 : ℝ) / 2)) *
        (rexp (-⟪q - y, S_obs⁻¹.toEuclideanLin (q - y)⟫ / 2) /
          rexp (-⟪q - q₀, S_pred⁻¹.toEuclideanLin (q - q₀)⟫ / 2)) by field_simp [h2pi_ne]]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg
    (Real.rpow_pos_of_pos hS_obs.det_pos _).le (Real.rpow_pos_of_pos hS_pred.det_pos _).le)
  rw [← Real.exp_sub, Real.exp_le_exp, neg_div, neg_div, sub_neg_eq_add, neg_add_eq_sub, ← sub_div]
  exact div_le_div_of_nonneg_right hquad_le (by norm_num)

end GaussianAndPredictability

/-! ### 3. Theorem 4.1: Existence, Uniqueness, and Closed-Form Characterization -/

section ExistenceAndUniqueness

private lemma isUniqueMudPointReal_multivariateGaussianPDFReal {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    IsUniqueMudPointReal (multivariateGaussianPDFReal μ S) μ := by
  have hdet := hS.det_pos
  have hpre : 0 < (2 * π) ^ (-(Fintype.card (Fin p) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    positivity
  rw [isUniqueMudPointReal_iff]
  refine ⟨(isMudPointReal_iff _ _).2 fun lam' ↦ ?_, fun lam' hlam' ↦ by_contra fun hne ↦ ?_⟩
  · have hnn := mahalanobisForm_nonneg hS (lam' - μ); rw [mahalanobisForm_def] at hnn
    simp only [multivariateGaussianPDFReal_def, sub_self, map_zero, inner_zero_right, neg_zero,
      zero_div, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_right hpre.le (Real.exp_le_one_iff.mpr (by linarith))
  · have hpos := mahalanobisForm_pos_of_ne_zero hS (sub_ne_zero.mpr hne)
    rw [mahalanobisForm_def] at hpos; have hle := (isMudPointReal_iff _ _).1 hlam' μ
    simp only [multivariateGaussianPDFReal_def, sub_self, map_zero, inner_zero_right, neg_zero,
      zero_div, Real.exp_zero, mul_one] at hle
    exact absurd hle (not_le.mpr (mul_lt_of_lt_one_right hpre
      (Real.exp_lt_one_iff.mpr (by linarith))))

/-- Linear-Gaussian MUD theorem: under `A.rank = m`,
`S_init.PosDef`, and `S_obs.PosDef`: (a) `mudPoint` is the unique MUD point; (b) `Q(mudPoint) = y`;
(c) `dciUpdatedMeasure = multivariateGaussian mudPoint updatedCov`, and when `m = p`,
    `mudPoint = A⁻¹ (y - b)`. -/
theorem mud_existence_uniqueness {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ} (hA : A.rank = m)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    IsUniqueMudPointReal (fun lam ↦ (dciUpdatedDensity (qoiAffine A b)
        (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF y S_obs)
        (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) lam).toReal)
        (mudPoint A b lam₀ S_init y) ∧
      (∀ lam', IsMudPoint (dciUpdatedDensity (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
          (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init))) lam' ↔
        lam' = mudPoint A b lam₀ S_init y) ∧
      qoiAffine A b (mudPoint A b lam₀ S_init y) = y ∧
      dciUpdatedMeasure volume (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
          (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) =
        multivariateGaussian (mudPoint A b lam₀ S_init y) (updatedCov A S_init S_obs) ∧
      (∀ hmp : m = p, (fun i : Fin m ↦ (mudPoint A b lam₀ S_init y).ofLp (finCongr hmp i)) =
        (A.submatrix id (finCongr hmp))⁻¹ *ᵥ (y - b).ofLp) := by
  have hupd := isUniqueMudPointReal_multivariateGaussianPDFReal (mudPoint A b lam₀ S_init y)
    (posDef_updatedCov hA hS_init hS_obs)
  refine ⟨?_, fun lam' ↦ ?_, qoiAffine_mudPoint hA b lam₀ hS_init y,
    dciUpdatedMeasure_linearGaussian_eq hA b lam₀ hS_init y hS_obs, fun hmp ↦ ?_⟩
  · rwa [show (fun lam ↦ (dciUpdatedDensity (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
        (multivariateGaussianPDF y S_obs) (multivariateGaussianPDF (qoiAffine A b lam₀)
          (predCov A S_init)) lam).toReal) =
        multivariateGaussianPDFReal (mudPoint A b lam₀ S_init y) (updatedCov A S_init S_obs) from
      funext (dciUpdatedDensity_toReal_linearGaussian_eq hA b lam₀ hS_init y hS_obs)]
  · rw [dciUpdatedDensity_linearGaussian_eq hA b lam₀ hS_init y hS_obs, multivariateGaussianPDF_def,
      isMudPoint_ofReal_iff (multivariateGaussianPDFReal_nonneg _ _ _)]
    exact ⟨fun h ↦ hupd.eq_of_isMudPointReal h, fun h ↦ h ▸ hupd.isMudPointReal⟩
  · subst hmp; rw [show A.submatrix id (finCongr rfl) = A by ext i j; simp,
      mudPoint_eq_inv_sub hA b lam₀ hS_init y]
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Predictable linear-Gaussian MUD theorem, also
establishing `IsDataConsistentPullback`, `IsProbabilityMeasure`, and the `m = p` square-case
characterization. -/
theorem mud_existence_uniqueness_of_isPredictable {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    (hpredict : IsPredictable (multivariateGaussianPDF y S_obs)
      (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) volume) :
    IsDataConsistentPullback (qoiAffine A b) (multivariateGaussian y S_obs)
        (dciUpdatedMeasure volume (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
          (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init))) ∧
      IsProbabilityMeasure (dciUpdatedMeasure volume (qoiAffine A b)
        (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF y S_obs)
        (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init))) ∧
      IsUniqueMudPointReal (fun lam ↦ (dciUpdatedDensity (qoiAffine A b)
        (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF y S_obs)
        (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) lam).toReal)
        (mudPoint A b lam₀ S_init y) ∧
      (∀ lam', IsMudPoint (dciUpdatedDensity (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
          (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init))) lam' ↔
        lam' = mudPoint A b lam₀ S_init y) ∧
      qoiAffine A b (mudPoint A b lam₀ S_init y) = y ∧
      dciUpdatedMeasure volume (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
          (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) =
        multivariateGaussian (mudPoint A b lam₀ S_init y) (updatedCov A S_init S_obs) ∧
      (∀ hmp : m = p, (fun i : Fin m ↦ (mudPoint A b lam₀ S_init y).ofLp (finCongr hmp i)) =
        (A.submatrix id (finCongr hmp))⁻¹ *ᵥ (y - b).ofLp) := by
  have hfin : IsFiniteMeasure (volume.withDensity (multivariateGaussianPDF lam₀ S_init)) := by
    rw [← multivariateGaussian_eq_withDensity hS_init lam₀]; infer_instance
  have hdc := dciUpdatedMeasure_map_eq_of_isPredictable volume volume (qoiAffine A b)
    (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF y S_obs)
    (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) (multivariateGaussian y S_obs)
    (measurable_qoiAffine A b) (measurable_multivariateGaussianPDF lam₀ S_init)
    (measurable_multivariateGaussianPDF y S_obs) (measurable_multivariateGaussianPDF
      (qoiAffine A b lam₀) (predCov A S_init))
    (by rw [← multivariateGaussian_eq_withDensity hS_init lam₀]
        exact dciPredictedMeasure_linearGaussian_eq hA b lam₀ hS_init)
    (multivariateGaussian_eq_withDensity hS_obs y) hpredict
  have hm := mud_existence_uniqueness hA b lam₀ hS_init y hS_obs
  exact ⟨hdc, ⟨by rw [← Set.preimage_univ (f := qoiAffine A b), ← Measure.map_apply
    (measurable_qoiAffine A b) MeasurableSet.univ, (isDataConsistentPullback_iff _ _ _).1 hdc,
    measure_univ]⟩, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

/-- Square-case (`m = p`) MUD theorem (`mudPoint = A⁻¹ (y - b)`, `updatedCov = A⁻¹ S_obs (Aᵀ)⁻¹`,
`\label{thm:MUD_existence_uniqueness}`(c); Appendix A, ll. 1498–1503). -/
theorem mud_existence_uniqueness_square {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.rank = p)
    (b : EuclideanSpace ℝ (Fin p)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin p)) {S_obs : Matrix (Fin p) (Fin p) ℝ} (hS_obs : S_obs.PosDef) :
    IsUniqueMudPointReal (fun lam ↦ (dciUpdatedDensity (qoiAffine A b)
        (multivariateGaussianPDF lam₀ S_init) (multivariateGaussianPDF y S_obs)
        (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) lam).toReal)
        (A⁻¹.toEuclideanLin (y - b)) ∧
      (∀ lam', IsMudPoint (dciUpdatedDensity (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
          (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init))) lam' ↔
        lam' = A⁻¹.toEuclideanLin (y - b)) ∧
      qoiAffine A b (A⁻¹.toEuclideanLin (y - b)) = y ∧
      updatedCov A S_init S_obs = A⁻¹ * S_obs * (Aᵀ)⁻¹ ∧
      dciUpdatedMeasure volume (qoiAffine A b) (multivariateGaussianPDF lam₀ S_init)
          (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) =
        multivariateGaussian (A⁻¹.toEuclideanLin (y - b)) (A⁻¹ * S_obs * (Aᵀ)⁻¹) := by
  have hm := mud_existence_uniqueness hA b lam₀ hS_init y hS_obs
  have hmp := mudPoint_eq_inv_sub hA b lam₀ hS_init y
  have hcov := updatedCov_eq_inv_mul_transpose_inv hA hS_init S_obs
  exact ⟨hmp ▸ hm.1, fun lam' ↦ hmp ▸ hm.2.1 lam', hmp ▸ hm.2.2.1, hcov,
    by rw [hm.2.2.2.1, hmp, hcov]⟩

end ExistenceAndUniqueness

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Concrete `1 × 2` witness matching Section 4.2: `A = [1, 1]`,
`b = 0`, `λ₀ = (1/4, 1/4)`, `Σ_init = [[1, -1/4], [-1/4, 1/2]]`, `y = 1`, `Σ_obs = [1/4]`. -/
theorem exists_linearGaussianMUD_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (lam₀ : EuclideanSpace ℝ (Fin 2)) (S_init : Matrix (Fin 2) (Fin 2) ℝ)
      (y : EuclideanSpace ℝ (Fin 1)) (S_obs : Matrix (Fin 1) (Fin 1) ℝ),
      A.rank = 1 ∧ S_init.PosDef ∧ S_obs.PosDef ∧ (predCov A S_init - S_obs).PosDef ∧
        IsPredictable (multivariateGaussianPDF y S_obs)
          (multivariateGaussianPDF (qoiAffine A b lam₀) (predCov A S_init)) volume ∧
        mudPoint A b lam₀ S_init y ≠ lam₀ ∧ qoiAffine A b (mudPoint A b lam₀ S_init y) = y := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let b : EuclideanSpace ℝ (Fin 1) := 0; let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let S_init : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(1 / 4 : ℝ)], ![-(1 / 4 : ℝ), 1 / 2]]
  let S_obs : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 4]]
  have hA : A.rank = 1 := by
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective A).mpr fun u v huv ↦ by
      ext i; fin_cases i; simpa [A, Matrix.vecMul, dotProduct] using congrFun huv 0
  have hS_init : S_init.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [S_init]) fun x hx ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S_init,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show x 0 * (1 * x 0 + -(1 / 4) * x 1) + x 1 * (-(1 / 4) * x 0 + 1 / 2 * x 1) =
        (x 0 - x 1 / 4) ^ 2 + 7 / 16 * (x 1) ^ 2 by ring]; by_contra hle
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 / 4), sq_nonneg (x 1)]
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 / 4), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hS_obs : S_obs.PosDef := by
    rw [show S_obs = Matrix.diagonal ![1 / 4] by ext i j; fin_cases i; fin_cases j; simp [S_obs],
      Matrix.posDef_diagonal_iff]; intro i; fin_cases i; norm_num
  have hsub : (predCov A S_init - S_obs).PosDef := by
    have hp : predCov A S_init = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [predCov_apply, Matrix.mul_apply, Fin.sum_univ_two, A, S_init]; norm_num
    rw [hp, show (1 : Matrix (Fin 1) (Fin 1) ℝ) - S_obs = Matrix.diagonal ![3 / 4] by
      ext i j; fin_cases i; fin_cases j; simp [S_obs]; norm_num, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i; norm_num
  refine ⟨A, b, lam₀, S_init, y, S_obs, hA, hS_init, hS_obs, hsub,
    isPredictable_multivariateGaussianPDF_of_posDef_sub y (qoiAffine A b lam₀)
      hS_obs (posDef_predCov_of_rank_eq hA hS_init) hsub, ?_,
    qoiAffine_mudPoint hA b lam₀ hS_init y⟩
  intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    (heq ▸ qoiAffine_mudPoint hA b lam₀ hS_init y)
  simp [qoiAffine_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, A, b, lam₀, y] at h0
  norm_num at h0

end Witnesses

end Papers.arxiv_2212_04587

end

end
