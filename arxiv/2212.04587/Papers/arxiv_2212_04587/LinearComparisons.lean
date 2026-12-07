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
public import Papers.arxiv_2212_04587.LinearGaussianMUD

import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Comparisons of MUD and MAP Estimates (`arXiv:2212.04587`)

Formalization of Section 4.2 (`\label{subsec:low-d-example}`, ll. 900–944) and Section 4.5
scaling, asymptotic limits, and `m = 1` convex-combination geometry
(`\label{sec:high-dim-linear-example}`, ll. 1089–1095, 1124, 1138, 1150–1151) of Michael Pilosov,
Carlos del-Castillo-Negrete, Tian Yu Yen, Troy Butler, and Clint Dawson,
*Parameter Estimation with Maximal Updated Densities* (`arXiv:2212.04587`,
`main.tex`). All results in this module rely only on standard Lean
axioms.

## Main declarations

* **Section 4.2 low-dimensional example (`2`-to-`1` linear QoI)**:
  - `Papers.arxiv_2212_04587.lowDimA`, `Papers.arxiv_2212_04587.lowDimLam₀`,
    `Papers.arxiv_2212_04587.lowDimSInit`, `Papers.arxiv_2212_04587.lowDimY`,
    `Papers.arxiv_2212_04587.lowDimSObs` (with `_def` equations `lowDimA_def`,
    `lowDimLam₀_def`, `lowDimSInit_def`, `lowDimY_def`, `lowDimSObs_def`): concrete parameter
    and observation data (`A = [1, 1]`, `λ₀ = (1/4, 1/4)`,
    `Σ_init = [[1, -1/4], [-1/4, 1/2]]`, `y = 1`, `Σ_obs`).
  - `Papers.arxiv_2212_04587.lowDim_rank`, `Papers.arxiv_2212_04587.lowDim_posDef_SInit`,
    `Papers.arxiv_2212_04587.lowDim_posDef_SObs`,
    `Papers.arxiv_2212_04587.lowDim_predCov_eq`,
    `Papers.arxiv_2212_04587.lowDim_posDef_predCov_sub`,
    `Papers.arxiv_2212_04587.lowDim_isPredictable`: rank, positive definiteness, predicted
    covariance `Σ_pred = 1`, and predictability.
  - `Papers.arxiv_2212_04587.lowDim_mudPoint_eq`,
    `Papers.arxiv_2212_04587.lowDim_updatedCov_eq`,
    `Papers.arxiv_2212_04587.lowDim_mapCov_eq`,
    `Papers.arxiv_2212_04587.lowDim_mapPoint_eq`,
    `Papers.arxiv_2212_04587.lowDim_mapPoint_convex`,
    `Papers.arxiv_2212_04587.lowDim_tikhonov_vs_dci_on_contour`: exact MUD/MAP points and
    covariances, strict convex combination `λ_MAP = (1/5) λ₀ + (4/5) λ_MUD`, and comparison of
    `tikhonovFunctional` and `dciFunctional` on the data-informed subspace and solution contour.
* **Section 4.5 prior scaling, asymptotic limits, and `m = 1` convex combination**:
  - `Papers.arxiv_2212_04587.mudPoint_smul_cov`: scale invariance of `mudPoint` under
    `α • Σ_init`.
  - `Papers.arxiv_2212_04587.mapPoint_smul_cov_eq`,
    `Papers.arxiv_2212_04587.tendsto_mapPoint_smul_cov_atTop`,
    `Papers.arxiv_2212_04587.tendsto_mapPoint_smul_cov_nhdsGT_zero`: Woodbury push-through
    formulas for `mapPoint` under `α • Σ_init`, convergence to `mudPoint` as `α → ∞`, and
    convergence to `λ₀` as `α → 0⁺`.
  - `Papers.arxiv_2212_04587.mapPoint_eq_convex_comb_of_dim_one`: exact convex combination
    between `λ₀` and `mudPoint` for scalar (`m = 1`) QoI maps.

## Source correspondence

* `main.tex`:
  - Section 4.2 (`\label{subsec:low-d-example}`, ll. 900–944): `lowDimA` through
    `lowDim_tikhonov_vs_dci_on_contour`.
  - Section 4.5 (`\label{sec:high-dim-linear-example}`, ll. 1089–1095, 1124, 1138, 1150–1151):
    `mudPoint_smul_cov`, `mapPoint_smul_cov_eq`, `tendsto_mapPoint_smul_cov_atTop`,
    `tendsto_mapPoint_smul_cov_nhdsGT_zero`, `mapPoint_eq_convex_comb_of_dim_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04587

open Filter MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### 1. Core Definitions for Section 4.2 -/

section Definitions

section LowDimExample

/-- Linear QoI matrix `A = [1, 1]`. -/
def lowDimA : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]

lemma lowDimA_def : lowDimA = Matrix.of ![![1, 1]] := by rfl

@[simp, grind =] lemma lowDimA_apply (i : Fin 1) (j : Fin 2) :
    lowDimA i j = ![![(1 : ℝ), 1]] i j := by rfl

/-- Initial mean `λ₀ = (0.25, 0.25)`. -/
def lowDimLam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]

lemma lowDimLam₀_def : lowDimLam₀ = WithLp.toLp 2 ![1 / 4, 1 / 4] := by rfl

@[simp, grind =] lemma lowDimLam₀_apply (i : Fin 2) :
    lowDimLam₀ i = ![(1 / 4 : ℝ), 1 / 4] i := by rfl

/-- Initial covariance `Σ_init = [[1, -0.25], [-0.25, 0.5]]`. -/
def lowDimSInit : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -(1 / 4 : ℝ)], ![-(1 / 4 : ℝ), 1 / 2]]

lemma lowDimSInit_def :
    lowDimSInit = Matrix.of ![![1, -(1 / 4 : ℝ)], ![-(1 / 4 : ℝ), 1 / 2]] := by rfl

@[simp, grind =] lemma lowDimSInit_apply (i j : Fin 2) :
    lowDimSInit i j = ![![(1 : ℝ), -(1 / 4)], ![-(1 / 4), 1 / 2]] i j := by rfl

/-- Observed mean `y = [1]`. -/
def lowDimY : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

lemma lowDimY_def : lowDimY = WithLp.toLp 2 ![1] := by rfl

@[simp, grind =] lemma lowDimY_apply (i : Fin 1) : lowDimY i = ![(1 : ℝ)] i := by rfl

/-- Observed covariance `Σ_obs = [0.25]`. -/
def lowDimSObs : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 4]]

lemma lowDimSObs_def : lowDimSObs = Matrix.of ![![1 / 4]] := by rfl

@[simp, grind =] lemma lowDimSObs_apply (i j : Fin 1) :
    lowDimSObs i j = ![![(1 / 4 : ℝ)]] i j := by rfl

end LowDimExample

end Definitions

/-! ### 2. Private Matrix and Inner-Product Helpers -/

section Helpers

private lemma posDef_det_isUnit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

private lemma inv_smul_of_ne_zero {k : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin k) (Fin k) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hsmul : c • M = (c • (1 : Matrix (Fin k) (Fin k) ℝ)) * M := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩, rfl⟩
  by_cases hM : IsUnit M
  · let _ : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul (A := M) c ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  · have hcM : ¬ IsUnit (c • M).det := by
      rw [← Matrix.isUnit_iff_isUnit_det, hsmul, IsUnit.mul_iff]
      exact fun h ↦ hM h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • M) hcM,
      Matrix.nonsing_inv_apply_not_isUnit M (by rwa [← Matrix.isUnit_iff_isUnit_det]), smul_zero]

private lemma continuousAt_matrix_inv_of_det_ne_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hdet : M.det ≠ 0) : ContinuousAt (Inv.inv : Matrix (Fin k) (Fin k) ℝ → _) M :=
  continuousAt_matrix_inv M (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_toEuclideanLin_symm {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.IsHermitian) (x y : EuclideanSpace ℝ (Fin k)) :
    ⟪P.toEuclideanLin x, y⟫ = ⟪x, P.toEuclideanLin y⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP.eq]

private lemma mapCov_mul_transpose_mul_obs_inv {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    mapCov A S_init S_obs * Aᵀ * S_obs⁻¹ = S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ := by
  have hpred_psd : (predCov A S_init).PosSemidef := by
    rw [predCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hS_init.posSemidef.mul_mul_conjTranspose_same A
  have hsum_pd : (predCov A S_init + S_obs).PosDef :=
    add_comm S_obs (predCov A S_init) ▸ hS_obs.add_posSemidef hpred_psd
  have hsum_inv := Matrix.nonsing_inv_mul _ (posDef_det_isUnit hsum_pd)
  have hobs_inv := Matrix.mul_nonsing_inv S_obs (posDef_det_isUnit hS_obs)
  rw [mapCov_eq_woodbury A hS_init hS_obs]
  calc (S_init - S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ * A * S_init) * Aᵀ * S_obs⁻¹
      = (S_init * Aᵀ - S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ * predCov A S_init) *
          S_obs⁻¹ := by
        rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc, predCov_def]
    _ = S_init * Aᵀ * (1 - (predCov A S_init + S_obs)⁻¹ * predCov A S_init) * S_obs⁻¹ := by
        rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = S_init * Aᵀ * ((predCov A S_init + S_obs)⁻¹ * S_obs) * S_obs⁻¹ := by
        congr 2; rw [← hsum_inv, Matrix.mul_add, add_sub_cancel_left]
    _ = S_init * Aᵀ * (predCov A S_init + S_obs)⁻¹ := by
        simp only [Matrix.mul_assoc, hobs_inv, Matrix.mul_one]

end Helpers

/-! ### 3. Section 4.2: Low-Dimensional `2`-to-`1` Example -/

section LowDimCalculations

/-- `lowDimA = [1, 1]` has full row rank `1`. -/
theorem lowDim_rank : lowDimA.rank = 1 := by
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective lowDimA).mpr fun u v huv ↦ by
    ext i; fin_cases i
    simpa [lowDimA_apply, Matrix.vecMul, dotProduct] using congrFun huv 0

/-- `lowDimSInit = [[1, -1/4], [-1/4, 1/2]]` is positive definite. -/
theorem lowDim_posDef_SInit : lowDimSInit.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [lowDimSInit_apply]) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, lowDimSInit_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  rw [show x 0 * (1 * x 0 + -(1 / 4) * x 1) + x 1 * (-(1 / 4) * x 0 + 1 / 2 * x 1) =
      (x 0 - x 1 / 4) ^ 2 + 7 / 16 * (x 1) ^ 2 by ring]
  by_contra hle
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 / 4), sq_nonneg (x 1)]
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 / 4), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- `lowDimSObs = [1/4]` is positive definite. -/
theorem lowDim_posDef_SObs : lowDimSObs.PosDef := by
  rw [show lowDimSObs = Matrix.diagonal ![1 / 4] by
      ext i j; fin_cases i; fin_cases j; simp [lowDimSObs_apply],
    Matrix.posDef_diagonal_iff]
  intro i; fin_cases i; norm_num

/-- Predicted covariance for the Section 4.2 example equals `1` (`[1]`). -/
theorem lowDim_predCov_eq : predCov lowDimA lowDimSInit = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp [predCov_apply, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- `predCov lowDimA lowDimSInit - lowDimSObs` is positive definite (`[3/4]`). -/
theorem lowDim_posDef_predCov_sub : (predCov lowDimA lowDimSInit - lowDimSObs).PosDef := by
  rw [lowDim_predCov_eq, show (1 : Matrix (Fin 1) (Fin 1) ℝ) - lowDimSObs =
      Matrix.diagonal ![3 / 4] by
      ext i j; fin_cases i; fin_cases j; simp [lowDimSObs_apply]; norm_num,
    Matrix.posDef_diagonal_iff]
  intro i; fin_cases i; norm_num

/-- The Section 4.2 example satisfies the predictability assumption `IsPredictable`. -/
theorem lowDim_isPredictable :
    IsPredictable (multivariateGaussianPDF lowDimY lowDimSObs)
      (multivariateGaussianPDF (qoiAffine lowDimA 0 lowDimLam₀) (predCov lowDimA lowDimSInit))
      volume :=
  isPredictable_multivariateGaussianPDF_of_posDef_sub lowDimY (qoiAffine lowDimA 0 lowDimLam₀)
    lowDim_posDef_SObs (posDef_predCov_of_rank_eq lowDim_rank lowDim_posDef_SInit)
    lowDim_posDef_predCov_sub

/-- Exact MUD point `(5/8, 3/8)` for the Section 4.2 example. -/
theorem lowDim_mudPoint_eq :
    mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY = WithLp.toLp 2 ![5 / 8, 3 / 8] := by
  ext i
  rw [mudPoint_apply, lowDim_predCov_eq, inv_one, Matrix.mul_one]
  fin_cases i <;>
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- Exact updated covariance `[[37/64, -25/64], [-25/64, 29/64]]` for the Section 4.2 example. -/
theorem lowDim_updatedCov_eq :
    updatedCov lowDimA lowDimSInit lowDimSObs =
      Matrix.of ![![37 / 64, -(25 / 64 : ℝ)], ![-(25 / 64 : ℝ), 29 / 64]] := by
  rw [updatedCov_def, lowDim_predCov_eq, inv_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]; norm_num

/-- Exact Bayesian posterior (MAP) covariance `[[11/20, -2/5], [-2/5, 9/20]]` for the Section 4.2
example. -/
theorem lowDim_mapCov_eq :
    mapCov lowDimA lowDimSInit lowDimSObs =
      Matrix.of ![![11 / 20, -(2 / 5 : ℝ)], ![-(2 / 5 : ℝ), 9 / 20]] := by
  have hsum : (predCov lowDimA lowDimSInit + lowDimSObs)⁻¹ = Matrix.of ![![4 / 5]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [lowDim_predCov_eq]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.add_apply]; norm_num
  rw [mapCov_eq_woodbury lowDimA lowDim_posDef_SInit lowDim_posDef_SObs, hsum]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]; norm_num

/-- Exact MAP point `(11/20, 7/20)` for the Section 4.2 example. -/
theorem lowDim_mapPoint_eq :
    mapPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY lowDimSObs =
      WithLp.toLp 2 ![11 / 20, 7 / 20] := by
  have hobs_inv : lowDimSObs⁻¹ = Matrix.of ![![4]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hA_obs : lowDimAᵀ * lowDimSObs⁻¹ = Matrix.of ![![4], ![4]] := by
    rw [hobs_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, lowDimA_apply, Matrix.of_apply,
        Fin.sum_univ_one, Matrix.cons_val_zero, Fin.isValue]; norm_num
  have hgain :
      mapCov lowDimA lowDimSInit lowDimSObs * lowDimAᵀ * lowDimSObs⁻¹ =
        Matrix.of ![![3 / 5], ![1 / 5]] := by
    rw [Matrix.mul_assoc, lowDim_mapCov_eq, hA_obs]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]; norm_num
  ext i; rw [mapPoint_apply, hgain]
  fin_cases i <;>
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; norm_num

/-- In the Section 4.2 example, `λ_MAP = (1/5) λ₀ + (4/5) λ_MUD` is a strict convex combination
of `λ₀` and `λ_MUD`, `Q(λ_MUD) = y`, and `Q(λ_MAP) ≠ y`. -/
theorem lowDim_mapPoint_convex :
    mapPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY lowDimSObs =
        (1 / 5 : ℝ) • lowDimLam₀ +
          (4 / 5 : ℝ) • mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY ∧
      qoiAffine lowDimA 0 (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY) = lowDimY ∧
      qoiAffine lowDimA 0 (mapPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY lowDimSObs) ≠
        lowDimY := by
  refine ⟨?_, qoiAffine_mudPoint lowDim_rank 0 lowDimLam₀ lowDim_posDef_SInit lowDimY, ?_⟩
  · rw [lowDim_mapPoint_eq, lowDim_mudPoint_eq]
    ext i
    fin_cases i <;> simp <;> norm_num
  · rw [lowDim_mapPoint_eq]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [qoiAffine_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0
    norm_num at h0

/-- In the Section 4.2 example, `effectiveRegularization` vanishes along the informed direction
`Σ_init Aᵀ`, whereas on the solution contour `λ_MUD + h` (`h ∈ ker A`), the QoI map and hence the
data-mismatch term remain constant at `y`, `dciFunctional` evaluates purely to the prior penalty
`mahalanobisForm lowDimSInit h` (vanishing at `λ_MUD`), and `tikhonovFunctional` retains the
strictly positive offset `1 / 4` (`\label{subsec:low-d-example}`, ll. 910–944). -/
theorem lowDim_tikhonov_vs_dci_on_contour :
    effectiveRegularization lowDimA lowDimSInit * (lowDimSInit * lowDimAᵀ) = 0 ∧
      (∀ u : EuclideanSpace ℝ (Fin 1),
        matrixQuadForm (effectiveRegularization lowDimA lowDimSInit)
          ((lowDimSInit * lowDimAᵀ).toEuclideanLin u) = 0) ∧
      (∀ h ∈ LinearMap.ker lowDimA.toEuclideanLin,
        qoiAffine lowDimA 0 (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY + h) = lowDimY ∧
          dciFunctional lowDimA 0 lowDimLam₀ lowDimSInit lowDimY lowDimSObs
            (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY + h) =
            mahalanobisForm lowDimSInit h ∧
          tikhonovFunctional lowDimA 0 lowDimLam₀ lowDimSInit lowDimY lowDimSObs
            (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY + h) =
            1 / 4 + mahalanobisForm lowDimSInit h) := by
  have hRmul : effectiveRegularization lowDimA lowDimSInit * (lowDimSInit * lowDimAᵀ) = 0 :=
    effectiveRegularization_mul_initCov_mul_transpose lowDim_rank lowDim_posDef_SInit
  refine ⟨hRmul, fun u ↦ ?_, fun h hh ↦ ?_⟩
  · rw [matrixQuadForm_def, ← toEuclideanLin_mul_apply, hRmul, map_zero, LinearMap.zero_apply,
      inner_zero_right]
  · have hAh : lowDimA.toEuclideanLin h = 0 := LinearMap.mem_ker.mp hh
    have hqoi_mud := qoiAffine_mudPoint lowDim_rank 0 lowDimLam₀ lowDim_posDef_SInit lowDimY
    have hqoi_h :
        qoiAffine lowDimA 0 (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY + h) = lowDimY := by
      rw [qoiAffine_apply, map_add, hAh, add_zero, ← qoiAffine_apply lowDimA 0, hqoi_mud]
    have hSinv : lowDimSInit⁻¹ = Matrix.of ![![8 / 7, 4 / 7], ![4 / 7, 16 / 7]] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hdiff_mah : mahalanobisForm lowDimSInit
        (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY - lowDimLam₀) = 1 / 4 := by
      rw [mahalanobisForm_def, lowDim_mudPoint_eq, hSinv, lowDimLam₀_def]
      simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_two]
      norm_num
    have horth : ⟪mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY - lowDimLam₀,
        lowDimSInit⁻¹.toEuclideanLin h⟫ = 0 := by
      rw [show mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY - lowDimLam₀ =
            (lowDimSInit * lowDimAᵀ * (predCov lowDimA lowDimSInit)⁻¹).toEuclideanLin
              (lowDimY - 0 - lowDimA.toEuclideanLin lowDimLam₀) by
            rw [mudPoint_apply, add_sub_cancel_left],
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply lowDimSInit lowDimAᵀ,
        inner_toEuclideanLin_symm lowDim_posDef_SInit.isHermitian,
        ← toEuclideanLin_mul_apply lowDimSInit lowDimSInit⁻¹ h,
        Matrix.mul_nonsing_inv _ (posDef_det_isUnit lowDim_posDef_SInit),
        show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
        LinearMap.id_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial lowDimA,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hAh,
        inner_zero_right]
    have hpred_mah : mahalanobisForm (predCov lowDimA lowDimSInit)
        (lowDimY - qoiAffine lowDimA 0 lowDimLam₀) = 1 / 4 := by
      rw [mahalanobisForm_def, lowDim_predCov_eq, inv_one,
        show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
        LinearMap.id_apply, PiLp.inner_apply, lowDimLam₀_def]
      simp [qoiAffine_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]; norm_num
    have htik : tikhonovFunctional lowDimA 0 lowDimLam₀ lowDimSInit lowDimY lowDimSObs
        (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY + h) =
        1 / 4 + mahalanobisForm lowDimSInit h := by
      rw [tikhonovFunctional_apply, hqoi_h, sub_self, mahalanobisForm_zero, zero_add,
        mahalanobisForm_def,
        show mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY + h - lowDimLam₀ =
          (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY - lowDimLam₀) + h by abel,
        map_add, inner_add_left, inner_add_right, inner_add_right,
        show ⟪h, lowDimSInit⁻¹.toEuclideanLin
            (mudPoint lowDimA 0 lowDimLam₀ lowDimSInit lowDimY - lowDimLam₀)⟫ = 0 by
          rw [real_inner_comm, inner_toEuclideanLin_symm lowDim_posDef_SInit.inv.isHermitian,
            horth],
        horth, add_zero, zero_add, ← mahalanobisForm_def, ← mahalanobisForm_def, hdiff_mah]
    refine ⟨hqoi_h, ?_, htik⟩
    rw [dciFunctional_apply, htik, hqoi_h, hpred_mah]; ring

end LowDimCalculations

/-! ### 4. Section 4.5: Prior Scaling, Asymptotic Limits, and `m = 1` Convexity -/

section ScalingAndLimits

/-- Scaling the initial covariance by any nonzero real scalar `α ≠ 0` leaves `mudPoint` unchanged
(`\label{sec:high-dim-linear-example}`, ll. 1150–1151). -/
theorem mudPoint_smul_cov {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    (S_init : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : α ≠ 0) :
    mudPoint A b lam₀ (α • S_init) y = mudPoint A b lam₀ S_init y := by
  have hpred : predCov A (α • S_init) = α • predCov A S_init := by
    simp only [predCov_def, Matrix.mul_smul, Matrix.smul_mul]
  rw [mudPoint_apply, mudPoint_apply, hpred, inv_smul_of_ne_zero hα, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Woodbury push-through expressions for `mapPoint` under prior scaling `α • S_init` (`0 < α`). -/
theorem mapPoint_smul_cov_eq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef)
    {α : ℝ} (hα : 0 < α) :
    mapPoint A b lam₀ (α • S_init) y S_obs =
        lam₀ + (S_init * Aᵀ * (predCov A S_init + α⁻¹ • S_obs)⁻¹).toEuclideanLin
          (y - b - A.toEuclideanLin lam₀) ∧
      mapPoint A b lam₀ (α • S_init) y S_obs =
        lam₀ + (α • (S_init * Aᵀ * (α • predCov A S_init + S_obs)⁻¹)).toEuclideanLin
          (y - b - A.toEuclideanLin lam₀) := by
  have hpred : predCov A (α • S_init) = α • predCov A S_init := by
    simp only [predCov_def, Matrix.mul_smul, Matrix.smul_mul]
  have hsecond :
      mapPoint A b lam₀ (α • S_init) y S_obs =
        lam₀ + (α • (S_init * Aᵀ * (α • predCov A S_init + S_obs)⁻¹)).toEuclideanLin
          (y - b - A.toEuclideanLin lam₀) := by
    rw [mapPoint_apply, mapCov_mul_transpose_mul_obs_inv A (hS_init.smul hα) hS_obs, hpred,
      Matrix.smul_mul, Matrix.smul_mul]
  refine ⟨?_, hsecond⟩
  rw [hsecond,
    show α • predCov A S_init + S_obs = α • (predCov A S_init + α⁻¹ • S_obs) by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul],
    inv_smul_of_ne_zero hα.ne', Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]

/-- As the prior covariance scale `α → ∞`, `mapPoint` converges to `mudPoint`
(`\label{sec:high-dim-linear-example}`, ll. 1150–1151). -/
theorem tendsto_mapPoint_smul_cov_atTop {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    Tendsto (fun α : ℝ ↦ mapPoint A b lam₀ (α • S_init) y S_obs) atTop
      (𝓝 (mudPoint A b lam₀ S_init y)) := by
  have hpred := posDef_predCov_of_rank_eq hA hS_init
  let r := y - b - A.toEuclideanLin lam₀
  have hlin_cont : Continuous fun M : Matrix (Fin p) (Fin m) ℝ ↦ lam₀ + M.toEuclideanLin r :=
    continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
      (continuous_id.matrix_mulVec continuous_const))
  have heval : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦
      lam₀ + (S_init * Aᵀ * M).toEuclideanLin r :=
    hlin_cont.comp (continuous_const.matrix_mul continuous_id)
  have hsum : Tendsto (fun α : ℝ ↦ predCov A S_init + α⁻¹ • S_obs) atTop
      (𝓝 (predCov A S_init)) := by
    have hsum0 := (tendsto_const_nhds (x := predCov A S_init)).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const S_obs)
    rwa [zero_smul, add_zero] at hsum0
  have hlim_mat := (continuousAt_matrix_inv_of_det_ne_zero hpred.det_pos.ne').tendsto.comp hsum
  have ht : Tendsto (fun α : ℝ ↦
      lam₀ + (S_init * Aᵀ * (predCov A S_init + α⁻¹ • S_obs)⁻¹).toEuclideanLin r) atTop
      (𝓝 (mudPoint A b lam₀ S_init y)) := by
    rw [mudPoint_apply]; exact heval.continuousAt.tendsto.comp hlim_mat
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (mapPoint_smul_cov_eq A b lam₀ hS_init y hS_obs hα).1.symm

/-- As the prior covariance scale `α → 0⁺`, `mapPoint` concentrates at the prior mean `λ₀`
(`\label{sec:high-dim-linear-example}`, ll. 1124, 1138). -/
theorem tendsto_mapPoint_smul_cov_nhdsGT_zero {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {S_obs : Matrix (Fin m) (Fin m) ℝ} (hS_obs : S_obs.PosDef) :
    Tendsto (fun α : ℝ ↦ mapPoint A b lam₀ (α • S_init) y S_obs) (𝓝[>] 0) (𝓝 lam₀) := by
  let r := y - b - A.toEuclideanLin lam₀
  have hsum : ContinuousAt (fun α : ℝ ↦ α • predCov A S_init + S_obs) 0 := by fun_prop
  have hinv_at : ContinuousAt (fun α : ℝ ↦ (α • predCov A S_init + S_obs)⁻¹) 0 :=
    (continuousAt_matrix_inv_of_det_ne_zero (by simpa using hS_obs.det_pos.ne')).comp hsum
  have hmul_cont : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ S_init * Aᵀ * M :=
    continuous_const.matrix_mul continuous_id
  have hg_at : ContinuousAt
      (fun α : ℝ ↦ α • (S_init * Aᵀ * (α • predCov A S_init + S_obs)⁻¹)) 0 :=
    continuousAt_id.smul (hmul_cont.continuousAt.comp hinv_at)
  have heval : Continuous fun M : Matrix (Fin p) (Fin m) ℝ ↦ lam₀ + M.toEuclideanLin r :=
    continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
      (continuous_id.matrix_mulVec continuous_const))
  have ht0 : Tendsto (fun α : ℝ ↦
      lam₀ + (α • (S_init * Aᵀ * (α • predCov A S_init + S_obs)⁻¹)).toEuclideanLin r)
      (𝓝 0) (𝓝 lam₀) := by
    simpa only [Function.comp_def, zero_smul, map_zero, LinearMap.zero_apply, add_zero] using
      (heval.continuousAt.comp hg_at).tendsto
  refine (ht0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (mapPoint_smul_cov_eq A b lam₀ hS_init y hS_obs hα).2.symm

/-- For a scalar QoI (`m = 1`), `mapPoint` is an exact strict convex combination of `λ₀` and
`mudPoint` with weights `s_obs / (s_pred + s_obs)` and `s_pred / (s_pred + s_obs)`
(`\label{sec:high-dim-linear-example}`, ll. 1091–1093). -/
theorem mapPoint_eq_convex_comb_of_dim_one {p : ℕ} {A : Matrix (Fin 1) (Fin p) ℝ}
    (hA : A.rank = 1) (b : EuclideanSpace ℝ (Fin 1)) (lam₀ : EuclideanSpace ℝ (Fin p))
    {S_init : Matrix (Fin p) (Fin p) ℝ} (hS_init : S_init.PosDef)
    (y : EuclideanSpace ℝ (Fin 1)) {S_obs : Matrix (Fin 1) (Fin 1) ℝ} (hS_obs : S_obs.PosDef) :
    let s_pred := predCov A S_init 0 0
    let s_obs := S_obs 0 0
    0 < s_pred ∧ 0 < s_obs ∧
      mapPoint A b lam₀ S_init y S_obs =
        (s_obs / (s_pred + s_obs)) • lam₀ +
          (s_pred / (s_pred + s_obs)) • mudPoint A b lam₀ S_init y := by
  have hpred := posDef_predCov_of_rank_eq hA hS_init
  have hs_pred : 0 < predCov A S_init 0 0 := by
    have hdot := hpred.dotProduct_mulVec_pos (x := ![(1 : ℝ)]) (fun h ↦ one_ne_zero (congrFun h 0))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hdot
  have hs_obs : 0 < S_obs 0 0 := by
    have hdot := hS_obs.dotProduct_mulVec_pos (x := ![(1 : ℝ)]) (fun h ↦ one_ne_zero (congrFun h 0))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hdot
  refine ⟨hs_pred, hs_obs, ?_⟩
  set s_pred := predCov A S_init 0 0; set s_obs := S_obs 0 0
  have hsum_pos : 0 < s_pred + s_obs := add_pos hs_pred hs_obs
  have hpred_inv : (predCov A S_init)⁻¹ = s_pred⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [Unique.eq_default i, Unique.eq_default j, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Fin.default_eq_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact mul_inv_cancel₀ hs_pred.ne'
  have hsum_inv :
      (predCov A S_init + S_obs)⁻¹ = (s_pred + s_obs)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [Unique.eq_default i, Unique.eq_default j, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Fin.default_eq_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    exact mul_inv_cancel₀ hsum_pos.ne'
  rw [mapPoint_apply, mapCov_mul_transpose_mul_obs_inv A hS_init hS_obs, hsum_inv,
    mudPoint_apply, hpred_inv]
  set v := (S_init * Aᵀ).toEuclideanLin (y - b - A.toEuclideanLin lam₀)
  have h1 : (S_init * Aᵀ * ((s_pred + s_obs)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toEuclideanLin
      (y - b - A.toEuclideanLin lam₀) = (s_pred + s_obs)⁻¹ • v := by
    rw [Matrix.mul_smul, Matrix.mul_one, map_smul, LinearMap.smul_apply]
  have h2 : (S_init * Aᵀ * (s_pred⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toEuclideanLin
      (y - b - A.toEuclideanLin lam₀) = s_pred⁻¹ • v := by
    rw [Matrix.mul_smul, Matrix.mul_one, map_smul, LinearMap.smul_apply]
  rw [h1, h2, smul_add, smul_smul, ← add_assoc, ← add_smul,
    show s_obs / (s_pred + s_obs) + s_pred / (s_pred + s_obs) = 1 by
      field_simp [hsum_pos.ne']; ring,
    one_smul,
    show s_pred / (s_pred + s_obs) * s_pred⁻¹ = (s_pred + s_obs)⁻¹ by
      field_simp [hs_pred.ne', hsum_pos.ne']]

end ScalingAndLimits

end Papers.arxiv_2212_04587

end

end
