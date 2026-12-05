module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.Deriv.Comp

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Weighted Least Squares and Projection Pursuit Regression

Formalization of Section 3.1 ("Projection pursuit regression", lines 413–460) of
Xiaoshu Zeng and Roger Ghanem, *Projection pursuit adaptation on polynomial chaos expansions*
(`arXiv:2211.13420`, `PPA.tex`), together with the general
weighted least squares (WLS) theory reused by the multivariate projection pursuit adaptation
formulation.

## Main declarations

- **General Weighted Least Squares (WLS)**:
  - `Papers.«arxiv-2211.13420».wlsObjective`, `Papers.«arxiv-2211.13420».wlsGramMatrix`,
    `Papers.«arxiv-2211.13420».wlsRhs`, `Papers.«arxiv-2211.13420».wlsEstimate`,
    `Papers.«arxiv-2211.13420».wlsObjective_nonneg`,
    `Papers.«arxiv-2211.13420».wlsGramMatrix_isSymm`: weighted least-squares objective, weighted
    Gram matrix $X^{\mathsf{T}} \mathrm{diag}(\omega) X$, right-hand side
    $X^{\mathsf{T}} W u$, and closed-form WLS estimator
    $(X^{\mathsf{T}} W X)^{-1} X^{\mathsf{T}} W u$.
  - `Papers.«arxiv-2211.13420».wlsObjective_eq_olsObjective_sqrt`,
    `Papers.«arxiv-2211.13420».wlsGramMatrix_eq_gramMatrix_sqrt`,
    `Papers.«arxiv-2211.13420».wlsRhs_eq_transpose_mulVec_sqrt`,
    `Papers.«arxiv-2211.13420».wlsEstimate_eq_multipleOlsEstimate_sqrt`,
    `Papers.«arxiv-2211.13420».wlsGramMatrix_posSemidef`,
    `Papers.«arxiv-2211.13420».posDef_wlsGramMatrix_iff`,
    `Papers.«arxiv-2211.13420».isUnit_det_wlsGramMatrix_iff`,
    `Papers.«arxiv-2211.13420».posDef_wlsGramMatrix_of_pos`,
    `Papers.«arxiv-2211.13420».isUnit_det_wlsGramMatrix_of_pos`,
    `Papers.«arxiv-2211.13420».isMinOn_wlsObjective_iff_normalEq`,
    `Papers.«arxiv-2211.13420».wlsGramMatrix_mulVec_wlsEstimate`,
    `Papers.«arxiv-2211.13420».wlsObjective_wlsEstimate_le`,
    `Papers.«arxiv-2211.13420».isMinOn_wlsObjective_iff_eq_wlsEstimate`,
    `Papers.«arxiv-2211.13420».wlsObjective_eq_add_of_normalEq`,
    `Papers.«arxiv-2211.13420».wlsEstimate_mulVec`,
    `Papers.«arxiv-2211.13420».dotProduct_wlsGramMatrix_mulVec`,
    `Papers.«arxiv-2211.13420».wlsEstimate_add`,
    `Papers.«arxiv-2211.13420».wlsEstimate_smul`: reduction to
    `ProbabilityTheory.olsObjective`, `ProbabilityTheory.gramMatrix`, and
    `ProbabilityTheory.multipleOlsEstimate` via $\sqrt{\omega}$-rescaled design matrices and
    targets, yielding positive semidefiniteness, positive definiteness, normal-equation optimality,
    strict minimizer uniqueness, linearity, and exact noiseless recovery.
- **Projection Pursuit Regression (PPR) & stage-wise residuals**:
  - `Papers.«arxiv-2211.13420».pprEval`, `Papers.«arxiv-2211.13420».pprLoss`,
    `Papers.«arxiv-2211.13420».pprResidual`, `Papers.«arxiv-2211.13420».pprStageLoss`,
    `Papers.«arxiv-2211.13420».pprStageLoss_snoc_eq_pprLoss`,
    `Papers.«arxiv-2211.13420».pprStageLoss_zero_eq_pprLoss`,
    `Papers.«arxiv-2211.13420».pprLoss_snoc_le_of_stageLoss_le`: additive ridge expansion,
    full-model sum-of-squares loss, stage-wise greedy residual $\nu$, stage-$j$ objective,
    exact equality between the stage-$j$ objective and the extended $(r + 1)$-term PPR loss, and
    stage-wise greedy loss non-increase.
- **First-order Taylor linearization & Gauss--Newton WLS equivalence**:
  - `Papers.«arxiv-2211.13420».dotProductCLM`,
    `Papers.«arxiv-2211.13420».hasFDerivAt_comp_dotProduct`,
    `Papers.«arxiv-2211.13420».pprLinearizedPred`,
    `Papers.«arxiv-2211.13420».isLittleO_sub_pprLinearizedPred`,
    `Papers.«arxiv-2211.13420».pprLinearizedLoss`,
    `Papers.«arxiv-2211.13420».pprWlsTarget`,
    `Papers.«arxiv-2211.13420».pprWlsWeights`,
    `Papers.«arxiv-2211.13420».pprLinearizedLoss_eq_wlsObjective`,
    `Papers.«arxiv-2211.13420».pprLinearizedLoss_eq_wlsObjective_add`,
    `Papers.«arxiv-2211.13420».isMinOn_pprLinearizedLoss_iff_wlsObjective`,
    `Papers.«arxiv-2211.13420».isMinOn_pprLinearizedLoss_iff_normalEq`,
    `Papers.«arxiv-2211.13420».isMinOn_pprLinearizedLoss_iff_eq_wlsEstimate`: Fréchet
    differentiability of `c ↦ fj (c ⬝ᵥ x)`, first-order Taylor predictor, exact agreement with
    WLS under nonvanishing derivatives, unconditional global-minimizer equivalence (even when
    some sample derivatives vanish), and unique closed-form Gauss--Newton update.
- **Concrete `[Nontrivial]` witnesses**:
  - `Papers.«arxiv-2211.13420».ppr_gaussNewton_linear_exact_recovery_witness`,
    `Papers.«arxiv-2211.13420».ppr_gaussNewton_quadratic_zero_deriv_witness`,
    `Papers.«arxiv-2211.13420».wls_rank_deficient_weight_witness`.

## Source correspondence

From `PPA.tex` (Section 3.1, lines 413–460):

- Lines 416–423: `pprEval`, `pprLoss`.
- Lines 424–433 (`\eqref{eq:opt_ppr_1}`): `pprResidual`, `pprStageLoss`,
  `pprStageLoss_snoc_eq_pprLoss`.
- Lines 437–441 (`\eqref{eq:taylor}`): `dotProductCLM`, `hasFDerivAt_comp_dotProduct`,
  `pprLinearizedPred`, `isLittleO_sub_pprLinearizedPred`.
- Lines 442–454 (`\eqref{eq:opt_ols}`, `\eqref{eq:ols}`): `pprLinearizedLoss`, `pprWlsTarget`,
  `pprWlsWeights`, `pprLinearizedLoss_eq_wlsObjective`,
  `pprLinearizedLoss_eq_wlsObjective_add`, `isMinOn_pprLinearizedLoss_iff_wlsObjective`,
  `isMinOn_pprLinearizedLoss_iff_normalEq`, `isMinOn_pprLinearizedLoss_iff_eq_wlsEstimate`,
  together with the general WLS API (`wlsObjective`, `wlsGramMatrix`, `wlsRhs`, `wlsEstimate`,
  `wlsGramMatrix_posSemidef`, `posDef_wlsGramMatrix_iff`, `posDef_wlsGramMatrix_of_pos`,
  `isMinOn_wlsObjective_iff_normalEq`, `isMinOn_wlsObjective_iff_eq_wlsEstimate`).
-/

@[expose] public section

open scoped Matrix Asymptotics Topology
open ProbabilityTheory

namespace Papers.arxiv_2211_13420

/-! ### General Weighted Least Squares (WLS) -/

section WeightedLeastSquaresDefs

/-- Weighted least-squares sum-of-squared-errors objective
$\sum_{i=0}^{N-1} \omega_i (u_i - (X c)_i)^2$ for weights `ω : Fin N → ℝ`, target
`u : Fin N → ℝ`, design matrix `X : Matrix (Fin N) (Fin d) ℝ`, and coefficient vector
`c : Fin d → ℝ`. -/
def wlsObjective {N d : ℕ} (ω u : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ)
    (c : Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, ω i * (u i - (X *ᵥ c) i) ^ 2

lemma wlsObjective_def {N d : ℕ} (ω u : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ)
    (c : Fin d → ℝ) :
    wlsObjective ω u X c = ∑ i : Fin N, ω i * (u i - (X *ᵥ c) i) ^ 2 := rfl

@[simp, grind =]
lemma wlsObjective_apply {N d : ℕ} (ω u : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ)
    (c : Fin d → ℝ) :
    wlsObjective ω u X c = ∑ i : Fin N, ω i * (u i - (X *ᵥ c) i) ^ 2 := rfl

/-- Nonnegativity of `wlsObjective` when every sample weight `ω i` is nonnegative. -/
lemma wlsObjective_nonneg {N d : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (u : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (c : Fin d → ℝ) :
    0 ≤ wlsObjective ω u X c :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (sq_nonneg _)

/-- Weighted Gram matrix $X^{\mathsf{T}} \mathrm{diag}(\omega) X \in \mathbb{R}^{d \times d}$. -/
def wlsGramMatrix {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω : Fin N → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Xᵀ * Matrix.diagonal ω * X

lemma wlsGramMatrix_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω : Fin N → ℝ) :
    wlsGramMatrix X ω = Xᵀ * Matrix.diagonal ω * X := rfl

@[simp, grind =]
lemma wlsGramMatrix_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω : Fin N → ℝ)
    (j k : Fin d) :
    wlsGramMatrix X ω j k = ∑ i : Fin N, ω i * (X i j * X i k) := by
  rw [wlsGramMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The weighted Gram matrix `wlsGramMatrix X ω` is symmetric. -/
lemma wlsGramMatrix_isSymm {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω : Fin N → ℝ) :
    (wlsGramMatrix X ω).IsSymm := by
  rw [Matrix.IsSymm, wlsGramMatrix_def, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    ← Matrix.mul_assoc]

@[simp, grind =]
lemma wlsGramMatrix_transpose {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω : Fin N → ℝ) :
    (wlsGramMatrix X ω)ᵀ = wlsGramMatrix X ω :=
  wlsGramMatrix_isSymm X ω

/-- Weighted least-squares normal-equation right-hand side
$X^{\mathsf{T}} \mathrm{diag}(\omega) u \in \mathbb{R}^d$. -/
def wlsRhs {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω u : Fin N → ℝ) : Fin d → ℝ :=
  Xᵀ *ᵥ (fun i ↦ ω i * u i)

lemma wlsRhs_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω u : Fin N → ℝ) :
    wlsRhs X ω u = Xᵀ *ᵥ (fun i ↦ ω i * u i) := rfl

@[simp, grind =]
lemma wlsRhs_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω u : Fin N → ℝ) (j : Fin d) :
    wlsRhs X ω u j = ∑ i : Fin N, ω i * (X i j * u i) := by
  simp only [wlsRhs_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Closed-form weighted least-squares estimator
$\hat{c} = (X^{\mathsf{T}} \mathrm{diag}(\omega) X)^{-1} X^{\mathsf{T}} \mathrm{diag}(\omega) u$,
totalized via Mathlib's nonsingular matrix inverse. -/
noncomputable def wlsEstimate {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ω u : Fin N → ℝ) : Fin d → ℝ :=
  (wlsGramMatrix X ω)⁻¹ *ᵥ wlsRhs X ω u

lemma wlsEstimate_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω u : Fin N → ℝ) :
    wlsEstimate X ω u = (wlsGramMatrix X ω)⁻¹ *ᵥ wlsRhs X ω u := rfl

@[simp, grind =]
lemma wlsEstimate_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω u : Fin N → ℝ)
    (j : Fin d) :
    wlsEstimate X ω u j = ((wlsGramMatrix X ω)⁻¹ *ᵥ wlsRhs X ω u) j := rfl

end WeightedLeastSquaresDefs

section WeightedLeastSquaresTheory

private lemma matrix_of_sqrt_mulVec {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω : Fin N → ℝ)
    (c : Fin d → ℝ) (i : Fin N) :
    ((Matrix.of fun r j ↦ Real.sqrt (ω r) * X r j) *ᵥ c) i =
      Real.sqrt (ω i) * (X *ᵥ c) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Under nonnegative weights `0 ≤ ω i`, `wlsObjective ω u X c` equals `olsObjective` on the
$\sqrt{\omega}$-rescaled design matrix and target vector. -/
theorem wlsObjective_eq_olsObjective_sqrt {N d : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (u : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (c : Fin d → ℝ) :
    wlsObjective ω u X c =
      olsObjective (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j)
        (fun i ↦ Real.sqrt (ω i) * u i) c := by
  rw [wlsObjective_def, olsObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrix_of_sqrt_mulVec]
  calc
    ω i * (u i - (X *ᵥ c) i) ^ 2
        = Real.sqrt (ω i) ^ 2 * (u i - (X *ᵥ c) i) ^ 2 := by rw [Real.sq_sqrt (hω i)]
    _ = (Real.sqrt (ω i) * u i - Real.sqrt (ω i) * (X *ᵥ c) i) ^ 2 := by ring

/-- Under nonnegative weights `0 ≤ ω i`, `wlsGramMatrix X ω` equals the unweighted `gramMatrix`
of the $\sqrt{\omega}$-rescaled design matrix. -/
theorem wlsGramMatrix_eq_gramMatrix_sqrt {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    wlsGramMatrix X ω = gramMatrix (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j) := by
  ext j k
  rw [wlsGramMatrix_apply, gramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.of_apply]
  calc
    ω i * (X i j * X i k)
        = Real.sqrt (ω i) ^ 2 * (X i j * X i k) := by rw [Real.sq_sqrt (hω i)]
    _ = Real.sqrt (ω i) * X i j * (Real.sqrt (ω i) * X i k) := by ring

/-- Under nonnegative weights `0 ≤ ω i`, `wlsRhs X ω u` equals the unweighted normal-equation
right-hand side of the $\sqrt{\omega}$-rescaled design matrix and target vector. -/
theorem wlsRhs_eq_transpose_mulVec_sqrt {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) (u : Fin N → ℝ) :
    wlsRhs X ω u =
      (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j)ᵀ *ᵥ (fun i ↦ Real.sqrt (ω i) * u i) := by
  ext j
  rw [wlsRhs_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ω i * (X i j * u i)
        = Real.sqrt (ω i) ^ 2 * (X i j * u i) := by rw [Real.sq_sqrt (hω i)]
    _ = Real.sqrt (ω i) * X i j * (Real.sqrt (ω i) * u i) := by ring

/-- Under nonnegative weights `0 ≤ ω i`, `wlsEstimate X ω u` equals `multipleOlsEstimate` on
the $\sqrt{\omega}$-rescaled design matrix and target vector. -/
theorem wlsEstimate_eq_multipleOlsEstimate_sqrt {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) (u : Fin N → ℝ) :
    wlsEstimate X ω u =
      multipleOlsEstimate (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j)
        (fun i ↦ Real.sqrt (ω i) * u i) := by
  rw [wlsEstimate_def, multipleOlsEstimate_def, wlsGramMatrix_eq_gramMatrix_sqrt X hω,
    wlsRhs_eq_transpose_mulVec_sqrt X hω u]

/-- Under nonnegative weights `0 ≤ ω i`, `wlsGramMatrix X ω` is positive semidefinite. -/
theorem wlsGramMatrix_posSemidef {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (wlsGramMatrix X ω).PosSemidef := by
  rw [wlsGramMatrix_eq_gramMatrix_sqrt X hω]
  exact gramMatrix_posSemidef _

/-- Under nonnegative weights `0 ≤ ω i`, `wlsGramMatrix X ω` is positive definite if and only if
the $\sqrt{\omega}$-weighted design map `c ↦ (fun i ↦ Real.sqrt (ω i) * (X *ᵥ c) i)` is
injective. -/
theorem posDef_wlsGramMatrix_iff {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (wlsGramMatrix X ω).PosDef ↔
      Function.Injective (fun c i ↦ Real.sqrt (ω i) * (X *ᵥ c) i) := by
  rw [wlsGramMatrix_eq_gramMatrix_sqrt X hω, posDef_gramMatrix_iff_injective]
  have hmul : (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j).mulVec =
      fun c i ↦ Real.sqrt (ω i) * (X *ᵥ c) i := by
    ext c i
    exact matrix_of_sqrt_mulVec X ω c i
  rw [hmul]

/-- Under nonnegative weights `0 ≤ ω i`, `wlsGramMatrix X ω` has invertible determinant if and
only if the $\sqrt{\omega}$-weighted design map is injective. -/
theorem isUnit_det_wlsGramMatrix_iff {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    IsUnit (wlsGramMatrix X ω).det ↔
      Function.Injective (fun c i ↦ Real.sqrt (ω i) * (X *ᵥ c) i) := by
  rw [wlsGramMatrix_eq_gramMatrix_sqrt X hω, isUnit_det_gramMatrix_iff_injective]
  have hmul : (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j).mulVec =
      fun c i ↦ Real.sqrt (ω i) * (X *ᵥ c) i := by
    ext c i
    exact matrix_of_sqrt_mulVec X ω c i
  rw [hmul]

/-- If every weight is strictly positive (`0 < ω i`) and `X.mulVec` is injective, then
`wlsGramMatrix X ω` is positive definite. -/
theorem posDef_wlsGramMatrix_of_pos {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i) (hX : Function.Injective X.mulVec) :
    (wlsGramMatrix X ω).PosDef := by
  rw [posDef_wlsGramMatrix_iff X fun i ↦ (hω i).le]
  intro c₁ c₂ hc
  apply hX
  ext i
  have hsqrt : Real.sqrt (ω i) ≠ 0 := (Real.sqrt_pos.mpr (hω i)).ne'
  exact mul_left_cancel₀ hsqrt (congrFun hc i)

/-- If every weight is strictly positive (`0 < ω i`) and `X.mulVec` is injective, then
`wlsGramMatrix X ω` has invertible determinant. -/
theorem isUnit_det_wlsGramMatrix_of_pos {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i) (hX : Function.Injective X.mulVec) :
    IsUnit (wlsGramMatrix X ω).det :=
  (isUnit_det_wlsGramMatrix_iff X fun i ↦ (hω i).le).mpr
    ((posDef_wlsGramMatrix_iff X fun i ↦ (hω i).le).mp (posDef_wlsGramMatrix_of_pos hω hX))

/-- Quadratic excess identity for `wlsObjective` around any solution `c₀` of the weighted normal
equations `wlsGramMatrix X ω *ᵥ c₀ = wlsRhs X ω u` under nonnegative weights. -/
theorem wlsObjective_eq_add_of_normalEq {N d : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {u : Fin N → ℝ} {X : Matrix (Fin N) (Fin d) ℝ} {c₀ : Fin d → ℝ}
    (hc₀ : wlsGramMatrix X ω *ᵥ c₀ = wlsRhs X ω u) (c : Fin d → ℝ) :
    wlsObjective ω u X c = wlsObjective ω u X c₀ + ∑ i : Fin N, ω i * (X *ᵥ (c - c₀)) i ^ 2 := by
  rw [wlsObjective_eq_olsObjective_sqrt hω, wlsObjective_eq_olsObjective_sqrt hω]
  have hnorm : gramMatrix (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j) *ᵥ c₀ =
      (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j)ᵀ *ᵥ (fun i ↦ Real.sqrt (ω i) * u i) := by
    rwa [← wlsGramMatrix_eq_gramMatrix_sqrt X hω, ← wlsRhs_eq_transpose_mulVec_sqrt X hω u]
  rw [olsObjective_eq_add_of_normalEq hnorm c]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrix_of_sqrt_mulVec, mul_pow, Real.sq_sqrt (hω i)]

/-- Under nonnegative weights `0 ≤ ω i`, `c` globally minimizes `wlsObjective ω u X` on
`Set.univ` if and only if `c` satisfies the weighted normal equations
`wlsGramMatrix X ω *ᵥ c = wlsRhs X ω u`. -/
theorem isMinOn_wlsObjective_iff_normalEq {N d : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (u : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (c : Fin d → ℝ) :
    IsMinOn (wlsObjective ω u X) Set.univ c ↔ wlsGramMatrix X ω *ᵥ c = wlsRhs X ω u := by
  have hobj : wlsObjective ω u X =
      olsObjective (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j)
        (fun i ↦ Real.sqrt (ω i) * u i) := by
    ext c'
    exact wlsObjective_eq_olsObjective_sqrt hω u X c'
  rw [hobj, isMinOn_olsObjective_iff_normalEq, ← wlsGramMatrix_eq_gramMatrix_sqrt X hω,
    ← wlsRhs_eq_transpose_mulVec_sqrt X hω u]

/-- Whenever `(wlsGramMatrix X ω).det` is a unit, `wlsEstimate X ω u` satisfies the weighted
normal equations `wlsGramMatrix X ω *ᵥ wlsEstimate X ω u = wlsRhs X ω u`. -/
theorem wlsGramMatrix_mulVec_wlsEstimate {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {ω : Fin N → ℝ} (hdet : IsUnit (wlsGramMatrix X ω).det) (u : Fin N → ℝ) :
    wlsGramMatrix X ω *ᵥ wlsEstimate X ω u = wlsRhs X ω u := by
  rw [wlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Global optimality of `wlsEstimate X ω u` under nonnegative weights and invertible weighted
Gram determinant. -/
theorem wlsObjective_wlsEstimate_le {N d : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {X : Matrix (Fin N) (Fin d) ℝ} (hdet : IsUnit (wlsGramMatrix X ω).det)
    (u : Fin N → ℝ) (c : Fin d → ℝ) :
    wlsObjective ω u X (wlsEstimate X ω u) ≤ wlsObjective ω u X c :=
  (isMinOn_wlsObjective_iff_normalEq hω u X (wlsEstimate X ω u)).mpr
    (wlsGramMatrix_mulVec_wlsEstimate hdet u) (Set.mem_univ c)

/-- Under nonnegative weights `0 ≤ ω i` and invertible weighted Gram determinant
`IsUnit (wlsGramMatrix X ω).det`, `c` globally minimizes `wlsObjective ω u X` on `Set.univ`
if and only if `c = wlsEstimate X ω u`. -/
theorem isMinOn_wlsObjective_iff_eq_wlsEstimate {N d : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {X : Matrix (Fin N) (Fin d) ℝ} (hdet : IsUnit (wlsGramMatrix X ω).det)
    (u : Fin N → ℝ) (c : Fin d → ℝ) :
    IsMinOn (wlsObjective ω u X) Set.univ c ↔ c = wlsEstimate X ω u := by
  have hobj : wlsObjective ω u X =
      olsObjective (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j)
        (fun i ↦ Real.sqrt (ω i) * u i) := by
    ext c'
    exact wlsObjective_eq_olsObjective_sqrt hω u X c'
  have hdet' : IsUnit (gramMatrix (Matrix.of fun i j ↦ Real.sqrt (ω i) * X i j)).det := by
    rwa [← wlsGramMatrix_eq_gramMatrix_sqrt X hω]
  rw [hobj, isMinOn_olsObjective_iff_eq_multipleOlsEstimate hdet',
    ← wlsEstimate_eq_multipleOlsEstimate_sqrt X hω u]

/-- Exact noiseless parameter recovery for `wlsEstimate`: when `IsUnit (wlsGramMatrix X ω).det`,
`wlsEstimate X ω (X *ᵥ c) = c`. -/
theorem wlsEstimate_mulVec {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {ω : Fin N → ℝ} (hdet : IsUnit (wlsGramMatrix X ω).det) (c : Fin d → ℝ) :
    wlsEstimate X ω (X *ᵥ c) = c := by
  have hrhs : wlsRhs X ω (X *ᵥ c) = wlsGramMatrix X ω *ᵥ c := by
    rw [wlsRhs_def, wlsGramMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    congr 1
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [wlsEstimate_def, hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Quadratic-form identity for `wlsGramMatrix`:
$c^{\mathsf{T}} (X^{\mathsf{T}} \mathrm{diag}(\omega) X c) =
  \sum_{i=0}^{N-1} \omega_i (X c)_i^2$. -/
theorem dotProduct_wlsGramMatrix_mulVec {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ω : Fin N → ℝ) (c : Fin d → ℝ) :
    c ⬝ᵥ (wlsGramMatrix X ω *ᵥ c) = ∑ i : Fin N, ω i * (X *ᵥ c) i ^ 2 := by
  rw [wlsGramMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Additivity of `wlsEstimate X ω` in the target vector `u`. -/
theorem wlsEstimate_add {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω u₁ u₂ : Fin N → ℝ) :
    wlsEstimate X ω (u₁ + u₂) = wlsEstimate X ω u₁ + wlsEstimate X ω u₂ := by
  have hrhs : wlsRhs X ω (u₁ + u₂) = wlsRhs X ω u₁ + wlsRhs X ω u₂ := by
    rw [wlsRhs_def, wlsRhs_def, wlsRhs_def, ← Matrix.mulVec_add]
    congr 1
    ext i
    simp [mul_add]
  rw [wlsEstimate_def, wlsEstimate_def, wlsEstimate_def, hrhs, Matrix.mulVec_add]

/-- Scalar homogeneity of `wlsEstimate X ω` in the target vector `u`. -/
theorem wlsEstimate_smul {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ω : Fin N → ℝ)
    (a : ℝ) (u : Fin N → ℝ) :
    wlsEstimate X ω (a • u) = a • wlsEstimate X ω u := by
  have hrhs : wlsRhs X ω (a • u) = a • wlsRhs X ω u := by
    rw [wlsRhs_def, wlsRhs_def, ← Matrix.mulVec_smul]
    congr 1
    ext i
    simp [smul_eq_mul]
    ring
  rw [wlsEstimate_def, wlsEstimate_def, hrhs, Matrix.mulVec_smul]

end WeightedLeastSquaresTheory

/-! ### Projection Pursuit Regression (PPR) & Stage-Wise Greedy Residuals -/

section ProjectionPursuitRegression

/-- Projection pursuit regression (PPR) predictor $\sum_{j=0}^{r-1} f_j(c_j^{\mathsf{T}} x)$
evaluated at `x : Fin d → ℝ`. -/
def pprEval {r d : ℕ} (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin r, f j (c j ⬝ᵥ x)

lemma pprEval_def {r d : ℕ} (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) (x : Fin d → ℝ) :
    pprEval f c x = ∑ j : Fin r, f j (c j ⬝ᵥ x) := rfl

@[simp, grind =]
lemma pprEval_apply {r d : ℕ} (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) (x : Fin d → ℝ) :
    pprEval f c x = ∑ j : Fin r, f j (c j ⬝ᵥ x) := rfl

/-- Empty ($r = 0$) PPR predictor evaluates to `0`. -/
lemma pprEval_zero {d : ℕ} (f : Fin 0 → ℝ → ℝ) (c : Fin 0 → Fin d → ℝ) (x : Fin d → ℝ) :
    pprEval f c x = 0 :=
  Fin.sum_univ_zero _

/-- Appending a stage `(fj, cj)` via `Fin.snoc` adds `fj (cj ⬝ᵥ x)` to `pprEval f c x`. -/
theorem pprEval_snoc {r d : ℕ} (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ)
    (fj : ℝ → ℝ) (cj : Fin d → ℝ) (x : Fin d → ℝ) :
    pprEval (Fin.snoc f fj) (Fin.snoc c cj) x = pprEval f c x + fj (cj ⬝ᵥ x) := by
  rw [pprEval_def, pprEval_def, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_last]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Full-model PPR sum-of-squared-errors loss
$\sum_{i=0}^{N-1} (y_i - \sum_{j=0}^{r-1} f_j(c_j^{\mathsf{T}} x^i))^2$, where row `X i`
is the $i$-th sample vector $x^i \in \mathbb{R}^d$. -/
def pprLoss {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, (y i - pprEval f c (X i)) ^ 2

lemma pprLoss_def {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) :
    pprLoss X y f c = ∑ i : Fin N, (y i - pprEval f c (X i)) ^ 2 := rfl

@[simp, grind =]
lemma pprLoss_apply {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) :
    pprLoss X y f c = ∑ i : Fin N, (y i - pprEval f c (X i)) ^ 2 := rfl

/-- Nonnegativity of `pprLoss`. -/
lemma pprLoss_nonneg {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) :
    0 ≤ pprLoss X y f c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Stage-wise greedy residual $\nu^i = y_i - \sum_{l=0}^{r-1} f_l(c_l^{\mathsf{T}} x^i)$
after fitting the first `r` ridge components `(f, c)`. -/
def pprResidual {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) (i : Fin N) : ℝ :=
  y i - pprEval f c (X i)

lemma pprResidual_def {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) :
    pprResidual X y f c = fun i ↦ y i - pprEval f c (X i) := rfl

@[simp, grind =]
lemma pprResidual_apply {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) (i : Fin N) :
    pprResidual X y f c i = y i - pprEval f c (X i) := rfl

/-- Updating `(f, c)` with `Fin.snoc` subtracts `fj (cj ⬝ᵥ X i)` from the residual. -/
theorem pprResidual_snoc {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) (fj : ℝ → ℝ) (cj : Fin d → ℝ) (i : Fin N) :
    pprResidual X y (Fin.snoc f fj) (Fin.snoc c cj) i =
      pprResidual X y f c i - fj (cj ⬝ᵥ X i) := by
  rw [pprResidual_apply, pprResidual_apply, pprEval_snoc]
  ring

/-- Single-stage PPR objective $\sum_{i=0}^{N-1} (\nu^i - f_j(c_j^{\mathsf{T}} x^i))^2$
for residual vector `ν : Fin N → ℝ` and candidate stage `(fj, cj)`. -/
def pprStageLoss {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj : ℝ → ℝ) (cj : Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, (ν i - fj (cj ⬝ᵥ X i)) ^ 2

lemma pprStageLoss_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj : ℝ → ℝ) (cj : Fin d → ℝ) :
    pprStageLoss X ν fj cj = ∑ i : Fin N, (ν i - fj (cj ⬝ᵥ X i)) ^ 2 := rfl

@[simp, grind =]
lemma pprStageLoss_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj : ℝ → ℝ) (cj : Fin d → ℝ) :
    pprStageLoss X ν fj cj = ∑ i : Fin N, (ν i - fj (cj ⬝ᵥ X i)) ^ 2 := rfl

/-- Nonnegativity of `pprStageLoss`. -/
lemma pprStageLoss_nonneg {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj : ℝ → ℝ) (cj : Fin d → ℝ) :
    0 ≤ pprStageLoss X ν fj cj :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Greedy stage-wise equivalence: minimizing `pprStageLoss` over `(fj, cj)` against the current
residual `pprResidual X y f c` equals the extended `(r + 1)`-component full loss
`pprLoss X y (Fin.snoc f fj) (Fin.snoc c cj)`. -/
theorem pprStageLoss_snoc_eq_pprLoss {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin N → ℝ) (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ)
    (fj : ℝ → ℝ) (cj : Fin d → ℝ) :
    pprStageLoss X (pprResidual X y f c) fj cj =
      pprLoss X y (Fin.snoc f fj) (Fin.snoc c cj) := by
  rw [pprStageLoss_def, pprLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pprResidual_apply, pprEval_snoc]
  ring

/-- `pprLoss X y f c` equals the sum of squared residuals `∑ i, pprResidual X y f c i ^ 2`. -/
lemma pprLoss_eq_sum_sq_pprResidual {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) :
    pprLoss X y f c = ∑ i : Fin N, pprResidual X y f c i ^ 2 :=
  rfl

/-- Appending the zero ridge function `0` leaves `pprLoss` unchanged. -/
theorem pprStageLoss_zero_eq_pprLoss {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ) (cj : Fin d → ℝ) :
    pprStageLoss X (pprResidual X y f c) 0 cj = pprLoss X y f c := by
  rw [pprStageLoss_def, pprLoss_eq_sum_sq_pprResidual]
  simp

/-- Stage-wise greedy monotonicity: any stage pair `(fj, cj)` improving on the zero ridge
function against the current residual does not increase the full PPR loss. -/
theorem pprLoss_snoc_le_of_stageLoss_le {N d r : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin N → ℝ) (f : Fin r → ℝ → ℝ) (c : Fin r → Fin d → ℝ)
    {fj : ℝ → ℝ} {cj c0 : Fin d → ℝ}
    (hle : pprStageLoss X (pprResidual X y f c) fj cj ≤
      pprStageLoss X (pprResidual X y f c) 0 c0) :
    pprLoss X y (Fin.snoc f fj) (Fin.snoc c cj) ≤ pprLoss X y f c := by
  rw [← pprStageLoss_snoc_eq_pprLoss]
  exact hle.trans_eq (pprStageLoss_zero_eq_pprLoss X y f c c0)

end ProjectionPursuitRegression

/-! ### First-Order Taylor Linearization and Gauss--Newton WLS Equivalence -/

section GaussNewtonTaylorWLS

/-- Continuous linear functional `δ ↦ δ ⬝ᵥ x` on `Fin d → ℝ`. -/
def dotProductCLM {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ where
  toFun δ := δ ⬝ᵥ x
  map_add' δ₁ δ₂ := add_dotProduct δ₁ δ₂ x
  map_smul' a δ := smul_dotProduct a δ x
  cont := by
    simp only [dotProduct]
    fun_prop

lemma dotProductCLM_def {d : ℕ} (x : Fin d → ℝ) :
    (dotProductCLM x : (Fin d → ℝ) → ℝ) = fun δ ↦ δ ⬝ᵥ x := rfl

@[simp, grind =]
lemma dotProductCLM_apply {d : ℕ} (x δ : Fin d → ℝ) :
    dotProductCLM x δ = δ ⬝ᵥ x := rfl

/-- Chain rule for univariate ridge functions along linear projections: if `fj` has scalar
derivative `dval` at `c_old ⬝ᵥ x`, then `c ↦ fj (c ⬝ᵥ x)` has exact Fréchet derivative
`δ ↦ dval * (δ ⬝ᵥ x)` at `c_old`. -/
theorem hasFDerivAt_comp_dotProduct {d : ℕ} {fj : ℝ → ℝ} {dval : ℝ} {c_old x : Fin d → ℝ}
    (hfj : HasDerivAt fj dval (c_old ⬝ᵥ x)) :
    HasFDerivAt (fun c ↦ fj (c ⬝ᵥ x)) (dval • dotProductCLM x) c_old :=
  hfj.comp_hasFDerivAt c_old (dotProductCLM x).hasFDerivAt

/-- First-order Taylor linearization of `c ↦ fj (c ⬝ᵥ x)` about `c_old`:
$f_j(c_{\mathrm{old}}^{\mathsf{T}} x) + f_j'(c_{\mathrm{old}}^{\mathsf{T}} x)
((c - c_{\mathrm{old}})^{\mathsf{T}} x)$. -/
def pprLinearizedPred {d : ℕ} (fj fj' : ℝ → ℝ) (c_old x c : Fin d → ℝ) : ℝ :=
  fj (c_old ⬝ᵥ x) + fj' (c_old ⬝ᵥ x) * ((c - c_old) ⬝ᵥ x)

lemma pprLinearizedPred_def {d : ℕ} (fj fj' : ℝ → ℝ) (c_old x c : Fin d → ℝ) :
    pprLinearizedPred fj fj' c_old x c =
      fj (c_old ⬝ᵥ x) + fj' (c_old ⬝ᵥ x) * ((c - c_old) ⬝ᵥ x) := rfl

@[simp, grind =]
lemma pprLinearizedPred_apply {d : ℕ} (fj fj' : ℝ → ℝ) (c_old x c : Fin d → ℝ) :
    pprLinearizedPred fj fj' c_old x c =
      fj (c_old ⬝ᵥ x) + fj' (c_old ⬝ᵥ x) * ((c - c_old) ⬝ᵥ x) := rfl

/-- At the expansion point `c = c_old`, `pprLinearizedPred` reproduces `fj (c_old ⬝ᵥ x)`. -/
lemma pprLinearizedPred_self {d : ℕ} (fj fj' : ℝ → ℝ) (c_old x : Fin d → ℝ) :
    pprLinearizedPred fj fj' c_old x c_old = fj (c_old ⬝ᵥ x) := by
  simp

/-- First-order Taylor remainder estimate: whenever `HasDerivAt fj (fj' (c_old ⬝ᵥ x))
(c_old ⬝ᵥ x)`, `fj (c ⬝ᵥ x) - pprLinearizedPred fj fj' c_old x c = o(c - c_old)` as
`c → c_old`. -/
theorem isLittleO_sub_pprLinearizedPred {d : ℕ} {fj fj' : ℝ → ℝ} {c_old x : Fin d → ℝ}
    (hfj : HasDerivAt fj (fj' (c_old ⬝ᵥ x)) (c_old ⬝ᵥ x)) :
    (fun c ↦ fj (c ⬝ᵥ x) - pprLinearizedPred fj fj' c_old x c) =o[𝓝 c_old]
      (fun c ↦ c - c_old) := by
  have hdiff := (hasFDerivAt_comp_dotProduct hfj).isLittleO
  refine hdiff.congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards with c
  simp only [pprLinearizedPred_apply, smul_apply, smul_eq_mul, dotProductCLM_apply]
  ring

/-- Gauss--Newton linearized stage loss
$\sum_{i=0}^{N-1} (\nu^i - \widehat{f}_{j,\mathrm{lin}}(c_{\mathrm{old}}, x^i; c))^2$. -/
def pprLinearizedLoss {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, (ν i - pprLinearizedPred fj fj' c_old (X i) c) ^ 2

lemma pprLinearizedLoss_def {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) :
    pprLinearizedLoss X ν fj fj' c_old c =
      ∑ i : Fin N, (ν i - pprLinearizedPred fj fj' c_old (X i) c) ^ 2 := rfl

@[simp, grind =]
lemma pprLinearizedLoss_apply {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) :
    pprLinearizedLoss X ν fj fj' c_old c =
      ∑ i : Fin N, (ν i - pprLinearizedPred fj fj' c_old (X i) c) ^ 2 := rfl

/-- Nonnegativity of `pprLinearizedLoss`. -/
lemma pprLinearizedLoss_nonneg {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) :
    0 ≤ pprLinearizedLoss X ν fj fj' c_old c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Gauss--Newton WLS pseudo-target
$u_i = c_{\mathrm{old}}^{\mathsf{T}} x^i +
  \frac{\nu^i - f_j(c_{\mathrm{old}}^{\mathsf{T}} x^i)}{f_j'(c_{\mathrm{old}}^{\mathsf{T}} x^i)}$
(totalized to `c_old ⬝ᵥ X i` when `fj' (c_old ⬝ᵥ X i) = 0`). -/
noncomputable def pprWlsTarget {N d : ℕ} (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old : Fin d → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) : ℝ :=
  c_old ⬝ᵥ X i + (ν i - fj (c_old ⬝ᵥ X i)) / fj' (c_old ⬝ᵥ X i)

lemma pprWlsTarget_def {N d : ℕ} (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old : Fin d → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) :
    pprWlsTarget ν fj fj' c_old X =
      fun i ↦ c_old ⬝ᵥ X i + (ν i - fj (c_old ⬝ᵥ X i)) / fj' (c_old ⬝ᵥ X i) := rfl

@[simp, grind =]
lemma pprWlsTarget_apply {N d : ℕ} (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old : Fin d → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
    pprWlsTarget ν fj fj' c_old X i =
      c_old ⬝ᵥ X i + (ν i - fj (c_old ⬝ᵥ X i)) / fj' (c_old ⬝ᵥ X i) := rfl

/-- Gauss--Newton WLS sample weights $\omega_i = (f_j'(c_{\mathrm{old}}^{\mathsf{T}} x^i))^2$. -/
def pprWlsWeights {N d : ℕ} (fj' : ℝ → ℝ) (c_old : Fin d → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) : ℝ :=
  (fj' (c_old ⬝ᵥ X i)) ^ 2

lemma pprWlsWeights_def {N d : ℕ} (fj' : ℝ → ℝ) (c_old : Fin d → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) :
    pprWlsWeights fj' c_old X = fun i ↦ (fj' (c_old ⬝ᵥ X i)) ^ 2 := rfl

@[simp, grind =]
lemma pprWlsWeights_apply {N d : ℕ} (fj' : ℝ → ℝ) (c_old : Fin d → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
    pprWlsWeights fj' c_old X i = (fj' (c_old ⬝ᵥ X i)) ^ 2 := rfl

/-- Every Gauss--Newton WLS weight is nonnegative. -/
lemma pprWlsWeights_nonneg {N d : ℕ} (fj' : ℝ → ℝ) (c_old : Fin d → ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
    0 ≤ pprWlsWeights fj' c_old X i :=
  sq_nonneg _

/-- Division-free representation of the Gauss--Newton normal-equation right-hand side, showing
invariance on samples where `fj' (c_old ⬝ᵥ X i) = 0`. -/
theorem wlsRhs_pprWlsWeights_pprWlsTarget {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old : Fin d → ℝ) :
    wlsRhs X (pprWlsWeights fj' c_old X) (pprWlsTarget ν fj fj' c_old X) =
      Xᵀ *ᵥ (fun i ↦
        fj' (c_old ⬝ᵥ X i) ^ 2 * (c_old ⬝ᵥ X i) +
          fj' (c_old ⬝ᵥ X i) * (ν i - fj (c_old ⬝ᵥ X i))) := by
  rw [wlsRhs_def]
  congr 1
  ext i
  rw [pprWlsWeights_apply, pprWlsTarget_apply]
  by_cases h0 : fj' (c_old ⬝ᵥ X i) = 0
  · simp [h0]
  · field_simp [h0]

private lemma pprLinearized_term_eq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ)
    (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) (i : Fin N) :
    (ν i - pprLinearizedPred fj fj' c_old (X i) c) ^ 2 =
      pprWlsWeights fj' c_old X i * (pprWlsTarget ν fj fj' c_old X i - (X *ᵥ c) i) ^ 2 +
        (if fj' (c_old ⬝ᵥ X i) = 0 then (ν i - fj (c_old ⬝ᵥ X i)) ^ 2 else 0) := by
  have hXc : (X *ᵥ c) i = c ⬝ᵥ X i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hsub : (c - c_old) ⬝ᵥ X i = c ⬝ᵥ X i - c_old ⬝ᵥ X i := sub_dotProduct c c_old (X i)
  rw [pprLinearizedPred_apply, pprWlsWeights_apply, pprWlsTarget_apply, hXc, hsub]
  by_cases h0 : fj' (c_old ⬝ᵥ X i) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, add_zero]
    have hlin : ν i - (fj (c_old ⬝ᵥ X i) + fj' (c_old ⬝ᵥ X i) * (c ⬝ᵥ X i - c_old ⬝ᵥ X i)) =
        fj' (c_old ⬝ᵥ X i) *
          (c_old ⬝ᵥ X i + (ν i - fj (c_old ⬝ᵥ X i)) / fj' (c_old ⬝ᵥ X i) - c ⬝ᵥ X i) := by
      field_simp [h0]
      ring
    rw [hlin, mul_pow]

/-- Unconditional decomposition of `pprLinearizedLoss` as `wlsObjective` plus a `c`-independent
constant arising from samples where `fj' (c_old ⬝ᵥ X i) = 0`. -/
theorem pprLinearizedLoss_eq_wlsObjective_add {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) :
    pprLinearizedLoss X ν fj fj' c_old c =
      wlsObjective (pprWlsWeights fj' c_old X) (pprWlsTarget ν fj fj' c_old X) X c +
        ∑ i : Fin N, if fj' (c_old ⬝ᵥ X i) = 0 then (ν i - fj (c_old ⬝ᵥ X i)) ^ 2 else 0 := by
  rw [pprLinearizedLoss_def, wlsObjective_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ pprLinearized_term_eq X ν fj fj' c_old c i

/-- Under nonvanishing derivatives `fj' (c_old ⬝ᵥ X i) ≠ 0`, `pprLinearizedLoss` coincides
exactly with `wlsObjective` for weights `pprWlsWeights` and target `pprWlsTarget`. -/
theorem pprLinearizedLoss_eq_wlsObjective {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ)
    (hfj' : ∀ i, fj' (c_old ⬝ᵥ X i) ≠ 0) :
    pprLinearizedLoss X ν fj fj' c_old c =
      wlsObjective (pprWlsWeights fj' c_old X) (pprWlsTarget ν fj fj' c_old X) X c := by
  rw [pprLinearizedLoss_eq_wlsObjective_add]
  have hzero : (∑ i : Fin N,
      if fj' (c_old ⬝ᵥ X i) = 0 then (ν i - fj (c_old ⬝ᵥ X i)) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hfj' i]
  rw [hzero, add_zero]

/-- Unconditional global-minimizer equivalence: even when some sample derivatives
`fj' (c_old ⬝ᵥ X i)` vanish, `c` globally minimizes `pprLinearizedLoss X ν fj fj' c_old`
on `Set.univ` if and only if `c` globally minimizes the corresponding `wlsObjective`. -/
theorem isMinOn_pprLinearizedLoss_iff_wlsObjective {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) :
    IsMinOn (pprLinearizedLoss X ν fj fj' c_old) Set.univ c ↔
      IsMinOn (wlsObjective (pprWlsWeights fj' c_old X)
        (pprWlsTarget ν fj fj' c_old X) X) Set.univ c := by
  set C : ℝ :=
    ∑ i : Fin N, if fj' (c_old ⬝ᵥ X i) = 0 then (ν i - fj (c_old ⬝ᵥ X i)) ^ 2 else 0
  refine ⟨fun hmin c' hc' ↦ ?_, fun hmin c' hc' ↦ ?_⟩
  · have hle : pprLinearizedLoss X ν fj fj' c_old c ≤
        pprLinearizedLoss X ν fj fj' c_old c' := hmin hc'
    rw [pprLinearizedLoss_eq_wlsObjective_add, pprLinearizedLoss_eq_wlsObjective_add] at hle
    exact (add_le_add_iff_right C).mp hle
  · change pprLinearizedLoss X ν fj fj' c_old c ≤ pprLinearizedLoss X ν fj fj' c_old c'
    rw [pprLinearizedLoss_eq_wlsObjective_add, pprLinearizedLoss_eq_wlsObjective_add]
    exact add_le_add (hmin hc') le_rfl

/-- Unconditional normal-equation characterization of global minimizers of `pprLinearizedLoss`. -/
theorem isMinOn_pprLinearizedLoss_iff_normalEq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) (c_old c : Fin d → ℝ) :
    IsMinOn (pprLinearizedLoss X ν fj fj' c_old) Set.univ c ↔
      wlsGramMatrix X (pprWlsWeights fj' c_old X) *ᵥ c =
        wlsRhs X (pprWlsWeights fj' c_old X) (pprWlsTarget ν fj fj' c_old X) := by
  rw [isMinOn_pprLinearizedLoss_iff_wlsObjective,
    isMinOn_wlsObjective_iff_normalEq (pprWlsWeights_nonneg fj' c_old X)]

/-- Invertibility of the Gauss--Newton weighted Gram determinant whenever `X.mulVec` is injective
and every sample derivative `fj' (c_old ⬝ᵥ X i)` is nonzero. -/
theorem isUnit_det_wlsGramMatrix_pprWlsWeights {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {fj' : ℝ → ℝ} {c_old : Fin d → ℝ}
    (hfj' : ∀ i, fj' (c_old ⬝ᵥ X i) ≠ 0) (hX : Function.Injective X.mulVec) :
    IsUnit (wlsGramMatrix X (pprWlsWeights fj' c_old X)).det :=
  isUnit_det_wlsGramMatrix_of_pos (fun i ↦ sq_pos_of_ne_zero (hfj' i)) hX

/-- Unique closed-form Gauss--Newton update: whenever the weighted Gram matrix
`wlsGramMatrix X (pprWlsWeights fj' c_old X)` has invertible determinant, `c` globally minimizes
`pprLinearizedLoss X ν fj fj' c_old` on `Set.univ` if and only if
`c = wlsEstimate X (pprWlsWeights fj' c_old X) (pprWlsTarget ν fj fj' c_old X)`. -/
theorem isMinOn_pprLinearizedLoss_iff_eq_wlsEstimate {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    (ν : Fin N → ℝ) (fj fj' : ℝ → ℝ) {c_old : Fin d → ℝ}
    (hdet : IsUnit (wlsGramMatrix X (pprWlsWeights fj' c_old X)).det) (c : Fin d → ℝ) :
    IsMinOn (pprLinearizedLoss X ν fj fj' c_old) Set.univ c ↔
      c = wlsEstimate X (pprWlsWeights fj' c_old X) (pprWlsTarget ν fj fj' c_old X) := by
  rw [isMinOn_pprLinearizedLoss_iff_wlsObjective,
    isMinOn_wlsObjective_iff_eq_wlsEstimate (pprWlsWeights_nonneg fj' c_old X) hdet]

end GaussNewtonTaylorWLS

/-! ### Concrete `[Nontrivial]` Witnesses -/

section PPRWitnesses

/-- Concrete full-rank Gauss--Newton exact-recovery witness for `N = 3`, `d = 2`: with
`X = designMatrixTwo ![1, 1, 1] ![0, 1, 2]`, `fj = id`, `fj' = fun _ ↦ 1`, `c_old = ![0, 0]`,
and noiseless residual `ν = X *ᵥ ![2, -3]`, the weighted Gram matrix is positive definite and the
unique global minimizer of `pprLinearizedLoss` is `![2, -3]`. -/
theorem ppr_gaussNewton_linear_exact_recovery_witness :
    let X : Matrix (Fin 3) (Fin 2) ℝ := designMatrixTwo ![1, 1, 1] ![0, 1, 2]
    let c_true : Fin 2 → ℝ := ![2, -3]
    let ν : Fin 3 → ℝ := X *ᵥ c_true
    let c_old : Fin 2 → ℝ := ![0, 0]
    let ω := pprWlsWeights (fun _ ↦ (1 : ℝ)) c_old X
    let u := pprWlsTarget ν id (fun _ ↦ 1) c_old X
    ω = ![1, 1, 1] ∧
      (wlsGramMatrix X ω).PosDef ∧
      IsUnit (wlsGramMatrix X ω).det ∧
      wlsEstimate X ω u = c_true ∧
      pprLinearizedLoss X ν id (fun _ ↦ 1) c_old c_true = 0 ∧
      (∀ c : Fin 2 → ℝ, IsMinOn (pprLinearizedLoss X ν id (fun _ ↦ 1) c_old) Set.univ c ↔
        c = c_true) := by
  intro X c_true ν c_old ω u
  have hω : ω = ![1, 1, 1] := by
    ext i
    fin_cases i <;> simp [ω, pprWlsWeights_apply]
  have hX_inj : Function.Injective X.mulVec := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp only [X, designMatrixTwo_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext j
    fin_cases j <;> simp <;> linarith
  have hω_pos : ∀ i, 0 < ω i := fun i ↦ by
    simp [ω, pprWlsWeights_apply]
  have hpd : (wlsGramMatrix X ω).PosDef := posDef_wlsGramMatrix_of_pos hω_pos hX_inj
  have hdet : IsUnit (wlsGramMatrix X ω).det := isUnit_det_wlsGramMatrix_of_pos hω_pos hX_inj
  have hu_eq : u = X *ᵥ c_true := by
    ext i
    simp [u, ν, pprWlsTarget_apply, c_old]
  have hest : wlsEstimate X ω u = c_true := by
    rw [hu_eq]
    exact wlsEstimate_mulVec hdet c_true
  have hloss : pprLinearizedLoss X ν id (fun _ ↦ 1) c_old c_true = 0 := by
    rw [pprLinearizedLoss_eq_wlsObjective _ _ _ _ _ _ (fun _ ↦ one_ne_zero)]
    change wlsObjective ω u X c_true = 0
    rw [wlsObjective_def, hu_eq]
    simp
  refine ⟨hω, hpd, hdet, hest, hloss, fun c ↦ ?_⟩
  rw [isMinOn_pprLinearizedLoss_iff_eq_wlsEstimate ν id (fun _ ↦ 1) hdet c]
  exact hest ▸ Iff.rfl

/-- Nonlinear (`fj x = x ^ 2`) boundary Gauss--Newton witness where sample `i = 0` has vanishing
derivative `fj' (c_old ⬝ᵥ X 0) = 0`: `pprLinearizedLoss` strictly exceeds `wlsObjective` by
`(ν 0) ^ 2 = 4`, yet `isUnit_det_wlsGramMatrix_iff` holds on the remaining two samples and
`wlsEstimate` remains the unique global minimizer of `pprLinearizedLoss`. -/
theorem ppr_gaussNewton_quadratic_zero_deriv_witness :
    let X : Matrix (Fin 3) (Fin 2) ℝ := designMatrixTwo ![0, 1, 1] ![1, 0, 1]
    let fj : ℝ → ℝ := fun t ↦ t ^ 2
    let fj' : ℝ → ℝ := fun t ↦ 2 * t
    let c_old : Fin 2 → ℝ := ![1, 0]
    let ν : Fin 3 → ℝ := ![2, 1, 4]
    let ω := pprWlsWeights fj' c_old X
    let u := pprWlsTarget ν fj fj' c_old X
    (∀ i, HasDerivAt fj (fj' (c_old ⬝ᵥ X i)) (c_old ⬝ᵥ X i)) ∧
      ω = ![0, 4, 4] ∧
      IsUnit (wlsGramMatrix X ω).det ∧
      pprLinearizedLoss X ν fj fj' c_old ![1, 1] = wlsObjective ω u X ![1, 1] + 4 ∧
      (∀ c : Fin 2 → ℝ, IsMinOn (pprLinearizedLoss X ν fj fj' c_old) Set.univ c ↔
        c = wlsEstimate X ω u) := by
  intro X fj fj' c_old ν ω u
  have hderiv : ∀ i, HasDerivAt fj (fj' (c_old ⬝ᵥ X i)) (c_old ⬝ᵥ X i) := fun i ↦ by
    simpa [fj, fj'] using (hasDerivAt_pow 2 (c_old ⬝ᵥ X i))
  have hω : ω = ![0, 4, 4] := by
    ext i
    fin_cases i <;>
      simp [ω, pprWlsWeights_apply, fj', c_old, X, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hinj : Function.Injective (fun c i ↦ Real.sqrt (ω i) * (X *ᵥ c) i) := by
    intro a b hab
    have h1 := congrFun hab 1
    have h2 := congrFun hab 2
    dsimp only at h1 h2
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hω1 : ω 1 = 4 := by rw [hω]; rfl
    have hω2 : ω 2 = 4 := by rw [hω]; rfl
    rw [hω1, hs4] at h1
    rw [hω2, hs4] at h2
    simp only [X, designMatrixTwo_mulVec] at h1 h2
    norm_num at h1 h2
    ext j
    fin_cases j <;> simp <;> linarith
  have hdet : IsUnit (wlsGramMatrix X ω).det :=
    (isUnit_det_wlsGramMatrix_iff X (pprWlsWeights_nonneg fj' c_old X)).mpr hinj
  have hgap : pprLinearizedLoss X ν fj fj' c_old ![1, 1] =
      wlsObjective ω u X ![1, 1] + 4 := by
    rw [pprLinearizedLoss_eq_wlsObjective_add]
    congr 1
    rw [Fin.sum_univ_three]
    simp [fj, fj', c_old, X, ν, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨hderiv, hω, hdet, hgap, fun c ↦ ?_⟩
  exact isMinOn_pprLinearizedLoss_iff_eq_wlsEstimate ν fj fj' hdet c

/-- Rank-deficient WLS non-uniqueness witness: even when `X` has full column rank, zeroing out
weight `ω 1 = 0` on `X = designMatrixTwo ![1, 0] ![0, 1]` yields `¬ IsUnit (wlsGramMatrix X ω).det`
and distinct global minimizers `![3, 0] ≠ ![3, 1]` of `wlsObjective ω ![3, 5] X`. -/
theorem wls_rank_deficient_weight_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := designMatrixTwo ![1, 0] ![0, 1]
    let ω : Fin 2 → ℝ := ![1, 0]
    let u : Fin 2 → ℝ := ![3, 5]
    Function.Injective X.mulVec ∧
      ¬ IsUnit (wlsGramMatrix X ω).det ∧
      IsMinOn (wlsObjective ω u X) Set.univ ![3, 0] ∧
      IsMinOn (wlsObjective ω u X) Set.univ ![3, 1] := by
  intro X ω u
  have hX_inj : Function.Injective X.mulVec := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp only [X, designMatrixTwo_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext j
    fin_cases j <;> simp <;> linarith
  have hω : ∀ i, 0 ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hnot_det : ¬ IsUnit (wlsGramMatrix X ω).det := by
    rw [isUnit_det_wlsGramMatrix_iff X hω]
    intro hinj
    have heq : (fun i ↦ Real.sqrt (ω i) * (X *ᵥ ![0, 0]) i) =
        (fun i ↦ Real.sqrt (ω i) * (X *ᵥ ![0, 1]) i) := by
      ext i
      fin_cases i <;> simp [ω, X, designMatrixTwo_mulVec]
    have h01 := congrFun (hinj heq) 1
    norm_num at h01
  have hmin0 : IsMinOn (wlsObjective ω u X) Set.univ ![3, 0] := by
    rw [isMinOn_wlsObjective_iff_normalEq hω]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, wlsGramMatrix_apply, wlsRhs_apply, X, ω, u,
      Fin.sum_univ_two]
  have hmin1 : IsMinOn (wlsObjective ω u X) Set.univ ![3, 1] := by
    rw [isMinOn_wlsObjective_iff_normalEq hω]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, wlsGramMatrix_apply, wlsRhs_apply, X, ω, u,
      Fin.sum_univ_two]
  exact ⟨hX_inj, hnot_det, hmin0, hmin1⟩

end PPRWitnesses

end Papers.arxiv_2211_13420
