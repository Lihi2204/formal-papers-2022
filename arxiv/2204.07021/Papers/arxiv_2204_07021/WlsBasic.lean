module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Luan, Yoonkyung Lee, Yunzhang Zhu, "On Measuring Model Complexity in Heteroscedastic Linear
Regression", arXiv:2204.07021 (v1), https://arxiv.org/abs/2204.07021. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2204_07021.Defs

import Mathlib.Tactic.Positivity

/-!
# Weighted Least Squares Estimators, Hat Matrices, and Degrees of Freedom

Formalizes the weighted least squares (WLS) framework of Section 4 of Luan, Lee, and Zhu
(`arXiv:2204.07021v1`):
- Weighted Gram matrix $X^{\mathsf{T}} Q X$, full-rank invertibility and positive definiteness
  criterion, closed-form WLS estimator $\hat{\beta} = (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q y$
  with global variational optimality for $\min_b \|y - X b\|_Q^2$, hat matrix
  $H = X (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q$, and hat vector
  $h_\ast = Q X (X^{\mathsf{T}} Q X)^{-1} x_\ast$.
- General WLS degrees-of-freedom formulas (Equations (4.1)–(4.2)):
  $\mathrm{df}_{\mathrm{F}} = \bar{w}^{-1} \mathrm{tr}((X^{\mathsf{T}} Q X)^{-1}
  X^{\mathsf{T}} Q T W X)$ and
  $\mathrm{df}_{\mathrm{R}} = \mathrm{df}_{\mathrm{F}} + \frac{n}{2}
  \mathrm{tr}((X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q T Q X (X^{\mathsf{T}} Q X)^{-1}
  (\Sigma - \frac{1}{n\bar{w}} X^{\mathsf{T}} W X))$,
  connecting `dfRLinear` directly to the test-distribution second-moment matrix
  $\Sigma = \mathbb{E}[w_\ast x_\ast x_\ast^{\mathsf{T}}] / \bar{w}$.
- Equal fitting and evaluation weights ($q = w$) formulas for subset regression, normalized
  whitened design matrix $\tilde{X} = W^{1/2} X / \sqrt{\bar{w}}$, orthogonal projection
  $\tilde{H} = \tilde{X}(\tilde{X}^{\mathsf{T}}\tilde{X})^{-1}\tilde{X}^{\mathsf{T}}$,
  and matrix $U = W^{1/2} T W^{1/2} / \bar{w}$.
- Optimal evaluation weights $w = 1/\tau$ (Section 4.2): invariance
  $\mathrm{df}_{\mathrm{F}}(q) = \zeta_\tau p$ for every fitting weight scheme $q$,
  Equation (4.5) for $\mathrm{df}_{\mathrm{R}}(q)$ (and the scale-consistent $\frac{1}{n\bar{w}}$
  form clarifying the Section 4.2 $\bar{w}$ factor), and the exact optimal-weight subset formula
  (Equation (4.3)): $\mathrm{df}_{\mathrm{R}}(p) = \frac{\zeta_\tau}{2}(p + n \bar{w}
  \mathrm{tr}((X_p^{\mathsf{T}} W X_p)^{-1} \Sigma_p))$.
- Weight interpolation path $q(\alpha; x) = (\alpha + (1 - \alpha)\tau(x))^{-1}$ (Equation (4.6))
  and exact equivalence between collapsed WLS and full-data OLS under duplicate observations.

## Main declarations

- `Papers.«arxiv-2204.07021».wlsGram`,
  `Papers.«arxiv-2204.07021».wlsEstimate`,
  `Papers.«arxiv-2204.07021».wlsHatMatrix`,
  `Papers.«arxiv-2204.07021».wlsHatVec`: WLS Gram matrix, parameter estimator,
  hat matrix, and out-of-sample hat vector.
- `Papers.«arxiv-2204.07021».wlsGram_posDef_of_injective`,
  `Papers.«arxiv-2204.07021».isUnit_det_wlsGram_of_injective`,
  `Papers.«arxiv-2204.07021».isMinOn_wlsObjective_iff_eq_wlsEstimate`:
  positive definiteness, nonsingularity, and strict global optimality of the WLS estimator.
- `Papers.«arxiv-2204.07021».dfFWls`,
  `Papers.«arxiv-2204.07021».dfRWls`,
  `Papers.«arxiv-2204.07021».dfFLinear_wlsHatMatrix`,
  `Papers.«arxiv-2204.07021».dfRLinear_wlsHatMatrix`: general WLS formulas
  (Equations (4.1)–(4.2)) derived directly from `dfFLinear` and `dfRLinear`.
- `Papers.«arxiv-2204.07021».dfRWls_same_weights`,
  `Papers.«arxiv-2204.07021».dfFWls_optimal_eval`,
  `Papers.«arxiv-2204.07021».dfRWls_optimal_both`,
  `Papers.«arxiv-2204.07021».wlsWeightPath`,
  `Papers.«arxiv-2204.07021».wlsEstimate_duplicate_data_eq_multipleOlsEstimate`:
  same-weight, optimal-weight, interpolation-path, and duplicate-data OLS equivalence identities.

## Source correspondence

From `predictive_df_wls_arxiv.tex` (`arXiv:2204.07021v1`):
- Remark 3.3 (Duplicate data): `wlsGram_ones_eq_gramMatrix`,
  `wlsEstimate_ones_eq_multipleOlsEstimate`, `wlsEstimate_duplicate_data_eq_multipleOlsEstimate`.
- Section 4 (`\label{sec: wls}`, `\label{eq: dfF_wls_general}`, `\label{eq: dfR_wls_general}`):
  `wlsGram`, `wlsEstimate`, `wlsHatMatrix`, `wlsHatVec`, `isMinOn_wlsObjective_iff_eq_wlsEstimate`,
  `dfFWls`, `dfRWls`, `dfFLinear_wlsHatMatrix`, `dfRLinear_wlsHatMatrix`.
- Section 4.1 (`\label{subsec: subset_regression}`, `\label{eq: dfR_wls_subset_special}`):
  `dfRWls_same_weights`, `normalizedDesign`, `normalizedU`, `dfFWls_eq_trace_normalized`,
  `dfRWls_eq_half_dfF_add_trace_normalized`, `dfRWls_optimal_both`.
- Section 4.2 (`\label{subsec: effect_of_weight}`, `\label{eq: dfR_wls_optimal}`,
  `\label{eq: q_alpha}`): `dfFWls_optimal_eval`, `dfRWls_optimal_eval`, `wlsWeightPath`,
  `wlsWeightPath_zero`, `wlsWeightPath_one`, `integral_inv_wlsWeightPath` (see
  `README.md#formalization-notes` for the $\bar{w}^{-1} = \zeta_\tau$ factor in Equation (4.7)).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_07021

/-! ### WLS Gram Matrix, Estimator, Optimality, and Hat Operators -/

section WlsGramNoKappaFintype

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted Gram matrix $X^{\mathsf{T}} Q X$ for design matrix `X : Matrix ι κ ℝ` and fitting
weights `q : ι → ℝ` ($Q = \mathrm{diag}(q)$). -/
def wlsGram (X : Matrix ι κ ℝ) (q : ι → ℝ) : Matrix κ κ ℝ :=
  Xᵀ * Matrix.diagonal q * X

/-- Definitional equation for `wlsGram`. -/
lemma wlsGram_def (X : Matrix ι κ ℝ) (q : ι → ℝ) :
    wlsGram X q = Xᵀ * Matrix.diagonal q * X := rfl

/-- The weighted Gram matrix $X^{\mathsf{T}} Q X$ is symmetric. -/
lemma wlsGram_isSymm (X : Matrix ι κ ℝ) (q : ι → ℝ) :
    (wlsGram X q).IsSymm := by
  rw [Matrix.IsSymm, wlsGram_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (Matrix.isSymm_diagonal q).eq, Matrix.mul_assoc]

/-- Under unit weights $q \equiv 1$, the WLS Gram matrix `wlsGram` coincides with
`ProbabilityTheory.gramMatrix`. -/
lemma wlsGram_ones_eq_gramMatrix (X : Matrix ι κ ℝ) :
    wlsGram X (fun _ ↦ 1) = gramMatrix X := by
  rw [wlsGram_def, gramMatrix_def, Matrix.diagonal_one, Matrix.mul_one]

/-- Weighted least-squares objective $\|y - X b\|_Q^2$. -/
def wlsObjective [Fintype κ] (X : Matrix ι κ ℝ) (q y : ι → ℝ) (b : κ → ℝ) : ℝ :=
  weightedNormSq (Matrix.diagonal q) (y - X *ᵥ b)

/-- Definitional equation for `wlsObjective`. -/
lemma wlsObjective_def [Fintype κ] (X : Matrix ι κ ℝ) (q y : ι → ℝ) (b : κ → ℝ) :
    wlsObjective X q y b = weightedNormSq (Matrix.diagonal q) (y - X *ᵥ b) := rfl

/-- Quadratic-form identity $v^{\mathsf{T}} (X^{\mathsf{T}} Q X) v = \|X v\|_Q^2$. -/
lemma dotProduct_wlsGram_mulVec [Fintype κ] (X : Matrix ι κ ℝ) (q : ι → ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (wlsGram X q *ᵥ v) = weightedNormSq (Matrix.diagonal q) (X *ᵥ v) := by
  rw [wlsGram_def, weightedNormSq_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- If $X$ has full column rank (`Function.Injective X.mulVec`) and $q_i > 0$ for all $i$, then
$X^{\mathsf{T}} Q X$ is positive definite. -/
theorem wlsGram_posDef_of_injective [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    (wlsGram X q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact wlsGram_isSymm X q
  · have hXv : X *ᵥ v ≠ 0 := by
      intro hzero
      apply hv
      exact hX (by simpa [Matrix.mulVec_zero] using hzero)
    simpa only [star_trivial, dotProduct_wlsGram_mulVec] using
      weightedNormSq_diagonal_pos hq hXv

end WlsGramNoKappaFintype

section WlsEstimatorAndHat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- If $X$ has full column rank and $q_i > 0$ for all $i$, then $\det(X^{\mathsf{T}} Q X)$ is a
unit (invertible). -/
theorem isUnit_det_wlsGram_of_injective {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    IsUnit (wlsGram X q).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (wlsGram_posDef_of_injective hX hq).isUnit

/-- Closed-form WLS parameter estimator
$\hat{\beta} = (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q y$. -/
def wlsEstimate (X : Matrix ι κ ℝ) (q y : ι → ℝ) : κ → ℝ :=
  (wlsGram X q)⁻¹ *ᵥ (Xᵀ *ᵥ (Matrix.diagonal q *ᵥ y))

/-- Definitional equation for `wlsEstimate`. -/
lemma wlsEstimate_def (X : Matrix ι κ ℝ) (q y : ι → ℝ) :
    wlsEstimate X q y = (wlsGram X q)⁻¹ *ᵥ (Xᵀ *ᵥ (Matrix.diagonal q *ᵥ y)) := rfl

/-- WLS normal equation $(X^{\mathsf{T}} Q X) \hat{\beta} = X^{\mathsf{T}} Q y$ when
$X^{\mathsf{T}} Q X$ is invertible. -/
lemma wlsGram_mulVec_wlsEstimate {X : Matrix ι κ ℝ} {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) (y : ι → ℝ) :
    wlsGram X q *ᵥ wlsEstimate X q y = Xᵀ *ᵥ (Matrix.diagonal q *ᵥ y) := by
  rw [wlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- Quadratic excess identity for WLS: when $X^{\mathsf{T}} Q X$ is invertible,
$\|y - X b\|_Q^2 = \|y - X \hat{\beta}\|_Q^2 + \|X (b - \hat{\beta})\|_Q^2$. -/
theorem wlsObjective_eq_add {X : Matrix ι κ ℝ} {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) (y : ι → ℝ) (b : κ → ℝ) :
    wlsObjective X q y b =
      wlsObjective X q y (wlsEstimate X q y) +
        weightedNormSq (Matrix.diagonal q) (X *ᵥ (b - wlsEstimate X q y)) := by
  let Q : Matrix ι ι ℝ := Matrix.diagonal q
  let βHat : κ → ℝ := wlsEstimate X q y
  let r : ι → ℝ := y - X *ᵥ βHat
  let d : ι → ℝ := X *ᵥ (b - βHat)
  have hsplit : y - X *ᵥ b = r - d := by
    ext i
    simp only [r, d, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  have horth : weightedInner Q r d = 0 := by
    have hnorm : Xᵀ *ᵥ (Q *ᵥ r) = 0 := by
      have hne := wlsGram_mulVec_wlsEstimate hG y
      rw [wlsGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hne
      simp only [r, Q, βHat, Matrix.mulVec_sub]
      rw [hne, sub_self]
    rw [weightedInner_comm_of_isSymm (Matrix.isSymm_diagonal q)]
    simp only [weightedInner_def, d]
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hnorm, dotProduct_zero]
  rw [wlsObjective_def, wlsObjective_def, hsplit,
    weightedNormSq_sub_of_isSymm (Matrix.isSymm_diagonal q), horth]
  ring

/-- **Global optimality and uniqueness of the WLS estimator** (Section 4):
when $X$ has full column rank and $q_i > 0$, $b \in \mathbb{R}^\kappa$ minimizes
$\|y - X b\|_Q^2$ over all $b$ if and only if $b = \hat{\beta} =
(X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q y$. -/
theorem isMinOn_wlsObjective_iff_eq_wlsEstimate {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {q : ι → ℝ} (hq : ∀ i, 0 < q i) (y : ι → ℝ) (b : κ → ℝ) :
    IsMinOn (wlsObjective X q y) Set.univ b ↔ b = wlsEstimate X q y := by
  have hG : IsUnit (wlsGram X q).det := isUnit_det_wlsGram_of_injective hX hq
  constructor
  · intro hmin
    have hle : wlsObjective X q y b ≤ wlsObjective X q y (wlsEstimate X q y) :=
      hmin (Set.mem_univ _)
    rw [wlsObjective_eq_add hG y b] at hle
    have hnn : 0 ≤ weightedNormSq (Matrix.diagonal q) (X *ᵥ (b - wlsEstimate X q y)) :=
      weightedNormSq_diagonal_nonneg (fun i ↦ (hq i).le) _
    have hzero : weightedNormSq (Matrix.diagonal q) (X *ᵥ (b - wlsEstimate X q y)) = 0 := by
      linarith
    by_contra hne
    have hdiff_ne : b - wlsEstimate X q y ≠ 0 := sub_ne_zero.mpr hne
    have hXdiff_ne : X *ᵥ (b - wlsEstimate X q y) ≠ 0 := by
      intro h0
      exact hdiff_ne (hX (by simpa [Matrix.mulVec_zero] using h0))
    exact (weightedNormSq_diagonal_pos hq hXdiff_ne).ne' hzero
  · rintro rfl b' _
    change wlsObjective X q y (wlsEstimate X q y) ≤ wlsObjective X q y b'
    rw [wlsObjective_eq_add hG y b']
    linarith [weightedNormSq_diagonal_nonneg (fun i ↦ (hq i).le) (X *ᵥ (b' - wlsEstimate X q y))]

/-- WLS hat matrix $H = X (X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q$. -/
def wlsHatMatrix (X : Matrix ι κ ℝ) (q : ι → ℝ) : Matrix ι ι ℝ :=
  X * (wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q

/-- Definitional equation for `wlsHatMatrix`. -/
lemma wlsHatMatrix_def (X : Matrix ι κ ℝ) (q : ι → ℝ) :
    wlsHatMatrix X q = X * (wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q := rfl

/-- Fitted values $H y$ equal $X \hat{\beta}$. -/
lemma wlsHatMatrix_mulVec (X : Matrix ι κ ℝ) (q y : ι → ℝ) :
    wlsHatMatrix X q *ᵥ y = X *ᵥ wlsEstimate X q y := by
  simp only [wlsHatMatrix_def, wlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The WLS hat matrix is idempotent ($H^2 = H$) whenever $X^{\mathsf{T}} Q X$ is invertible. -/
lemma wlsHatMatrix_mul_self {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det) :
    wlsHatMatrix X q * wlsHatMatrix X q = wlsHatMatrix X q := by
  have h1 : (wlsGram X q)⁻¹ * (Xᵀ * (Matrix.diagonal q * X)) = 1 := by
    rw [← Matrix.mul_assoc Xᵀ, ← wlsGram_def]
    exact Matrix.nonsing_inv_mul _ hG
  calc wlsHatMatrix X q * wlsHatMatrix X q
      = X * ((wlsGram X q)⁻¹ * (Xᵀ * (Matrix.diagonal q * X))) *
          ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q) := by
        simp only [wlsHatMatrix_def, Matrix.mul_assoc]
    _ = X * (1 : Matrix κ κ ℝ) * ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q) := by rw [h1]
    _ = wlsHatMatrix X q := by
        rw [Matrix.mul_one]
        simp only [wlsHatMatrix_def, Matrix.mul_assoc]

/-- $H X = X$ whenever $X^{\mathsf{T}} Q X$ is invertible. -/
lemma wlsHatMatrix_mul_design {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det) :
    wlsHatMatrix X q * X = X := by
  calc wlsHatMatrix X q * X
      = X * ((wlsGram X q)⁻¹ * wlsGram X q) := by
        simp only [wlsHatMatrix_def, wlsGram_def, Matrix.mul_assoc]
    _ = X := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]

/-- Trace of the WLS hat matrix equals the number of predictors $|\kappa|$ whenever
$X^{\mathsf{T}} Q X$ is invertible. -/
lemma trace_wlsHatMatrix {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det) :
    (wlsHatMatrix X q).trace = (Fintype.card κ : ℝ) := by
  have hrot : (wlsHatMatrix X q).trace = ((wlsGram X q)⁻¹ * wlsGram X q).trace := by
    calc (wlsHatMatrix X q).trace
        = (X * ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q)).trace := by
          simp only [wlsHatMatrix_def, Matrix.mul_assoc]
      _ = ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * X).trace := Matrix.trace_mul_comm X _
      _ = ((wlsGram X q)⁻¹ * wlsGram X q).trace := by
          simp only [wlsGram_def, Matrix.mul_assoc]
  rw [hrot, Matrix.nonsing_inv_mul _ hG, Matrix.trace_one]

/-- WLS out-of-sample hat vector $h_\ast = Q X (X^{\mathsf{T}} Q X)^{-1} x_\ast$ at a test
covariate vector $x_\ast \in \mathbb{R}^\kappa$. -/
def wlsHatVec (X : Matrix ι κ ℝ) (q : ι → ℝ) (xStar : κ → ℝ) : ι → ℝ :=
  Matrix.diagonal q *ᵥ (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar))

/-- Definitional equation for `wlsHatVec`. -/
lemma wlsHatVec_def (X : Matrix ι κ ℝ) (q : ι → ℝ) (xStar : κ → ℝ) :
    wlsHatVec X q xStar = Matrix.diagonal q *ᵥ (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar)) := rfl

private lemma wlsGram_inv_transpose (X : Matrix ι κ ℝ) (q : ι → ℝ) :
    (wlsGram X q)⁻¹ᵀ = (wlsGram X q)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, (wlsGram_isSymm X q).eq]

/-- Prediction $h_\ast^{\mathsf{T}} y = x_\ast^{\mathsf{T}} \hat{\beta}$. -/
lemma wlsHatVec_dotProduct (X : Matrix ι κ ℝ) (q y : ι → ℝ) (xStar : κ → ℝ) :
    wlsHatVec X q xStar ⬝ᵥ y = xStar ⬝ᵥ wlsEstimate X q y := by
  rw [wlsHatVec_def, wlsEstimate_def, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (Matrix.isSymm_diagonal q).eq, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    wlsGram_inv_transpose, dotProduct_comm]

/-- Quadratic-form identity for the WLS hat vector:
$\|h_\ast\|_T^2 = \mathrm{tr}\!\left((X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q T Q X
(X^{\mathsf{T}} Q X)^{-1} x_\ast x_\ast^{\mathsf{T}}\right)$. -/
lemma weightedNormSq_wlsHatVec (X : Matrix ι κ ℝ) (q τ : ι → ℝ) (xStar : κ → ℝ) :
    weightedNormSq (Matrix.diagonal τ) (wlsHatVec X q xStar) =
      ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X *
        (wlsGram X q)⁻¹ * Matrix.vecMulVec xStar xStar).trace := by
  set A : Matrix κ κ ℝ :=
    (wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X *
      (wlsGram X q)⁻¹
  have htr : (A * Matrix.vecMulVec xStar xStar).trace = xStar ⬝ᵥ (A *ᵥ xStar) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [htr, weightedNormSq_def, wlsHatVec_def]
  calc (Matrix.diagonal q *ᵥ (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar))) ⬝ᵥ
        (Matrix.diagonal τ *ᵥ (Matrix.diagonal q *ᵥ (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar))))
      = (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar)) ⬝ᵥ
          ((Matrix.diagonal q)ᵀ *ᵥ
            (Matrix.diagonal τ *ᵥ (Matrix.diagonal q *ᵥ (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar))))) := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    _ = ((wlsGram X q)⁻¹ *ᵥ xStar) ⬝ᵥ
          (Xᵀ *ᵥ (Matrix.diagonal q *ᵥ
            (Matrix.diagonal τ *ᵥ (Matrix.diagonal q *ᵥ (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar)))))) := by
        rw [(Matrix.isSymm_diagonal q).eq, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    _ = xStar ⬝ᵥ
          ((wlsGram X q)⁻¹ᵀ *ᵥ (Xᵀ *ᵥ (Matrix.diagonal q *ᵥ
            (Matrix.diagonal τ *ᵥ (Matrix.diagonal q *ᵥ (X *ᵥ ((wlsGram X q)⁻¹ *ᵥ xStar))))))) := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    _ = xStar ⬝ᵥ (A *ᵥ xStar) := by
        rw [wlsGram_inv_transpose]
        simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ### General WLS Degrees-of-Freedom Formulas (Equations (4.1)–(4.2)) -/

/-- General WLS classical model degrees of freedom (Equation (4.1) / `\label{eq: dfF_wls_general}`):
$\mathrm{df}_{\mathrm{F}} = \frac{1}{\bar{w}}
\mathrm{tr}\!\left((X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q T W X\right)$. -/
def dfFWls (X : Matrix ι κ ℝ) (q τ w : ι → ℝ) : ℝ :=
  ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal w * X).trace /
    meanVal w

/-- Definitional equation for `dfFWls`. -/
lemma dfFWls_def (X : Matrix ι κ ℝ) (q τ w : ι → ℝ) :
    dfFWls X q τ w =
      ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal w * X).trace /
        meanVal w := rfl

/-- **Derivation of Equation (4.1)** (`\label{eq: dfF_wls_general}`):
for the WLS hat matrix $H = X(X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q$,
`dfFLinear H τ w = dfFWls X q τ w`. -/
theorem dfFLinear_wlsHatMatrix (X : Matrix ι κ ℝ) (q τ w : ι → ℝ) :
    dfFLinear (wlsHatMatrix X q) τ w = dfFWls X q τ w := by
  rw [dfFLinear_def, wlsHatMatrix_def, dfFWls_def]
  congr 1
  calc (X * (wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal w).trace
      = (X * ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ *
          Matrix.diagonal w)).trace := by simp only [Matrix.mul_assoc]
    _ = ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ *
          Matrix.diagonal w * X).trace :=
        Matrix.trace_mul_comm X _

/-- General WLS predictive model degrees of freedom
(Equation (4.2) / `\label{eq: dfR_wls_general}`):
$\mathrm{df}_{\mathrm{R}} = \mathrm{df}_{\mathrm{F}} + \frac{n}{2}
\mathrm{tr}\!\left((X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q T Q X (X^{\mathsf{T}} Q X)^{-1}
\left(\Sigma - \frac{1}{n\bar{w}} X^{\mathsf{T}} W X\right)\right)$,
where $\Sigma = \mathbb{E}[w_\ast x_\ast x_\ast^{\mathsf{T}}] / \bar{w}$. -/
def dfRWls (X : Matrix ι κ ℝ) (q τ w : ι → ℝ) (SigmaMat : Matrix κ κ ℝ) : ℝ :=
  dfFWls X q τ w +
    ((Fintype.card ι : ℝ) / 2) *
      ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X *
        (wlsGram X q)⁻¹ *
        (SigmaMat - ((Fintype.card ι : ℝ) * meanVal w)⁻¹ • (Xᵀ * Matrix.diagonal w * X))).trace

/-- Definitional equation for `dfRWls`. -/
lemma dfRWls_def (X : Matrix ι κ ℝ) (q τ w : ι → ℝ) (SigmaMat : Matrix κ κ ℝ) :
    dfRWls X q τ w SigmaMat =
      dfFWls X q τ w +
        ((Fintype.card ι : ℝ) / 2) *
          ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X *
            (wlsGram X q)⁻¹ *
            (SigmaMat -
              ((Fintype.card ι : ℝ) * meanVal w)⁻¹ • (Xᵀ * Matrix.diagonal w * X))).trace :=
  rfl

/-- **Derivation of Equation (4.2)** (`\label{eq: dfR_wls_general}`):
given test covariate distribution `P` with weighted second-moment matrix
$\Sigma_{jk} = \mathbb{E}[w_\ast x_{\ast, j} x_{\ast, k}] / \bar{w}$,
`dfRLinear (wlsHatMatrix X q) τ w (∫ w_* ‖h_*‖_T^2) = dfRWls X q τ w Σ`. -/
theorem dfRLinear_wlsHatMatrix [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Matrix ι κ ℝ) (q τ : ι → ℝ) {w : ι → ℝ} (hw : meanVal w ≠ 0)
    {wStar : Ω → ℝ} {xStar : Ω → κ → ℝ}
    (hint : ∀ j k, Integrable (fun ω ↦ wStar ω * (xStar ω j * xStar ω k)) P) :
    let SigmaMat : Matrix κ κ ℝ := Matrix.of fun j k ↦
      (∫ ω, wStar ω * (xStar ω j * xStar ω k) ∂P) / meanVal w
    dfRLinear (wlsHatMatrix X q) τ w
        (∫ ω, wStar ω * weightedNormSq (Matrix.diagonal τ) (wlsHatVec X q (xStar ω)) ∂P) =
      dfRWls X q τ w SigmaMat := by
  intro SigmaMat
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set M : Matrix κ κ ℝ :=
    (wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X *
      (wlsGram X q)⁻¹
  have hE : ∫ ω, wStar ω * weightedNormSq (Matrix.diagonal τ) (wlsHatVec X q (xStar ω)) ∂P =
      meanVal w * (M * SigmaMat).trace := by
    have hpt : ∀ ω, wStar ω * weightedNormSq (Matrix.diagonal τ) (wlsHatVec X q (xStar ω)) =
        ∑ j : κ, ∑ k : κ, M j k * (wStar ω * (xStar ω k * xStar ω j)) := fun ω ↦ by
      rw [weightedNormSq_wlsHatVec]
      simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (hint k j).const_mul (M j k)]
    have hinner : ∀ j : κ,
        ∫ ω, (∑ k : κ, M j k * (wStar ω * (xStar ω k * xStar ω j))) ∂P =
          meanVal w * ∑ k : κ, M j k * SigmaMat k j := fun j ↦ by
      rw [integral_finsetSum _ fun k _ ↦ (hint k j).const_mul (M j k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      simp only [SigmaMat, Matrix.of_apply]
      field_simp [hw]
    simp_rw [hinner, ← Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have htr_in : (Matrix.diagonal w * wlsHatMatrix X q * Matrix.diagonal τ *
      (wlsHatMatrix X q)ᵀ).trace =
      (M * (Xᵀ * Matrix.diagonal w * X)).trace := by
    have hHt : (wlsHatMatrix X q)ᵀ = Matrix.diagonal q * X * (wlsGram X q)⁻¹ * Xᵀ := by
      rw [wlsHatMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, (Matrix.isSymm_diagonal q).eq, wlsGram_inv_transpose]
      simp only [Matrix.mul_assoc]
    rw [hHt, wlsHatMatrix_def]
    calc (Matrix.diagonal w * (X * (wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q) * Matrix.diagonal τ *
            (Matrix.diagonal q * X * (wlsGram X q)⁻¹ * Xᵀ)).trace
        = ((Matrix.diagonal w * X) *
            ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q *
              X * (wlsGram X q)⁻¹ * Xᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q *
            X * (wlsGram X q)⁻¹ * Xᵀ * (Matrix.diagonal w * X)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (M * (Xᵀ * Matrix.diagonal w * X)).trace := by simp only [M, Matrix.mul_assoc]
  rw [dfRLinear_def, dfFLinear_wlsHatMatrix, hE, htr_in, dfRWls_def]
  congr 1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  change ((Fintype.card ι : ℝ) / (2 * meanVal w)) *
      (meanVal w * (M * SigmaMat).trace -
        (M * (Xᵀ * Matrix.diagonal w * X)).trace / (Fintype.card ι : ℝ)) =
    ((Fintype.card ι : ℝ) / 2) *
      ((M * SigmaMat).trace -
        ((Fintype.card ι : ℝ) * meanVal w)⁻¹ * (M * (Xᵀ * Matrix.diagonal w * X)).trace)
  field_simp [hcard, hw]

end WlsEstimatorAndHat

/-! ### Same-Weight Subset Regression and Normalized Design ($\tilde{X}$, $U$) -/

section NormalizedDesignNoKappaFintype

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized design matrix $\tilde{X} = W^{1/2} X / \sqrt{\bar{w}}$ (Section 4.1). -/
def normalizedDesign (X : Matrix ι κ ℝ) (w : ι → ℝ) : Matrix ι κ ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w)) * X

/-- Definitional equation for `normalizedDesign`. -/
lemma normalizedDesign_def (X : Matrix ι κ ℝ) (w : ι → ℝ) :
    normalizedDesign X w = Matrix.diagonal (fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w)) * X :=
  rfl

/-- Weight-variance matrix $U = W^{1/2} T W^{1/2} / \bar{w}$ (Section 4.1). -/
def normalizedU (τ w : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ w i * τ i / meanVal w)

/-- Definitional equation for `normalizedU`. -/
lemma normalizedU_def (τ w : ι → ℝ) :
    normalizedU τ w = Matrix.diagonal (fun i ↦ w i * τ i / meanVal w) := rfl

lemma normalizedU_isSymm (τ w : ι → ℝ) : (normalizedU τ w).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Normalized Gram identity: $\tilde{X}^{\mathsf{T}} \tilde{X} = \bar{w}^{-1} X^{\mathsf{T}} W X$
when $w_i \ge 0$ and $\bar{w} > 0$. -/
lemma normalizedDesign_gram {X : Matrix ι κ ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwbar : 0 < meanVal w) :
    (normalizedDesign X w)ᵀ * normalizedDesign X w = (meanVal w)⁻¹ • wlsGram X w := by
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w)) =
      (meanVal w)⁻¹ • Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [div_mul_div_comm, Real.mul_self_sqrt (hw i), Real.mul_self_sqrt hwbar.le,
        inv_mul_eq_div]
    · simp [h]
  calc (normalizedDesign X w)ᵀ * normalizedDesign X w
      = Xᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w))) * X := by
        rw [normalizedDesign_def, Matrix.transpose_mul, (Matrix.isSymm_diagonal _).eq]
        simp only [Matrix.mul_assoc]
    _ = Xᵀ * ((meanVal w)⁻¹ • Matrix.diagonal w) * X := by rw [hdiag]
    _ = (meanVal w)⁻¹ • wlsGram X w := by
        simp only [wlsGram_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Normalized cross-weight identity:
$\tilde{X}^{\mathsf{T}} U \tilde{X} = \bar{w}^{-2} X^{\mathsf{T}} W T W X$. -/
lemma normalizedDesign_mul_U_mul {X : Matrix ι κ ℝ} {τ w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwbar : 0 < meanVal w) :
    (normalizedDesign X w)ᵀ * normalizedU τ w * normalizedDesign X w =
      ((meanVal w) ^ 2)⁻¹ •
        (Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X) := by
  let s : ι → ℝ := fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w)
  have hmid : Matrix.diagonal s * normalizedU τ w * Matrix.diagonal s =
      ((meanVal w) ^ 2)⁻¹ • (Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w) := by
    rw [normalizedU_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, s]
      have hsqw : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i)
      have hsqbar : Real.sqrt (meanVal w) * Real.sqrt (meanVal w) = meanVal w :=
        Real.mul_self_sqrt hwbar.le
      calc Real.sqrt (w i) / Real.sqrt (meanVal w) * (w i * τ i / meanVal w) *
            (Real.sqrt (w i) / Real.sqrt (meanVal w))
          = (Real.sqrt (w i) * Real.sqrt (w i)) * (w i * τ i) /
              ((Real.sqrt (meanVal w) * Real.sqrt (meanVal w)) * meanVal w) := by ring
        _ = w i * (w i * τ i) / (meanVal w * meanVal w) := by rw [hsqw, hsqbar]
        _ = (meanVal w ^ 2)⁻¹ * (w i * τ i * w i) := by ring
    · simp [h]
  calc (normalizedDesign X w)ᵀ * normalizedU τ w * normalizedDesign X w
      = Xᵀ * (Matrix.diagonal s * normalizedU τ w * Matrix.diagonal s) * X := by
        change (Matrix.diagonal s * X)ᵀ * normalizedU τ w * (Matrix.diagonal s * X) = _
        rw [Matrix.transpose_mul, (Matrix.isSymm_diagonal s).eq]
        simp only [Matrix.mul_assoc]
    _ = ((meanVal w) ^ 2)⁻¹ •
          (Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X) := by
        rw [hmid]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end NormalizedDesignNoKappaFintype

section SubsetAndOptimalFormulas

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma inv_smul_matrix {c : ℝ} (hc : c ≠ 0) (M : Matrix κ κ ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hM]
  · have hcM : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul]
      intro hprod
      exact hM ((IsUnit.mul_iff.mp hprod).2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcM, Matrix.nonsing_inv_apply_not_isUnit _ hM,
      smul_zero]

/-- Normalized inverse Gram identity:
$(\tilde{X}^{\mathsf{T}} \tilde{X})^{-1} = \bar{w} (X^{\mathsf{T}} W X)^{-1}$. -/
lemma normalizedDesign_gram_inv {X : Matrix ι κ ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwbar : 0 < meanVal w) :
    ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ = meanVal w • (wlsGram X w)⁻¹ := by
  rw [normalizedDesign_gram hw hwbar, inv_smul_matrix (inv_ne_zero hwbar.ne'), inv_inv]

/-- Same-weight ($q = w$) classical degrees of freedom in normalized coordinates (Appendix A.3):
$\mathrm{df}_{\mathrm{F}} =
\mathrm{tr}\!\left((\tilde{X}^{\mathsf{T}} \tilde{X})^{-1}
\tilde{X}^{\mathsf{T}} U \tilde{X}\right)$. -/
theorem dfFWls_eq_trace_normalized {X : Matrix ι κ ℝ} {τ w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwbar : 0 < meanVal w) :
    dfFWls X w τ w =
      (((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *
        (normalizedDesign X w)ᵀ * normalizedU τ w * normalizedDesign X w).trace := by
  have hassoc : ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *
      (normalizedDesign X w)ᵀ * normalizedU τ w * normalizedDesign X w =
      ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *
        ((normalizedDesign X w)ᵀ * normalizedU τ w * normalizedDesign X w) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, normalizedDesign_gram_inv hw hwbar, normalizedDesign_mul_U_mul hw hwbar,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, dfFWls_def]
  have hcoeff : meanVal w * (meanVal w ^ 2)⁻¹ = (meanVal w)⁻¹ := by
    field_simp [hwbar.ne']
  rw [hcoeff, ← inv_mul_eq_div]
  congr 2
  simp only [Matrix.mul_assoc]

/-- Same-weight ($q = w$) predictive degrees of freedom (Section 4.1):
$\mathrm{df}_{\mathrm{R}} = \frac{1}{2} \mathrm{df}_{\mathrm{F}} + \frac{n}{2}
\mathrm{tr}\!\left((X^{\mathsf{T}} W X)^{-1} X^{\mathsf{T}} W T W X
(X^{\mathsf{T}} W X)^{-1} \Sigma\right)$ whenever $X^{\mathsf{T}} W X$ is invertible. -/
theorem dfRWls_same_weights [Nonempty ι] {X : Matrix ι κ ℝ} {τ w : ι → ℝ}
    (hG : IsUnit (wlsGram X w).det) (hwbar : meanVal w ≠ 0) (SigmaMat : Matrix κ κ ℝ) :
    dfRWls X w τ w SigmaMat =
      (1 / 2) * dfFWls X w τ w +
        ((Fintype.card ι : ℝ) / 2) *
          ((wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X *
            (wlsGram X w)⁻¹ * SigmaMat).trace := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set A : Matrix κ κ ℝ :=
    (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X *
      (wlsGram X w)⁻¹
  have hcancel : A * (Xᵀ * Matrix.diagonal w * X) =
      (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X := by
    simp only [A, Matrix.mul_assoc]
    have h1 : (wlsGram X w)⁻¹ * (Xᵀ * (Matrix.diagonal w * X)) = 1 := by
      rw [← Matrix.mul_assoc Xᵀ, ← wlsGram_def]
      exact Matrix.nonsing_inv_mul _ hG
    rw [h1, Matrix.mul_one]
  rw [dfRWls_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  change dfFWls X w τ w + ((Fintype.card ι : ℝ) / 2) *
      ((A * SigmaMat).trace - ((Fintype.card ι : ℝ) * meanVal w)⁻¹ *
        (A * (Xᵀ * Matrix.diagonal w * X)).trace) = _
  rw [hcancel, dfFWls_def]
  field_simp [hcard, hwbar]
  ring

/-- Normalized-coordinate form of `dfRWls` when $q = w$ (Appendix A.4):
with $G = (\tilde{X}^{\mathsf{T}} \tilde{X})^{-1} \tilde{X}^{\mathsf{T}} U \tilde{X}
(\tilde{X}^{\mathsf{T}} \tilde{X})^{-1}$,
$\mathrm{df}_{\mathrm{R}} = \frac{1}{2} \mathrm{df}_{\mathrm{F}} + \frac{n}{2}
\mathrm{tr}(G \Sigma)$. -/
theorem dfRWls_eq_half_dfF_add_trace_normalized [Nonempty ι] {X : Matrix ι κ ℝ} {τ w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwbar : 0 < meanVal w) (hG : IsUnit (wlsGram X w).det)
    (SigmaMat : Matrix κ κ ℝ) :
    let Xtilde := normalizedDesign X w
    let G := (Xtildeᵀ * Xtilde)⁻¹ * Xtildeᵀ * normalizedU τ w * Xtilde * (Xtildeᵀ * Xtilde)⁻¹
    dfRWls X w τ w SigmaMat =
      (1 / 2) * dfFWls X w τ w + ((Fintype.card ι : ℝ) / 2) * (G * SigmaMat).trace := by
  intro Xtilde G
  rw [dfRWls_same_weights hG hwbar.ne' SigmaMat]
  congr 2
  have hGeq : G = (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ *
      Matrix.diagonal w * X * (wlsGram X w)⁻¹ := by
    dsimp only [G, Xtilde]
    have hmul : (normalizedDesign X w)ᵀ * normalizedU τ w * normalizedDesign X w =
        ((meanVal w) ^ 2)⁻¹ •
          (Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X) :=
      normalizedDesign_mul_U_mul hw hwbar
    calc ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ *
          normalizedU τ w * normalizedDesign X w *
          ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹
        = ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *
          ((normalizedDesign X w)ᵀ * normalizedU τ w * normalizedDesign X w) *
          ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (meanVal w • (wlsGram X w)⁻¹) *
          (((meanVal w) ^ 2)⁻¹ • (Xᵀ * Matrix.diagonal w * Matrix.diagonal τ *
            Matrix.diagonal w * X)) *
          (meanVal w • (wlsGram X w)⁻¹) := by
          rw [normalizedDesign_gram_inv hw hwbar, hmul]
      _ = (meanVal w * ((meanVal w ^ 2)⁻¹ * meanVal w)) •
          ((wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ *
            Matrix.diagonal w * X * (wlsGram X w)⁻¹) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ *
            Matrix.diagonal w * X * (wlsGram X w)⁻¹ := by
          have h1 : meanVal w * ((meanVal w ^ 2)⁻¹ * meanVal w) = 1 := by
            field_simp [hwbar.ne']
          rw [h1, one_smul]
  rw [hGeq]

/-! ### Optimal Weights and Section 4.2 Formulas -/

/-- **Invariance of $\mathrm{df}_{\mathrm{F}}$ under optimal evaluation weights $w = 1/\tau$**
(Section 4.2): for any fitting weight scheme $q$ with $X^{\mathsf{T}} Q X$ invertible and any
positive $\tau_i > 0$, $\mathrm{df}_{\mathrm{F}}(q) = \zeta_\tau p$ (independent of $q$). -/
theorem dfFWls_optimal_eval {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    dfFWls X q τ (fun i ↦ (τ i)⁻¹) = harmonicMean τ * (Fintype.card κ : ℝ) := by
  rw [← dfFLinear_wlsHatMatrix,
    show (fun i ↦ (τ i)⁻¹) = fun i ↦ 1 * (τ i)⁻¹ by ext; ring,
    dfFLinear_optimal_weights one_ne_zero _ hτ, trace_wlsHatMatrix hG]

/-- **Equation (4.3)** (`\label{eq: dfR_wls_subset_special}`): when both fitting and evaluation
weights equal $w_i = c / \tau_i$ ($c > 0$, $\tau_i > 0$) and $X^{\mathsf{T}} W X$ is invertible,
$\mathrm{df}_{\mathrm{R}} = \frac{\zeta_\tau}{2} \left(p + n \bar{w}
\mathrm{tr}\!\left((X^{\mathsf{T}} W X)^{-1} \Sigma\right)\right)$. -/
theorem dfRWls_optimal_both [Nonempty ι] {X : Matrix ι κ ℝ} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {c : ℝ} (hc : 0 < c) (hG : IsUnit (wlsGram X (fun i ↦ c * (τ i)⁻¹)).det)
    (SigmaMat : Matrix κ κ ℝ) :
    let w : ι → ℝ := fun i ↦ c * (τ i)⁻¹
    dfRWls X w τ w SigmaMat =
      (harmonicMean τ / 2) *
        ((Fintype.card κ : ℝ) +
          (Fintype.card ι : ℝ) * meanVal w * ((wlsGram X w)⁻¹ * SigmaMat).trace) := by
  intro w
  have hwpos : ∀ i, 0 < w i := fun i ↦ mul_pos hc (inv_pos.mpr (hτ i))
  have hwbar_pos : 0 < meanVal w := meanVal_pos hwpos
  have hwbar_eq : meanVal w = c * (harmonicMean τ)⁻¹ := by
    simp only [w, meanVal_smul, meanVal_inv_eq_inv_harmonicMean]
  have hTW : Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w = c • Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, w]
      have hti : (τ i)⁻¹ * τ i = 1 := inv_mul_cancel₀ (hτ i).ne'
      calc c * (τ i)⁻¹ * τ i * (c * (τ i)⁻¹)
          = c * ((τ i)⁻¹ * τ i) * (c * (τ i)⁻¹) := by ring
        _ = c * (c * (τ i)⁻¹) := by rw [hti, mul_one]
    · simp [h]
  have hdfF : dfFWls X w τ w = harmonicMean τ * (Fintype.card κ : ℝ) := by
    rw [← dfFLinear_wlsHatMatrix, dfFLinear_optimal_weights hc.ne' _ hτ, trace_wlsHatMatrix hG]
  rw [dfRWls_same_weights hG hwbar_pos.ne' SigmaMat, hdfF]
  have hmid : (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w *
      X * (wlsGram X w)⁻¹ = c • (wlsGram X w)⁻¹ := by
    calc (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w *
          X * (wlsGram X w)⁻¹
        = (wlsGram X w)⁻¹ * Xᵀ * (Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w) *
          X * (wlsGram X w)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (wlsGram X w)⁻¹ * Xᵀ * (c • Matrix.diagonal w) * X * (wlsGram X w)⁻¹ := by rw [hTW]
      _ = c • ((wlsGram X w)⁻¹ * wlsGram X w * (wlsGram X w)⁻¹) := by
          simp only [wlsGram_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = c • (wlsGram X w)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mul]
  rw [hmid, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hwbar_eq]
  have hhm : harmonicMean τ ≠ 0 := (harmonicMean_pos hτ).ne'
  field_simp [hhm]

/-- **Section 4.2 optimal-evaluation formula (exact scale-consistent form of Equation (4.5))**:
setting $w_i = 1/\tau_i$ in Equation (4.2) yields
$\mathrm{df}_{\mathrm{R}}(q) = \zeta_\tau p + \frac{n}{2}
\mathrm{tr}\!\left((X^{\mathsf{T}} Q X)^{-1} X^{\mathsf{T}} Q T Q X (X^{\mathsf{T}} Q X)^{-1}
(\Sigma - \frac{\zeta_\tau}{n} X^{\mathsf{T}} T^{-1} X)\right)$. -/
theorem dfRWls_optimal_eval {X : Matrix ι κ ℝ} {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (SigmaMat : Matrix κ κ ℝ) :
    dfRWls X q τ (fun i ↦ (τ i)⁻¹) SigmaMat =
      harmonicMean τ * (Fintype.card κ : ℝ) +
        ((Fintype.card ι : ℝ) / 2) *
          ((wlsGram X q)⁻¹ * Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X *
            (wlsGram X q)⁻¹ *
            (SigmaMat - (harmonicMean τ / (Fintype.card ι : ℝ)) •
              (Xᵀ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) * X))).trace := by
  rw [dfRWls_def, dfFWls_optimal_eval hG hτ]
  have hcoeff : ((Fintype.card ι : ℝ) * meanVal (fun i ↦ (τ i)⁻¹))⁻¹ =
      harmonicMean τ / (Fintype.card ι : ℝ) := by
    rw [mul_inv, meanVal_inv_eq_inv_harmonicMean, inv_inv, div_eq_mul_inv, mul_comm]
  rw [hcoeff]

/-- Under unit weights $q \equiv 1$, the WLS estimator `wlsEstimate` coincides with
`ProbabilityTheory.multipleOlsEstimate`. -/
lemma wlsEstimate_ones_eq_multipleOlsEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    wlsEstimate X (fun _ ↦ 1) y = multipleOlsEstimate X y := by
  rw [wlsEstimate_def, multipleOlsEstimate_def, wlsGram_ones_eq_gramMatrix, Matrix.diagonal_one,
    Matrix.one_mulVec]

end SubsetAndOptimalFormulas

/-! ### Counterexample, Weight Interpolation Path, and Duplicate-Data OLS Equivalence -/

section CounterexampleAndWeightPath

/-- **Counterexample to the omitted $\bar{w}^{-1} = \zeta_\tau$ factor in Section 4.2
(`\label{eq: dfR_wls_optimal}`, line 453)**:
Take $n = 2$, $p = 1$, distinct covariates $x_1 = 1$, $x_2 = -1$ ($X = (1, -1)^{\mathsf{T}}$),
heteroscedastic variance function $\tau(x) = 1/2$ for $x \ge 0$ and $3/2$ for $x < 0$ (so
$\tau = (1/2, 3/2)$, $\bar{\tau} = 1$, $\bar{w} = 4/3$, $\zeta_\tau = 3/4$), test covariate
distribution $P_\ast = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{-1}$ (satisfying
$\mathbb{E}[\tau(x_\ast)] = 1$ and $\Sigma = \mathbb{E}[w_\ast x_\ast x_\ast^{\mathsf{T}}] /
\bar{w} = (1)$), and fitting/evaluation weights $q = w = 1/\tau$.
Then Equation (4.2) gives $\mathrm{df}_{\mathrm{R}} = 3/4$, whereas Equation (4.5) using
$R_{\mathrm{paper}} = \Sigma - \frac{1}{n} X^{\mathsf{T}} T^{-1} X = -1/3$ evaluates to
$5/8 \neq 3/4$. -/
theorem eq_dfR_wls_optimal_missing_barw_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let τFn : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 / 2 else 3 / 2
    let wFn : ℝ → ℝ := fun x ↦ (τFn x)⁻¹
    let τ : Fin 2 → ℝ := fun i ↦ τFn (X i 0)
    let w : Fin 2 → ℝ := fun i ↦ wFn (X i 0)
    let Q : Measure ℝ :=
      (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac (-1)
    let SigmaMat : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ (∫ x, wFn x * (x * x) ∂Q) / meanVal w
    let Rpaper : Matrix (Fin 1) (Fin 1) ℝ :=
      SigmaMat - ((Fintype.card (Fin 2) : ℝ)⁻¹ • (Xᵀ * Matrix.diagonal w * X))
    IsProbabilityMeasure Q ∧
      ∫ x, τFn x ∂Q = 1 ∧
      SigmaMat = 1 ∧
      dfRWls X w τ w SigmaMat = 3 / 4 ∧
      harmonicMean τ * (Fintype.card (Fin 1) : ℝ) +
        ((Fintype.card (Fin 2) : ℝ) / 2) *
          ((wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X *
            (wlsGram X w)⁻¹ * Rpaper).trace = 5 / 8 := by
  intro X τFn wFn τ w Q SigmaMat Rpaper
  have hQprob : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hint1 : ∀ f : ℝ → ℝ, Integrable f ((1 / 2 : ENNReal) • Measure.dirac (1 : ℝ)) :=
    fun f ↦ (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)).smul_measure (by norm_num)
  have hint2 : ∀ f : ℝ → ℝ, Integrable f ((1 / 2 : ENNReal) • Measure.dirac (-1 : ℝ)) :=
    fun f ↦ (integrable_dirac (a := (-1 : ℝ)) (f := f) (by simp)).smul_measure (by norm_num)
  have hQ_eval : ∀ f : ℝ → ℝ, ∫ x, f x ∂Q = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
    intro f
    rw [show Q = (1 / 2 : ENNReal) • Measure.dirac 1 +
        (1 / 2 : ENNReal) • Measure.dirac (-1) from rfl,
      integral_add_measure (hint1 f) (hint2 f), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hGval : wlsGram X w = Matrix.of fun _ _ ↦ (8 / 3 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    rw [wlsGram_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, X, w, wFn, τFn,
      Fin.sum_univ_two]
    norm_num
  have hGinv : (wlsGram X w)⁻¹ = Matrix.of fun _ _ ↦ (3 / 8 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hGval]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq, Fin.sum_univ_one]
    norm_num
  have hwbar : meanVal w = 4 / 3 := by
    simp only [meanVal_def, w, wFn, τFn, X, Matrix.of_apply, Fin.sum_univ_two, Fintype.card_fin]
    norm_num
  have hhm : harmonicMean τ = 3 / 4 := by
    rw [harmonicMean_eq_inv_meanVal]
    have hinv_eq : (fun i ↦ (τ i)⁻¹) = w := rfl
    rw [hinv_eq, hwbar]
    norm_num
  have hSigma : SigmaMat = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [SigmaMat, Matrix.of_apply, hQ_eval, hwbar, wFn, τFn, Matrix.one_apply_eq]
    norm_num
  have hmid : Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X =
      Matrix.of fun _ _ ↦ (8 / 3 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, X, w, τ, wFn, τFn,
      Fin.sum_univ_two]
    norm_num
  have hM : (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X *
      (wlsGram X w)⁻¹ = Matrix.of fun _ _ ↦ (3 / 8 : ℝ) := by
    have hassoc : (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w *
        X * (wlsGram X w)⁻¹ =
        (wlsGram X w)⁻¹ * (Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X) *
          (wlsGram X w)⁻¹ := by simp only [Matrix.mul_assoc]
    rw [hassoc, hGinv, hmid]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    norm_num
  have hXWX : Xᵀ * Matrix.diagonal w * X = Matrix.of fun _ _ ↦ (8 / 3 : ℝ) := hGval
  have hdfF : dfFWls X w τ w = 3 / 4 := by
    rw [dfFWls_def, hwbar]
    have hassoc : (wlsGram X w)⁻¹ * Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w *
        X = (wlsGram X w)⁻¹ *
          (Xᵀ * Matrix.diagonal w * Matrix.diagonal τ * Matrix.diagonal w * X) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hGinv, hmid]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    norm_num
  refine ⟨hQprob, ?_, hSigma, ?_, ?_⟩
  · rw [hQ_eval]
    simp only [τFn]
    norm_num
  · rw [dfRWls_def, hdfF, hSigma, hM, hXWX, hwbar, Fintype.card_fin]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_one]
    norm_num
  · have hR : Rpaper = 1 - (Fintype.card (Fin 2) : ℝ)⁻¹ • (Xᵀ * Matrix.diagonal w * X) := by
      dsimp only [Rpaper]
      rw [hSigma]
    rw [hhm, hR, hM]
    simp only [hXWX, Fintype.card_fin, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_one]
    norm_num

/-- Weight interpolation path $q(\alpha; x) = (\alpha + (1 - \alpha) \tau(x))^{-1}$ for
$\alpha \in [0, 1]$ (Equation (4.6) / `\label{eq: q_alpha}`). -/
def wlsWeightPath (α : ℝ) (τ : ℝ) : ℝ :=
  (α + (1 - α) * τ)⁻¹

/-- Definitional equation for `wlsWeightPath`. -/
lemma wlsWeightPath_def (α τ : ℝ) :
    wlsWeightPath α τ = (α + (1 - α) * τ)⁻¹ := rfl

/-- At $\alpha = 0$, the interpolation path recovers the optimal weight $1/\tau$. -/
@[simp, grind =]
lemma wlsWeightPath_zero (τ : ℝ) : wlsWeightPath 0 τ = τ⁻¹ := by
  simp [wlsWeightPath_def]

/-- At $\alpha = 1$, the interpolation path recovers equal weights $q \equiv 1$. -/
@[simp, grind =]
lemma wlsWeightPath_one (τ : ℝ) : wlsWeightPath 1 τ = 1 := by
  simp [wlsWeightPath_def]

/-- For $\alpha \in [0, 1]$ and $\tau > 0$, $q(\alpha; \tau) > 0$. -/
lemma wlsWeightPath_pos {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    0 < wlsWeightPath α τ := by
  rw [wlsWeightPath_def]
  apply inv_pos.mpr
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · linarith
  · exact add_pos_of_nonneg_of_pos hα0 (mul_pos (by linarith) hτ)

/-- Expectation normalization along the weight path (Section 4.2):
if $\mathbb{E}[\tau(X)] = 1$, then $\mathbb{E}[1 / q(\alpha; X)] = 1$
for every $\alpha \in \mathbb{R}$. -/
theorem integral_inv_wlsWeightPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ_int : Integrable τ P)
    (hτ_mean : ∫ ω, τ ω ∂P = 1) (α : ℝ) :
    ∫ ω, (wlsWeightPath α (τ ω))⁻¹ ∂P = 1 := by
  have heq : (fun ω ↦ (wlsWeightPath α (τ ω))⁻¹) = fun ω ↦ α + (1 - α) * τ ω := by
    ext ω
    simp [wlsWeightPath_def]
  rw [heq, integral_add (integrable_const α) (hτ_int.const_mul (1 - α)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hτ_mean]
  ring

end CounterexampleAndWeightPath

/-! ### Duplicate-Data Equivalence (Remark 3.3) -/

section DuplicateDataEquivalence

variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β]

/-- **Remark 3.3 (Duplicate data, WLS vs. OLS estimator equivalence)**:
collapsing $n_i > 0$ replicates per covariate vector $x_i$ ($i \in \kappa$) to group means
$\bar{y}_i = \frac{1}{n_i} \sum_{j=1}^{n_i} y_{i,j}$ with weights $w_i = n_i$ yields the exact same
weighted Gram matrix, right-hand normal vector, and parameter estimate as ordinary least squares
(`ProbabilityTheory.multipleOlsEstimate`) on the full replicated dataset. -/
theorem wlsEstimate_duplicate_data_eq_multipleOlsEstimate [DecidableEq β]
    (nRep : κ → ℕ) (hn : ∀ i, 0 < nRep i) (X : Matrix κ β ℝ)
    (y : (i : κ) → Fin (nRep i) → ℝ) :
    let w : κ → ℝ := fun i ↦ (nRep i : ℝ)
    let yBar : κ → ℝ := fun i ↦ (∑ j : Fin (nRep i), y i j) / (nRep i : ℝ)
    let Xfull : Matrix (Σ i : κ, Fin (nRep i)) β ℝ := Matrix.of fun p j ↦ X p.1 j
    let yfull : (Σ i : κ, Fin (nRep i)) → ℝ := fun p ↦ y p.1 p.2
    wlsGram X w = gramMatrix Xfull ∧
      wlsEstimate X w yBar = multipleOlsEstimate Xfull yfull := by
  intro w yBar Xfull yfull
  have hgram : wlsGram X w = gramMatrix Xfull := by
    ext a b
    rw [wlsGram_def, gramMatrix_apply, Matrix.mul_assoc]
    have hdiag_X : Matrix.diagonal w * X = Matrix.of fun i j ↦ w i * X i j := by
      ext i j
      exact Matrix.diagonal_mul w X i j
    rw [hdiag_X]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sigma,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w, Xfull]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrhs : Xᵀ *ᵥ (Matrix.diagonal w *ᵥ yBar) = Xfullᵀ *ᵥ yfull := by
    ext a
    have hdiag_y : Matrix.diagonal w *ᵥ yBar = fun i ↦ w i * yBar i := by
      ext i
      exact Matrix.mulVec_diagonal w yBar i
    rw [hdiag_y]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sigma,
      Matrix.of_apply, w, yBar, Xfull, yfull]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hni : (nRep i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
    rw [← Finset.mul_sum]
    field_simp [hni]
  refine ⟨hgram, ?_⟩
  rw [wlsEstimate_def, multipleOlsEstimate_def, hgram, hrhs]

end DuplicateDataEquivalence

end Papers.arxiv_2204_07021
