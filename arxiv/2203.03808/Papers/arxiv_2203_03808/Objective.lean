module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Non-Negative Least Squares with Non-Negative Data: Objectives, Reductions, and Duality

Problem formulations, structural reductions, objective bounds, hyperrectangle restriction, and
Lagrangian primal-dual gap foundations for Non-Negative Least Squares with Non-Negative Data
(NNLS+) over `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin m) (Fin n) ℝ`, formalized under standard
Lean axioms:

1. **Standing matrix predicates and column-weighted norms**: `IsNNLSPlusMatrix`,
   `IsNondegenerateNNMatrix`, `onesVec`, `colVec`, `colNormSq`, `lambdaDiag`, `lambdaNormSq`
   (bridged to `Optimization.weightedNormSq`), `lambdaNorm`, the Cauchy–Schwarz operator-to-`Λ`
   bound `‖A x‖_2^2 ≤ n ‖x‖_Λ^2`, and the nonnegative lower bound `‖x‖_Λ^2 ≤ ‖A x‖_2^2`.
2. **NNLS objectives, reductions, and first-order optimality**: `nonnegOrthantSet`, `origNNLSObj`
   (bridged to `NNLS.primalObj`), `quadNNLSObj`, `quadNNLSGrad`, equivalence of least-squares and
   quadratic minimizers, coordinate clamping when `c_j ≤ 0`, unboundedness below on zero columns
   with `c_j > 0`, zero-row removal invariance, positive coordinate rescaling to `scaledObj`,
   gradient `scaledGrad` and rescaled gradient-gap invariance `inner_quadNNLSGrad_unscaleVec_sub`,
   quadratic Taylor expansion, convexity, first-order optimality, and unconditional attainment
   `exists_isScaledNNLSOpt` under `IsNNLSPlusMatrix`.
3. **Structural properties of the scaled NNLS+ optimum and box restriction**: dual feasibility
   `∇f(x⋆) ≥ 0`, complementary slackness `⟪x⋆, ∇f(x⋆)⟫ = 0`, optimal-value identities
   `f(x⋆) = -(1/2)‖A x⋆‖_2^2 = -(1/2)⟪1, x⋆⟫`, Bregman-like identity
   `f(x) - f(x⋆) + (1/2)‖A(x - x⋆)‖_2^2 = ⟪∇f(x), x - x⋆⟫`, hyperrectangle localization
   `x⋆ ∈ optBox A` and box-constrained equivalence `isScaledNNLSOpt_iff_mem_optBox`, two-sided
   optimal-value bounds, strict negativity of `f(x⋆)`, and initial potential bound
   `phiZero A 0 x⋆ ≤ |f(x⋆)|`.
4. **Lagrangian formulation and relaxed primal-dual gap**: `lagrangian`, dual attainment on
   `nonnegOrthantSet m` and `Set.univ`, `relaxedGap`, primal optimality-gap upper bound
   `scaledObj_sub_le_relaxedGap`, and optimal-dual gap nonnegativity
   `relaxedGap_nonneg_of_isScaledNNLSOpt`.

## Main declarations

- Matrix predicates and `Λ`-norms: `IsNNLSPlusMatrix`, `IsNondegenerateNNMatrix`, `onesVec`,
  `colVec`, `colNormSq`, `lambdaDiag`, `lambdaNormSq`, `lambdaNorm`,
  `norm_toEuclideanLin_sq_le_mul_lambdaNormSq`, `norm_toEuclideanLin_le_sqrt_mul_lambdaNorm`,
  `lambdaNormSq_le_norm_toEuclideanLin_sq`.
- Objectives, WLOG reductions, and first-order optimality: `nonnegOrthantSet`, `origNNLSObj`,
  `quadNNLSObj`, `quadNNLSGrad`, `hasGradientAt_quadNNLSObj`, `origNNLSObj_eq_quadNNLSObj_add`,
  `clampCoordZero`, `quadNNLSObj_clampCoordZero_le`, `not_bddBelow_quadNNLSObj_of_col_eq_zero`,
  `rescaleCols`, `rescaleVec`, `unscaleVec`, `scaledObj`, `scaledObj_rescaleCols_rescaleVec`,
  `scaledGrad`, `inner_quadNNLSGrad_unscaleVec_sub`, `scaledObj_sub_scaledObj`,
  `hasGradientAt_scaledObj`, `convexOn_scaledObj`, `scaledObj_min_iff_inner_scaledGrad_nonneg`,
  `IsScaledNNLSOpt`, `exists_isScaledNNLSOpt`.
- Structural properties of `IsScaledNNLSOpt` and `optBox`: `IsScaledNNLSOpt.scaledGrad_nonneg`,
  `IsScaledNNLSOpt.inner_scaledGrad_eq_zero`, `IsScaledNNLSOpt.scaledObj_eq_neg_half_norm_sq`,
  `IsScaledNNLSOpt.scaledObj_eq_neg_half_inner_ones`,
  `scaledObj_sub_add_half_norm_sq_eq_inner_scaledGrad`, `optBox`, `IsScaledNNLSOpt.mem_optBox`,
  `isScaledNNLSOpt_iff_mem_optBox`, `IsScaledNNLSOpt.neg_half_sum_inv_colNormSq_le`,
  `IsScaledNNLSOpt.scaledObj_le_neg_inv_two_mul_inf`, `IsScaledNNLSOpt.scaledObj_neg`,
  `IsScaledNNLSOpt.abs_scaledObj_pos`, `phiZero`, `phiZero_zero_le_abs_scaledObj`.
- Lagrangian and relaxed primal-dual gap: `lagrangian`, `lagrangian_self_eq_scaledObj`,
  `lagrangian_le_scaledObj`, `isGreatest_lagrangian_nonnegOrthant`, `relaxedGap`,
  `scaledObj_sub_le_relaxedGap`, `relaxedGap_nonneg_of_isScaledNNLSOpt`.

## Source correspondence

- `introduction.tex`: ,
  , .
- `analysis.tex`: ,
  , , ,
  , , , , ,
  , , ,
  .
- `appendices.tex`: ,
  , .

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Standing matrix predicates, column vectors, and `Λ`-weighted norms -/

section MatrixAndLambdaNorm

/-- Standing NNLS+ matrix hypothesis: `A` has entrywise nonnegative entries and every column of `A`
has at least one nonzero entry. -/
def IsNNLSPlusMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∃ i, A i j ≠ 0

lemma isNNLSPlusMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsNNLSPlusMatrix A = ((∀ i j, 0 ≤ A i j) ∧ ∀ j, ∃ i, A i j ≠ 0) := rfl

@[simp, grind =]
lemma isNNLSPlusMatrix_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsNNLSPlusMatrix A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∃ i, A i j ≠ 0 := Iff.rfl

/-- An NNLS+ matrix has nonnegative entries everywhere. -/
theorem IsNNLSPlusMatrix.nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (i : Fin m) (j : Fin n) : 0 ≤ A i j :=
  hA.1 i j

/-- Every column of an NNLS+ matrix contains at least one nonzero entry. -/
theorem IsNNLSPlusMatrix.exists_col_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (j : Fin n) : ∃ i, A i j ≠ 0 :=
  hA.2 j

/-- Full non-degenerate nonnegative matrix hypothesis: `A` is entrywise nonnegative and has no
all-zero row and no all-zero column. -/
def IsNondegenerateNNMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∃ j, A i j ≠ 0) ∧ ∀ j, ∃ i, A i j ≠ 0

lemma isNondegenerateNNMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsNondegenerateNNMatrix A =
      ((∀ i j, 0 ≤ A i j) ∧ (∀ i, ∃ j, A i j ≠ 0) ∧ ∀ j, ∃ i, A i j ≠ 0) := rfl

@[simp, grind =]
lemma isNondegenerateNNMatrix_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsNondegenerateNNMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∃ j, A i j ≠ 0) ∧ ∀ j, ∃ i, A i j ≠ 0 := Iff.rfl

/-- Every non-degenerate nonnegative matrix satisfies `IsNNLSPlusMatrix`. -/
theorem IsNondegenerateNNMatrix.isNNLSPlusMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNondegenerateNNMatrix A) : IsNNLSPlusMatrix A :=
  ⟨hA.1, hA.2.2⟩

/-- All-ones vector `1 ∈ ℝ^n` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ 1)

lemma onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ ↦ 1) := rfl

@[simp, grind =]
lemma onesVec_apply (n : ℕ) (j : Fin n) : onesVec n j = 1 := rfl

/-- Left inner product with `onesVec n` equals the sum of coordinates. -/
theorem inner_onesVec_left {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVec n, x⟫_ℝ = ∑ j, x j := by
  simp [PiLp.inner_apply]

/-- Right inner product with `onesVec n` equals the sum of coordinates. -/
theorem inner_onesVec_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, onesVec n⟫_ℝ = ∑ j, x j := by
  rw [real_inner_comm, inner_onesVec_left]

/-- The `j`-th column vector `A_{:j}` of `A : Matrix (Fin m) (Fin n) ℝ` in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ A i j)

lemma colVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colVec A j = WithLp.toLp 2 (fun i ↦ A i j) := rfl

@[simp, grind =]
lemma colVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    colVec A j i = A i j := rfl

/-- Column-expansion formula `A x = ∑ j, x_j • A_{:j}` in `EuclideanSpace ℝ (Fin m)`. -/
theorem toEuclideanLin_eq_sum_smul_colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin x = ∑ j, x j • colVec A j := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, colVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma single_apply {n : ℕ} (j k : Fin n) (c : ℝ) :
    (EuclideanSpace.single j c).ofLp k = if k = j then c else 0 := by
  simp [EuclideanSpace.single]

/-- Action of `A.toEuclideanLin` on a scaled basis vector `EuclideanSpace.single j c`. -/
theorem toEuclideanLin_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (c : ℝ) :
    A.toEuclideanLin (EuclideanSpace.single j c) = c • colVec A j := by
  rw [toEuclideanLin_eq_sum_smul_colVec, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma inner_toEuclideanLin_eq_inner_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma transpose_toEuclideanLin_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (Aᵀ.toEuclideanLin y) j = ⟪colVec A j, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, colVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Squared Euclidean norm `‖A_{:j}‖_2^2` of the `j`-th column of `A`. -/
noncomputable def colNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ‖colVec A j‖ ^ 2

lemma colNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNormSq A j = ‖colVec A j‖ ^ 2 := rfl

/-- Coordinate-sum formula `colNormSq A j = ∑ i, (A i j) ^ 2`. -/
theorem colNormSq_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNormSq A j = ∑ i, (A i j) ^ 2 := by
  rw [colNormSq_def, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, colVec_apply]

/-- Squared column norms are nonnegative. -/
theorem colNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ colNormSq A j := by
  rw [colNormSq_def]
  positivity

/-- Under `IsNNLSPlusMatrix A`, every column of `A` has strictly positive squared Euclidean norm. -/
theorem IsNNLSPlusMatrix.colNormSq_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (j : Fin n) : 0 < colNormSq A j := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_col_ne_zero j
  rw [colNormSq_eq_sum]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (A i j)) (Finset.mem_univ i₀))

/-- Diagonal matrix `Λ = diag(‖A_{:1}‖_2^2, ..., ‖A_{:n}‖_2^2)` of squared column norms of `A`. -/
noncomputable def lambdaDiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (colNormSq A)

lemma lambdaDiag_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lambdaDiag A = Matrix.diagonal (colNormSq A) := rfl

/-- Under `IsNNLSPlusMatrix A`, the diagonal matrix `lambdaDiag A` is positive definite. -/
theorem IsNNLSPlusMatrix.posDef_lambdaDiag {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) : (lambdaDiag A).PosDef := by
  rw [lambdaDiag_def, Matrix.posDef_diagonal_iff]
  exact fun j ↦ hA.colNormSq_pos j

/-- Squared `Λ`-weighted Euclidean norm `‖x‖_Λ^2 = ∑ j, ‖A_{:j}‖_2^2 * x_j^2`. -/
noncomputable def lambdaNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j, colNormSq A j * (x j) ^ 2

lemma lambdaNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lambdaNormSq A x = ∑ j, colNormSq A j * (x j) ^ 2 := rfl

@[simp]
lemma lambdaNormSq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lambdaNormSq A 0 = 0 := by
  simp [lambdaNormSq_def]

/-- Nonnegativity of the squared `Λ`-norm `lambdaNormSq A x`. -/
theorem lambdaNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lambdaNormSq A x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (colNormSq_nonneg A j) (sq_nonneg (x j))

/-- Negation invariance of `lambdaNormSq A`. -/
@[simp]
theorem lambdaNormSq_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lambdaNormSq A (-x) = lambdaNormSq A x := by
  simp [lambdaNormSq_def]

/-- Quadratic homogeneity of `lambdaNormSq A` under scalar multiplication. -/
theorem lambdaNormSq_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lambdaNormSq A (c • x) = c ^ 2 * lambdaNormSq A x := by
  rw [lambdaNormSq_def, lambdaNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Evaluation of `lambdaNormSq A` on a single-coordinate vector `EuclideanSpace.single j c`. -/
theorem lambdaNormSq_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (c : ℝ) :
    lambdaNormSq A (EuclideanSpace.single j c) = colNormSq A j * c ^ 2 := by
  rw [lambdaNormSq_def, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Bridge identifying `lambdaNormSq A x` with `Optimization.weightedNormSq (lambdaDiag A) x`. -/
theorem lambdaNormSq_eq_weightedNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lambdaNormSq A x = Optimization.weightedNormSq (lambdaDiag A) x := by
  rw [lambdaNormSq_def, lambdaDiag_def, Optimization.weightedNormSq_diagonal]

/-- `Λ`-weighted Euclidean seminorm `‖x‖_Λ = √(∑ j, ‖A_{:j}‖_2^2 * x_j^2)`. -/
noncomputable def lambdaNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (lambdaNormSq A x)

lemma lambdaNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lambdaNorm A x = Real.sqrt (lambdaNormSq A x) := rfl

@[simp]
lemma lambdaNorm_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lambdaNorm A 0 = 0 := by
  simp [lambdaNorm_def]

/-- Nonnegativity of `lambdaNorm A x`. -/
theorem lambdaNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lambdaNorm A x :=
  Real.sqrt_nonneg _

/-- Negation invariance of `lambdaNorm A`. -/
@[simp]
theorem lambdaNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lambdaNorm A (-x) = lambdaNorm A x := by
  simp [lambdaNorm_def]

/-- Positive homogeneity of `lambdaNorm A` under scalar multiplication. -/
theorem lambdaNorm_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : lambdaNorm A (c • x) = |c| * lambdaNorm A x := by
  rw [lambdaNorm_def, lambdaNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← lambdaNorm_def]

/-- Squaring `lambdaNorm A x` recovers `lambdaNormSq A x`. -/
theorem sq_lambdaNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (lambdaNorm A x) ^ 2 = lambdaNormSq A x :=
  Real.sq_sqrt (lambdaNormSq_nonneg A x)

/-- Cauchy–Schwarz upper bound `‖A x‖_2^2 ≤ n * ‖x‖_Λ^2` relating the Euclidean operator action of
`A` to the column-weighted squared norm `lambdaNormSq A x`. -/
theorem norm_toEuclideanLin_sq_le_mul_lambdaNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤ (n : ℝ) * lambdaNormSq A x := by
  have htri : ‖A.toEuclideanLin x‖ ≤ ∑ j : Fin n, 1 * (|x j| * ‖colVec A j‖) := by
    rw [toEuclideanLin_eq_sum_smul_colVec]
    refine (norm_sum_le Finset.univ fun j ↦ x j • colVec A j).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [one_mul, norm_smul, Real.norm_eq_abs]
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (∑ j : Fin n, 1 * (|x j| * ‖colVec A j‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |x j| * ‖colVec A j‖)
  have hones : (∑ _ : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
  have hrhs : (∑ j : Fin n, (|x j| * ‖colVec A j‖) ^ 2) = lambdaNormSq A x := by
    rw [lambdaNormSq_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, sq_abs, ← colNormSq_def, mul_comm]
  rw [hones, hrhs] at hcs
  exact hsq.trans hcs

/-- Square-root form `‖A x‖_2 ≤ √n * ‖x‖_Λ` of `norm_toEuclideanLin_sq_le_mul_lambdaNormSq`. -/
theorem norm_toEuclideanLin_le_sqrt_mul_lambdaNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ Real.sqrt n * lambdaNorm A x := by
  have h := Real.sqrt_le_sqrt (norm_toEuclideanLin_sq_le_mul_lambdaNormSq A x)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n), ← lambdaNorm_def] at h

/-- When `A` and `x` are entrywise nonnegative, `‖x‖_Λ^2 ≤ ‖A x‖_2^2` because all cross-column
inner products are nonnegative. -/
theorem lambdaNormSq_le_norm_toEuclideanLin_sq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ j, 0 ≤ x j) :
    lambdaNormSq A x ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
  have hnorm : ‖A.toEuclideanLin x‖ ^ 2 = ∑ i : Fin m, (∑ j : Fin n, A i j * x j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  have hlam : lambdaNormSq A x = ∑ i : Fin m, ∑ j : Fin n, (A i j * x j) ^ 2 := by
    simp only [lambdaNormSq_def, colNormSq_eq_sum, Finset.sum_mul, mul_pow]
    rw [Finset.sum_comm]
  rw [hlam, hnorm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA i k) (hx k)) (Finset.mem_univ j))
    (mul_nonneg (hA i j) (hx j))

end MatrixAndLambdaNorm

/-! ### NNLS objectives, WLOG problem reductions, and first-order optimality -/

section ObjectivesAndReductions

/-- The nonnegative orthant `ℝ_+^n = {x ∈ ℝ^n | ∀ j, 0 ≤ x_j}` in `EuclideanSpace ℝ (Fin n)`. -/
def nonnegOrthantSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, 0 ≤ x j}

lemma nonnegOrthantSet_def (n : ℕ) :
    nonnegOrthantSet n = {x | ∀ j, 0 ≤ x j} := rfl

@[simp, grind =]
lemma mem_nonnegOrthantSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthantSet n ↔ ∀ j, 0 ≤ x j := Iff.rfl

private lemma nonnegOrthantSet_eq_properCone (n : ℕ) :
    nonnegOrthantSet n = (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Convexity of the nonnegative orthant `nonnegOrthantSet n`. -/
theorem convex_nonnegOrthantSet (n : ℕ) : Convex ℝ (nonnegOrthantSet n) := by
  rw [nonnegOrthantSet_eq_properCone]
  exact (ProperCone.nonnegOrthant (Fin n)).convex

/-- Closedness of the nonnegative orthant `nonnegOrthantSet n`. -/
theorem isClosed_nonnegOrthantSet (n : ℕ) : IsClosed (nonnegOrthantSet n) := by
  rw [nonnegOrthantSet_eq_properCone]
  exact (ProperCone.nonnegOrthant (Fin n)).isClosed

/-- The origin `0` belongs to `nonnegOrthantSet n`. -/
theorem zero_mem_nonnegOrthantSet (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegOrthantSet n :=
  fun _ ↦ le_rfl

/-- Original NNLS least-squares objective `x ↦ (1 / 2) * ‖A x - b‖_2^2`. -/
noncomputable def origNNLSObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2

lemma origNNLSObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    origNNLSObj A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := rfl

/-- Bridge identifying `origNNLSObj A b x` with `NNLS.primalObj A b x`. -/
theorem origNNLSObj_eq_primalObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    origNNLSObj A b x = NNLS.primalObj A b x := by
  rw [origNNLSObj_def, NNLS.primalObj_eq_toEuclideanLin]

/-- Equivalent quadratic NNLS objective `f̄(x) = (1 / 2) * ‖A x‖_2^2 - ⟪c, x⟫_ℝ`. -/
noncomputable def quadNNLSObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x‖ ^ 2 - ⟪c, x⟫_ℝ

lemma quadNNLSObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    quadNNLSObj A c x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x‖ ^ 2 - ⟪c, x⟫_ℝ := rfl

@[simp]
lemma quadNNLSObj_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    quadNNLSObj A c 0 = 0 := by
  simp [quadNNLSObj_def]

/-- Constant-shift identity `origNNLSObj A b x = quadNNLSObj A (Aᵀ b) x + (1 / 2) * ‖b‖_2^2`. -/
theorem origNNLSObj_eq_quadNNLSObj_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    origNNLSObj A b x = quadNNLSObj A (Aᵀ.toEuclideanLin b) x + (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  rw [origNNLSObj_def, quadNNLSObj_def, norm_sub_sq_real, inner_toEuclideanLin_eq_inner_transpose,
    real_inner_comm]
  ring

/-- Minimizing `origNNLSObj A b` over `nonnegOrthantSet n` is equivalent to minimizing
`quadNNLSObj A (Aᵀ.toEuclideanLin b)` over `nonnegOrthantSet n`, and coincides with
`NNLS.IsPrimalOptimal A b`. -/
theorem isPrimalOptimal_iff_quadNNLSObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {xStar : EuclideanSpace ℝ (Fin n)} :
    NNLS.IsPrimalOptimal A b xStar ↔
      xStar ∈ nonnegOrthantSet n ∧
        ∀ x ∈ nonnegOrthantSet n,
          quadNNLSObj A (Aᵀ.toEuclideanLin b) xStar ≤
            quadNNLSObj A (Aᵀ.toEuclideanLin b) x := by
  rw [NNLS.isPrimalOptimal_iff]
  refine and_congr Iff.rfl (forall_congr' fun x ↦ imp_congr Iff.rfl ?_)
  rw [← origNNLSObj_eq_primalObj, ← origNNLSObj_eq_primalObj, origNNLSObj_eq_quadNNLSObj_add,
    origNNLSObj_eq_quadNNLSObj_add]
  exact add_le_add_iff_right _

/-- Coordinate-clamped vector obtained from `x` by setting coordinate `j₀` to `0`. -/
def clampCoordZero {n : ℕ} (j₀ : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update x.ofLp j₀ 0)

lemma clampCoordZero_def {n : ℕ} (j₀ : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clampCoordZero j₀ x = WithLp.toLp 2 (Function.update x.ofLp j₀ 0) := rfl

@[simp, grind =]
lemma clampCoordZero_apply_self {n : ℕ} (j₀ : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    clampCoordZero j₀ x j₀ = 0 := by
  simp [clampCoordZero_def]

lemma clampCoordZero_apply_of_ne {n : ℕ} {j₀ j : Fin n} (x : EuclideanSpace ℝ (Fin n))
    (hj : j ≠ j₀) : clampCoordZero j₀ x j = x j := by
  simp [clampCoordZero_def, hj]

/-- Clamping coordinate `j₀` to `0` preserves membership in `nonnegOrthantSet n`. -/
theorem clampCoordZero_mem_nonnegOrthantSet {n : ℕ} (j₀ : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthantSet n) : clampCoordZero j₀ x ∈ nonnegOrthantSet n := fun j ↦ by
  by_cases hj : j = j₀
  · subst hj; simp
  · rw [clampCoordZero_apply_of_ne x hj]; exact hx j

/-- **WLOG reduction (i)** (nonpositive linear coefficient): when `A` is entrywise nonnegative and
`c j₀ ≤ 0`, clamping coordinate `j₀` of any `x ∈ nonnegOrthantSet n` to `0` does not increase
`quadNNLSObj A c`. -/
theorem quadNNLSObj_clampCoordZero_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {c x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthantSet n)
    {j₀ : Fin n} (hc : c j₀ ≤ 0) :
    quadNNLSObj A c (clampCoordZero j₀ x) ≤ quadNNLSObj A c x := by
  have hnorm : ‖A.toEuclideanLin (clampCoordZero j₀ x)‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hnn₁ : 0 ≤ ∑ j : Fin n, A i j * clampCoordZero j₀ x j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (clampCoordZero_mem_nonnegOrthantSet j₀ hx j)
    have hle : ∑ j : Fin n, A i j * clampCoordZero j₀ x j ≤ ∑ j : Fin n, A i j * x j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj
        rw [clampCoordZero_apply_self, mul_zero]
        exact mul_nonneg (hA i j) (hx j)
      · rw [clampCoordZero_apply_of_ne x hj]
    exact pow_le_pow_left₀ hnn₁ hle 2
  have hinner : ⟪c, x⟫_ℝ - ⟪c, clampCoordZero j₀ x⟫_ℝ = c j₀ * x j₀ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j₀]
    · simp [mul_comm]
    · intro j _ hj
      rw [clampCoordZero_apply_of_ne x hj, sub_self]
    · intro hj₀
      exact False.elim (hj₀ (Finset.mem_univ j₀))
  have hcj : c j₀ * x j₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hx j₀)
  rw [quadNNLSObj_def, quadNNLSObj_def]
  linarith

/-- If `A` is entrywise nonnegative and `c j₀ < 0`, every minimizer of `quadNNLSObj A c` over
`nonnegOrthantSet n` satisfies `xStar j₀ = 0`. -/
theorem apply_eq_zero_of_quadNNLSObj_min_of_neg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {c xStar : EuclideanSpace ℝ (Fin n)} {j₀ : Fin n} (hc : c j₀ < 0)
    (hxStar : xStar ∈ nonnegOrthantSet n)
    (hmin : ∀ x ∈ nonnegOrthantSet n, quadNNLSObj A c xStar ≤ quadNNLSObj A c x) :
    xStar j₀ = 0 := by
  by_contra hne
  have hpos : 0 < xStar j₀ := lt_of_le_of_ne (hxStar j₀) (Ne.symm hne)
  let xClamp := clampCoordZero j₀ xStar
  have hmin_clamp : quadNNLSObj A c xStar ≤ quadNNLSObj A c xClamp :=
    hmin xClamp (clampCoordZero_mem_nonnegOrthantSet j₀ hxStar)
  have hnorm : ‖A.toEuclideanLin xClamp‖ ^ 2 ≤ ‖A.toEuclideanLin xStar‖ ^ 2 := by
    have h0 := quadNNLSObj_clampCoordZero_le hA hxStar (c := 0) (j₀ := j₀) le_rfl
    simpa [quadNNLSObj_def] using h0
  have hinner : ⟪c, xStar⟫_ℝ - ⟪c, xClamp⟫_ℝ = c j₀ * xStar j₀ := by
    simp only [xClamp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j₀]
    · simp [mul_comm]
    · intro j _ hj
      rw [clampCoordZero_apply_of_ne xStar hj, sub_self]
    · intro hj₀
      exact False.elim (hj₀ (Finset.mem_univ j₀))
  have hneg : c j₀ * xStar j₀ < 0 := mul_neg_of_neg_of_pos hc hpos
  rw [quadNNLSObj_def, quadNNLSObj_def] at hmin_clamp
  linarith

/-- If `A` is entrywise nonnegative, `c j₀ ≤ 0`, and `quadNNLSObj A c` attains a minimum on
`nonnegOrthantSet n`, then it attains its minimum at a point `xStar` with `xStar j₀ = 0`. -/
theorem exists_quadNNLSObj_min_apply_eq_zero_of_nonpos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {c : EuclideanSpace ℝ (Fin n)} {j₀ : Fin n} (hc : c j₀ ≤ 0)
    (hex : ∃ xStar ∈ nonnegOrthantSet n,
      ∀ x ∈ nonnegOrthantSet n, quadNNLSObj A c xStar ≤ quadNNLSObj A c x) :
    ∃ xStar ∈ nonnegOrthantSet n, xStar j₀ = 0 ∧
      ∀ x ∈ nonnegOrthantSet n, quadNNLSObj A c xStar ≤ quadNNLSObj A c x := by
  obtain ⟨x₀, hx₀, hmin⟩ := hex
  refine ⟨clampCoordZero j₀ x₀, clampCoordZero_mem_nonnegOrthantSet j₀ hx₀,
    clampCoordZero_apply_self j₀ x₀, fun x hx ↦ ?_⟩
  exact (quadNNLSObj_clampCoordZero_le hA hx₀ hc).trans (hmin x hx)

/-- **WLOG reduction (ii)** (zero column): if column `j₀` of `A` vanishes identically and
`0 < c j₀`, then `quadNNLSObj A c` is unbounded below on `nonnegOrthantSet n`. -/
theorem not_bddBelow_quadNNLSObj_of_col_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {j₀ : Fin n} (hcol : ∀ i, A i j₀ = 0) (hc : 0 < c j₀) :
    ¬ BddBelow (quadNNLSObj A c '' nonnegOrthantSet n) := by
  rintro ⟨B, hB⟩
  let t : ℝ := max 0 ((-B + 1) / c j₀)
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ t
  have hx : x ∈ nonnegOrthantSet n := fun j ↦ by
    simp only [x, single_apply]
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  have hcol0 : colVec A j₀ = 0 := by ext i; simp [hcol i]
  have hAx : A.toEuclideanLin x = 0 := by
    rw [toEuclideanLin_single, hcol0, smul_zero]
  have hcx : ⟪c, x⟫_ℝ = c j₀ * t := by
    simp [x, EuclideanSpace.inner_single_right, mul_comm]
  have hval : quadNNLSObj A c x = -(c j₀ * t) := by
    rw [quadNNLSObj_def, hAx, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, hcx]
  have hle : B ≤ -(c j₀ * t) := hval ▸ hB ⟨x, hx, rfl⟩
  have ht : (-B + 1) / c j₀ ≤ t := le_max_right 0 _
  have hmul : -B + 1 ≤ t * c j₀ := (div_le_iff₀ hc).mp ht
  linarith

/-- Removing rows outside a row subset `R : Finset (Fin m)` that contains all nonzero rows leaves
`quadNNLSObj` unchanged everywhere. -/
theorem quadNNLSObj_submatrix_rows_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) (hR : ∀ i ∉ R, ∀ j, A i j = 0) (c x : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖(A.submatrix (Subtype.val : R → Fin m) id).toEuclideanLin x‖ ^ 2 - ⟪c, x⟫_ℝ =
      quadNNLSObj A c x := by
  rw [quadNNLSObj_def]
  congr 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subset (Finset.subset_univ R),
    ← Finset.sum_coe_sort R fun i ↦ (∑ j : Fin n, A i j * x j) ^ 2]
  intro i _ hiR
  have h0 : ∑ j : Fin n, A i j * x j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hR i hiR j, zero_mul]
  rw [h0, zero_pow two_ne_zero]

/-- Scaled NNLS+ objective `f(x) = (1 / 2) * ‖A x‖_2^2 - ⟪1, x⟫_ℝ`. -/
noncomputable def scaledObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x‖ ^ 2 - ⟪onesVec n, x⟫_ℝ

lemma scaledObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledObj A x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x‖ ^ 2 - ⟪onesVec n, x⟫_ℝ := rfl

@[simp]
lemma scaledObj_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : scaledObj A 0 = 0 := by
  simp [scaledObj_def]

/-- Column-rescaled matrix `Â` with entries `Â_{i,j} = A_{i,j} / c_j`. -/
noncomputable def rescaleCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i j / c j

lemma rescaleCols_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    rescaleCols A c = Matrix.of fun i j ↦ A i j / c j := rfl

@[simp, grind =]
lemma rescaleCols_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) : rescaleCols A c i j = A i j / c j := rfl

/-- Forward coordinate rescaling `x̂_j = c_j * x_j`. -/
noncomputable def rescaleVec {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ c j * x j)

lemma rescaleVec_def {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    rescaleVec c x = WithLp.toLp 2 (fun j ↦ c j * x j) := rfl

@[simp, grind =]
lemma rescaleVec_apply {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    rescaleVec c x j = c j * x j := rfl

/-- Inverse coordinate rescaling `x_j = x̂_j / c_j`. -/
noncomputable def unscaleVec {n : ℕ} (c xHat : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ xHat j / c j)

lemma unscaleVec_def {n : ℕ} (c xHat : EuclideanSpace ℝ (Fin n)) :
    unscaleVec c xHat = WithLp.toLp 2 (fun j ↦ xHat j / c j) := rfl

@[simp, grind =]
lemma unscaleVec_apply {n : ℕ} (c xHat : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    unscaleVec c xHat j = xHat j / c j := rfl

/-- `unscaleVec c` is a left inverse to `rescaleVec c` when `c` has positive coordinates. -/
theorem unscaleVec_rescaleVec {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ j, 0 < c j)
    (x : EuclideanSpace ℝ (Fin n)) : unscaleVec c (rescaleVec c x) = x := by
  ext j
  simp [mul_div_cancel_left₀ _ (hc j).ne']

/-- `rescaleVec c` is a right inverse to `unscaleVec c` when `c` has positive coordinates. -/
theorem rescaleVec_unscaleVec {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ j, 0 < c j)
    (xHat : EuclideanSpace ℝ (Fin n)) : rescaleVec c (unscaleVec c xHat) = xHat := by
  ext j
  simp [mul_div_cancel₀ _ (hc j).ne']

/-- Positive coordinate rescaling preserves `IsNNLSPlusMatrix`. -/
theorem IsNNLSPlusMatrix.rescaleCols {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ j, 0 < c j) :
    IsNNLSPlusMatrix (Papers.arxiv_2203_03808.rescaleCols A c) := by
  refine ⟨fun i j ↦ div_nonneg (hA.nonneg i j) (hc j).le, fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := hA.exists_col_ne_zero j
  exact ⟨i, div_ne_zero hi (hc j).ne'⟩

/-- Positive coordinate rescaling preserves membership in `nonnegOrthantSet n`. -/
theorem rescaleVec_mem_nonnegOrthantSet_iff {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    (hc : ∀ j, 0 < c j) {x : EuclideanSpace ℝ (Fin n)} :
    rescaleVec c x ∈ nonnegOrthantSet n ↔ x ∈ nonnegOrthantSet n :=
  forall_congr' fun j ↦ mul_nonneg_iff_of_pos_left (hc j)

/-- **WLOG reduction (iii)** (positive coordinate rescaling): for `c > 0`, dividing column `j` of
`A` by `c_j` and setting `x̂_j = c_j * x_j` satisfies
`scaledObj (rescaleCols A c) (rescaleVec c x) = quadNNLSObj A c x`. -/
theorem scaledObj_rescaleCols_rescaleVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ j, 0 < c j) (x : EuclideanSpace ℝ (Fin n)) :
    scaledObj (rescaleCols A c) (rescaleVec c x) = quadNNLSObj A c x := by
  have hAx : (rescaleCols A c).toEuclideanLin (rescaleVec c x) = A.toEuclideanLin x := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rescaleCols_apply, rescaleVec_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [(hc j).ne']
  have hinner : ⟪onesVec n, rescaleVec c x⟫_ℝ = ⟪c, x⟫_ℝ := by
    simp [PiLp.inner_apply, mul_comm]
  rw [scaledObj_def, quadNNLSObj_def, hAx, hinner]

/-- Euclidean gradient `∇f(x) = Aᵀ A x - 1` of `scaledObj A`. -/
noncomputable def scaledGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Aᵀ.toEuclideanLin (A.toEuclideanLin x) - onesVec n

lemma scaledGrad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledGrad A x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) - onesVec n := rfl

/-- Coordinate formula `(scaledGrad A x) j = ⟪colVec A j, A.toEuclideanLin x⟫_ℝ - 1`. -/
@[simp, grind =]
theorem scaledGrad_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (scaledGrad A x) j = ⟪colVec A j, A.toEuclideanLin x⟫_ℝ - 1 := by
  rw [scaledGrad_def, WithLp.ofLp_sub, Pi.sub_apply, transpose_toEuclideanLin_apply, onesVec_apply]

/-- Exact quadratic Taylor expansion of `scaledObj A` around `x`:
`scaledObj A y - scaledObj A x = ⟪scaledGrad A x, y - x⟫_ℝ + (1 / 2) * ‖A (y - x)‖_2^2`. -/
theorem scaledObj_sub_scaledObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    scaledObj A y - scaledObj A x =
      ⟪scaledGrad A x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖A.toEuclideanLin (y - x)‖ ^ 2 := by
  have hy : A.toEuclideanLin y = A.toEuclideanLin x + A.toEuclideanLin (y - x) := by
    rw [← map_add, add_sub_cancel]
  have hinner : ⟪A.toEuclideanLin x, A.toEuclideanLin (y - x)⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x), y - x⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
  rw [scaledObj_def, scaledObj_def, hy, norm_add_sq_real, hinner, scaledGrad_def, inner_sub_left,
    inner_sub_right (onesVec n)]
  ring

/-- `scaledObj A` has Euclidean gradient `scaledGrad A x` at every `x`. -/
theorem hasGradientAt_scaledObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : HasGradientAt (scaledObj A) (scaledGrad A x) x := by
  have hquad : HasFDerivAt (NNLS.primalObj A 0) (innerSL ℝ (NNLS.primalGrad A 0 x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (NNLS.hasGradientAt_primalObj A 0 x)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪onesVec n, y⟫_ℝ)
      (innerSL ℝ (onesVec n)) x :=
    (innerSL ℝ (onesVec n)).hasFDerivAt
  have hsub := hquad.sub hlin
  have hfun : (NNLS.primalObj A 0 - fun y ↦ ⟪onesVec n, y⟫_ℝ) = scaledObj A := by
    ext y
    rw [Pi.sub_apply, NNLS.primalObj_eq_toEuclideanLin, sub_zero, ← scaledObj_def]
  have hgrad : innerSL ℝ (NNLS.primalGrad A 0 x) - innerSL ℝ (onesVec n) =
      innerSL ℝ (scaledGrad A x) := by
    ext v
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left,
      NNLS.primalGrad_eq_toEuclideanLin, sub_zero, ← scaledGrad_def]
  rw [hfun, hgrad] at hsub
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsub

/-- Euclidean gradient `∇f̄(x) = Aᵀ A x - c` of `quadNNLSObj A c`. -/
noncomputable def quadNNLSGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Aᵀ.toEuclideanLin (A.toEuclideanLin x) - c

lemma quadNNLSGrad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    quadNNLSGrad A c x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) - c := rfl

@[simp, grind =]
lemma quadNNLSGrad_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    quadNNLSGrad A c x j = ⟪colVec A j, A.toEuclideanLin x⟫_ℝ - c j := by
  rw [quadNNLSGrad_def, WithLp.ofLp_sub, Pi.sub_apply, transpose_toEuclideanLin_apply]

/-- `quadNNLSObj A c` has Euclidean gradient `quadNNLSGrad A c x` at every `x`. -/
theorem hasGradientAt_quadNNLSObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadNNLSObj A c) (quadNNLSGrad A c x) x := by
  have hquad : HasFDerivAt (NNLS.primalObj A 0) (innerSL ℝ (NNLS.primalGrad A 0 x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (NNLS.hasGradientAt_primalObj A 0 x)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫_ℝ)
      (innerSL ℝ c) x :=
    (innerSL ℝ c).hasFDerivAt
  have hsub := hquad.sub hlin
  have hfun : (NNLS.primalObj A 0 - fun y ↦ ⟪c, y⟫_ℝ) = quadNNLSObj A c := by
    ext y; rw [Pi.sub_apply, NNLS.primalObj_eq_toEuclideanLin, sub_zero, ← quadNNLSObj_def]
  have hgrad : innerSL ℝ (NNLS.primalGrad A 0 x) - innerSL ℝ c =
      innerSL ℝ (quadNNLSGrad A c x) := by
    ext v; rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
      ← inner_sub_left, NNLS.primalGrad_eq_toEuclideanLin, sub_zero, ← quadNNLSGrad_def]
  rw [hfun, hgrad] at hsub
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsub

/-- Inverse coordinate rescaling `unscaleVec c` preserves `nonnegOrthantSet n` when `c > 0`. -/
theorem unscaleVec_mem_nonnegOrthantSet {n : ℕ} {c xHat : EuclideanSpace ℝ (Fin n)}
    (hc : ∀ j, 0 < c j) (hxHat : xHat ∈ nonnegOrthantSet n) :
    unscaleVec c xHat ∈ nonnegOrthantSet n :=
  fun j ↦ div_nonneg (hxHat j) (hc j).le

/-- Exact invariance of the gradient inner-product gap under positive coordinate rescaling:
`⟪∇f̄(unscaleVec c x̂), unscaleVec c x̂ - x⋆⟫ = ⟪∇f(x̂), x̂ - rescaleVec c x⋆⟫`. -/
theorem inner_quadNNLSGrad_unscaleVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ j, 0 < c j)
    (xHat xStar : EuclideanSpace ℝ (Fin n)) :
    ⟪quadNNLSGrad A c (unscaleVec c xHat), unscaleVec c xHat - xStar⟫_ℝ =
      ⟪scaledGrad (rescaleCols A c) xHat, xHat - rescaleVec c xStar⟫_ℝ := by
  have hAx : (rescaleCols A c).toEuclideanLin xHat = A.toEuclideanLin (unscaleVec c xHat) := by
    ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rescaleCols_apply,
      unscaleVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcol : ∀ j, colVec (rescaleCols A c) j = (c j)⁻¹ • colVec A j := fun j ↦ by
    ext i; simp [colVec_apply, div_eq_inv_mul]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply, unscaleVec_apply,
    rescaleVec_apply, quadNNLSGrad_apply, scaledGrad_apply, hAx, hcol j, real_inner_smul_left]
  have hcj : c j ≠ 0 := (hc j).ne'
  field_simp [hcj]

/-- Global convexity of `scaledObj A` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_scaledObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (scaledObj A) := by
  rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun x _ ↦ hasGradientAt_scaledObj A x)]
  intro x _ y _
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (y - x)‖ ^ 2 := by positivity
  linarith [scaledObj_sub_scaledObj A x y]

/-- First-order optimality characterization for minimizing `scaledObj A` over any convex set
`C ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem scaledObj_min_iff_inner_scaledGrad_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ C) :
    (∀ x ∈ C, scaledObj A xStar ≤ scaledObj A x) ↔
      (∀ x ∈ C, 0 ≤ ⟪scaledGrad A xStar, x - xStar⟫_ℝ) := by
  refine ⟨fun hmin x hx ↦ ?_, fun hfo x hx ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    let g : ℝ := ⟪scaledGrad A xStar, x - xStar⟫_ℝ
    let L : ℝ := ‖A.toEuclideanLin (x - xStar)‖ ^ 2
    let t : ℝ := min (1 / 2) (-g / (L + 1))
    have hL_pos : 0 < L + 1 := by dsimp [L]; positivity
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hlt) hL_pos)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let z : EuclideanSpace ℝ (Fin n) := (1 - t) • xStar + t • x
    have hz_mem : z ∈ C := hC hxStar hx (by linarith) ht_pos.le (by ring)
    have hz_sub : z - xStar = t • (x - xStar) := by
      dsimp only [z]
      module
    have hexp := scaledObj_sub_scaledObj A xStar z
    rw [hz_sub, real_inner_smul_right, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow] at hexp
    have htL : t * (L + 1) ≤ -g := (le_div_iff₀ hL_pos).mp (min_le_right _ _)
    have hL_nn : 0 ≤ L := sq_nonneg _
    have hmin_z : scaledObj A xStar ≤ scaledObj A z := hmin z hz_mem
    nlinarith
  · have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (x - xStar)‖ ^ 2 := by positivity
    linarith [scaledObj_sub_scaledObj A xStar x, hfo x hx]

/-- Primal optimality for the scaled NNLS+ problem: `xStar ∈ ℝ_+^n` minimizes `scaledObj A` over
`nonnegOrthantSet n`. -/
def IsScaledNNLSOpt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ nonnegOrthantSet n ∧ ∀ x ∈ nonnegOrthantSet n, scaledObj A xStar ≤ scaledObj A x

lemma isScaledNNLSOpt_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsScaledNNLSOpt A xStar =
      (xStar ∈ nonnegOrthantSet n ∧
        ∀ x ∈ nonnegOrthantSet n, scaledObj A xStar ≤ scaledObj A x) := rfl

@[simp, grind =]
lemma isScaledNNLSOpt_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsScaledNNLSOpt A xStar ↔
      xStar ∈ nonnegOrthantSet n ∧
        ∀ x ∈ nonnegOrthantSet n, scaledObj A xStar ≤ scaledObj A x := Iff.rfl

/-- Bijection between minimizers of `quadNNLSObj A c` on `nonnegOrthantSet n` and solutions of
`IsScaledNNLSOpt (rescaleCols A c)` when `c` has positive coordinates. -/
theorem isScaledNNLSOpt_rescaleCols_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ j, 0 < c j) {xStar : EuclideanSpace ℝ (Fin n)} :
    IsScaledNNLSOpt (rescaleCols A c) (rescaleVec c xStar) ↔
      xStar ∈ nonnegOrthantSet n ∧
        ∀ x ∈ nonnegOrthantSet n, quadNNLSObj A c xStar ≤ quadNNLSObj A c x := by
  rw [isScaledNNLSOpt_iff, rescaleVec_mem_nonnegOrthantSet_iff hc]
  refine and_congr Iff.rfl ⟨fun h x hx ↦ ?_, fun h xHat hxHat ↦ ?_⟩
  · rw [← scaledObj_rescaleCols_rescaleVec A hc xStar, ← scaledObj_rescaleCols_rescaleVec A hc x]
    exact h (rescaleVec c x) ((rescaleVec_mem_nonnegOrthantSet_iff hc).mpr hx)
  · have hx : unscaleVec c xHat ∈ nonnegOrthantSet n :=
      (rescaleVec_mem_nonnegOrthantSet_iff hc).mp (by rwa [rescaleVec_unscaleVec hc])
    have hle := h (unscaleVec c xHat) hx
    rwa [← scaledObj_rescaleCols_rescaleVec A hc xStar,
      ← scaledObj_rescaleCols_rescaleVec A hc (unscaleVec c xHat), rescaleVec_unscaleVec hc] at hle

/-- First-order variational inequality for `IsScaledNNLSOpt A xStar`. -/
theorem IsScaledNNLSOpt.inner_scaledGrad_sub_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar)
    (hx : x ∈ nonnegOrthantSet n) :
    0 ≤ ⟪scaledGrad A xStar, x - xStar⟫_ℝ :=
  (scaledObj_min_iff_inner_scaledGrad_nonneg A (convex_nonnegOrthantSet n) hxStar.1).mp hxStar.2
    x hx

/-- Every NNLS+ matrix `A` admits a global minimizer `xStar` for `scaledObj A` over
`nonnegOrthantSet n`. -/
theorem exists_isScaledNNLSOpt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) : ∃ xStar, IsScaledNNLSOpt A xStar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, zero_mem_nonnegOrthantSet 0, fun x _ ↦ by rw [Subsingleton.elim x 0]⟩
  · have : NeZero n := ⟨hn.ne'⟩
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (colNormSq A)
    have hμ_pos : 0 < μ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hA.colNormSq_pos j
    have hcont : Continuous (scaledObj A) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasGradientAt_scaledObj A x).continuousAt
    let S : Set (EuclideanSpace ℝ (Fin n)) := nonnegOrthantSet n ∩ {x | scaledObj A x ≤ 0}
    have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S :=
      ⟨zero_mem_nonnegOrthantSet n, by simp⟩
    let R : ℝ := 2 * ‖onesVec n‖ / μ
    have hsub : S ⊆ Metric.closedBall 0 R := fun x ⟨hx_nn, hx_le⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hx0 : ‖x‖ = 0
      · rw [hx0]; positivity
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have hμ_le : μ * ‖x‖ ^ 2 ≤ lambdaNormSq A x := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, lambdaNormSq_def]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
        have hlam_le := hμ_le.trans (lambdaNormSq_le_norm_toEuclideanLin_sq hA.nonneg hx_nn)
        have hones_le : ⟪onesVec n, x⟫_ℝ ≤ ‖onesVec n‖ * ‖x‖ := real_inner_le_norm _ _
        rw [Set.mem_ofPred_eq, scaledObj_def] at hx_le
        have hmul : (μ / 2 * ‖x‖) * ‖x‖ ≤ ‖onesVec n‖ * ‖x‖ := by nlinarith
        have hlin : μ / 2 * ‖x‖ ≤ ‖onesVec n‖ := le_of_mul_le_mul_right hmul hx_pos
        dsimp only [R]
        rw [le_div_iff₀ hμ_pos]
        linarith
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
        ((isClosed_nonnegOrthantSet n).inter (isClosed_le hcont continuous_const)) hsub
    obtain ⟨xStar, hxStar_S, hxStar_min⟩ := hS_compact.exists_isMinOn ⟨0, h0S⟩ hcont.continuousOn
    refine ⟨xStar, hxStar_S.1, fun x hx ↦ ?_⟩
    by_cases hle : scaledObj A x ≤ 0
    · exact hxStar_min ⟨hx, hle⟩
    · exact hxStar_S.2.trans (lt_of_not_ge hle).le

end ObjectivesAndReductions

/-! ### Structural properties of the scaled NNLS+ optimum and hyperrectangle restriction -/

section ObjectiveProperties

/-- Dual feasibility at any scaled NNLS+ optimum: `∀ j, 0 ≤ scaledGrad A xStar j`. -/
theorem IsScaledNNLSOpt.scaledGrad_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar) (j : Fin n) :
    0 ≤ scaledGrad A xStar j := by
  let x : EuclideanSpace ℝ (Fin n) := xStar + EuclideanSpace.single j (1 : ℝ)
  have hx : x ∈ nonnegOrthantSet n := fun k ↦ by
    simp only [x, WithLp.ofLp_add, Pi.add_apply, single_apply]
    split_ifs <;> linarith [hxStar.1 k]
  have hfo := hxStar.inner_scaledGrad_sub_nonneg hx
  simpa [x, EuclideanSpace.inner_single_right] using hfo

/-- Complementary slackness in inner-product form: `⟪xStar, scaledGrad A xStar⟫_ℝ = 0`. -/
theorem IsScaledNNLSOpt.inner_scaledGrad_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar) :
    ⟪xStar, scaledGrad A xStar⟫_ℝ = 0 := by
  have h₀ := hxStar.inner_scaledGrad_sub_nonneg (zero_mem_nonnegOrthantSet n)
  rw [zero_sub, inner_neg_right, real_inner_comm] at h₀
  have h₂x : (2 : ℝ) • xStar ∈ nonnegOrthantSet n := fun j ↦ by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    linarith [hxStar.1 j]
  have h₂ := hxStar.inner_scaledGrad_sub_nonneg h₂x
  rw [show (2 : ℝ) • xStar - xStar = xStar by module, real_inner_comm] at h₂
  linarith

/-- Coordinatewise complementary slackness `xStar j * scaledGrad A xStar j = 0` at a scaled
NNLS+ optimum. -/
theorem IsScaledNNLSOpt.mul_scaledGrad_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar) (j : Fin n) :
    xStar j * scaledGrad A xStar j = 0 := by
  have hsum : ∑ k : Fin n, scaledGrad A xStar k * xStar k = 0 := by
    simpa [PiLp.inner_apply] using hxStar.inner_scaledGrad_eq_zero
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (hxStar.scaledGrad_nonneg k) (hxStar.1 k)).mp hsum j (Finset.mem_univ j)
  linarith

private lemma IsScaledNNLSOpt.norm_toEuclideanLin_sq_eq_inner_ones {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) :
    ‖A.toEuclideanLin xStar‖ ^ 2 = ⟪onesVec n, xStar⟫_ℝ := by
  have h0 := hxStar.inner_scaledGrad_eq_zero
  rw [scaledGrad_def, inner_sub_right, ← inner_toEuclideanLin_eq_inner_transpose,
    real_inner_self_eq_norm_sq, real_inner_comm (onesVec n) xStar] at h0
  linarith

/-- Optimal-value norm identity `scaledObj A xStar = -(1 / 2) * ‖A.toEuclideanLin xStar‖ ^ 2`. -/
theorem IsScaledNNLSOpt.scaledObj_eq_neg_half_norm_sq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar) :
    scaledObj A xStar = -(1 / 2 : ℝ) * ‖A.toEuclideanLin xStar‖ ^ 2 := by
  rw [scaledObj_def, ← hxStar.norm_toEuclideanLin_sq_eq_inner_ones]
  ring

/-- Optimal-value linear identity `scaledObj A xStar = -(1 / 2) * ⟪onesVec n, xStar⟫_ℝ`. -/
theorem IsScaledNNLSOpt.scaledObj_eq_neg_half_inner_ones {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar) :
    scaledObj A xStar = -(1 / 2 : ℝ) * ⟪onesVec n, xStar⟫_ℝ := by
  rw [scaledObj_def, hxStar.norm_toEuclideanLin_sq_eq_inner_ones]
  ring

/-- Exact identity combining the primal optimality gap and residual distance at a scaled NNLS+
optimum `xStar`:
`scaledObj A x - scaledObj A xStar + (1 / 2) * ‖A (x - xStar)‖_2^2 = ⟪scaledGrad A x, x - xStar⟫_ℝ`.
-/
theorem scaledObj_sub_add_half_norm_sq_eq_inner_scaledGrad {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) (x : EuclideanSpace ℝ (Fin n)) :
    scaledObj A x - scaledObj A xStar + (1 / 2 : ℝ) * ‖A.toEuclideanLin (x - xStar)‖ ^ 2 =
      ⟪scaledGrad A x, x - xStar⟫_ℝ := by
  have hinner : ⟪A.toEuclideanLin x, A.toEuclideanLin xStar⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x), xStar⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
  have hself : ‖A.toEuclideanLin x‖ ^ 2 = ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x), x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
  rw [scaledObj_def, hxStar.scaledObj_eq_neg_half_norm_sq, map_sub, norm_sub_sq_real,
    hxStar.norm_toEuclideanLin_sq_eq_inner_ones, scaledGrad_def, inner_sub_left, inner_sub_right,
    inner_sub_right, hinner, hself]
  ring

/-- Hyperrectangle `𝒳 = {x ∈ ℝ^n | ∀ j, 0 ≤ x_j ≤ 1 / ‖A_{:j}‖_2^2}` containing all optimal
solutions of the scaled NNLS+ problem. -/
def optBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j, 0 ≤ x j ∧ x j ≤ (colNormSq A j)⁻¹}

lemma optBox_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    optBox A = {x | ∀ j, 0 ≤ x j ∧ x j ≤ (colNormSq A j)⁻¹} := rfl

@[simp, grind =]
lemma mem_optBox_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ optBox A ↔ ∀ j, 0 ≤ x j ∧ x j ≤ (colNormSq A j)⁻¹ := Iff.rfl

/-- The origin `0` belongs to `optBox A`. -/
theorem zero_mem_optBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ optBox A := fun j ↦
  ⟨le_rfl, inv_nonneg.mpr (colNormSq_nonneg A j)⟩

/-- `optBox A` is contained in `nonnegOrthantSet n`. -/
theorem optBox_subset_nonnegOrthantSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    optBox A ⊆ nonnegOrthantSet n :=
  fun _ hx j ↦ (hx j).1

/-- Convexity of the hyperrectangle `optBox A`. -/
theorem convex_optBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Convex ℝ (optBox A) := by
  intro x hx y hy a b ha hb hab j
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1), ?_⟩
  calc a * x j + b * y j
      ≤ a * (colNormSq A j)⁻¹ + b * (colNormSq A j)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha) (mul_le_mul_of_nonneg_left (hy j).2 hb)
    _ = (a + b) * (colNormSq A j)⁻¹ := by ring
    _ = (colNormSq A j)⁻¹ := by rw [hab, one_mul]

/-- Closedness of the hyperrectangle `optBox A`. -/
theorem isClosed_optBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : IsClosed (optBox A) := by
  have heq : optBox A = ⋂ j : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j) ⁻¹' Set.Icc 0 (colNormSq A j)⁻¹ := by
    ext x; simp [optBox_def]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)

/-- Compactness of the hyperrectangle `optBox A`. -/
theorem isCompact_optBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : IsCompact (optBox A) := by
  let R : ℝ := Real.sqrt (∑ j : Fin n, ((colNormSq A j)⁻¹) ^ 2)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
    (isClosed_optBox A) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ ∑ j : Fin n, ((colNormSq A j)⁻¹) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ (hx j).1 (hx j).2 2
  exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Every optimal solution `xStar` of the scaled NNLS+ problem belongs to `optBox A`. -/
theorem IsScaledNNLSOpt.mem_optBox {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) : xStar ∈ optBox A := fun j ↦ by
  refine ⟨hxStar.1 j, ?_⟩
  by_cases hxj : xStar j = 0
  · rw [hxj]
    exact inv_nonneg.mpr (colNormSq_nonneg A j)
  · have hgrad0 : scaledGrad A xStar j = 0 :=
      (mul_eq_zero.mp (hxStar.mul_scaledGrad_eq_zero j)).resolve_left hxj
    have hinner1 : ⟪colVec A j, A.toEuclideanLin xStar⟫_ℝ = 1 := by
      rw [scaledGrad_apply] at hgrad0
      linarith
    have hsum : ⟪colVec A j, A.toEuclideanLin xStar⟫_ℝ =
        ∑ k : Fin n, (∑ i : Fin m, A i j * A i k) * xStar k := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, colVec_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hle : colNormSq A j * xStar j ≤ ⟪colVec A j, A.toEuclideanLin xStar⟫_ℝ := by
      rw [hsum, colNormSq_eq_sum]
      have hdiag : (∑ i : Fin m, (A i j) ^ 2) * xStar j =
          (∑ i : Fin m, A i j * A i j) * xStar j := by
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdiag]
      exact Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.nonneg i j)
          (hA.nonneg i k)) (hxStar.1 k))
        (Finset.mem_univ j)
    rw [hinner1] at hle
    have hpos : 0 < colNormSq A j := hA.colNormSq_pos j
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_one] at hmul

/-- Restricting the feasible set of `scaledObj A` from `nonnegOrthantSet n` to `optBox A`
preserves the set of optimal solutions exactly under `IsNNLSPlusMatrix A`. -/
theorem isScaledNNLSOpt_iff_mem_optBox {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)} :
    IsScaledNNLSOpt A xStar ↔
      xStar ∈ optBox A ∧ ∀ x ∈ optBox A, scaledObj A xStar ≤ scaledObj A x := by
  refine ⟨fun hxStar ↦ ⟨hxStar.mem_optBox hA,
    fun x hx ↦ hxStar.2 x (optBox_subset_nonnegOrthantSet A hx)⟩, fun ⟨hxBox, hminBox⟩ ↦ ?_⟩
  obtain ⟨xOpt, hxOpt⟩ := exists_isScaledNNLSOpt hA
  refine ⟨optBox_subset_nonnegOrthantSet A hxBox, fun x hx ↦ ?_⟩
  exact (hminBox xOpt (hxOpt.mem_optBox hA)).trans (hxOpt.2 x hx)

/-- Lower bound `-(1 / 2) * ∑ j, (colNormSq A j)⁻¹ ≤ scaledObj A xStar` on the optimal value of
the scaled NNLS+ problem. -/
theorem IsScaledNNLSOpt.neg_half_sum_inv_colNormSq_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) :
    -(1 / 2 : ℝ) * ∑ j, (colNormSq A j)⁻¹ ≤ scaledObj A xStar := by
  rw [hxStar.scaledObj_eq_neg_half_inner_ones, inner_onesVec_left]
  have hsum : ∑ j, xStar j ≤ ∑ j, (colNormSq A j)⁻¹ :=
    Finset.sum_le_sum fun j _ ↦ (hxStar.mem_optBox hA j).2
  linarith

/-- Upper bound `scaledObj A xStar ≤ -(1 / (2 * min_j ‖A_{:j}‖_2^2))` on the optimal value of the
scaled NNLS+ problem for nonempty column dimension `n`. -/
theorem IsScaledNNLSOpt.scaledObj_le_neg_inv_two_mul_inf {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) :
    scaledObj A xStar ≤
      -(1 / (2 * Finset.univ.inf' Finset.univ_nonempty (colNormSq A))) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (colNormSq A)
  have hk_pos : 0 < colNormSq A k := hA.colNormSq_pos k
  let γ : ℝ := (colNormSq A k)⁻¹
  let xHat : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k γ
  have hxHat : xHat ∈ nonnegOrthantSet n := fun j ↦ by
    simp only [xHat, single_apply]
    split_ifs
    · exact inv_nonneg.mpr hk_pos.le
    · exact le_rfl
  have hval : scaledObj A xHat = -(1 / (2 * colNormSq A k)) := by
    rw [scaledObj_def, toEuclideanLin_single, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_pow, ← colNormSq_def]
    have hinner : ⟪onesVec n, xHat⟫_ℝ = γ := by
      simp [xHat, EuclideanSpace.inner_single_right]
    rw [hinner]
    dsimp only [γ]
    field_simp [hk_pos.ne']
    ring
  rw [hk, ← hval]
  exact hxStar.2 xHat hxHat

/-- For `n > 0` (`[NeZero n]`) and `IsNNLSPlusMatrix A`, the optimal objective value
`scaledObj A xStar` is strictly negative. -/
theorem IsScaledNNLSOpt.scaledObj_neg {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) : scaledObj A xStar < 0 := by
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (colNormSq A) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hA.colNormSq_pos j
  have hneg : -(1 / (2 * Finset.univ.inf' Finset.univ_nonempty (colNormSq A))) < 0 :=
    neg_neg_of_pos (by positivity)
  exact (hxStar.scaledObj_le_neg_inv_two_mul_inf hA).trans_lt hneg

/-- For `n > 0` (`[NeZero n]`) and `IsNNLSPlusMatrix A`, `0 < |scaledObj A xStar|`. -/
theorem IsScaledNNLSOpt.abs_scaledObj_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) : 0 < |scaledObj A xStar| :=
  abs_pos.mpr (hxStar.scaledObj_neg hA).ne

/-- Initial potential `φ₀(x) = (1 / 2) * ‖x - x₀‖_Λ^2` centered at `x₀`. -/
noncomputable def phiZero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * lambdaNormSq A (x - x₀)

lemma phiZero_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    phiZero A x₀ x = (1 / 2 : ℝ) * lambdaNormSq A (x - x₀) := rfl

@[simp]
lemma phiZero_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    phiZero A x₀ x₀ = 0 := by
  simp [phiZero_def]

/-- Nonnegativity of the initial potential `phiZero A x₀ x`. -/
theorem phiZero_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : 0 ≤ phiZero A x₀ x :=
  mul_nonneg (by norm_num) (lambdaNormSq_nonneg A (x - x₀))

/-- Initialization bound at `x₀ = 0`: for any NNLS+ matrix `A` and scaled NNLS+ optimum `xStar`,
`phiZero A 0 xStar ≤ |scaledObj A xStar|`. -/
theorem phiZero_zero_le_abs_scaledObj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsScaledNNLSOpt A xStar) :
    phiZero A 0 xStar ≤ |scaledObj A xStar| := by
  have hlam : lambdaNormSq A xStar ≤ ‖A.toEuclideanLin xStar‖ ^ 2 :=
    lambdaNormSq_le_norm_toEuclideanLin_sq hA.nonneg hxStar.1
  have hnonpos : scaledObj A xStar ≤ 0 := by
    simpa only [scaledObj_zero] using hxStar.2 0 (zero_mem_nonnegOrthantSet n)
  rw [phiZero_def, sub_zero, abs_of_nonpos hnonpos, hxStar.scaledObj_eq_neg_half_norm_sq]
  linarith

end ObjectiveProperties

/-! ### Lagrangian formulation and relaxed primal-dual gap -/

section LagrangianAndGap

/-- Primal-dual Lagrangian `ℒ(x, y) = ⟪A x, y⟫_ℝ - (1 / 2) * ‖y‖_2^2 - ⟪1, x⟫_ℝ`. -/
noncomputable def lagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪A.toEuclideanLin x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 - ⟪onesVec n, x⟫_ℝ

lemma lagrangian_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    lagrangian A x y = ⟪A.toEuclideanLin x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 - ⟪onesVec n, x⟫_ℝ := rfl

/-- Exact quadratic slack between `scaledObj A x` and `lagrangian A x y`:
`scaledObj A x - lagrangian A x y = (1 / 2) * ‖A x - y‖_2^2`. -/
theorem scaledObj_sub_lagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    scaledObj A x - lagrangian A x y = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - y‖ ^ 2 := by
  rw [scaledObj_def, lagrangian_def, norm_sub_sq_real]
  ring

/-- Evaluating `lagrangian A x` at `y = A.toEuclideanLin x` recovers `scaledObj A x`. -/
@[simp]
theorem lagrangian_self_eq_scaledObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lagrangian A x (A.toEuclideanLin x) = scaledObj A x := by
  have h := scaledObj_sub_lagrangian A x (A.toEuclideanLin x)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at h
  linarith

/-- Upper bound `lagrangian A x y ≤ scaledObj A x` for every primal vector `x` and dual vector
`y`. -/
theorem lagrangian_le_scaledObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    lagrangian A x y ≤ scaledObj A x := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin x - y‖ ^ 2 := by positivity
  linarith [scaledObj_sub_lagrangian A x y]

/-- Dual maximization identity: when `A` is an NNLS+ matrix and `x ∈ nonnegOrthantSet n`,
`A.toEuclideanLin x ∈ nonnegOrthantSet m` and `scaledObj A x` is the maximum value of
`lagrangian A x` over both `nonnegOrthantSet m` and `Set.univ`. -/
theorem isGreatest_lagrangian_nonnegOrthant {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthantSet n) :
    A.toEuclideanLin x ∈ nonnegOrthantSet m ∧
      IsGreatest (lagrangian A x '' nonnegOrthantSet m) (scaledObj A x) ∧
      IsGreatest (lagrangian A x '' Set.univ) (scaledObj A x) := by
  have hAx : A.toEuclideanLin x ∈ nonnegOrthantSet m := fun i ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i j) (hx j)
  refine ⟨hAx, ⟨⟨A.toEuclideanLin x, hAx, lagrangian_self_eq_scaledObj A x⟩, ?_⟩,
    ⟨⟨A.toEuclideanLin x, Set.mem_univ _, lagrangian_self_eq_scaledObj A x⟩, ?_⟩⟩
  · rintro _ ⟨y, -, rfl⟩
    exact lagrangian_le_scaledObj A x y
  · rintro _ ⟨y, -, rfl⟩
    exact lagrangian_le_scaledObj A x y

/-- Relaxed primal-dual gap `Gap_ℒ^{(u, v)}(x, y) = ℒ(x, v) - ℒ(u, y)`. -/
noncomputable def relaxedGap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  lagrangian A x v - lagrangian A u y

lemma relaxedGap_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    relaxedGap A u v x y = lagrangian A x v - lagrangian A u y := rfl

/-- Primal error bound via the relaxed primal-dual gap: for any `x`, `xStar`, and `y`,
`scaledObj A x - scaledObj A xStar ≤ relaxedGap A xStar (A.toEuclideanLin x) x y`. -/
theorem scaledObj_sub_le_relaxedGap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x xStar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    scaledObj A x - scaledObj A xStar ≤ relaxedGap A xStar (A.toEuclideanLin x) x y := by
  rw [relaxedGap_def, lagrangian_self_eq_scaledObj]
  linarith [lagrangian_le_scaledObj A xStar y]

/-- Exact decomposition of `relaxedGap A xStar (A.toEuclideanLin xStar) x y` into the first-order
stationarity pairing and dual residual norm squared. -/
theorem relaxedGap_optimal_dual_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    relaxedGap A xStar (A.toEuclideanLin xStar) x y =
      ⟪scaledGrad A xStar, x - xStar⟫_ℝ + (1 / 2 : ℝ) * ‖A.toEuclideanLin xStar - y‖ ^ 2 := by
  have hinner : ⟪A.toEuclideanLin (x - xStar), A.toEuclideanLin xStar⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin xStar), x - xStar⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
  have hdiff : lagrangian A x (A.toEuclideanLin xStar) - scaledObj A xStar =
      ⟪scaledGrad A xStar, x - xStar⟫_ℝ := by
    rw [lagrangian_def, scaledObj_def, scaledGrad_def, inner_sub_left,
      inner_sub_right (onesVec n), ← hinner, map_sub, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  linarith [relaxedGap_def A xStar (A.toEuclideanLin xStar) x y,
    scaledObj_sub_lagrangian A xStar y, hdiff]

/-- Nonnegativity of the relaxed primal-dual gap anchored at `(xStar, A xStar)` for any scaled
NNLS+ optimum `xStar`, feasible primal vector `x ∈ nonnegOrthantSet n`, and arbitrary dual vector
`y`. -/
theorem relaxedGap_nonneg_of_isScaledNNLSOpt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hxStar : IsScaledNNLSOpt A xStar)
    (hx : x ∈ nonnegOrthantSet n) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ relaxedGap A xStar (A.toEuclideanLin xStar) x y := by
  rw [relaxedGap_optimal_dual_eq]
  have hfo := hxStar.inner_scaledGrad_sub_nonneg hx
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin xStar - y‖ ^ 2 := by positivity
  linarith

end LagrangianAndGap

/-! ### Non-vacuity witness on a non-diagonal `2 × 2` NNLS+ matrix -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the non-diagonal matrix
`A = [[2, 1], [1, 2]]` and explicit optimum `xStar = (1 / 9, 1 / 9)`, verifying
`IsNondegenerateNNMatrix`, `IsScaledNNLSOpt`, `mem_optBox`, the two-sided objective bounds, and
`phiZero_zero_le_abs_scaledObj`. -/
theorem finTwo_nonDiag_nnlsPlus_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 9 : ℝ))
    IsNondegenerateNNMatrix A ∧ IsScaledNNLSOpt A xStar ∧ xStar ∈ optBox A ∧
      scaledObj A xStar = -(1 / 9 : ℝ) ∧ phiZero A 0 xStar ≤ |scaledObj A xStar| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 9 : ℝ))
  have hA_nd : IsNondegenerateNNMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨0, ?_⟩, fun j ↦ ⟨0, ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [A]
    · fin_cases i <;> simp [A]
    · fin_cases j <;> simp [A]
  have hA : IsNNLSPlusMatrix A := hA_nd.isNNLSPlusMatrix
  have hx_nn : xStar ∈ nonnegOrthantSet 2 := fun _ ↦ by simp [xStar]
  have hgrad0 : scaledGrad A xStar = 0 := by
    ext j
    fin_cases j <;>
      simp only [scaledGrad_apply, colVec_apply, A, xStar, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        WithLp.ofLp_zero, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue] <;>
      norm_num
  have hx_opt : IsScaledNNLSOpt A xStar := ⟨hx_nn,
    (scaledObj_min_iff_inner_scaledGrad_nonneg A (convex_nonnegOrthantSet 2) hx_nn).mpr fun x _ ↦ by
      rw [hgrad0, inner_zero_left]⟩
  have hval : scaledObj A xStar = -(1 / 9 : ℝ) := by
    rw [hx_opt.scaledObj_eq_neg_half_inner_ones, inner_onesVec_left]
    simp [xStar]
  exact ⟨hA_nd, hx_opt, hx_opt.mem_optBox hA, hval, phiZero_zero_le_abs_scaledObj hA hx_opt⟩

end Witness

end Papers.arxiv_2203_03808
