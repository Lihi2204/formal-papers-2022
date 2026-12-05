module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Li, Ruoming Jin, Zhenming Liu, Bin
   Ren, Jing Gao, Zhi Liu, "Towards Reliable Item Sampling for Recommendation Evaluation",
   arXiv:2211.15743 (v3), https://arxiv.org/abs/2211.15743. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15743.RankSamplingDefs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

/-!
# Closed-Form Matrix Estimator and Convexity Analysis

Matrix quadratic form representation of $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$, proof
that $\mathcal{L}$ is convex (and strictly convex with unique global minimizer `mnEstimator`
when $N \ge 3$ and $M \ge 1$), asymptotic $1/M$ decay of the variance penalty, comparison
against the Krichene--Rendle Bias-Variance (BV) estimator, and a concrete non-degenerate witness.

## Main declarations

- `Papers.arxiv_2211_15743.condMatrix`, `priorDiag`, `colSumDiag`, `quadMatrix`, `mnEstimator`:
  matrix objects for the closed-form estimator (`eq:new_loss`, `eq:mn_closed`, `eq:new_parameters`).
- `Papers.arxiv_2211_15743.bvColSumDiag`, `bvQuadMatrix`, `bvEstimator`:
  matrix objects for the Krichene--Rendle BV estimator (`eq:leastsquare`, `eq:eq_bv`).
- `Papers.arxiv_2211_15743.totalLoss_eq_quadratic`, `totalLoss_eq_new_loss`:
  Frobenius and quadratic form representations of $\mathcal{L}$.
- `Papers.arxiv_2211_15743.quadMatrix_posSemidef`, `totalLoss_convexOn`:
  positive semidefiniteness and global convexity of $\mathcal{L}$, resolving the paper's
  non-convexity remark in Section 3 (`arxiv_text/estimator.tex`).
- `Papers.arxiv_2211_15743.quadMatrix_posDef`, `totalLoss_strictConvexOn`,
  `mnEstimator_isUniqueMin`: invertibility and unique global optimality of `mnEstimator`.
- `Papers.arxiv_2211_15743.bvQuadMatrix_posDef`, `bvEstimator_isUniqueMin`,
  `sqrtPrior_condMatrix_mul`, `sqrtPrior_condMatrix_mulVec`, `bvEstimator_eq_sqrtPrior_formula`,
  `mnQuadMatrix_eq_bvQuadMatrix_of_uniform`, `mnEstimator_eq_bvEstimator_of_uniform`,
  `totalLoss_eq_bvLoss_of_uniform`, `unweightedVarianceLoss_antitone`,
  `tendsto_unweightedVarianceLoss_atTop`, `tendsto_totalLoss_atTop`,
  `erratum_convex_and_uniqueMin_witness`: BV unique optimality, `√D A` identity, coincidence of
  matrices, estimators, and losses under uniform prior with `γ = N / M`, monotone $1/M$
  variance decay as $M \to \infty$, and non-vacuity.

## Source correspondence

- `arXiv:2211.15743v3`, Section 3 (`arxiv_text/estimator.tex`, `sec:newestimator`), item 2
  ("while the objective is not convex"), Section 3.2 (`sec:closedform`), `(eq:new_loss)`,
  `(eq:mn_closed)`, `(eq:new_parameters)`, `(eq:eq_bv)`, and `arxiv_text/appendix.tex`
  (Appendix A `eq:leastsquare` and Appendix F `sec:app_ls`).

## Formalization notes

- Section 3 (`arxiv_text/estimator.tex`, item 2) remarks that $\mathcal{L}$ is not convex due to
  $-\frac{1}{M}\|A\mathbf{x}\|_F^2$ in `(eq:new_loss)`. Combining
  $\frac{1}{M}\mathbf{x}^T\Lambda_1\mathbf{x} - \frac{1}{M}\|A\mathbf{x}\|_F^2$ yields
  $\mathcal{L}_2 \ge 0$, so `quadMatrix` is positive semidefinite (`quadMatrix_posSemidef`),
  `totalLoss` is globally convex (`totalLoss_convexOn`), and for $N \ge 3$ and $M \ge 1$ it is
  strictly convex (`totalLoss_strictConvexOn`) with unique minimizer `mnEstimator`
  (`mnEstimator_isUniqueMin`). See `Papers/arxiv_2211_15743/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_15743

open Matrix

noncomputable section

section MatrixObjects

/-- Conditional rank transition matrix $A \in \mathbb{R}^{N \times n}$, $A_{R, r} = P(r \mid R)$. -/
def condMatrix (N n : ℕ) (hN : 2 ≤ N) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun k j ↦ condRankProb hN k j

/-- Unfolding lemma for `condMatrix`. -/
theorem condMatrix_def (N n : ℕ) (hN : 2 ≤ N) :
    condMatrix N n hN = Matrix.of fun k j ↦ condRankProb hN k j := (rfl)

/-- Entrywise evaluation of `condMatrix`. -/
@[simp] theorem condMatrix_apply (N n : ℕ) (hN : 2 ≤ N) (k : Fin N) (j : Fin n) :
    condMatrix N n hN k j = condRankProb hN k j := (rfl)

/-- Matrix-vector product `(condMatrix N n hN *ᵥ x) k`. -/
@[simp] theorem condMatrix_mulVec (N n : ℕ) (hN : 2 ≤ N) (x : Fin n → ℝ) (k : Fin N) :
    (condMatrix N n hN *ᵥ x) k = ∑ j : Fin n, condRankProb hN k j * x j := (rfl)

/-- Diagonal prior rank weight matrix $D = \mathrm{diag}(P(R)) \in \mathbb{R}^{N \times N}$. -/
def priorDiag {N : ℕ} (P : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal P

/-- Unfolding lemma for `priorDiag`. -/
theorem priorDiag_def {N : ℕ} (P : Fin N → ℝ) : priorDiag P = Matrix.diagonal P := (rfl)

/-- Entrywise evaluation of `priorDiag`. -/
@[simp] theorem priorDiag_apply {N : ℕ} (P : Fin N → ℝ) (i j : Fin N) :
    priorDiag P i j = if i = j then P i else 0 := (rfl)

/-- Matrix-vector product `(priorDiag P *ᵥ v) k`. -/
@[simp] theorem priorDiag_mulVec {N : ℕ} (P v : Fin N → ℝ) (k : Fin N) :
    (priorDiag P *ᵥ v) k = P k * v k := Matrix.mulVec_diagonal P v k

/-- Diagonal column-sum matrix $\Lambda_1 = \mathrm{diag}(\sum_{R=1}^N P(r \mid R))$. -/
def colSumDiag (N n : ℕ) (hN : 2 ≤ N) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ ∑ k : Fin N, condRankProb hN k j

/-- Unfolding lemma for `colSumDiag`. -/
theorem colSumDiag_def (N n : ℕ) (hN : 2 ≤ N) :
    colSumDiag N n hN = Matrix.diagonal fun j ↦ ∑ k : Fin N, condRankProb hN k j := (rfl)

/-- Matrix-vector product `(colSumDiag N n hN *ᵥ x) j`. -/
@[simp] theorem colSumDiag_mulVec (N n : ℕ) (hN : 2 ≤ N) (x : Fin n → ℝ) (j : Fin n) :
    (colSumDiag N n hN *ᵥ x) j = (∑ k : Fin N, condRankProb hN k j) * x j :=
  Matrix.mulVec_diagonal _ x j

/-- Quadratic form matrix $Q = A^T D A - \frac{1}{M} A^T A + \frac{1}{M} \Lambda_1$
associated with `totalLoss` (`eq:mn_closed`). -/
def quadMatrix (M N n : ℕ) (hN : 2 ≤ N) (P : Fin N → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (condMatrix N n hN)ᵀ * priorDiag P * condMatrix N n hN -
    (1 / (M : ℝ)) • ((condMatrix N n hN)ᵀ * condMatrix N n hN) + (1 / (M : ℝ)) • colSumDiag N n hN

/-- Unfolding lemma for `quadMatrix`. -/
theorem quadMatrix_def (M N n : ℕ) (hN : 2 ≤ N) (P : Fin N → ℝ) :
    quadMatrix M N n hN P = (condMatrix N n hN)ᵀ * priorDiag P * condMatrix N n hN -
      (1 / (M : ℝ)) • ((condMatrix N n hN)ᵀ * condMatrix N n hN) +
      (1 / (M : ℝ)) • colSumDiag N n hN := (rfl)

/-- Closed-form estimator $\mathbf{x}^* = Q^{-1} A^T D \mathbf{b}$ (`eq:mn_closed`). -/
def mnEstimator (M N n : ℕ) (hN : 2 ≤ N) (P b : Fin N → ℝ) : Fin n → ℝ :=
  (quadMatrix M N n hN P)⁻¹ *ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b))

/-- Unfolding lemma for `mnEstimator`. -/
theorem mnEstimator_def (M N n : ℕ) (hN : 2 ≤ N) (P b : Fin N → ℝ) :
    mnEstimator M N n hN P b =
      (quadMatrix M N n hN P)⁻¹ *ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b)) := (rfl)

/-- Diagonal matrix $\mathrm{diag}(\mathbf{c})$ with $c_r = \sum_{R=1}^N P(R) P(r \mid R)$
in the Krichene--Rendle BV estimator (`eq:leastsquare`). -/
def bvColSumDiag {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ ∑ k : Fin N, P k * condRankProb hN k j

/-- Unfolding lemma for `bvColSumDiag`. -/
theorem bvColSumDiag_def {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) :
    bvColSumDiag (n := n) hN P =
      Matrix.diagonal fun j ↦ ∑ k : Fin N, P k * condRankProb hN k j := (rfl)

/-- Matrix-vector product `(bvColSumDiag hN P *ᵥ x) j`. -/
@[simp] theorem bvColSumDiag_mulVec {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) (x : Fin n → ℝ)
    (j : Fin n) : (bvColSumDiag hN P *ᵥ x) j = (∑ k : Fin N, P k * condRankProb hN k j) * x j :=
  Matrix.mulVec_diagonal _ x j

/-- Quadratic form matrix $Q_{BV} = (1 - \gamma) A^T D A + \gamma \mathrm{diag}(\mathbf{c})$
for the Krichene--Rendle BV objective (`eq:leastsquare`). -/
def bvQuadMatrix {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) (P : Fin N → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - γ) • ((condMatrix N n hN)ᵀ * priorDiag P * condMatrix N n hN) + γ • bvColSumDiag hN P

/-- Unfolding lemma for `bvQuadMatrix`. -/
theorem bvQuadMatrix_def {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) (P : Fin N → ℝ) :
    bvQuadMatrix (n := n) hN γ P = (1 - γ) • ((condMatrix N n hN)ᵀ * priorDiag P *
      condMatrix N n hN) + γ • bvColSumDiag hN P := (rfl)

/-- Krichene--Rendle BV closed-form estimator (`eq:leastsquare`). -/
def bvEstimator {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) (P b : Fin N → ℝ) : Fin n → ℝ :=
  (bvQuadMatrix hN γ P)⁻¹ *ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b))

/-- Unfolding lemma for `bvEstimator`. -/
theorem bvEstimator_def {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) (P b : Fin N → ℝ) :
    bvEstimator (n := n) hN γ P b =
      (bvQuadMatrix hN γ P)⁻¹ *ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b)) := (rfl)

end MatrixObjects

section QuadraticIdentities

/-- Express `biasLoss` using the matrix-vector product `condMatrix N n hN *ᵥ x`. -/
theorem biasLoss_eq_sum_mulVec {N n : ℕ} (hN : 2 ≤ N) (P b : Fin N → ℝ) (x : Fin n → ℝ) :
    biasLoss hN P b x = ∑ k : Fin N, P k * ((condMatrix N n hN *ᵥ x) k - b k) ^ 2 := by
  rw [biasLoss_def]; simp only [condMatrix_mulVec]

/-- Frobenius expression $\mathcal{L}_1 = \|\sqrt{D} A \mathbf{x} - \sqrt{D}\mathbf{b}\|_F^2$
when `0 ≤ P k` for every `k` (`eq:new_loss`, `sec:app_ls`). -/
theorem biasLoss_eq_sqrt_norm_sq {N n : ℕ} (hN : 2 ≤ N) {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k)
    (b : Fin N → ℝ) (x : Fin n → ℝ) : biasLoss hN P b x = ∑ k : Fin N,
      ((priorDiag (fun k ↦ Real.sqrt (P k)) *ᵥ (condMatrix N n hN *ᵥ x - b)) k) ^ 2 := by
  rw [biasLoss_eq_sum_mulVec]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [priorDiag_mulVec, Pi.sub_apply, mul_pow, Real.sq_sqrt (hP k)]

/-- Quadratic expansion of `biasLoss` in terms of `condMatrix`, `priorDiag`, and `b`. -/
theorem biasLoss_eq_quadratic {N n : ℕ} (hN : 2 ≤ N) (P b : Fin N → ℝ) (x : Fin n → ℝ) :
    biasLoss hN P b x = ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 -
      2 * (x ⬝ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b))) + b ⬝ᵥ (priorDiag P *ᵥ b) := by
  rw [biasLoss_eq_sum_mulVec]
  have hlin : x ⬝ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b)) =
      ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k * b k := by
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [priorDiag_mulVec]; ring
  have hconst : b ⬝ᵥ (priorDiag P *ᵥ b) = ∑ k : Fin N, P k * b k ^ 2 := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by rw [priorDiag_mulVec]; ring
  have hexp : ∑ k : Fin N, P k * ((condMatrix N n hN *ᵥ x) k - b k) ^ 2 = ∑ k : Fin N,
      (P k * (condMatrix N n hN *ᵥ x) k ^ 2 - 2 * (P k * (condMatrix N n hN *ᵥ x) k * b k) +
        P k * b k ^ 2) := Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlin, hconst, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem sum_weighted_diag_dot {N n : ℕ} (hN : 2 ≤ N) (w : Fin N → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.diagonal (fun j ↦ ∑ k : Fin N, w k * condRankProb hN k j) *ᵥ x) =
      ∑ k : Fin N, ∑ j : Fin n, w k * (x j ^ 2 * condRankProb hN k j) := by
  rw [dotProduct]
  calc ∑ j : Fin n, x j *
        (Matrix.diagonal (fun j ↦ ∑ k : Fin N, w k * condRankProb hN k j) *ᵥ x) j
      = ∑ j : Fin n, ∑ k : Fin N, w k * (x j ^ 2 * condRankProb hN k j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_diagonal, Finset.sum_mul (s := Finset.univ), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin N, ∑ j : Fin n, w k * (x j ^ 2 * condRankProb hN k j) := Finset.sum_comm

private theorem sum_weighted_condVar {N n : ℕ} (hN : 2 ≤ N) (w : Fin N → ℝ) (x : Fin n → ℝ) :
    ∑ k : Fin N, w k * condVar hN k x =
      ∑ k : Fin N, ∑ j : Fin n, w k * (x j ^ 2 * condRankProb hN k j) -
        ∑ k : Fin N, w k * (condMatrix N n hN *ᵥ x) k ^ 2 := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condVar_def, condMatrix_mulVec, ← Finset.mul_sum]
  have hc : ∑ j : Fin n, condRankProb hN k j * x j = ∑ j : Fin n, x j * condRankProb hN k j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hc]; ring

/-- Quadratic form identity for `unweightedVarianceLoss`:
$\mathcal{L}_2 = \frac{1}{M}(\mathbf{x}^T \Lambda_1 \mathbf{x} - \|A \mathbf{x}\|_F^2)$
(`sec:app_ls`). -/
theorem unweightedVarianceLoss_eq_quadratic (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (x : Fin n → ℝ) :
    unweightedVarianceLoss M hN x = (1 / (M : ℝ)) *
      (x ⬝ᵥ (colSumDiag N n hN *ᵥ x) - ∑ k : Fin N, (condMatrix N n hN *ᵥ x) k ^ 2) := by
  rw [unweightedVarianceLoss_def, ← Finset.mul_sum]; congr 1
  have h1 := sum_weighted_diag_dot hN (fun _ ↦ 1) x
  have h2 := sum_weighted_condVar hN (fun _ ↦ 1) x
  simp only [one_mul, colSumDiag_def] at h1 h2 ⊢; linarith

/-- Square-root Frobenius form $\mathcal{L}_2 = \frac{1}{M}(\|\sqrt{\Lambda_1}\mathbf{x}\|_F^2
- \|A\mathbf{x}\|_F^2)$ (`eq:new_loss`, `sec:app_ls`). -/
theorem unweightedVarianceLoss_eq_sqrt_norm_sq (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (x : Fin n → ℝ) :
    unweightedVarianceLoss M hN x = (1 / (M : ℝ)) *
      (∑ j : Fin n, (Real.sqrt (∑ k : Fin N, condRankProb hN k j) * x j) ^ 2 -
        ∑ k : Fin N, (condMatrix N n hN *ᵥ x) k ^ 2) := by
  rw [unweightedVarianceLoss_eq_quadratic]; congr 2; rw [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnn : 0 ≤ ∑ k : Fin N, condRankProb hN k j :=
    Finset.sum_nonneg fun k _ ↦ condRankProb_nonneg hN k j
  rw [colSumDiag_mulVec, mul_pow, Real.sq_sqrt hnn]; ring

private theorem transpose_prior_mul_dotProduct {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ (((condMatrix N n hN)ᵀ * priorDiag P * condMatrix N n hN) *ᵥ x) =
      ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [priorDiag_mulVec]; ring

/-- Quadratic form evaluation of `quadMatrix`:
$\mathbf{x}^T Q \mathbf{x} = \sum_{R=1}^N P(R)(A\mathbf{x})_R^2 + \mathcal{L}_2(\mathbf{x})$. -/
theorem quadMatrix_dotProduct_mulVec (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ (quadMatrix M N n hN P *ᵥ x) =
      ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 + unweightedVarianceLoss M hN x := by
  rw [quadMatrix_def, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h2 : x ⬝ᵥ (((condMatrix N n hN)ᵀ * condMatrix N n hN) *ᵥ x) =
      ∑ k : Fin N, (condMatrix N n hN *ᵥ x) k ^ 2 := by
    rw [← mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [transpose_prior_mul_dotProduct, h2, unweightedVarianceLoss_eq_quadratic]; ring

/-- Complete quadratic form representation of `totalLoss` (`eq:new_loss`, `eq:mn_closed`). -/
theorem totalLoss_eq_quadratic (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (P b : Fin N → ℝ) (x : Fin n → ℝ) :
    totalLoss M hN P b x = x ⬝ᵥ (quadMatrix M N n hN P *ᵥ x) -
      2 * (x ⬝ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b))) + b ⬝ᵥ (priorDiag P *ᵥ b) := by
  rw [totalLoss_def, biasLoss_eq_quadratic, quadMatrix_dotProduct_mulVec]; ring

/-- Complete Frobenius least-squares expression `(eq:new_loss)` when `0 ≤ P k` for all `k`. -/
theorem totalLoss_eq_new_loss (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) {P : Fin N → ℝ}
    (hP : ∀ k, 0 ≤ P k) (b : Fin N → ℝ) (x : Fin n → ℝ) : totalLoss M hN P b x =
      ∑ k : Fin N, ((priorDiag (fun k ↦ Real.sqrt (P k)) *ᵥ (condMatrix N n hN *ᵥ x - b)) k) ^ 2 +
        (1 / (M : ℝ)) * (∑ j : Fin n, (Real.sqrt (∑ k : Fin N, condRankProb hN k j) * x j) ^ 2 -
          ∑ k : Fin N, (condMatrix N n hN *ᵥ x) k ^ 2) := by
  rw [totalLoss_def, biasLoss_eq_sqrt_norm_sq hN hP, unweightedVarianceLoss_eq_sqrt_norm_sq]

end QuadraticIdentities

section ConvexityAndUniqueMinimizer

private theorem transpose_prior_cond_isHermitian {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) :
    ((condMatrix N n hN)ᵀ * priorDiag P * condMatrix N n hN).IsHermitian := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (condMatrix N n hN)]
  exact Matrix.isHermitian_conjTranspose_mul_mul _ (Matrix.isHermitian_diagonal P)

private theorem quadratic_convex_diff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (v : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) {a t : ℝ} (hat : a + t = 1) :
    a • (x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ v) + c) + t • (y ⬝ᵥ (Q *ᵥ y) - 2 * (y ⬝ᵥ v) + c) -
        ((a • x + t • y) ⬝ᵥ (Q *ᵥ (a • x + t • y)) - 2 * ((a • x + t • y) ⬝ᵥ v) + c) =
      (a * t) * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := by
  have hsym : y ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ y) := by
    conv_lhs => rw [← hQ.isSymm.eq]; exact Matrix.dotProduct_transpose_mulVec Q y x
  have hquad : (a • x + t • y) ⬝ᵥ (Q *ᵥ (a • x + t • y)) =
      a ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) + 2 * (a * t) * (x ⬝ᵥ (Q *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (Q *ᵥ y)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym]; ring
  have hdiff_quad : (x - y) ⬝ᵥ (Q *ᵥ (x - y)) =
      x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ (Q *ᵥ y)) + y ⬝ᵥ (Q *ᵥ y) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]; ring
  have hlin : (a • x + t • y) ⬝ᵥ v = a * (x ⬝ᵥ v) + t * (y ⬝ᵥ v) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have ha' : a - a ^ 2 = a * t := by linear_combination -a * hat
  have ht' : t - t ^ 2 = a * t := by linear_combination -t * hat
  rw [smul_eq_mul, smul_eq_mul, hquad, hdiff_quad, hlin]
  linear_combination (x ⬝ᵥ (Q *ᵥ x)) * ha' + (y ⬝ᵥ (Q *ᵥ y)) * ht' + c * hat

private theorem quadratic_convexOn_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (v : Fin n → ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ fun x ↦ x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ v) + c := by
  refine ⟨convex_univ, fun x _ y _ a t ha ht hat ↦ ?_⟩
  have hdiff := quadratic_convex_diff hQ.isHermitian v c x y hat
  have hq := hQ.dotProduct_mulVec_nonneg (x - y); rw [star_trivial] at hq
  have hnonneg : 0 ≤ (a * t) * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := mul_nonneg (mul_nonneg ha ht) hq
  linarith

private theorem quadratic_strictConvexOn_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (v : Fin n → ℝ) (c : ℝ) :
    StrictConvexOn ℝ Set.univ fun x ↦ x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ v) + c := by
  refine ⟨convex_univ, fun x _ y _ hxy a t ha ht hat ↦ ?_⟩
  have hdiff := quadratic_convex_diff hQ.isHermitian v c x y hat
  have hq := hQ.dotProduct_mulVec_pos (sub_ne_zero.2 hxy); rw [star_trivial] at hq
  have hpos : 0 < (a * t) * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := mul_pos (mul_pos ha ht) hq
  linarith

private theorem quadratic_sub_minimizer {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (v : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    (x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ v) + c) -
        ((Q⁻¹ *ᵥ v) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ v)) - 2 * ((Q⁻¹ *ᵥ v) ⬝ᵥ v) + c) =
      (x - Q⁻¹ *ᵥ v) ⬝ᵥ (Q *ᵥ (x - Q⁻¹ *ᵥ v)) := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hmul : Q *ᵥ (Q⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
  have hsym : (Q⁻¹ *ᵥ v) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ v := by
    have htr := Matrix.dotProduct_transpose_mulVec Q x (Q⁻¹ *ᵥ v)
    rw [hQ.isHermitian.isSymm.eq, hmul] at htr; exact htr.symm
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hmul, hsym]; ring

private theorem weighted_posSemidef {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQh : Q.IsHermitian) {P : Fin N → ℝ} (w : Fin N → ℝ)
    (hP : ∀ k, 0 ≤ P k) (hw : ∀ k, 0 ≤ w k) (hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) =
      ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 + ∑ k : Fin N, w k * condVar hN k x) :
    Q.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQh fun x ↦ ?_
  rw [star_trivial, hquad]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (sq_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (condVar_nonneg hN hn k x))

private theorem weighted_posDef_of_interior {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQh : Q.IsHermitian) {P : Fin N → ℝ} (w : Fin N → ℝ)
    (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) =
      ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 + ∑ k : Fin N, w k * condVar hN k x)
    (hint : ∃ k : Fin N, 0 < k.val ∧ k.val + 1 < N ∧ 0 < w k) : Q.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hQh fun x hx ↦ ?_
  rw [star_trivial]
  have hnonneg : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    simpa [star_trivial] using
      (weighted_posSemidef hN hn hQh w hP_nonneg hw_nonneg hquad).dotProduct_mulVec_nonneg x
  by_contra hle; push Not at hle
  have hzero : x ⬝ᵥ (Q *ᵥ x) = 0 := le_antisymm hle hnonneg; rw [hquad] at hzero
  have hbn : 0 ≤ ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP_nonneg k) (sq_nonneg _)
  have hvn : 0 ≤ ∑ k : Fin N, w k * condVar hN k x :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nonneg k) (condVar_nonneg hN hn k x)
  have hbz : ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 = 0 := by linarith
  have hvz : ∑ k : Fin N, w k * condVar hN k x = 0 := by linarith
  have hve := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (hw_nonneg k) (condVar_nonneg hN hn k x)).1 hvz
  obtain ⟨k₀, hk₀_lo, hk₀_hi, hk₀_pos⟩ := hint
  have hk₀_var : condVar hN k₀ x = 0 :=
    (mul_eq_zero.1 (hve k₀ (Finset.mem_univ k₀))).resolve_left hk₀_pos.ne'
  have hconst := (condVar_eq_zero_iff_const_of_interior hN hn hk₀_lo hk₀_hi x).1 hk₀_var
  let j₀ : Fin n := ⟨0, hn⟩
  have hAx : ∀ k : Fin N, (condMatrix N n hN *ᵥ x) k = x j₀ := fun k ↦ by
    rw [condMatrix_mulVec]
    have hr : ∀ j : Fin n, condRankProb hN k j * x j = condRankProb hN k j * x j₀ :=
      fun j ↦ by rw [hconst j j₀]
    simp_rw [hr, ← Finset.sum_mul, sum_condRankProb_eq_one hN hn k, one_mul]
  have hc2 : x j₀ ^ 2 = 0 := by
    have hs : ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 = x j₀ ^ 2 := by
      simp_rw [hAx, ← Finset.sum_mul, hP_sum, one_mul]
    linarith
  exact hx (funext fun j ↦ by rw [Pi.zero_apply, hconst j j₀, sq_eq_zero_iff.1 hc2])

/-- `quadMatrix` is symmetric (`IsHermitian` over `ℝ`). -/
theorem quadMatrix_isHermitian (M N n : ℕ) (hN : 2 ≤ N) (P : Fin N → ℝ) :
    (quadMatrix M N n hN P).IsHermitian := by
  rw [quadMatrix_def]
  have hAA : ((condMatrix N n hN)ᵀ * condMatrix N n hN).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (condMatrix N n hN)]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  exact ((transpose_prior_cond_isHermitian hN P).sub (hAA.smul (isSelfAdjoint_iff.2 rfl))).add
    ((Matrix.isHermitian_diagonal _).smul (isSelfAdjoint_iff.2 rfl))

/-- `quadMatrix` is positive semidefinite whenever `1 ≤ n` and `∀ k, 0 ≤ P k`. -/
theorem quadMatrix_posSemidef (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k) : (quadMatrix M N n hN P).PosSemidef :=
  weighted_posSemidef hN hn (quadMatrix_isHermitian M N n hN P) (fun _ ↦ 1 / (M : ℝ)) hP
    (fun _ ↦ by positivity) fun x ↦ by rw [quadMatrix_dotProduct_mulVec, unweightedVarianceLoss_def]

/-- `totalLoss` is convex on `Set.univ` whenever `1 ≤ n` and `∀ k, 0 ≤ P k`,
correcting the remark in Section 3 (`estimator.tex`) claiming it is not convex. -/
theorem totalLoss_convexOn (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k) (b : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (totalLoss (n := n) M hN P b) :=
  (quadratic_convexOn_of_posSemidef (quadMatrix_posSemidef M hN hn hP) _ _).congr
    fun x _ ↦ (totalLoss_eq_quadratic M hN P b x).symm

/-- `quadMatrix` is positive definite when `3 ≤ N`, `1 ≤ n`, `1 ≤ M`, and `P` is a
probability distribution on `Fin N`. -/
theorem quadMatrix_posDef {M N n : ℕ} (hN : 2 ≤ N) (hN3 : 3 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1) :
    (quadMatrix M N n hN P).PosDef := by
  refine weighted_posDef_of_interior hN hn (quadMatrix_isHermitian M N n hN P)
    (fun _ ↦ 1 / (M : ℝ)) hP_nonneg hP_sum (fun _ ↦ by positivity)
    (fun x ↦ by rw [quadMatrix_dotProduct_mulVec, unweightedVarianceLoss_def]) ?_
  have hM_pos : 0 < (1 / (M : ℝ)) := by positivity
  exact ⟨⟨1, by omega⟩, by simp, by simp; omega, hM_pos⟩

/-- `quadMatrix` is a unit (invertible) under the hypotheses of `quadMatrix_posDef`. -/
theorem quadMatrix_isUnit {M N n : ℕ} (hN : 2 ≤ N) (hN3 : 3 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1) :
    IsUnit (quadMatrix M N n hN P) := (quadMatrix_posDef hN hN3 hn hM hP_nonneg hP_sum).isUnit

/-- `totalLoss` is strictly convex on `Set.univ` under the hypotheses of `quadMatrix_posDef`. -/
theorem totalLoss_strictConvexOn {M N n : ℕ} (hN : 2 ≤ N) (hN3 : 3 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (b : Fin N → ℝ) : StrictConvexOn ℝ Set.univ (totalLoss (n := n) M hN P b) :=
  (quadratic_strictConvexOn_of_posDef (quadMatrix_posDef hN hN3 hn hM hP_nonneg hP_sum) _ _).congr
    fun x _ ↦ (totalLoss_eq_quadratic M hN P b x).symm

/-- Exact quadratic excess of `totalLoss` above `mnEstimator` (`eq:mn_closed`). -/
theorem totalLoss_sub_mnEstimator {M N n : ℕ} (hN : 2 ≤ N) (hN3 : 3 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (b : Fin N → ℝ) (x : Fin n → ℝ) :
    totalLoss M hN P b x - totalLoss M hN P b (mnEstimator M N n hN P b) =
      (x - mnEstimator M N n hN P b) ⬝ᵥ
        (quadMatrix M N n hN P *ᵥ (x - mnEstimator M N n hN P b)) := by
  rw [totalLoss_eq_quadratic, totalLoss_eq_quadratic, mnEstimator_def]
  exact quadratic_sub_minimizer (quadMatrix_posDef hN hN3 hn hM hP_nonneg hP_sum) _ _ x

/-- `mnEstimator` is the unique strict global minimizer of `totalLoss` (`eq:mn_closed`). -/
theorem mnEstimator_isUniqueMin {M N n : ℕ} (hN : 2 ≤ N) (hN3 : 3 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (b : Fin N → ℝ) (x : Fin n → ℝ) (hx : x ≠ mnEstimator M N n hN P b) :
    totalLoss M hN P b (mnEstimator M N n hN P b) < totalLoss M hN P b x := by
  have hsub := totalLoss_sub_mnEstimator hN hN3 hn hM hP_nonneg hP_sum b x
  have hpos := (quadMatrix_posDef hN hN3 hn hM hP_nonneg hP_sum).dotProduct_mulVec_pos
    (sub_ne_zero.2 hx); rw [star_trivial] at hpos; linarith

/-- Non-strict global optimality of `mnEstimator` for `totalLoss`. -/
theorem mnEstimator_isGlobalMin {M N n : ℕ} (hN : 2 ≤ N) (hN3 : 3 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (b : Fin N → ℝ) (x : Fin n → ℝ) :
    totalLoss M hN P b (mnEstimator M N n hN P b) ≤ totalLoss M hN P b x := by
  by_cases hx : x = mnEstimator M N n hN P b
  · rw [hx]
  · exact (mnEstimator_isUniqueMin hN hN3 hn hM hP_nonneg hP_sum b x hx).le

end ConvexityAndUniqueMinimizer

section BVComparisonAndWitness

/-- Quadratic form evaluation of `bvQuadMatrix`:
$\mathbf{x}^T Q_{BV} \mathbf{x} = \sum_{R=1}^N P(R)(A\mathbf{x})_R^2 +
\gamma \sum_{R=1}^N P(R)\mathrm{Var}(x \mid R)$. -/
theorem bvQuadMatrix_dotProduct_mulVec {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) (P : Fin N → ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ (bvQuadMatrix hN γ P *ᵥ x) =
      ∑ k : Fin N, P k * (condMatrix N n hN *ᵥ x) k ^ 2 +
        γ * ∑ k : Fin N, P k * condVar hN k x := by
  rw [bvQuadMatrix_def, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h2 := sum_weighted_diag_dot hN P x
  rw [← bvColSumDiag_def] at h2; rw [transpose_prior_mul_dotProduct, h2, sum_weighted_condVar]; ring

/-- Quadratic form representation of the Krichene--Rendle BV loss (`eq:leastsquare`,
`eq:eq_bv`). -/
theorem bvLoss_eq_quadratic {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) (P b : Fin N → ℝ) (x : Fin n → ℝ) :
    bvLoss hN γ P b x = x ⬝ᵥ (bvQuadMatrix hN γ P *ᵥ x) -
      2 * (x ⬝ᵥ ((condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b))) + b ⬝ᵥ (priorDiag P *ᵥ b) := by
  rw [bvLoss_def, biasLoss_eq_quadratic, bvQuadMatrix_dotProduct_mulVec]; ring

/-- `bvQuadMatrix` is symmetric (`IsHermitian` over `ℝ`). -/
theorem bvQuadMatrix_isHermitian {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) (P : Fin N → ℝ) :
    (bvQuadMatrix (n := n) hN γ P).IsHermitian := by
  rw [bvQuadMatrix_def]
  exact ((transpose_prior_cond_isHermitian hN P).smul (isSelfAdjoint_iff.2 rfl)).add
    ((Matrix.isHermitian_diagonal _).smul (isSelfAdjoint_iff.2 rfl))

/-- `bvQuadMatrix` is positive semidefinite for `1 ≤ n`, `0 ≤ γ`, and `∀ k, 0 ≤ P k`. -/
theorem bvQuadMatrix_posSemidef {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 ≤ γ)
    {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k) : (bvQuadMatrix (n := n) hN γ P).PosSemidef :=
  weighted_posSemidef hN hn (bvQuadMatrix_isHermitian hN γ P) (fun k ↦ γ * P k) hP
    (fun k ↦ mul_nonneg hγ (hP k))
    fun x ↦ by rw [bvQuadMatrix_dotProduct_mulVec, Finset.mul_sum]; simp_rw [mul_assoc]

/-- `bvLoss` is convex on `Set.univ` when `1 ≤ n`, `0 ≤ γ`, and `∀ k, 0 ≤ P k`. -/
theorem bvLoss_convexOn {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 ≤ γ)
    {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k) (b : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (bvLoss (n := n) hN γ P b) :=
  (quadratic_convexOn_of_posSemidef (bvQuadMatrix_posSemidef hN hn hγ hP) _ _).congr
    fun x _ ↦ (bvLoss_eq_quadratic hN γ P b x).symm

/-- `bvQuadMatrix` is positive definite for every `γ > 0` whenever `1 ≤ n`, `P` sums to `1`
with nonnegative entries, and `P` is strictly positive at some interior rank
(which implies `3 ≤ N`). -/
theorem bvQuadMatrix_posDef {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (hP_int : ∃ k : Fin N, 0 < k.val ∧ k.val + 1 < N ∧ 0 < P k) :
    (bvQuadMatrix (n := n) hN γ P).PosDef := by
  refine weighted_posDef_of_interior hN hn (bvQuadMatrix_isHermitian hN γ P) (fun k ↦ γ * P k)
    hP_nonneg hP_sum (fun k ↦ mul_nonneg hγ.le (hP_nonneg k))
    (fun x ↦ by rw [bvQuadMatrix_dotProduct_mulVec, Finset.mul_sum]; simp_rw [mul_assoc]) ?_
  obtain ⟨k₀, hk₀_lo, hk₀_hi, hk₀_pos⟩ := hP_int; exact ⟨k₀, hk₀_lo, hk₀_hi, mul_pos hγ hk₀_pos⟩

/-- `bvQuadMatrix` is a unit under the hypotheses of `bvQuadMatrix_posDef`. -/
theorem bvQuadMatrix_isUnit {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (hP_int : ∃ k : Fin N, 0 < k.val ∧ k.val + 1 < N ∧ 0 < P k) :
    IsUnit (bvQuadMatrix (n := n) hN γ P) :=
  (bvQuadMatrix_posDef hN hn hγ hP_nonneg hP_sum hP_int).isUnit

/-- `bvLoss` is strictly convex on `Set.univ` under the hypotheses of `bvQuadMatrix_posDef`. -/
theorem bvLoss_strictConvexOn {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (hP_int : ∃ k : Fin N, 0 < k.val ∧ k.val + 1 < N ∧ 0 < P k) (b : Fin N → ℝ) :
    StrictConvexOn ℝ Set.univ (bvLoss (n := n) hN γ P b) :=
  (quadratic_strictConvexOn_of_posDef
    (bvQuadMatrix_posDef hN hn hγ hP_nonneg hP_sum hP_int) _ _).congr
    fun x _ ↦ (bvLoss_eq_quadratic hN γ P b x).symm

/-- `bvEstimator` is the unique strict global minimizer of `bvLoss` (`eq:leastsquare`). -/
theorem bvEstimator_isUniqueMin {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {P : Fin N → ℝ} (hP_nonneg : ∀ k, 0 ≤ P k) (hP_sum : ∑ k : Fin N, P k = 1)
    (hP_int : ∃ k : Fin N, 0 < k.val ∧ k.val + 1 < N ∧ 0 < P k)
    (b : Fin N → ℝ) (x : Fin n → ℝ) (hx : x ≠ bvEstimator (n := n) hN γ P b) :
    bvLoss hN γ P b (bvEstimator (n := n) hN γ P b) < bvLoss hN γ P b x := by
  have hsub : bvLoss hN γ P b x - bvLoss hN γ P b (bvEstimator (n := n) hN γ P b) =
      (x - bvEstimator (n := n) hN γ P b) ⬝ᵥ
        (bvQuadMatrix hN γ P *ᵥ (x - bvEstimator (n := n) hN γ P b)) := by
    rw [bvLoss_eq_quadratic, bvLoss_eq_quadratic, bvEstimator_def]
    exact quadratic_sub_minimizer (bvQuadMatrix_posDef hN hn hγ hP_nonneg hP_sum hP_int) _ _ x
  have hpos := (bvQuadMatrix_posDef hN hn hγ hP_nonneg hP_sum hP_int).dotProduct_mulVec_pos
    (sub_ne_zero.2 hx); rw [star_trivial] at hpos; linarith

/-- Krichene--Rendle square-root-weighted matrix identity `(\sqrt{D} A)^T (\sqrt{D} A) = A^T D A`
when `∀ k, 0 ≤ P k` (`eq:leastsquare`). -/
theorem sqrtPrior_condMatrix_mul {N n : ℕ} (hN : 2 ≤ N) {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k) :
    (priorDiag (fun k ↦ Real.sqrt (P k)) * condMatrix N n hN)ᵀ *
        (priorDiag (fun k ↦ Real.sqrt (P k)) * condMatrix N n hN) =
      (condMatrix N n hN)ᵀ * priorDiag P * condMatrix N n hN := by
  have hsq : priorDiag (fun k ↦ Real.sqrt (P k)) * priorDiag (fun k ↦ Real.sqrt (P k)) =
      priorDiag P := by
    ext i j
    simp only [priorDiag_def, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hP i)]
    · simp [hij]
  have htr : (priorDiag (fun k ↦ Real.sqrt (P k)))ᵀ = priorDiag (fun k ↦ Real.sqrt (P k)) := by
    rw [priorDiag_def, Matrix.diagonal_transpose]
  rw [Matrix.transpose_mul, htr, Matrix.mul_assoc,
    ← Matrix.mul_assoc (priorDiag (fun k ↦ Real.sqrt (P k))) (priorDiag _) (condMatrix N n hN),
    hsq, Matrix.mul_assoc]

/-- Krichene--Rendle square-root-weighted right-hand side `(\sqrt{D} A)^T (\sqrt{D} b) = A^T D b`
when `∀ k, 0 ≤ P k` (`eq:leastsquare`). -/
theorem sqrtPrior_condMatrix_mulVec {N n : ℕ} (hN : 2 ≤ N) {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k)
    (b : Fin N → ℝ) :
    (priorDiag (fun k ↦ Real.sqrt (P k)) * condMatrix N n hN)ᵀ *ᵥ
        (priorDiag (fun k ↦ Real.sqrt (P k)) *ᵥ b) =
      (condMatrix N n hN)ᵀ *ᵥ (priorDiag P *ᵥ b) := by
  have hsq : priorDiag (fun k ↦ Real.sqrt (P k)) * priorDiag (fun k ↦ Real.sqrt (P k)) =
      priorDiag P := by
    ext i j
    simp only [priorDiag_def, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hP i)]
    · simp [hij]
  have htr : (priorDiag (fun k ↦ Real.sqrt (P k)))ᵀ = priorDiag (fun k ↦ Real.sqrt (P k)) := by
    rw [priorDiag_def, Matrix.diagonal_transpose]
  rw [Matrix.transpose_mul, htr, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, hsq, ← Matrix.mulVec_mulVec]

/-- Equivalence between `bvEstimator` and the Krichene--Rendle square-root-weighted matrix
formula `((1 - γ) A_kr^T A_kr + γ diag(c))⁻¹ A_kr^T b_kr` (`eq:leastsquare`). -/
theorem bvEstimator_eq_sqrtPrior_formula {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ)
    {P : Fin N → ℝ} (hP : ∀ k, 0 ≤ P k) (b : Fin N → ℝ) :
    let A_kr := priorDiag (fun k ↦ Real.sqrt (P k)) * condMatrix N n hN
    let b_kr := priorDiag (fun k ↦ Real.sqrt (P k)) *ᵥ b
    bvEstimator (n := n) hN γ P b =
      ((1 - γ) • (A_krᵀ * A_kr) + γ • bvColSumDiag hN P)⁻¹ *ᵥ (A_krᵀ *ᵥ b_kr) := by
  intro A_kr b_kr
  rw [bvEstimator_def, bvQuadMatrix_def, sqrtPrior_condMatrix_mul hN hP,
    sqrtPrior_condMatrix_mulVec hN hP b]

/-- Under a uniform global rank prior `P = fun _ ↦ 1 / N` and hyperparameter `γ = N / M`
with `1 ≤ M`, the new quadratic matrix coincides with the Krichene--Rendle BV quadratic matrix. -/
theorem mnQuadMatrix_eq_bvQuadMatrix_of_uniform (M N n : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) :
    quadMatrix M N n hN (fun _ ↦ (1 : ℝ) / (N : ℝ)) =
      bvQuadMatrix (n := n) hN ((N : ℝ) / (M : ℝ)) (fun _ ↦ (1 : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hD : priorDiag (fun _ : Fin N ↦ (1 : ℝ) / (N : ℝ)) =
      ((1 : ℝ) / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; simp [priorDiag_apply, Matrix.one_apply]
  have hbvD : bvColSumDiag (n := n) hN (fun _ ↦ (1 : ℝ) / (N : ℝ)) =
      ((1 : ℝ) / (N : ℝ)) • colSumDiag N n hN := by
    ext i j; simp only [bvColSumDiag_def, colSumDiag_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]; split_ifs <;> simp [Finset.mul_sum]
  rw [quadMatrix_def, bvQuadMatrix_def, hD, hbvD, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, smul_smul, smul_smul]
  have h1 : (1 - (N : ℝ) / (M : ℝ)) * (1 / (N : ℝ)) = 1 / (N : ℝ) - 1 / (M : ℝ) := by
    field_simp [hN0, hM0]
  have h2 : ((N : ℝ) / (M : ℝ)) * (1 / (N : ℝ)) = 1 / (M : ℝ) := by
    field_simp [hN0, hM0]
  rw [h1, h2, sub_smul]

/-- Under a uniform global rank prior `P = fun _ ↦ 1 / N` and `γ = N / M` with `1 ≤ M`,
`mnEstimator` coincides with `bvEstimator` (`sec:closedform`). -/
theorem mnEstimator_eq_bvEstimator_of_uniform (M N n : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M)
    (b : Fin N → ℝ) :
    mnEstimator M N n hN (fun _ ↦ (1 : ℝ) / (N : ℝ)) b =
      bvEstimator (n := n) hN ((N : ℝ) / (M : ℝ)) (fun _ ↦ (1 : ℝ) / (N : ℝ)) b := by
  rw [mnEstimator_def, bvEstimator_def, mnQuadMatrix_eq_bvQuadMatrix_of_uniform M N n hN hM]

/-- Under a uniform global rank prior `P = fun _ ↦ 1 / N` and `γ = N / M` with `1 ≤ M`,
`totalLoss` coincides with the Krichene--Rendle `bvLoss` (`sec:closedform`). -/
theorem totalLoss_eq_bvLoss_of_uniform {M N n : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (b : Fin N → ℝ) (x : Fin n → ℝ) :
    totalLoss M hN (fun _ ↦ (1 : ℝ) / (N : ℝ)) b x =
      bvLoss (n := n) hN ((N : ℝ) / (M : ℝ)) (fun _ ↦ (1 : ℝ) / (N : ℝ)) b x := by
  rw [totalLoss_eq_quadratic, bvLoss_eq_quadratic,
    mnQuadMatrix_eq_bvQuadMatrix_of_uniform M N n hN hM]

/-- The variance regularization term `unweightedVarianceLoss` is antitone in the user count `M`
for `1 ≤ M₁ ≤ M₂` and `1 ≤ n` (`sec:closedform`). -/
theorem unweightedVarianceLoss_antitone {M₁ M₂ N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hM₁ : 1 ≤ M₁)
    (hle : M₁ ≤ M₂) (x : Fin n → ℝ) :
    unweightedVarianceLoss M₂ hN x ≤ unweightedVarianceLoss M₁ hN x := by
  rw [unweightedVarianceLoss_def, unweightedVarianceLoss_def]
  have hdiv : 1 / (M₂ : ℝ) ≤ 1 / (M₁ : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 hM₁) (Nat.cast_le.2 hle)
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right hdiv (condVar_nonneg hN hn k x)

/-- As the number of testing users `M` grows without bound, the variance regularization term
`unweightedVarianceLoss` converges to `0` (`sec:closedform`). -/
theorem tendsto_unweightedVarianceLoss_atTop {N n : ℕ} (hN : 2 ≤ N) (x : Fin n → ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ unweightedVarianceLoss (n := n) M hN x) Filter.atTop (nhds 0) := by
  have hcast : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge b
    exact ⟨N₀, fun M hM ↦ hN₀.trans (Nat.cast_le.2 hM)⟩
  have hinv : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) := by
    simp_rw [one_div]
    exact hcast.inv_tendsto_atTop
  have hmul : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ) * ∑ k : Fin N, condVar hN k x)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hinv.mul_const (∑ k : Fin N, condVar hN k x)
  simpa only [unweightedVarianceLoss_def, Finset.mul_sum] using hmul

/-- As the number of testing users `M` grows without bound, `totalLoss` converges to the pure
bias objective `biasLoss` (`sec:closedform`). -/
theorem tendsto_totalLoss_atTop {N n : ℕ} (hN : 2 ≤ N) (P b : Fin N → ℝ) (x : Fin n → ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ totalLoss (n := n) M hN P b x) Filter.atTop
      (nhds (biasLoss hN P b x)) := by
  have hsum : Filter.Tendsto (fun M : ℕ ↦ biasLoss hN P b x + unweightedVarianceLoss M hN x)
      Filter.atTop (nhds (biasLoss hN P b x)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := biasLoss hN P b x)).add (tendsto_unweightedVarianceLoss_atTop hN x)
  simpa only [totalLoss_def] using hsum

/-- Non-degenerate concrete witness (`M = 2`, `N = 3`, `n = 2`, non-uniform prior
`P = ![1/2, 1/4, 1/4]`, non-constant target `b = ![1, 1, 0]`) simultaneously satisfying
`ConvexOn`, `StrictConvexOn`, and `mnEstimator_isUniqueMin`. -/
theorem erratum_convex_and_uniqueMin_witness :
    let hN : 2 ≤ 3 := by decide
    let P : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let b : Fin 3 → ℝ := ![1, 1, 0]
    (∀ k, 0 ≤ P k) ∧ (∑ k : Fin 3, P k = 1) ∧ P 0 ≠ P 1 ∧ b 0 ≠ b 2 ∧
      ConvexOn ℝ Set.univ (totalLoss (n := 2) 2 hN P b) ∧
      StrictConvexOn ℝ Set.univ (totalLoss (n := 2) 2 hN P b) ∧
      ∀ x : Fin 2 → ℝ, x ≠ mnEstimator 2 3 2 hN P b →
        totalLoss 2 hN P b (mnEstimator 2 3 2 hN P b) < totalLoss 2 hN P b x := by
  intro hN P b
  have hP_nn : ∀ k : Fin 3, 0 ≤ P k := fun k ↦ by fin_cases k <;> simp [P]
  have hP_sum : ∑ k : Fin 3, P k = 1 := by simp [P, Fin.sum_univ_three]; norm_num
  refine ⟨hP_nn, hP_sum, by simp [P], by simp [b], totalLoss_convexOn 2 hN (by decide) hP_nn b,
    totalLoss_strictConvexOn hN (by decide) (by decide) (by decide) hP_nn hP_sum b,
    fun x hx ↦ mnEstimator_isUniqueMin hN (by decide) (by decide) (by decide) hP_nn hP_sum b x hx⟩

end BVComparisonAndWitness

end

end Papers.arxiv_2211_15743
