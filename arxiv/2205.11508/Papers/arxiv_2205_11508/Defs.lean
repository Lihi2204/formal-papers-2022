module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Dataset, Graph Laplacian, VICReg, LPP, and LDA Definitions

This module formalizes the centering, empirical covariance, graph Laplacian, multi-view /
supervised similarity relation, VICReg, Laplacian Eigenmaps, Kernel Locality Preserving
Projections, Locality Preserving Projections, and Linear Discriminant Analysis definitions of
Randall Balestriero and Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning
Recover Global and Local Spectral Embedding Methods* (`arXiv:2205.11508v1`).

## Main declarations

* `Papers.«arxiv-2205.11508».onesMatrix`, `Papers.«arxiv-2205.11508».centeringMatrix`,
  `Papers.«arxiv-2205.11508».IsColumnCentered`, `Papers.«arxiv-2205.11508».rowConstMatrix`,
  `Papers.«arxiv-2205.11508».empiricalCov`: centering projection
  $M = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^T$ and empirical covariance
  $\mathrm{Cov}(Z) = \frac{1}{N} Z^T M Z$.
* `Papers.«arxiv-2205.11508».degreeVec`, `Papers.«arxiv-2205.11508».degreeMatrix`,
  `Papers.«arxiv-2205.11508».graphLaplacian`, `Papers.«arxiv-2205.11508».multiViewDataset`,
  `Papers.«arxiv-2205.11508».multiViewRelation`, `Papers.«arxiv-2205.11508».supervisedRelation`,
  `Papers.«arxiv-2205.11508».normalizedSupervisedRelation`: graph Laplacians and multi-view /
  supervised similarity graphs.
* `Papers.«arxiv-2205.11508».vicregVarHinge`, `Papers.«arxiv-2205.11508».vicregVarSq`,
  `Papers.«arxiv-2205.11508».vicregCovLoss`, `Papers.«arxiv-2205.11508».pairwiseSqDistMatrix`,
  `Papers.«arxiv-2205.11508».vicregInvRaw`, `Papers.«arxiv-2205.11508».vicregInvLoss`,
  `Papers.«arxiv-2205.11508».vicregHingeLoss`, `Papers.«arxiv-2205.11508».vicregQuadLoss`,
  `Papers.«arxiv-2205.11508».vicregSpectralMatrix`,
  `Papers.«arxiv-2205.11508».vicregSparseAugMatrix`:
  VICReg objectives and combined Laplacian operators.
* `Papers.«arxiv-2205.11508».IsLEFeasible`, `Papers.«arxiv-2205.11508».leObjective`,
  `Papers.«arxiv-2205.11508».IsKLPPFeasible`, `Papers.«arxiv-2205.11508».klppObjective`,
  `Papers.«arxiv-2205.11508».IsLPPFeasible`, `Papers.«arxiv-2205.11508».lppObjective`,
  `Papers.«arxiv-2205.11508».classCount`, `Papers.«arxiv-2205.11508».classMean`,
  `Papers.«arxiv-2205.11508».totalScatter`, `Papers.«arxiv-2205.11508».betweenScatter`,
  `Papers.«arxiv-2205.11508».withinScatter`, `Papers.«arxiv-2205.11508».betweenScatter_posSemidef`,
  `Papers.«arxiv-2205.11508».totalScatter_eq_withinScatter_add_betweenScatter`:
  Laplacian Eigenmaps, Kernel LPP, LPP, and LDA scatter matrices.

## Source correspondence

* `content/background.tex` (`\label{sec:background}`, `\label{eq:Xprime}`, `\label{eq:VICReg}`).
* `content/vicreg.tex` (`\label{eq:VICReg_optimal}`, `\label{eq:sparse_J}`, `\label{eq:LE}`,
  `\label{eq:KLPP}`, `\label{eq:H}`).
* `content/proof.tex` (`\label{proof:vicreg_lda}`).

## Formalization notes

None in this module; see `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for
theorem-level notes.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius

/-! ### Centering Matrix and Empirical Covariance -/

/-- The `N × N` all-ones matrix $\mathbf{1}\mathbf{1}^T$. -/
def onesMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem onesMatrix_def (N : ℕ) :
    onesMatrix N = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
theorem onesMatrix_apply (N : ℕ) (i j : Fin N) :
    onesMatrix N i j = 1 := by rfl

@[simp]
theorem onesMatrix_transpose (N : ℕ) :
    (onesMatrix N)ᵀ = onesMatrix N := by
  ext i j; simp

theorem onesMatrix_isSymm (N : ℕ) :
    (onesMatrix N).IsSymm :=
  onesMatrix_transpose N

theorem onesMatrix_mul_self (N : ℕ) :
    onesMatrix N * onesMatrix N = (N : ℝ) • onesMatrix N := by
  ext i j
  simp [Matrix.mul_apply]

/-- The `N × N` centering matrix $M = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^T$. -/
noncomputable def centeringMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (N : ℝ)⁻¹ • onesMatrix N

theorem centeringMatrix_def (N : ℕ) :
    centeringMatrix N = 1 - (N : ℝ)⁻¹ • onesMatrix N := by rfl

theorem centeringMatrix_apply (N : ℕ) (i j : Fin N) :
    centeringMatrix N i j = (if i = j then 1 else 0) - (N : ℝ)⁻¹ := by
  simp [centeringMatrix, Matrix.one_apply]

@[simp]
theorem centeringMatrix_transpose (N : ℕ) :
    (centeringMatrix N)ᵀ = centeringMatrix N := by
  simp [centeringMatrix, Matrix.transpose_sub, Matrix.transpose_smul]

theorem centeringMatrix_isSymm (N : ℕ) :
    (centeringMatrix N).IsSymm :=
  centeringMatrix_transpose N

theorem centeringMatrix_mul_self {N : ℕ} (hN : 0 < N) :
    centeringMatrix N * centeringMatrix N = centeringMatrix N := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, onesMatrix_mul_self, smul_smul, smul_smul]
  have hmul : (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N : ℝ) = (N : ℝ)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hNr, mul_one]
  rw [hmul, sub_self, sub_zero]

theorem centeringMatrix_mul_onesMatrix {N : ℕ} (hN : 0 < N) :
    centeringMatrix N * onesMatrix N = 0 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, onesMatrix_mul_self,
    smul_smul, inv_mul_cancel₀ hNr, one_smul, sub_self]

theorem onesMatrix_mul_centeringMatrix {N : ℕ} (hN : 0 < N) :
    onesMatrix N * centeringMatrix N = 0 := by
  rw [← centeringMatrix_transpose N, ← onesMatrix_transpose N, ← Matrix.transpose_mul,
    centeringMatrix_mul_onesMatrix hN, Matrix.transpose_zero]

/-- A matrix `Z : Matrix (Fin N) (Fin K) ℝ` is column-centered when every column sums to zero
($\mathbf{1}^T Z = 0$). -/
def IsColumnCentered {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) : Prop :=
  ∀ k : Fin K, ∑ i : Fin N, Z i k = 0

@[simp]
theorem isColumnCentered_iff {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    IsColumnCentered Z ↔ ∀ k : Fin K, ∑ i : Fin N, Z i k = 0 := by rfl

theorem isColumnCentered_centeringMatrix_mul {N K : ℕ} (hN : 0 < N)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    IsColumnCentered (centeringMatrix N * Z) := by
  intro k
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmat : centeringMatrix N * Z = Z - (N : ℝ)⁻¹ • (onesMatrix N * Z) := by
    rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  calc ∑ i : Fin N, (centeringMatrix N * Z) i k
      = ∑ i : Fin N, (Z i k - (N : ℝ)⁻¹ * ∑ m : Fin N, Z m k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hmat]
          simp [Matrix.mul_apply]
    _ = (∑ i : Fin N, Z i k) - (N : ℝ) * ((N : ℝ)⁻¹ * ∑ m : Fin N, Z m k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    _ = 0 := by
          rw [← mul_assoc, mul_inv_cancel₀ hNr, one_mul, sub_self]

theorem centeringMatrix_mul_eq_self_of_isColumnCentered {N K : ℕ}
    {Z : Matrix (Fin N) (Fin K) ℝ} (hZ : IsColumnCentered Z) :
    centeringMatrix N * Z = Z := by
  have hmat : centeringMatrix N * Z = Z - (N : ℝ)⁻¹ • (onesMatrix N * Z) := by
    rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [hmat]
  ext i k
  simp [Matrix.mul_apply, hZ k]

/-- Constant-row matrix $\mathbf{1} b^T$ repeating a row vector `b : Fin K → ℝ` across `N` rows. -/
def rowConstMatrix (N : ℕ) {K : ℕ} (b : Fin K → ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun _ k ↦ b k

@[simp]
theorem rowConstMatrix_apply (N : ℕ) {K : ℕ} (b : Fin K → ℝ) (i : Fin N) (k : Fin K) :
    rowConstMatrix N b i k = b k := by rfl

theorem centeringMatrix_mul_rowConstMatrix {N K : ℕ} (hN : 0 < N) (b : Fin K → ℝ) :
    centeringMatrix N * rowConstMatrix N b = 0 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmat :
      centeringMatrix N * rowConstMatrix N b =
        rowConstMatrix N b - (N : ℝ)⁻¹ • (onesMatrix N * rowConstMatrix N b) := by
    rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [hmat]
  ext i k
  simp [Matrix.mul_apply, Finset.card_univ, hNr]

/-- The empirical (uncorrected) `K × K` sample covariance matrix
$\mathrm{Cov}(Z) = \frac{1}{N} Z^T M Z$. -/
noncomputable def empiricalCov {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (N : ℝ)⁻¹ • (Zᵀ * centeringMatrix N * Z)

theorem empiricalCov_def {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    empiricalCov Z = (N : ℝ)⁻¹ • (Zᵀ * centeringMatrix N * Z) := by rfl

@[simp]
theorem empiricalCov_transpose {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    (empiricalCov Z)ᵀ = empiricalCov Z := by
  simp [empiricalCov, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem empiricalCov_isSymm {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    (empiricalCov Z).IsSymm :=
  empiricalCov_transpose Z

theorem empiricalCov_eq_centered_gram {N K : ℕ} (hN : 0 < N)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    empiricalCov Z = (N : ℝ)⁻¹ • ((centeringMatrix N * Z)ᵀ * (centeringMatrix N * Z)) := by
  rw [empiricalCov_def, Matrix.transpose_mul, centeringMatrix_transpose]
  congr 1
  calc Zᵀ * centeringMatrix N * Z
      = Zᵀ * (centeringMatrix N * centeringMatrix N) * Z := by rw [centeringMatrix_mul_self hN]
    _ = Zᵀ * centeringMatrix N * (centeringMatrix N * Z) := by simp [Matrix.mul_assoc]

theorem empiricalCov_posSemidef {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    (empiricalCov Z).PosSemidef := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hz : empiricalCov Z = 0 := by
      rw [empiricalCov_def]; norm_num
    rw [hz]
    exact Matrix.PosSemidef.zero
  · rw [empiricalCov_eq_centered_gram hN]
    have hct : (centeringMatrix N * Z)ᵀ = (centeringMatrix N * Z)ᴴ := by
      ext i j; simp
    rw [hct]
    exact (Matrix.posSemidef_conjTranspose_mul_self (centeringMatrix N * Z)).smul (by positivity)

theorem empiricalCov_diag_nonneg {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) (k : Fin K) :
    0 ≤ empiricalCov Z k k :=
  (empiricalCov_posSemidef Z).diag_nonneg

theorem empiricalCov_add_rowConstMatrix {N K : ℕ} (hN : 0 < N)
    (Z : Matrix (Fin N) (Fin K) ℝ) (b : Fin K → ℝ) :
    empiricalCov (Z + rowConstMatrix N b) = empiricalCov Z := by
  have hadd : centeringMatrix N * (Z + rowConstMatrix N b) = centeringMatrix N * Z := by
    rw [Matrix.mul_add, centeringMatrix_mul_rowConstMatrix hN, add_zero]
  rw [empiricalCov_eq_centered_gram hN, empiricalCov_eq_centered_gram hN, hadd]

/-! ### Graph Degree Matrix, Graph Laplacian, Multi-View & Supervised Graphs -/

/-- Row-sum degree vector $d_i = \sum_j G_{i,j}$ of a relation matrix `G`. -/
def degreeVec {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  fun i ↦ ∑ j : Fin N, G i j

@[simp]
theorem degreeVec_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    degreeVec G i = ∑ j : Fin N, G i j := by rfl

/-- Diagonal degree matrix $D = \mathrm{diag}(G \mathbf{1})$ of a relation matrix `G`. -/
def degreeMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (degreeVec G)

theorem degreeMatrix_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    degreeMatrix G = Matrix.diagonal (degreeVec G) := by rfl

@[simp]
theorem degreeMatrix_apply_same {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    degreeMatrix G i i = ∑ j : Fin N, G i j := by
  simp [degreeMatrix]

@[simp]
theorem degreeMatrix_transpose {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    (degreeMatrix G)ᵀ = degreeMatrix G := by
  simp [degreeMatrix]

/-- Unnormalized graph Laplacian matrix $L = D - G$. -/
def graphLaplacian {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  degreeMatrix G - G

theorem graphLaplacian_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    graphLaplacian G = degreeMatrix G - G := by rfl

theorem graphLaplacian_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    graphLaplacian G i j = degreeMatrix G i j - G i j := by rfl

theorem graphLaplacian_isSymm {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    (graphLaplacian G).IsSymm := by
  rw [Matrix.IsSymm, graphLaplacian_def, Matrix.transpose_sub, degreeMatrix_transpose, hG.eq]

theorem graphLaplacian_row_sum {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, graphLaplacian G i j = 0 := by
  simp [graphLaplacian, degreeMatrix, Matrix.diagonal_apply]

theorem graphLaplacian_mul_onesMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    graphLaplacian G * onesMatrix N = 0 := by
  ext i j
  simp [Matrix.mul_apply, graphLaplacian_row_sum]

theorem onesMatrix_mul_graphLaplacian {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    onesMatrix N * graphLaplacian G = 0 := by
  rw [← onesMatrix_transpose N, ← (graphLaplacian_isSymm hG).eq, ← Matrix.transpose_mul,
    graphLaplacian_mul_onesMatrix, Matrix.transpose_zero]

theorem centeringMatrix_mul_graphLaplacian {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) :
    centeringMatrix N * graphLaplacian G = graphLaplacian G := by
  rw [centeringMatrix_def, sub_mul, one_mul, smul_mul_assoc, onesMatrix_mul_graphLaplacian hG,
    smul_zero, sub_zero]

theorem graphLaplacian_mul_centeringMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    graphLaplacian G * centeringMatrix N = graphLaplacian G := by
  rw [centeringMatrix_def, mul_sub, mul_one, mul_smul_comm, graphLaplacian_mul_onesMatrix,
    smul_zero, sub_zero]

/-- Multi-view stacked dataset $X = [\mathrm{View}_1(X')^T, \dots, \mathrm{View}_V(X')^T]^T$
(`eq:Xprime`, indexed on `Fin (V * N')` via `finProdFinEquiv`). -/
def multiViewDataset {V N' D : ℕ}
    (views : Fin V → Matrix (Fin N') (Fin D) ℝ) : Matrix (Fin (V * N')) (Fin D) ℝ :=
  Matrix.of fun idx d ↦
    let p := finProdFinEquiv.symm idx
    views p.1 p.2 d

/-- Multi-view unweighted positive-pair relation matrix connecting distinct views `(v, n)` and
`(v', n)` of the same underlying sample `n` (`content/background.tex`, lines 8–16). -/
def multiViewRelation (V N' : ℕ) : Matrix (Fin (V * N')) (Fin (V * N')) ℝ :=
  Matrix.of fun i j ↦
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    if pi.2 = pj.2 ∧ pi.1 ≠ pj.1 then 1 else 0

theorem multiViewRelation_isSymm (V N' : ℕ) :
    (multiViewRelation V N').IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, multiViewRelation, Matrix.of_apply]
  exact if_congr (and_congr eq_comm ne_comm) rfl rfl

/-- Supervised relation matrix $(G_s)_{i,j} = \mathbf{1}_{y_i = y_j}\mathbf{1}_{i \neq j}$
(`eq:H`, `content/vicreg.tex`). -/
def supervisedRelation {N C : ℕ} (y : Fin N → Fin C) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if y i = y j ∧ i ≠ j then 1 else 0

@[simp]
theorem supervisedRelation_apply {N C : ℕ} (y : Fin N → Fin C) (i j : Fin N) :
    supervisedRelation y i j = if y i = y j ∧ i ≠ j then 1 else 0 := by rfl

theorem supervisedRelation_isSymm {N C : ℕ} (y : Fin N → Fin C) :
    (supervisedRelation y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, supervisedRelation_apply]
  exact if_congr (and_congr eq_comm ne_comm) rfl rfl

/-- Cardinality $N_c = |\{i : y_i = c\}|$ of class `c`. -/
def classCount {N C : ℕ} (y : Fin N → Fin C) (c : Fin C) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ y i = c).card

theorem classCount_def {N C : ℕ} (y : Fin N → Fin C) (c : Fin C) :
    classCount y c = (Finset.univ.filter fun i : Fin N ↦ y i = c).card := by rfl

/-- Class-normalized supervised relation matrix $(\widetilde{G}_s)_{i,j} = \frac{1}{N_{y_i}}
\mathbf{1}_{y_i = y_j}$ with unit row sums on inhabited classes (`content/proof.tex`, line 432). -/
noncomputable def normalizedSupervisedRelation {N C : ℕ} (y : Fin N → Fin C) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if y i = y j then (classCount y (y i) : ℝ)⁻¹ else 0

@[simp]
theorem normalizedSupervisedRelation_apply {N C : ℕ} (y : Fin N → Fin C) (i j : Fin N) :
    normalizedSupervisedRelation y i j =
      if y i = y j then (classCount y (y i) : ℝ)⁻¹ else 0 := by rfl

theorem normalizedSupervisedRelation_isSymm {N C : ℕ} (y : Fin N → Fin C) :
    (normalizedSupervisedRelation y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, normalizedSupervisedRelation_apply]
  split_ifs with h1 h2 h2
  · rw [h2]
  · exact absurd h1.symm h2
  · exact absurd (Eq.symm h2) h1
  · rfl

/-! ### VICReg, Laplacian Eigenmaps, LPP, and LDA Objectives -/

/-- Original hinge variance term $\sum_{k=1}^K \max(0, 1 - \sqrt{\mathrm{Cov}(Z)_{k,k}})$ in
`\label{eq:VICReg}`. -/
noncomputable def vicregVarHinge {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  ∑ k : Fin K, max 0 (1 - Real.sqrt (empiricalCov Z k k))

theorem vicregVarHinge_def {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregVarHinge Z = ∑ k : Fin K, max 0 (1 - Real.sqrt (empiricalCov Z k k)) := by rfl

/-- Quadratic variance term $\sum_{k=1}^K (1 - \mathrm{Cov}(Z)_{k,k})^2$ used in Section 3.1
(`content/vicreg.tex`, lines 15 and 36). -/
noncomputable def vicregVarSq {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  ∑ k : Fin K, (1 - empiricalCov Z k k) ^ 2

theorem vicregVarSq_def {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregVarSq Z = ∑ k : Fin K, (1 - empiricalCov Z k k) ^ 2 := by rfl

/-- Off-diagonal covariance decorrelation term
$\sum_{k=1}^K \sum_{j \neq k} \mathrm{Cov}(Z)_{k,j}^2$ in `\label{eq:VICReg}`. -/
noncomputable def vicregCovLoss {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, (empiricalCov Z k j) ^ 2

theorem vicregCovLoss_def {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregCovLoss Z = ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, (empiricalCov Z k j) ^ 2 := by rfl

/-- Matrix of pairwise squared Euclidean distances $D_{i,j} = \|Z_{i,\cdot} - Z_{j,\cdot}\|_2^2$
between rows of `Z`. -/
def pairwiseSqDistMatrix {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin K, (Z i k - Z j k) ^ 2

@[simp]
theorem pairwiseSqDistMatrix_apply {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) (i j : Fin N) :
    pairwiseSqDistMatrix Z i j = ∑ k : Fin K, (Z i k - Z j k) ^ 2 := by rfl

/-- Every diagonal entry of `pairwiseSqDistMatrix Z` vanishes. -/
theorem pairwiseSqDistMatrix_self {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) (i : Fin N) :
    pairwiseSqDistMatrix Z i i = 0 := by
  simp

theorem pairwiseSqDistMatrix_isSymm {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    (pairwiseSqDistMatrix Z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, pairwiseSqDistMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Unscaled pairwise invariance sum $\sum_{i,j} G_{i,j} \|Z_{i,\cdot} - Z_{j,\cdot}\|_2^2$ in
`\label{eq:VICReg_trace}`. -/
def vicregInvRaw {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, G i j * pairwiseSqDistMatrix Z i j

theorem vicregInvRaw_def {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregInvRaw G Z = ∑ i : Fin N, ∑ j : Fin N, G i j * pairwiseSqDistMatrix Z i j := by rfl

/-- Normalized invariance loss $\frac{1}{N} \sum_{i,j} G_{i,j} \|Z_{i,\cdot} - Z_{j,\cdot}\|_2^2$
weighted by `1 / N`. -/
noncomputable def vicregInvLoss {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  (N : ℝ)⁻¹ * vicregInvRaw G Z

theorem vicregInvLoss_def {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregInvLoss G Z = (N : ℝ)⁻¹ * vicregInvRaw G Z := by rfl

/-- The full hinge-variance VICReg loss (`\label{eq:VICReg}`). -/
noncomputable def vicregHingeLoss {N K : ℕ} (α β γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  α * vicregVarHinge Z + β * vicregCovLoss Z + γ * vicregInvLoss G Z

theorem vicregHingeLoss_def {N K : ℕ} (α β γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregHingeLoss α β γ G Z =
      α * vicregVarHinge Z + β * vicregCovLoss Z + γ * vicregInvLoss G Z := by rfl

/-- The quadratic-variance VICReg loss (`content/vicreg.tex`, lines 15, 36, and Theorem 1). -/
noncomputable def vicregQuadLoss {N K : ℕ} (α β γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  α * vicregVarSq Z + β * vicregCovLoss Z + γ * vicregInvLoss G Z

theorem vicregQuadLoss_def {N K : ℕ} (α β γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregQuadLoss α β γ G Z =
      α * vicregVarSq Z + β * vicregCovLoss Z + γ * vicregInvLoss G Z := by rfl

/-- Combined complete-graph and SSL-graph spectral operator
$(I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^T) - \frac{\gamma}{\alpha}(D - G)$
(`\label{eq:VICReg_optimal}`). -/
noncomputable def vicregSpectralMatrix {N : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  centeringMatrix N - (γ / α) • graphLaplacian G

theorem vicregSpectralMatrix_def {N : ℕ} (α γ : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) :
    vicregSpectralMatrix α γ G = centeringMatrix N - (γ / α) • graphLaplacian G := by rfl

theorem vicregSpectralMatrix_isSymm {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) :
    (vicregSpectralMatrix α γ G).IsSymm := by
  rw [Matrix.IsSymm, vicregSpectralMatrix_def, Matrix.transpose_sub, centeringMatrix_transpose,
    Matrix.transpose_smul, (graphLaplacian_isSymm hG).eq]

/-- Sparse symmetric `(N + 1) × (N + 1)` augmented matrix
$\begin{pmatrix} 0 & \mathbf{1}^T \\ \mathbf{1} & I_N - \frac{\gamma}{\alpha} L \end{pmatrix}$
(`\label{eq:sparse_J}`, indexed on `Unit ⊕ Fin N`). -/
noncomputable def vicregSparseAugMatrix {N : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Unit ⊕ Fin N) (Unit ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
    (1 - (γ / α) • graphLaplacian G)

theorem vicregSparseAugMatrix_def {N : ℕ} (α γ : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) :
    vicregSparseAugMatrix α γ G =
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (1 - (γ / α) • graphLaplacian G) := by rfl

/-- Feasibility for Laplacian Eigenmaps (`\label{eq:LE}`): column-centered embeddings satisfying
$Z^T D Z = I_K$ (excluding the constant zero-eigenvalue mode $\mathbf{1}$). -/
def IsLEFeasible {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) : Prop :=
  IsColumnCentered Z ∧ Zᵀ * degreeMatrix G * Z = 1

@[simp]
theorem isLEFeasible_iff {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    IsLEFeasible G Z ↔ IsColumnCentered Z ∧ Zᵀ * degreeMatrix G * Z = 1 := by rfl

/-- Dirichlet trace objective $\mathrm{Tr}(Z^T (D - G) Z)$ of Laplacian Eigenmaps
(`\label{eq:LE}`). -/
def leObjective {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  (Zᵀ * graphLaplacian G * Z).trace

theorem leObjective_def {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    leObjective G Z = (Zᵀ * graphLaplacian G * Z).trace := by rfl

/-- Feasibility for Kernel Locality Preserving Projections (`\label{eq:KLPP}`). -/
def IsKLPPFeasible {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) : Prop :=
  IsColumnCentered (Φ * W) ∧ Wᵀ * Φᵀ * degreeMatrix G * Φ * W = 1

@[simp]
theorem isKLPPFeasible_iff {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) :
    IsKLPPFeasible G Φ W ↔ IsColumnCentered (Φ * W) ∧ Wᵀ * Φᵀ * degreeMatrix G * Φ * W = 1 := by
  rfl

/-- Trace objective $\mathrm{Tr}(W^T \Phi^T (D - G) \Phi W)$ of Kernel LPP (`\label{eq:KLPP}`). -/
def klppObjective {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) : ℝ :=
  (Wᵀ * Φᵀ * graphLaplacian G * Φ * W).trace

theorem klppObjective_def {N S K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin S) ℝ) (W : Matrix (Fin S) (Fin K) ℝ) :
    klppObjective G Φ W = (Wᵀ * Φᵀ * graphLaplacian G * Φ * W).trace := by rfl

/-- Feasibility $W^T X^T D X W = I_K$ for linear Locality Preserving Projections (LPP). -/
def IsLPPFeasible {N D K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) (W : Matrix (Fin D) (Fin K) ℝ) : Prop :=
  Wᵀ * Xᵀ * degreeMatrix G * X * W = 1

@[simp]
theorem isLPPFeasible_iff {N D K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) (W : Matrix (Fin D) (Fin K) ℝ) :
    IsLPPFeasible G X W ↔ Wᵀ * Xᵀ * degreeMatrix G * X * W = 1 := by rfl

/-- Trace objective $\mathrm{Tr}(W^T X^T (D - G) X W)$ of linear LPP. -/
def lppObjective {N D K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) (W : Matrix (Fin D) (Fin K) ℝ) : ℝ :=
  (Wᵀ * Xᵀ * graphLaplacian G * X * W).trace

theorem lppObjective_def {N D K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) (W : Matrix (Fin D) (Fin K) ℝ) :
    lppObjective G X W = (Wᵀ * Xᵀ * graphLaplacian G * X * W).trace := by rfl

/-- Empirical mean $\mu_c = \frac{1}{N_c} \sum_{y_i = c} x_i \in \mathbb{R}^D$ of class `c`. -/
noncomputable def classMean {N D C : ℕ} (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ)
    (c : Fin C) : Fin D → ℝ :=
  fun d ↦ (classCount y c : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ y i = c), X i d

@[simp]
theorem classMean_apply {N D C : ℕ} (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ)
    (c : Fin C) (d : Fin D) :
    classMean y X c d =
      (classCount y c : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ y i = c), X i d := by rfl

/-- Total scatter matrix $\Sigma_t = \frac{1}{N} X^T X$ for centered inputs `X`
(`content/proof.tex`, line 430). -/
noncomputable def totalScatter {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  (N : ℝ)⁻¹ • (Xᵀ * X)

theorem totalScatter_def {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) :
    totalScatter X = (N : ℝ)⁻¹ • (Xᵀ * X) := by rfl

/-- Between-class scatter matrix $\Sigma_b = \sum_{c=1}^C \frac{N_c}{N} \mu_c \mu_c^T$
(`content/proof.tex`, line 435). -/
noncomputable def betweenScatter {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  ∑ c : Fin C, ((classCount y c : ℝ) / (N : ℝ)) •
    Matrix.vecMulVec (classMean y X c) (classMean y X c)

theorem betweenScatter_def {N D C : ℕ} (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ) :
    betweenScatter y X =
      ∑ c : Fin C, ((classCount y c : ℝ) / (N : ℝ)) •
        Matrix.vecMulVec (classMean y X c) (classMean y X c) := by rfl

/-- Within-class scatter matrix $\Sigma_w = \Sigma_t - \Sigma_b$ (`content/proof.tex`, line 437). -/
noncomputable def withinScatter {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  totalScatter X - betweenScatter y X

theorem withinScatter_def {N D C : ℕ} (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ) :
    withinScatter y X = totalScatter X - betweenScatter y X := by rfl

/-- `betweenScatter y X` is symmetric positive semidefinite. -/
theorem betweenScatter_posSemidef {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) : (betweenScatter y X).PosSemidef := by
  rw [betweenScatter_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun c _ ↦ ?_
  have hcoef : 0 ≤ (classCount y c : ℝ) / (N : ℝ) := by positivity
  let μ := classMean y X c
  have hvec : Matrix.vecMulVec μ μ =
      Matrix.replicateCol (Fin 1) μ * (Matrix.replicateCol (Fin 1) μ)ᴴ := by
    ext d₁ d₂; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hvec]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul hcoef

/-- Total scatter decomposes into within-class scatter plus between-class scatter. -/
theorem totalScatter_eq_withinScatter_add_betweenScatter {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) :
    totalScatter X = withinScatter y X + betweenScatter y X := by
  rw [withinScatter_def, sub_add_cancel]

end Papers.arxiv_2205_11508
