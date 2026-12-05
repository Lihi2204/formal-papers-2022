module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Quan Gan, David Wipf, Gesine
   Reinert, Junchi Yan, Mihai Cucuringu, "GNNRank: Learning Global Rankings from Pairwise
   Comparisons via Directed Graph Neural Networks", arXiv:2202.00211 (v1),
   https://arxiv.org/abs/2202.00211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Pairwise Comparison Matrices, SerialRank Similarity, Upset Losses, and Kendall's Tau

This module formalizes the pairwise comparison matrices, the SerialRank similarity matrix, the
trainable and evaluation upset loss objectives, the score transformations, the score-to-ranking
correspondence, and the Kendall's $\tau$ rank-correlation evaluation from Sections 3.1–3.3 of
Yixuan He, Quan Gan, David Wipf, Gesine Reinert, Junchi Yan, and Mihai Cucuringu, *"GNNRank:
Learning Global Rankings from Pairwise Comparisons via Directed Graph Neural Networks"*
(`arXiv:2202.00211v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Comparison matrices and support count**:
  `Papers.arxiv_2202_00211.skewComparisonMatrix`,
  `Papers.arxiv_2202_00211.nonzeroEntryCount`,
  `Papers.arxiv_2202_00211.scoreDiffMatrix`,
  `Papers.arxiv_2202_00211.signMatrix`.
- **Binary comparison and SerialRank similarity matrices**:
  `Papers.arxiv_2202_00211.binaryComparisonMatrix`,
  `Papers.arxiv_2202_00211.serialRankSimilarity`,
  `Papers.arxiv_2202_00211.serialRankSimilarity_isSymm`,
  `Papers.arxiv_2202_00211.serialRankSimilarity_isHermitian`,
  `Papers.arxiv_2202_00211.serialRankSimilarity_posSemidef`,
  `Papers.arxiv_2202_00211.serialRankSimilarity_nonneg`,
  `Papers.arxiv_2202_00211.serialRankSimilarity_le_natCast`,
  `Papers.arxiv_2202_00211.half_natCast_le_serialRankSimilarity_diag`,
  `Papers.arxiv_2202_00211.serialRankSimilarity_eq_count_formula`.
- **Naive, ratio, margin, and simple upset losses**:
  `Papers.arxiv_2202_00211.upsetNaiveLoss`,
  `Papers.arxiv_2202_00211.upsetNaiveLoss_nonneg`,
  `Papers.arxiv_2202_00211.upsetNaiveLoss_le_one`,
  `Papers.arxiv_2202_00211.upsetNaiveLoss_eq_zero_of_sign_eq`,
  `Papers.arxiv_2202_00211.normComparisonMatrix`,
  `Papers.arxiv_2202_00211.scoreRatioMatrix`,
  `Papers.arxiv_2202_00211.maskedScoreRatioMatrix`,
  `Papers.arxiv_2202_00211.frobeniusNormSq`,
  `Papers.arxiv_2202_00211.upsetRatioLoss`,
  `Papers.arxiv_2202_00211.upsetRatioLoss_nonneg`,
  `Papers.arxiv_2202_00211.abs_normComparisonMatrix_le_one`,
  `Papers.arxiv_2202_00211.nonzeroEntryCount_normComparisonMatrix_eq`,
  `Papers.arxiv_2202_00211.upsetMarginLoss` (using canonical `Real.relu`),
  `Papers.arxiv_2202_00211.upsetMarginLoss_nonneg`,
  `Papers.arxiv_2202_00211.upsetSimpleLoss`,
  `Papers.arxiv_2202_00211.upsetSimpleLoss_nonneg`,
  `Papers.arxiv_2202_00211.upsetSimpleLoss_const`,
  `Papers.arxiv_2202_00211.upsetNaiveLoss_le_upsetSimpleLoss`.
- **Unit-sphere score transformation** (alongside Mathlib's `Real.sigmoid`):
  `Papers.arxiv_2202_00211.unitSphereScoreTransform`,
  `Papers.arxiv_2202_00211.unitSphereScoreTransform_mem_Icc_of_norm_le_one`.
- **Induced global rankings and Kendall's $\tau$**:
  `Papers.arxiv_2202_00211.IsInducedRanking`,
  `Papers.arxiv_2202_00211.IsStrictInducedRanking`,
  `Papers.arxiv_2202_00211.exists_isInducedRanking`,
  `Papers.arxiv_2202_00211.eq_of_isInducedRanking_of_injective`,
  `Papers.arxiv_2202_00211.permKendallTau`,
  `Papers.arxiv_2202_00211.neg_one_le_permKendallTau`,
  `Papers.arxiv_2202_00211.permKendallTau_le_one`,
  `Papers.arxiv_2202_00211.kendallUStat_perm_eq_one_sub`,
  `Papers.arxiv_2202_00211.kendallUStat_perm_eq_permKendallTau`.

## Source correspondence

Corresponds to `icml_arxiv.tex` (Sections 3.1–3.3 and Figure 1):
- Section 3.1 (line 238) and Figure 1: `IsInducedRanking`, `IsStrictInducedRanking`,
  `exists_isInducedRanking`, `eq_of_isInducedRanking_of_injective`.
- Section 3.2 (lines 245, 253–254): `binaryComparisonMatrix`, `serialRankSimilarity`,
  `serialRankSimilarity_isSymm`, `serialRankSimilarity_isHermitian`,
  `serialRankSimilarity_posSemidef`, `serialRankSimilarity_nonneg`,
  `serialRankSimilarity_le_natCast`, `half_natCast_le_serialRankSimilarity_diag`,
  `serialRankSimilarity_eq_count_formula`.
- Section 3.3, Eq. (1) (, lines 262–273): `skewComparisonMatrix`,
  `nonzeroEntryCount`, `scoreDiffMatrix`, `signMatrix`, `upsetNaiveLoss`,
  `upsetNaiveLoss_nonneg`, `upsetNaiveLoss_le_one`, `upsetNaiveLoss_eq_zero_of_sign_eq`.
- Section 3.3, Eq. (2) (, lines 276–288): `normComparisonMatrix`,
  `scoreRatioMatrix`, `maskedScoreRatioMatrix`, `frobeniusNormSq`, `upsetRatioLoss`,
  `upsetRatioLoss_nonneg`, `abs_normComparisonMatrix_le_one`,
  `nonzeroEntryCount_normComparisonMatrix_eq`.
- Section 3.3 (line 290): `unitSphereScoreTransform`,
  `unitSphereScoreTransform_mem_Icc_of_norm_le_one` (with `Real.sigmoid` from Mathlib).
- Section 3.3, Eq. (3) (, lines 292–299): `upsetMarginLoss`,
  `upsetMarginLoss_nonneg`, `upsetMarginLoss_eq_zero_of_margin` (using `Real.relu`).
- Section 3.3, Eq. (4) (, lines 302–310): `upsetSimpleLoss`,
  `upsetSimpleLoss_nonneg`, `upsetSimpleLoss_const`, `upsetNaiveLoss_le_upsetSimpleLoss`.
- Section 3.3 (line 311): `permKendallTau`, `neg_one_le_permKendallTau`, `permKendallTau_le_one`,
  `kendallUStat_perm_eq_one_sub`, `kendallUStat_perm_eq_permKendallTau`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2202_00211

private lemma cast_card_filter_univ {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ x : α, if p x then (1 : ℝ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

private lemma sum_fin_prod {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ p : Fin n × Fin n, f p.1 p.2 :=
  (Fintype.sum_prod_type (f := fun p : Fin n × Fin n ↦ f p.1 p.2)).symm

section ComparisonMatrices

variable {n : ℕ}

/-- The skew-symmetric pairwise comparison matrix $\mathbf{M}' = \mathbf{A} - \mathbf{A}^\top$
associated with an adjacency matrix $\mathbf{A} \in \mathbb{R}^{n \times n}$. -/
def skewComparisonMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A - Aᵀ

/-- Definitional unfolding of `skewComparisonMatrix`. -/
theorem skewComparisonMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    skewComparisonMatrix A = A - Aᵀ := rfl

@[simp, grind =]
theorem skewComparisonMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    skewComparisonMatrix A i j = A i j - A j i := rfl

/-- `skewComparisonMatrix A` is skew-symmetric. -/
theorem skewComparisonMatrix_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    (skewComparisonMatrix A)ᵀ = -skewComparisonMatrix A := by
  ext i j
  simp [neg_sub]

/-- Diagonal entries of `skewComparisonMatrix A` vanish. -/
theorem skewComparisonMatrix_diag (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    skewComparisonMatrix A i i = 0 := by
  simp

/-- The number $t(\mathbf{M}) = |\{(i, j) : \mathbf{M}_{i,j} \neq 0\}|$ of nonzero entries of a
matrix $\mathbf{M} \in \mathbb{R}^{n \times n}$. -/
noncomputable def nonzeroEntryCount (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ M p.1 p.2 ≠ 0).card

/-- Definitional unfolding of `nonzeroEntryCount`. -/
theorem nonzeroEntryCount_def (M : Matrix (Fin n) (Fin n) ℝ) :
    nonzeroEntryCount M = (Finset.univ.filter fun p : Fin n × Fin n ↦ M p.1 p.2 ≠ 0).card := rfl

/-- The number of nonzero entries of an $n \times n$ matrix is at most $n^2$. -/
theorem nonzeroEntryCount_le_sq (M : Matrix (Fin n) (Fin n) ℝ) :
    nonzeroEntryCount M ≤ n * n := by
  classical
  rw [nonzeroEntryCount_def]
  calc
    (Finset.univ.filter fun p : Fin n × Fin n ↦ M p.1 p.2 ≠ 0).card
        ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp

/-- A matrix has a positive nonzero entry count if and only if some entry is nonzero. -/
theorem nonzeroEntryCount_pos_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    0 < nonzeroEntryCount M ↔ ∃ i j : Fin n, M i j ≠ 0 := by
  classical
  rw [nonzeroEntryCount_def, Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- A matrix has zero nonzero entry count if and only if all its entries vanish. -/
theorem nonzeroEntryCount_eq_zero_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    nonzeroEntryCount M = 0 ↔ ∀ i j : Fin n, M i j = 0 := by
  classical
  rw [nonzeroEntryCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- The pairwise score difference matrix $\mathbf{T}'_{i,j} = r_i - r_j$ induced by a score
vector $\mathbf{r} \in \mathbb{R}^n$. -/
def scoreDiffMatrix (r : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ r i - r j

/-- Definitional unfolding of `scoreDiffMatrix`. -/
theorem scoreDiffMatrix_def (r : Fin n → ℝ) :
    scoreDiffMatrix r = Matrix.of fun i j ↦ r i - r j := rfl

@[simp, grind =]
theorem scoreDiffMatrix_apply (r : Fin n → ℝ) (i j : Fin n) :
    scoreDiffMatrix r i j = r i - r j := rfl

/-- `scoreDiffMatrix r` is skew-symmetric. -/
theorem scoreDiffMatrix_transpose (r : Fin n → ℝ) :
    (scoreDiffMatrix r)ᵀ = -scoreDiffMatrix r := by
  ext i j
  simp [neg_sub]

/-- Diagonal entries of `scoreDiffMatrix r` vanish. -/
theorem scoreDiffMatrix_diag (r : Fin n → ℝ) (i : Fin n) :
    scoreDiffMatrix r i i = 0 := by
  simp

/-- A constant score vector induces the zero score difference matrix. -/
@[simp]
theorem scoreDiffMatrix_const (c : ℝ) :
    scoreDiffMatrix (fun _ : Fin n ↦ c) = 0 := by
  ext i j
  simp

/-- Elementwise sign matrix $\mathrm{sign}(\mathbf{M})_{i,j} = \mathrm{sign}(\mathbf{M}_{i,j})$. -/
noncomputable def signMatrix (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.map Real.sign

/-- Definitional unfolding of `signMatrix`. -/
theorem signMatrix_def (M : Matrix (Fin n) (Fin n) ℝ) :
    signMatrix M = M.map Real.sign := rfl

@[simp, grind =]
theorem signMatrix_apply (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    signMatrix M i j = Real.sign (M i j) := rfl

/-- Every entry of `signMatrix M` has absolute value at most `1`. -/
theorem abs_signMatrix_le_one (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |signMatrix M i j| ≤ 1 := by
  rw [signMatrix_apply]
  rcases Real.sign_apply_eq (M i j) with h | h | h <;> rw [h] <;> norm_num

end ComparisonMatrices

section SerialRank

variable {n : ℕ}

/-- The binary comparison matrix $\mathbf{C}$ with entries
$\mathbf{C}_{i,j} = \mathrm{sign}(\mathbf{A}_{i,j} - \mathbf{A}_{j,i})$. -/
noncomputable def binaryComparisonMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sign (A i j - A j i)

/-- Definitional unfolding of `binaryComparisonMatrix`. -/
theorem binaryComparisonMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    binaryComparisonMatrix A = Matrix.of fun i j ↦ Real.sign (A i j - A j i) := rfl

@[simp, grind =]
theorem binaryComparisonMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    binaryComparisonMatrix A i j = Real.sign (A i j - A j i) := rfl

/-- `binaryComparisonMatrix A` coincides with `signMatrix (skewComparisonMatrix A)`. -/
theorem binaryComparisonMatrix_eq_signMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    binaryComparisonMatrix A = signMatrix (skewComparisonMatrix A) := by
  ext i j
  rfl

/-- `binaryComparisonMatrix A` is skew-symmetric. -/
theorem binaryComparisonMatrix_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    (binaryComparisonMatrix A)ᵀ = -binaryComparisonMatrix A := by
  ext i j
  change Real.sign (A j i - A i j) = -Real.sign (A i j - A j i)
  rw [show A j i - A i j = -(A i j - A j i) by ring, Real.sign_neg]

/-- Diagonal entries of `binaryComparisonMatrix A` vanish. -/
theorem binaryComparisonMatrix_diag (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    binaryComparisonMatrix A i i = 0 := by
  simp

/-- Every entry of `binaryComparisonMatrix A` lies in $\{-1, 0, 1\}$. -/
theorem binaryComparisonMatrix_mem_values (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    binaryComparisonMatrix A i j = -1 ∨ binaryComparisonMatrix A i j = 0 ∨
      binaryComparisonMatrix A i j = 1 :=
  Real.sign_apply_eq (A i j - A j i)

/-- Every entry of `binaryComparisonMatrix A` has absolute value at most `1`. -/
theorem abs_binaryComparisonMatrix_le_one (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |binaryComparisonMatrix A i j| ≤ 1 := by
  rcases binaryComparisonMatrix_mem_values A i j with h | h | h <;> rw [h] <;> norm_num

/-- The SerialRank similarity matrix
$\mathbf{S}' = \frac{1}{2}(n\mathbf{1}\mathbf{1}^\top + \mathbf{C}\mathbf{C}^\top)$,
where $\mathbf{C}$ is `binaryComparisonMatrix A`. -/
noncomputable def serialRankSimilarity (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • ((n : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) +
    binaryComparisonMatrix A * (binaryComparisonMatrix A)ᵀ)

/-- Definitional unfolding of `serialRankSimilarity`. -/
theorem serialRankSimilarity_def (A : Matrix (Fin n) (Fin n) ℝ) :
    serialRankSimilarity A =
      (1 / 2 : ℝ) • ((n : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) +
        binaryComparisonMatrix A * (binaryComparisonMatrix A)ᵀ) := rfl

@[simp, grind =]
theorem serialRankSimilarity_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    serialRankSimilarity A i j =
      2⁻¹ * ((n : ℝ) +
        ∑ k : Fin n, binaryComparisonMatrix A i k * binaryComparisonMatrix A j k) := by
  simp [serialRankSimilarity_def, Matrix.mul_apply]

/-- `serialRankSimilarity A` is entrywise symmetric. -/
theorem serialRankSimilarity_comm (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    serialRankSimilarity A i j = serialRankSimilarity A j i := by
  simp only [serialRankSimilarity_apply]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `serialRankSimilarity A` is symmetric (`Matrix.IsSymm`). -/
theorem serialRankSimilarity_isSymm (A : Matrix (Fin n) (Fin n) ℝ) :
    (serialRankSimilarity A).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  exact serialRankSimilarity_comm A j i

/-- `serialRankSimilarity A` is Hermitian (`Matrix.IsHermitian`). -/
theorem serialRankSimilarity_isHermitian (A : Matrix (Fin n) (Fin n) ℝ) :
    (serialRankSimilarity A).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (serialRankSimilarity_isSymm A)

/-- `serialRankSimilarity A` is positive semidefinite (`Matrix.PosSemidef`). -/
theorem serialRankSimilarity_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) :
    (serialRankSimilarity A).PosSemidef := by
  have hones : (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))) =
      Matrix.replicateCol (Fin 1) (1 : Fin n → ℝ) *
        (Matrix.replicateCol (Fin 1) (1 : Fin n → ℝ))ᴴ := by
    ext i j
    simp [Matrix.mul_apply]
  have h1 : (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))).PosSemidef := by
    rw [hones]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have h2 : (binaryComparisonMatrix A * (binaryComparisonMatrix A)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (binaryComparisonMatrix A)
  rw [serialRankSimilarity_def]
  exact ((h1.smul (Nat.cast_nonneg n)).add h2).smul (by norm_num)

/-- Every entry of `serialRankSimilarity A` is nonnegative. -/
theorem serialRankSimilarity_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ serialRankSimilarity A i j := by
  rw [serialRankSimilarity_apply]
  have hsum : -(n : ℝ) ≤
      ∑ k : Fin n, binaryComparisonMatrix A i k * binaryComparisonMatrix A j k := by
    calc
      -(n : ℝ) = ∑ _k : Fin n, (-1 : ℝ) := by simp
      _ ≤ ∑ k : Fin n, binaryComparisonMatrix A i k * binaryComparisonMatrix A j k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := abs_le.mp (abs_binaryComparisonMatrix_le_one A i k)
          have h2 := abs_le.mp (abs_binaryComparisonMatrix_le_one A j k)
          nlinarith
  linarith

/-- Every entry of `serialRankSimilarity A` is at most $n$. -/
theorem serialRankSimilarity_le_natCast (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    serialRankSimilarity A i j ≤ n := by
  rw [serialRankSimilarity_apply]
  have hsum : (∑ k : Fin n, binaryComparisonMatrix A i k * binaryComparisonMatrix A j k) ≤ n := by
    calc
      (∑ k : Fin n, binaryComparisonMatrix A i k * binaryComparisonMatrix A j k)
          ≤ ∑ _k : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := abs_le.mp (abs_binaryComparisonMatrix_le_one A i k)
            have h2 := abs_le.mp (abs_binaryComparisonMatrix_le_one A j k)
            nlinarith
      _ = n := by simp
  linarith

/-- Every diagonal entry of `serialRankSimilarity A` is at least $n / 2$. -/
theorem half_natCast_le_serialRankSimilarity_diag (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (n : ℝ) / 2 ≤ serialRankSimilarity A i i := by
  rw [serialRankSimilarity_apply]
  have hsum : 0 ≤ ∑ k : Fin n, binaryComparisonMatrix A i k * binaryComparisonMatrix A i k :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  linarith

/-- Combinatorial count decomposition of the SerialRank similarity matrix entries:
$\mathbf{S}'_{i,j}$ equals $\frac{n}{2}$ plus half of
$|\{k : \mathbf{C}_{i,k}=1 \wedge \mathbf{C}_{j,k}=1\}| +
|\{k : \mathbf{C}_{i,k}=-1 \wedge \mathbf{C}_{j,k}=-1\}| -
|\{k : \mathbf{C}_{i,k}\mathbf{C}_{j,k}=-1\}|$. -/
theorem serialRankSimilarity_eq_count_formula (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    serialRankSimilarity A i j = (n : ℝ) / 2 +
      (((Finset.univ.filter fun k : Fin n ↦
          binaryComparisonMatrix A i k = 1 ∧ binaryComparisonMatrix A j k = 1).card : ℝ) +
       ((Finset.univ.filter fun k : Fin n ↦
          binaryComparisonMatrix A i k = -1 ∧ binaryComparisonMatrix A j k = -1).card : ℝ) -
       ((Finset.univ.filter fun k : Fin n ↦
          binaryComparisonMatrix A i k * binaryComparisonMatrix A j k = -1).card : ℝ)) / 2 := by
  rw [serialRankSimilarity_apply]
  have hterm : ∀ k : Fin n,
      binaryComparisonMatrix A i k * binaryComparisonMatrix A j k =
        (if binaryComparisonMatrix A i k = 1 ∧ binaryComparisonMatrix A j k = 1
          then (1 : ℝ) else 0) +
        (if binaryComparisonMatrix A i k = -1 ∧ binaryComparisonMatrix A j k = -1
          then (1 : ℝ) else 0) -
        (if binaryComparisonMatrix A i k * binaryComparisonMatrix A j k = -1
          then (1 : ℝ) else 0) := by
    intro k
    rcases binaryComparisonMatrix_mem_values A i k with h1 | h1 | h1 <;>
      rcases binaryComparisonMatrix_mem_values A j k with h2 | h2 | h2
    all_goals
      rw [h1, h2]
      norm_num
  have hsum :
      (∑ k : Fin n, binaryComparisonMatrix A i k * binaryComparisonMatrix A j k) =
        ((Finset.univ.filter fun k : Fin n ↦
            binaryComparisonMatrix A i k = 1 ∧ binaryComparisonMatrix A j k = 1).card : ℝ) +
        ((Finset.univ.filter fun k : Fin n ↦
            binaryComparisonMatrix A i k = -1 ∧ binaryComparisonMatrix A j k = -1).card : ℝ) -
        ((Finset.univ.filter fun k : Fin n ↦
            binaryComparisonMatrix A i k * binaryComparisonMatrix A j k = -1).card : ℝ) := by
    rw [cast_card_filter_univ, cast_card_filter_univ, cast_card_filter_univ,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum]
  ring

end SerialRank

section NaiveUpsetLoss

variable {n : ℕ}

/-- The naive upset loss
$\mathcal{L}_{\mathrm{upset, naive}} =
\frac{1}{t(\mathbf{M}')} \sum_{i,j : \mathbf{M}'_{i,j} \neq 0}
\mathbf{1}[\mathrm{sign}(\mathbf{T}'_{i,j}) \neq \mathrm{sign}(\mathbf{M}'_{i,j})]$. -/
noncomputable def upsetNaiveLoss (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter fun p : Fin n × Fin n ↦
      skewComparisonMatrix A p.1 p.2 ≠ 0 ∧
        Real.sign (scoreDiffMatrix r p.1 p.2) ≠
          Real.sign (skewComparisonMatrix A p.1 p.2)).card : ℝ) /
    (nonzeroEntryCount (skewComparisonMatrix A) : ℝ)

/-- Definitional unfolding of `upsetNaiveLoss`. -/
theorem upsetNaiveLoss_def (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    upsetNaiveLoss A r =
      ((Finset.univ.filter fun p : Fin n × Fin n ↦
          skewComparisonMatrix A p.1 p.2 ≠ 0 ∧
            Real.sign (scoreDiffMatrix r p.1 p.2) ≠
              Real.sign (skewComparisonMatrix A p.1 p.2)).card : ℝ) /
        (nonzeroEntryCount (skewComparisonMatrix A) : ℝ) := rfl

/-- `upsetNaiveLoss` is nonnegative. -/
theorem upsetNaiveLoss_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    0 ≤ upsetNaiveLoss A r := by
  rw [upsetNaiveLoss_def]
  positivity

/-- `upsetNaiveLoss` is at most `1`. -/
theorem upsetNaiveLoss_le_one (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    upsetNaiveLoss A r ≤ 1 := by
  classical
  rw [upsetNaiveLoss_def, nonzeroEntryCount_def]
  have hsub :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        skewComparisonMatrix A p.1 p.2 ≠ 0 ∧
          Real.sign (scoreDiffMatrix r p.1 p.2) ≠
            Real.sign (skewComparisonMatrix A p.1 p.2)) ⊆
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        skewComparisonMatrix A p.1 p.2 ≠ 0) :=
    fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  have hcard :
      ((Finset.univ.filter fun p : Fin n × Fin n ↦
          skewComparisonMatrix A p.1 p.2 ≠ 0 ∧
            Real.sign (scoreDiffMatrix r p.1 p.2) ≠
              Real.sign (skewComparisonMatrix A p.1 p.2)).card : ℝ) ≤
      ((Finset.univ.filter fun p : Fin n × Fin n ↦
          skewComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact div_le_one_of_le₀ hcard (Nat.cast_nonneg _)

/-- `upsetNaiveLoss` vanishes whenever `scoreDiffMatrix r` and `skewComparisonMatrix A` have
matching signs on all nonzero entries of `skewComparisonMatrix A`. -/
theorem upsetNaiveLoss_eq_zero_of_sign_eq (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (h : ∀ i j : Fin n, skewComparisonMatrix A i j ≠ 0 →
      Real.sign (scoreDiffMatrix r i j) = Real.sign (skewComparisonMatrix A i j)) :
    upsetNaiveLoss A r = 0 := by
  rw [upsetNaiveLoss_def]
  have hemp :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        skewComparisonMatrix A p.1 p.2 ≠ 0 ∧
          Real.sign (scoreDiffMatrix r p.1 p.2) ≠
            Real.sign (skewComparisonMatrix A p.1 p.2)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ ⟨hne, hneq⟩
    exact hneq (h p.1 p.2 hne)
  rw [Finset.card_eq_zero.mpr hemp, Nat.cast_zero, zero_div]

/-- When `skewComparisonMatrix A` has at least one nonzero entry, `upsetNaiveLoss` vanishes if
and only if predicted score differences agree in sign with all nonzero entries of
`skewComparisonMatrix A`. -/
theorem upsetNaiveLoss_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (ht : 0 < nonzeroEntryCount (skewComparisonMatrix A)) :
    upsetNaiveLoss A r = 0 ↔
      ∀ i j : Fin n, skewComparisonMatrix A i j ≠ 0 →
        Real.sign (scoreDiffMatrix r i j) = Real.sign (skewComparisonMatrix A i j) := by
  classical
  refine ⟨fun h0 i j hne ↦ ?_, upsetNaiveLoss_eq_zero_of_sign_eq A r⟩
  rw [upsetNaiveLoss_def, div_eq_zero_iff] at h0
  have ht_ne : (nonzeroEntryCount (skewComparisonMatrix A) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have hcard :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        skewComparisonMatrix A p.1 p.2 ≠ 0 ∧
          Real.sign (scoreDiffMatrix r p.1 p.2) ≠
            Real.sign (skewComparisonMatrix A p.1 p.2)).card = 0 :=
    Nat.cast_eq_zero.mp (h0.resolve_right ht_ne)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  by_contra hneq
  exact hcard (Finset.mem_univ (i, j)) ⟨hne, hneq⟩

end NaiveUpsetLoss

section RatioUpsetLoss

variable {n : ℕ}

/-- The normalized pairwise comparison matrix with entries
$\mathbf{M}_{i,j} = (\mathbf{A}_{i,j} - \mathbf{A}_{j,i}) /
(\mathbf{A}_{i,j} + \mathbf{A}_{j,i})$. -/
noncomputable def normComparisonMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (A i j - A j i) / (A i j + A j i)

/-- Definitional unfolding of `normComparisonMatrix`. -/
theorem normComparisonMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    normComparisonMatrix A = Matrix.of fun i j ↦ (A i j - A j i) / (A i j + A j i) := rfl

@[simp, grind =]
theorem normComparisonMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    normComparisonMatrix A i j = (A i j - A j i) / (A i j + A j i) := rfl

/-- `normComparisonMatrix A` is skew-symmetric. -/
theorem normComparisonMatrix_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    (normComparisonMatrix A)ᵀ = -normComparisonMatrix A := by
  ext i j
  change (A j i - A i j) / (A j i + A i j) = -((A i j - A j i) / (A i j + A j i))
  rw [add_comm (A j i) (A i j), ← neg_div, neg_sub]

/-- Diagonal entries of `normComparisonMatrix A` vanish. -/
theorem normComparisonMatrix_diag (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    normComparisonMatrix A i i = 0 := by
  simp

/-- For an entrywise nonnegative adjacency matrix $\mathbf{A}$, every entry of
`normComparisonMatrix A` satisfies $|\mathbf{M}_{i,j}| \le 1$. -/
theorem abs_normComparisonMatrix_le_one {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (i j : Fin n) :
    |normComparisonMatrix A i j| ≤ 1 := by
  rw [normComparisonMatrix_apply, abs_div]
  have hij := hA i j
  have hji := hA j i
  have hden : 0 ≤ A i j + A j i := add_nonneg hij hji
  rw [abs_of_nonneg hden]
  rcases eq_or_lt_of_le hden with heq | hpos
  · simp [← heq]
  · rw [div_le_one hpos, abs_le]
    constructor <;> linarith

/-- For an entrywise nonnegative adjacency matrix $\mathbf{A}$, the nonzero entries of
`normComparisonMatrix A` coincide with the nonzero entries of `skewComparisonMatrix A`. -/
theorem normComparisonMatrix_ne_zero_iff {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (i j : Fin n) :
    normComparisonMatrix A i j ≠ 0 ↔ skewComparisonMatrix A i j ≠ 0 := by
  rw [normComparisonMatrix_apply, skewComparisonMatrix_apply]
  refine ⟨fun h h0 ↦ h (by simp [h0]), fun h ↦ div_ne_zero h ?_⟩
  have hij := hA i j
  have hji := hA j i
  intro hsum
  apply h
  linarith

/-- For an entrywise nonnegative adjacency matrix $\mathbf{A}$,
$t(\mathbf{M}) = t(\mathbf{M}')$. -/
theorem nonzeroEntryCount_normComparisonMatrix_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    nonzeroEntryCount (normComparisonMatrix A) = nonzeroEntryCount (skewComparisonMatrix A) := by
  classical
  rw [nonzeroEntryCount_def, nonzeroEntryCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact normComparisonMatrix_ne_zero_iff hA p.1 p.2

/-- The pairwise score ratio matrix
$\mathbf{T}_{i,j} = \frac{r_i - r_j}{r_i + r_j}$. -/
noncomputable def scoreRatioMatrix (r : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (r i - r j) / (r i + r j)

/-- Definitional unfolding of `scoreRatioMatrix`. -/
theorem scoreRatioMatrix_def (r : Fin n → ℝ) :
    scoreRatioMatrix r = Matrix.of fun i j ↦ (r i - r j) / (r i + r j) := rfl

@[simp, grind =]
theorem scoreRatioMatrix_apply (r : Fin n → ℝ) (i j : Fin n) :
    scoreRatioMatrix r i j = (r i - r j) / (r i + r j) := rfl

/-- `scoreRatioMatrix r` is skew-symmetric. -/
theorem scoreRatioMatrix_transpose (r : Fin n → ℝ) :
    (scoreRatioMatrix r)ᵀ = -scoreRatioMatrix r := by
  ext i j
  change (r j - r i) / (r j + r i) = -((r i - r j) / (r i + r j))
  rw [add_comm (r j) (r i), ← neg_div, neg_sub]

/-- Diagonal entries of `scoreRatioMatrix r` vanish. -/
theorem scoreRatioMatrix_diag (r : Fin n → ℝ) (i : Fin n) :
    scoreRatioMatrix r i i = 0 := by
  simp

/-- For a nonnegative score vector $\mathbf{r}$, every entry of `scoreRatioMatrix r` satisfies
$|\mathbf{T}_{i,j}| \le 1$. -/
theorem abs_scoreRatioMatrix_le_one {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 ≤ r i) (i j : Fin n) :
    |scoreRatioMatrix r i j| ≤ 1 := by
  rw [scoreRatioMatrix_apply, abs_div]
  have hi := hr i
  have hj := hr j
  have hden : 0 ≤ r i + r j := add_nonneg hi hj
  rw [abs_of_nonneg hden]
  rcases eq_or_lt_of_le hden with heq | hpos
  · simp [← heq]
  · rw [div_le_one hpos, abs_le]
    constructor <;> linarith

/-- The masked score ratio matrix $\tilde{\mathbf{T}}$, equal to $\mathbf{T}_{i,j}$ where
$\mathbf{M}_{i,j} \neq 0$ and $0$ otherwise. -/
noncomputable def maskedScoreRatioMatrix (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if normComparisonMatrix A i j ≠ 0 then scoreRatioMatrix r i j else 0

/-- Definitional unfolding of `maskedScoreRatioMatrix`. -/
theorem maskedScoreRatioMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    maskedScoreRatioMatrix A r =
      Matrix.of fun i j ↦
        if normComparisonMatrix A i j ≠ 0 then scoreRatioMatrix r i j else 0 := rfl

@[simp, grind =]
theorem maskedScoreRatioMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (i j : Fin n) :
    maskedScoreRatioMatrix A r i j =
      if normComparisonMatrix A i j ≠ 0 then scoreRatioMatrix r i j else 0 := rfl

/-- Evaluation of `maskedScoreRatioMatrix` on a nonzero comparison entry. -/
theorem maskedScoreRatioMatrix_apply_of_ne {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    {i j : Fin n} (h : normComparisonMatrix A i j ≠ 0) :
    maskedScoreRatioMatrix A r i j = scoreRatioMatrix r i j := by
  rw [maskedScoreRatioMatrix_apply, ite_eq_left h]

/-- Evaluation of `maskedScoreRatioMatrix` on a zero comparison entry. -/
theorem maskedScoreRatioMatrix_apply_of_eq {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    {i j : Fin n} (h : normComparisonMatrix A i j = 0) :
    maskedScoreRatioMatrix A r i j = 0 := by
  rw [maskedScoreRatioMatrix_apply, ite_eq_right (not_not.mpr h)]

/-- The squared Frobenius norm $\|\mathbf{M}\|_F^2 = \sum_{i,j} \mathbf{M}_{i,j}^2$ of a real
$n \times n$ matrix. -/
def frobeniusNormSq (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq M = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := rfl

/-- `frobeniusNormSq` is nonnegative. -/
theorem frobeniusNormSq_nonneg (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)

/-- `frobeniusNormSq M` equals the square of the Frobenius norm on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq M =
      (@norm (Matrix (Fin n) (Fin n) ℝ)
        (@SeminormedAddCommGroup.toNorm _ Matrix.frobeniusSeminormedAddCommGroup) M) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul]
  · simp [frobeniusNormSq_def]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

/-- Transposition preserves `frobeniusNormSq`. -/
theorem frobeniusNormSq_transpose (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq Mᵀ = frobeniusNormSq M := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm]
  rfl

/-- `frobeniusNormSq M` vanishes if and only if `M = 0`. -/
theorem frobeniusNormSq_eq_zero_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _, sq_eq_zero_iff]
  exact ⟨fun h ↦ by ext i j; exact h i j, fun h i j ↦ by simp [h]⟩

/-- The differentiable ratio-based upset loss
$\mathcal{L}_{\mathrm{upset, ratio}} = \|\tilde{\mathbf{T}} - \mathbf{M}\|_F^2 / t(\mathbf{M})$. -/
noncomputable def upsetRatioLoss (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : ℝ :=
  frobeniusNormSq (maskedScoreRatioMatrix A r - normComparisonMatrix A) /
    (nonzeroEntryCount (normComparisonMatrix A) : ℝ)

/-- Definitional unfolding of `upsetRatioLoss`. -/
theorem upsetRatioLoss_def (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    upsetRatioLoss A r =
      frobeniusNormSq (maskedScoreRatioMatrix A r - normComparisonMatrix A) /
        (nonzeroEntryCount (normComparisonMatrix A) : ℝ) := rfl

/-- `upsetRatioLoss` is nonnegative. -/
theorem upsetRatioLoss_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    0 ≤ upsetRatioLoss A r := by
  rw [upsetRatioLoss_def]
  exact div_nonneg (frobeniusNormSq_nonneg _) (Nat.cast_nonneg _)

/-- For nonnegative adjacency matrices and nonnegative score vectors, `upsetRatioLoss` is at
most `4`. -/
theorem upsetRatioLoss_le_four {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hr : ∀ i : Fin n, 0 ≤ r i) :
    upsetRatioLoss A r ≤ 4 := by
  rw [upsetRatioLoss_def, frobeniusNormSq_def, nonzeroEntryCount_def]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
          (maskedScoreRatioMatrix A r i j - normComparisonMatrix A i j) ^ 2) ≤
        4 * ((Finset.univ.filter fun p : Fin n × Fin n ↦
          normComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ) := by
    rw [sum_fin_prod fun i j ↦
      (maskedScoreRatioMatrix A r i j - normComparisonMatrix A i j) ^ 2]
    rw [cast_card_filter_univ, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp : normComparisonMatrix A p.1 p.2 ≠ 0
    · rw [ite_eq_left hp, mul_one, maskedScoreRatioMatrix_apply_of_ne hp]
      have hM := abs_le.mp (abs_normComparisonMatrix_le_one hA p.1 p.2)
      have hT := abs_le.mp (abs_scoreRatioMatrix_le_one hr p.1 p.2)
      nlinarith
    · push Not at hp
      rw [ite_eq_right (not_not.mpr hp), mul_zero, maskedScoreRatioMatrix_apply_of_eq hp, hp]
      norm_num
  have hdiv :
      (∑ i : Fin n, ∑ j : Fin n,
          (maskedScoreRatioMatrix A r i j - normComparisonMatrix A i j) ^ 2) /
        ((Finset.univ.filter fun p : Fin n × Fin n ↦
          normComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ) ≤
      (4 * ((Finset.univ.filter fun p : Fin n × Fin n ↦
          normComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ)) /
        ((Finset.univ.filter fun p : Fin n × Fin n ↦
          normComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ) :=
    div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
  refine hdiv.trans ?_
  by_cases h0 :
      ((Finset.univ.filter fun p : Fin n × Fin n ↦
        normComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ) = 0
  · rw [h0, div_zero]
    norm_num
  · rw [mul_div_cancel_right₀ _ h0]

end RatioUpsetLoss

section ScoreTransformations

/-- The affine score transformation $x \mapsto \frac{x + 1}{2}$ mapping $[-1, 1]$ into $[0, 1]$. -/
noncomputable def unitSphereScoreTransform (x : ℝ) : ℝ :=
  (x + 1) / 2

/-- Definitional unfolding of `unitSphereScoreTransform`. -/
theorem unitSphereScoreTransform_def (x : ℝ) :
    unitSphereScoreTransform x = (x + 1) / 2 := rfl

/-- `unitSphereScoreTransform x` is nonnegative whenever `-1 ≤ x`. -/
theorem unitSphereScoreTransform_nonneg_of_neg_one_le {x : ℝ} (hx : -1 ≤ x) :
    0 ≤ unitSphereScoreTransform x := by
  rw [unitSphereScoreTransform_def]
  linarith

/-- `unitSphereScoreTransform x` is at most `1` whenever `x ≤ 1`. -/
theorem unitSphereScoreTransform_le_one_of_le_one {x : ℝ} (hx : x ≤ 1) :
    unitSphereScoreTransform x ≤ 1 := by
  rw [unitSphereScoreTransform_def]
  linarith

/-- For any vector `r` in the closed unit ball of `EuclideanSpace ℝ (Fin n)` (`‖r‖ ≤ 1`), each
transformed coordinate `(r i + 1) / 2` lies in `[0, 1]`. -/
theorem unitSphereScoreTransform_mem_Icc_of_norm_le_one {n : ℕ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : ‖r‖ ≤ 1) (i : Fin n) :
    0 ≤ unitSphereScoreTransform (r i) ∧ unitSphereScoreTransform (r i) ≤ 1 := by
  have hsq : (r i) ^ 2 ≤ 1 := by
    calc
      (r i) ^ 2 ≤ ∑ j : Fin n, (r j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (r j)) (Finset.mem_univ i)
      _ = ‖r‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq r).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg r) hr 2
      _ = 1 := one_pow 2
  have hbounds : -1 ≤ r i ∧ r i ≤ 1 := by
    constructor <;> nlinarith
  exact ⟨unitSphereScoreTransform_nonneg_of_neg_one_le hbounds.1,
    unitSphereScoreTransform_le_one_of_le_one hbounds.2⟩

end ScoreTransformations

section MarginAndSimpleLoss

variable {n : ℕ}

/-- The margin-based upset loss
$\mathcal{L}_{\mathrm{upset, margin}} =
\frac{1}{t(\mathbf{M})} \sum_{i,j} (\mathbf{M}_{i,j} + |\mathbf{M}_{i,j}|) \cdot
\mathrm{ReLU}(r_j - r_i + \varepsilon)$. -/
noncomputable def upsetMarginLoss (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (ε : ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
      (normComparisonMatrix A i j + |normComparisonMatrix A i j|) * Real.relu (r j - r i + ε)) /
    (nonzeroEntryCount (normComparisonMatrix A) : ℝ)

/-- Definitional unfolding of `upsetMarginLoss`. -/
theorem upsetMarginLoss_def (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (ε : ℝ) :
    upsetMarginLoss A r ε =
      (∑ i : Fin n, ∑ j : Fin n,
          (normComparisonMatrix A i j + |normComparisonMatrix A i j|) *
            Real.relu (r j - r i + ε)) /
        (nonzeroEntryCount (normComparisonMatrix A) : ℝ) := rfl

/-- `upsetMarginLoss` is nonnegative. -/
theorem upsetMarginLoss_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (ε : ℝ) :
    0 ≤ upsetMarginLoss A r ε := by
  rw [upsetMarginLoss_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Nat.cast_nonneg _)
  have h1 : 0 ≤ normComparisonMatrix A i j + |normComparisonMatrix A i j| := by
    linarith [neg_abs_le (normComparisonMatrix A i j)]
  exact mul_nonneg h1 (Real.relu_nonneg _)

/-- `upsetMarginLoss` vanishes whenever every positive comparison entry $\mathbf{M}_{i,j} > 0$
is separated by at least the margin $\varepsilon$ ($r_i - r_j \ge \varepsilon$). -/
theorem upsetMarginLoss_eq_zero_of_margin {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    {ε : ℝ} (h : ∀ i j : Fin n, 0 < normComparisonMatrix A i j → ε ≤ r i - r j) :
    upsetMarginLoss A r ε = 0 := by
  rw [upsetMarginLoss_def]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        (normComparisonMatrix A i j + |normComparisonMatrix A i j|) *
          Real.relu (r j - r i + ε)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases le_or_gt (normComparisonMatrix A i j) 0 with hle | hpos
    · rw [abs_of_nonpos hle]
      ring
    · have hmargin : r j - r i + ε ≤ 0 := by linarith [h i j hpos]
      rw [Real.relu_of_nonpos hmargin, mul_zero]
  rw [hsum, zero_div]

/-- The simple evaluation upset loss
$\mathcal{L}_{\mathrm{upset, simple}} =
\|\mathrm{sign}(\mathbf{T}') - \mathrm{sign}(\mathbf{M}')\|_F^2 / t(\mathbf{M}')$. -/
noncomputable def upsetSimpleLoss (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : ℝ :=
  frobeniusNormSq (signMatrix (scoreDiffMatrix r) - signMatrix (skewComparisonMatrix A)) /
    (nonzeroEntryCount (skewComparisonMatrix A) : ℝ)

/-- Definitional unfolding of `upsetSimpleLoss`. -/
theorem upsetSimpleLoss_def (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    upsetSimpleLoss A r =
      frobeniusNormSq (signMatrix (scoreDiffMatrix r) - signMatrix (skewComparisonMatrix A)) /
        (nonzeroEntryCount (skewComparisonMatrix A) : ℝ) := rfl

/-- `upsetSimpleLoss` is nonnegative. -/
theorem upsetSimpleLoss_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    0 ≤ upsetSimpleLoss A r := by
  rw [upsetSimpleLoss_def]
  exact div_nonneg (frobeniusNormSq_nonneg _) (Nat.cast_nonneg _)

/-- Assigning the same score to every node yields $\mathcal{L}_{\mathrm{upset, simple}} = 1$
whenever $\mathbf{M}'$ has at least one nonzero entry. -/
theorem upsetSimpleLoss_const {A : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 < nonzeroEntryCount (skewComparisonMatrix A)) (c : ℝ) :
    upsetSimpleLoss A (fun _ ↦ c) = 1 := by
  classical
  rw [upsetSimpleLoss_def, frobeniusNormSq_def, nonzeroEntryCount_def]
  have hnum :
      (∑ i : Fin n, ∑ j : Fin n,
          ((signMatrix (scoreDiffMatrix (fun _ : Fin n ↦ c)) -
            signMatrix (skewComparisonMatrix A)) i j) ^ 2) =
        ((Finset.univ.filter fun p : Fin n × Fin n ↦
          skewComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ) := by
    rw [sum_fin_prod fun i j ↦
      ((signMatrix (scoreDiffMatrix (fun _ : Fin n ↦ c)) -
        signMatrix (skewComparisonMatrix A)) i j) ^ 2]
    rw [cast_card_filter_univ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.sub_apply, signMatrix_apply, scoreDiffMatrix_apply, signMatrix_apply,
      sub_self, Real.sign_zero, zero_sub, neg_sq]
    rcases Real.sign_apply_eq (skewComparisonMatrix A p.1 p.2) with hs | hs | hs
    · have hne : skewComparisonMatrix A p.1 p.2 ≠ 0 := by
        intro h0
        rw [h0, Real.sign_zero] at hs
        norm_num at hs
      rw [hs, ite_eq_left hne]
      norm_num
    · have heq : skewComparisonMatrix A p.1 p.2 = 0 := Real.sign_eq_zero_iff.mp hs
      rw [hs, ite_eq_right (not_not.mpr heq)]
      norm_num
    · have hne : skewComparisonMatrix A p.1 p.2 ≠ 0 := by
        intro h0
        rw [h0, Real.sign_zero] at hs
        norm_num at hs
      rw [hs, ite_eq_left hne]
      norm_num
  rw [hnum]
  have ht_ne :
      ((Finset.univ.filter fun p : Fin n × Fin n ↦
        skewComparisonMatrix A p.1 p.2 ≠ 0).card : ℝ) ≠ 0 := by
    rw [← nonzeroEntryCount_def]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  exact div_self ht_ne

/-- `upsetNaiveLoss` is bounded above by `upsetSimpleLoss` for all comparison matrices and score
vectors. -/
theorem upsetNaiveLoss_le_upsetSimpleLoss (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    upsetNaiveLoss A r ≤ upsetSimpleLoss A r := by
  classical
  rw [upsetNaiveLoss_def, upsetSimpleLoss_def, frobeniusNormSq_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [cast_card_filter_univ,
    sum_fin_prod fun i j ↦
      ((signMatrix (scoreDiffMatrix r) - signMatrix (skewComparisonMatrix A)) i j) ^ 2]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Matrix.sub_apply, signMatrix_apply, signMatrix_apply]
  split_ifs with h
  · rcases h with ⟨hne, hneq⟩
    have hm : Real.sign (skewComparisonMatrix A p.1 p.2) = -1 ∨
        Real.sign (skewComparisonMatrix A p.1 p.2) = 1 :=
      Real.sign_apply_eq_of_ne_zero _ hne
    rcases Real.sign_apply_eq (scoreDiffMatrix r p.1 p.2) with ht | ht | ht <;>
      rcases hm with hm | hm
    · exact absurd (ht.trans hm.symm) hneq
    · rw [ht, hm]; norm_num
    · rw [ht, hm]; norm_num
    · rw [ht, hm]; norm_num
    · rw [ht, hm]; norm_num
    · exact absurd (ht.trans hm.symm) hneq
  · exact sq_nonneg _

/-- `upsetSimpleLoss` vanishes when the elementwise signs of `scoreDiffMatrix r` and
`skewComparisonMatrix A` coincide identically. -/
theorem upsetSimpleLoss_eq_zero_of_signMatrix_eq {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    (h : signMatrix (scoreDiffMatrix r) = signMatrix (skewComparisonMatrix A)) :
    upsetSimpleLoss A r = 0 := by
  rw [upsetSimpleLoss_def, h, sub_self,
    (frobeniusNormSq_eq_zero_iff (0 : Matrix (Fin n) (Fin n) ℝ)).mpr rfl, zero_div]

end MarginAndSimpleLoss

section InducedRankingsAndKendallTau

open PaperLib.Equiv.Perm

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ is an induced ranking for a score vector
$\mathbf{r} \in \mathbb{R}^n$ when lower rank positions correspond to at least as large scores:
$\sigma(i) < \sigma(j) \implies r_j \le r_i$. -/
def IsInducedRanking (r : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, σ i < σ j → r j ≤ r i

/-- Definitional unfolding of `IsInducedRanking`. -/
theorem isInducedRanking_iff (r : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    IsInducedRanking r σ ↔ ∀ i j : Fin n, σ i < σ j → r j ≤ r i := Iff.rfl

/-- `IsInducedRanking r σ` is equivalent to strict score inequalities strictly reversing rank
positions: $r_i < r_j \implies \sigma(j) < \sigma(i)$. -/
theorem isInducedRanking_iff_lt (r : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    IsInducedRanking r σ ↔ ∀ i j : Fin n, r i < r j → σ j < σ i := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hσ ↦ ?_⟩
  · rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
    · exact absurd (h i j hlt) (not_le_of_gt hij)
    · have hij_eq : i = j := σ.injective heq
      subst hij_eq
      exact absurd hij (lt_irrefl _)
    · exact hgt
  · by_contra hlt
    push Not at hlt
    exact lt_asymm hσ (h i j hlt)

/-- `IsInducedRanking r σ` is equivalent to `r ∘ σ.symm` being antitone (sorted in nonincreasing
score order). -/
theorem isInducedRanking_iff_antitone_symm (r : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    IsInducedRanking r σ ↔ Antitone (r ∘ σ.symm) := by
  refine ⟨fun h a b hab ↦ ?_, fun h i j hσ ↦ ?_⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hσ : σ (σ.symm a) < σ (σ.symm b) := by simpa using hlt
      exact h (σ.symm a) (σ.symm b) hσ
  · have hab : σ i ≤ σ j := hσ.le
    simpa using h hab

/-- Every real score vector $\mathbf{r} \in \mathbb{R}^n$ admits at least one induced ranking
$\sigma \in \mathfrak{S}_n$. -/
theorem exists_isInducedRanking (r : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), IsInducedRanking r σ := by
  refine ⟨(Tuple.sortDesc r).symm, (isInducedRanking_iff_antitone_symm r _).mpr ?_⟩
  simpa using Tuple.antitone_sortDesc r

/-- When the score vector $\mathbf{r}$ is injective (no tied scores), its induced ranking is
unique. -/
theorem eq_of_isInducedRanking_of_injective {r : Fin n → ℝ} (hr : Function.Injective r)
    {σ π : Equiv.Perm (Fin n)} (hσ : IsInducedRanking r σ) (hπ : IsInducedRanking r π) :
    σ = π := by
  have hcomp : r ∘ ⇑σ.symm = r ∘ ⇑π.symm :=
    Tuple.unique_antitone
      ((isInducedRanking_iff_antitone_symm r σ).mp hσ)
      ((isInducedRanking_iff_antitone_symm r π).mp hπ)
  have hsymm : σ.symm = π.symm := Equiv.coe_inj.mp (hr.comp_left hcomp)
  exact Equiv.symm_bijective.injective hsymm

/-- A permutation $\sigma \in \mathfrak{S}_n$ is a strict induced ranking for $\mathbf{r}$ when
$\sigma(i) < \sigma(j) \iff r_j < r_i$ for all $i, j$. -/
def IsStrictInducedRanking (r : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, σ i < σ j ↔ r j < r i

/-- Definitional unfolding of `IsStrictInducedRanking`. -/
theorem isStrictInducedRanking_iff (r : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    IsStrictInducedRanking r σ ↔ ∀ i j : Fin n, σ i < σ j ↔ r j < r i := Iff.rfl

/-- Every strict induced ranking is an induced ranking. -/
theorem IsStrictInducedRanking.isInducedRanking {r : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : IsStrictInducedRanking r σ) : IsInducedRanking r σ :=
  fun i j hσ ↦ ((h i j).mp hσ).le

/-- Any score vector admitting a strict induced ranking is injective. -/
theorem IsStrictInducedRanking.injective {r : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : IsStrictInducedRanking r σ) : Function.Injective r := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hgt
  · exact ((h i j).mp hlt).ne hij.symm
  · exact ((h j i).mp hgt).ne hij

/-- `IsStrictInducedRanking r σ` holds if and only if `IsInducedRanking r σ` and `r` is
injective. -/
theorem isStrictInducedRanking_iff_isInducedRanking_and_injective {r : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} :
    IsStrictInducedRanking r σ ↔ IsInducedRanking r σ ∧ Function.Injective r := by
  refine ⟨fun h ↦ ⟨h.isInducedRanking, h.injective⟩, fun ⟨hind, hinj⟩ i j ↦ ?_⟩
  refine ⟨fun hσ ↦ lt_of_le_of_ne (hind i j hσ) (hinj.ne (σ.injective.ne_iff.mp hσ.ne')),
    fun hr ↦ ?_⟩
  exact (isInducedRanking_iff_lt r σ).mp hind j i hr

/-- Every injective score vector admits a strict induced ranking. -/
theorem exists_isStrictInducedRanking_of_injective {r : Fin n → ℝ} (hr : Function.Injective r) :
    ∃ σ : Equiv.Perm (Fin n), IsStrictInducedRanking r σ := by
  obtain ⟨σ, hσ⟩ := exists_isInducedRanking r
  exact ⟨σ, isStrictInducedRanking_iff_isInducedRanking_and_injective.mpr ⟨hσ, hr⟩⟩

/-- A strict induced ranking is unique. -/
theorem eq_of_isStrictInducedRanking {r : Fin n → ℝ} {σ π : Equiv.Perm (Fin n)}
    (hσ : IsStrictInducedRanking r σ) (hπ : IsStrictInducedRanking r π) :
    σ = π :=
  eq_of_isInducedRanking_of_injective hσ.injective hσ.isInducedRanking hπ.isInducedRanking

/-- Every permutation is an induced ranking of a constant score vector. -/
theorem isInducedRanking_const (c : ℝ) (σ : Equiv.Perm (Fin n)) :
    IsInducedRanking (fun _ : Fin n ↦ c) σ :=
  fun _ _ _ ↦ le_rfl

/-- The identity permutation is the strict induced ranking of a strictly decreasing score
vector. -/
theorem isStrictInducedRanking_one_of_strictAnti {r : Fin n → ℝ} (hr : StrictAnti r) :
    IsStrictInducedRanking r 1 :=
  fun _ _ ↦ ⟨fun h ↦ hr h, fun h ↦ hr.lt_iff_gt.mp h⟩

/-- The reversal permutation `Fin.revPerm` is the strict induced ranking of a strictly increasing
score vector. -/
theorem isStrictInducedRanking_revPerm_of_strictMono {r : Fin n → ℝ} (hr : StrictMono r) :
    IsStrictInducedRanking r Fin.revPerm := by
  intro i j
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
  exact ⟨fun h ↦ hr h, fun h ↦ hr.lt_iff_lt.mp h⟩

/-- Normalized Kendall's tau rank correlation
$\tau(\sigma, \pi) = 1 - \frac{2 d_\tau(\sigma, \pi)}{\binom{n}{2}}$ between two permutations
$\sigma, \pi \in \mathfrak{S}_n$. -/
noncomputable def permKendallTau (σ π : Equiv.Perm (Fin n)) : ℝ :=
  1 - 2 * (kendallDist σ π : ℝ) / (n.choose 2 : ℝ)

/-- Definitional unfolding of `permKendallTau`. -/
theorem permKendallTau_def (σ π : Equiv.Perm (Fin n)) :
    permKendallTau σ π = 1 - 2 * (kendallDist σ π : ℝ) / (n.choose 2 : ℝ) := rfl

/-- Kendall's tau of a permutation with itself equals `1`. -/
@[simp]
theorem permKendallTau_self (σ : Equiv.Perm (Fin n)) :
    permKendallTau σ σ = 1 := by
  simp [permKendallTau_def, kendallDist_self]

/-- `permKendallTau` is symmetric in its two permutation arguments. -/
theorem permKendallTau_comm (σ π : Equiv.Perm (Fin n)) :
    permKendallTau σ π = permKendallTau π σ := by
  rw [permKendallTau_def, permKendallTau_def, kendallDist_comm]

/-- For $n \ge 2$, `permKendallTau σ π` is at least `-1`. -/
theorem neg_one_le_permKendallTau (hn : 2 ≤ n) (σ π : Equiv.Perm (Fin n)) :
    -1 ≤ permKendallTau σ π := by
  rw [permKendallTau_def]
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hle : (kendallDist σ π : ℝ) ≤ (n.choose 2 : ℝ) :=
    Nat.cast_le.mpr (kendallDist_le_choose_two σ π)
  have hdiv : 2 * (kendallDist σ π : ℝ) / (n.choose 2 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- For $n \ge 2$, `permKendallTau σ π` is at most `1`. -/
theorem permKendallTau_le_one (hn : 2 ≤ n) (σ π : Equiv.Perm (Fin n)) :
    permKendallTau σ π ≤ 1 := by
  rw [permKendallTau_def]
  have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hnonneg : 0 ≤ 2 * (kendallDist σ π : ℝ) / (n.choose 2 : ℝ) :=
    div_nonneg (by positivity) hpos.le
  linarith

/-- For $n \ge 2$, `permKendallTau σ π` lies in the closed interval `[-1, 1]`. -/
theorem permKendallTau_mem_Icc (hn : 2 ≤ n) (σ π : Equiv.Perm (Fin n)) :
    permKendallTau σ π ∈ Set.Icc (-1) 1 :=
  ⟨neg_one_le_permKendallTau hn σ π, permKendallTau_le_one hn σ π⟩

/-- For $n \ge 2$, the identity permutation and its reversal achieve `permKendallTau = -1`. -/
theorem permKendallTau_one_revPerm (hn : 2 ≤ n) :
    permKendallTau (1 : Equiv.Perm (Fin n)) Fin.revPerm = -1 := by
  rw [permKendallTau_def, kendallDist_one_revPerm]
  have hne : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hn))
  rw [mul_div_cancel_right₀ _ hne]
  norm_num

private lemma card_offDiag_fin (n : ℕ) :
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  classical
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  simp only [not_ne_iff, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [hdiag] at htot
  have hcast : ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card : ℝ) + (n : ℝ) =
      (n : ℝ) * (n : ℝ) := by
    exact_mod_cast htot
  linarith

/-- Exact unnormalized identity connecting `ProbabilityTheory.kendallUStat` on the induced rank
pairs `(σ i, π i)` with `Equiv.Perm.kendallDist σ π` for all $n \in \mathbb{N}$. -/
theorem mul_kendallUStat_perm_eq (σ π : Equiv.Perm (Fin n)) :
    ((n : ℝ) * ((n : ℝ) - 1)) *
        ProbabilityTheory.kendallUStat (fun i : Fin n ↦ (((σ i : ℕ) : ℝ), ((π i : ℕ) : ℝ))) =
      (n : ℝ) * ((n : ℝ) - 1) - 4 * (kendallDist σ π : ℝ) := by
  classical
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> (rw [Subsingleton.elim σ π]; simp [kendallDist_self])
  · have hn_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_ne_zero (by linarith) (by linarith)
    rw [ProbabilityTheory.kendallUStat_def, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
    let D₁ : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ π p.2 < π p.1 ∧ σ p.1 < σ p.2
    let D₂ : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ π p.1 < π p.2 ∧ σ p.2 < σ p.1
    have hD₁ : D₁.card = kendallDist σ π :=
      (kendallDist_eq_card_discordantPairs σ π).symm
    have hD₂ : D₂.card = D₁.card := by
      refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hne, hπ, hσ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hπ, hσ⟩
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hne, hπ, hσ⟩
        exact ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hπ, hσ⟩,
          Prod.swap_swap q⟩
    have hdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2.2.2 (Finset.mem_filter.mp hp2).2.2.2
    have hsub : D₁ ∪ D₂ ⊆ D := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp2).2.1⟩
    have hunion_card : (D₁ ∪ D₂).card = 2 * kendallDist σ π := by
      rw [Finset.card_union_of_disjoint hdisj, hD₂, hD₁, two_mul]
    have hneg_term : ∀ p ∈ D₁ ∪ D₂,
        ProbabilityTheory.concordanceKernel (((σ p.1 : ℕ) : ℝ), ((π p.1 : ℕ) : ℝ))
          (((σ p.2 : ℕ) : ℝ), ((π p.2 : ℕ) : ℝ)) = -1 := by
      intro p hp
      rw [ProbabilityTheory.concordanceKernel_def]
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases (Finset.mem_filter.mp hp1).2 with ⟨_, hπ, hσ⟩
        have h1 : ((σ p.1 : ℕ) : ℝ) - ((σ p.2 : ℕ) : ℝ) < 0 :=
          sub_neg.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hσ))
        have h2 : 0 < ((π p.1 : ℕ) : ℝ) - ((π p.2 : ℕ) : ℝ) :=
          sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hπ))
        exact Real.sign_of_neg (mul_neg_of_neg_of_pos h1 h2)
      · rcases (Finset.mem_filter.mp hp2).2 with ⟨_, hπ, hσ⟩
        have h1 : 0 < ((σ p.1 : ℕ) : ℝ) - ((σ p.2 : ℕ) : ℝ) :=
          sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hσ))
        have h2 : ((π p.1 : ℕ) : ℝ) - ((π p.2 : ℕ) : ℝ) < 0 :=
          sub_neg.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hπ))
        exact Real.sign_of_neg (mul_neg_of_pos_of_neg h1 h2)
    have hpos_term : ∀ p ∈ D \ (D₁ ∪ D₂),
        ProbabilityTheory.concordanceKernel (((σ p.1 : ℕ) : ℝ), ((π p.1 : ℕ) : ℝ))
          (((σ p.2 : ℕ) : ℝ), ((π p.2 : ℕ) : ℝ)) = 1 := by
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hp
      rcases hp with ⟨hpD, hp1, hp2⟩
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpD).2
      have hσ_ne : σ p.1 ≠ σ p.2 := σ.injective.ne hne
      have hπ_ne : π p.1 ≠ π p.2 := π.injective.ne hne
      rw [ProbabilityTheory.concordanceKernel_def]
      rcases lt_or_gt_of_ne hσ_ne with hσ | hσ <;> rcases lt_or_gt_of_ne hπ_ne with hπ | hπ
      · have h1 : ((σ p.1 : ℕ) : ℝ) - ((σ p.2 : ℕ) : ℝ) < 0 :=
          sub_neg.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hσ))
        have h2 : ((π p.1 : ℕ) : ℝ) - ((π p.2 : ℕ) : ℝ) < 0 :=
          sub_neg.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hπ))
        exact Real.sign_of_pos (mul_pos_of_neg_of_neg h1 h2)
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hπ, hσ⟩) hp1
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hπ, hσ⟩) hp2
      · have h1 : 0 < ((σ p.1 : ℕ) : ℝ) - ((σ p.2 : ℕ) : ℝ) :=
          sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hσ))
        have h2 : 0 < ((π p.1 : ℕ) : ℝ) - ((π p.2 : ℕ) : ℝ) :=
          sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hπ))
        exact Real.sign_of_pos (mul_pos h1 h2)
    change ∑ p ∈ D, ProbabilityTheory.concordanceKernel (((σ p.1 : ℕ) : ℝ), ((π p.1 : ℕ) : ℝ))
      (((σ p.2 : ℕ) : ℝ), ((π p.2 : ℕ) : ℝ)) = _
    rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hpos_term, Finset.sum_congr rfl hneg_term]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
    have hdiff_card : ((D \ (D₁ ∪ D₂)).card : ℝ) = (D.card : ℝ) - ((D₁ ∪ D₂).card : ℝ) := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      have hcast : ((D \ (D₁ ∪ D₂)).card : ℝ) + ((D₁ ∪ D₂).card : ℝ) = (D.card : ℝ) := by
        exact_mod_cast h
      linarith
    rw [hdiff_card, card_offDiag_fin n, hunion_card]
    push_cast
    ring

/-- For $n \ge 2$, the finite-sample Kendall U-statistic `ProbabilityTheory.kendallUStat` on
`(σ i, π i)` equals $1 - \frac{2 d_\tau(\sigma, \pi)}{\binom{n}{2}}$. -/
theorem kendallUStat_perm_eq_one_sub (hn : 2 ≤ n) (σ π : Equiv.Perm (Fin n)) :
    ProbabilityTheory.kendallUStat (fun i : Fin n ↦ (((σ i : ℕ) : ℝ), ((π i : ℕ) : ℝ))) =
      1 - 2 * (kendallDist σ π : ℝ) / (n.choose 2 : ℝ) := by
  have hn_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_ne_zero (by linarith) (by linarith)
  have hchoose_nat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub]
        exact ⟨(2 * k + 1) * k, by ring⟩
    exact Nat.mul_div_cancel' hdiv
  have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (show 1 ≤ n by omega)
    have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hchoose_nat
    rwa [h1] at hcast
  have hmul := mul_kendallUStat_perm_eq σ π
  have hdiv : ProbabilityTheory.kendallUStat
      (fun i : Fin n ↦ (((σ i : ℕ) : ℝ), ((π i : ℕ) : ℝ))) =
      ((n : ℝ) * ((n : ℝ) - 1) - 4 * (kendallDist σ π : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [eq_div_iff hn_ne, mul_comm]
    exact hmul
  rw [hdiv, sub_div, div_self hn_ne, ← hchoose]
  have hchoose_ne : (n.choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hn))
  field_simp [hchoose_ne]
  ring

/-- For $n \ge 2$, `ProbabilityTheory.kendallUStat` on `(σ i, π i)` equals
`permKendallTau σ π`. -/
theorem kendallUStat_perm_eq_permKendallTau (hn : 2 ≤ n) (σ π : Equiv.Perm (Fin n)) :
    ProbabilityTheory.kendallUStat (fun i : Fin n ↦ (((σ i : ℕ) : ℝ), ((π i : ℕ) : ℝ))) =
      permKendallTau σ π :=
  (kendallUStat_perm_eq_one_sub hn σ π).trans (permKendallTau_def σ π).symm

end InducedRankingsAndKendallTau

end Papers.arxiv_2202_00211
