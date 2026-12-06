module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.Supersaturation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Matrix Norms, Sparsity Counts, and Discrepancy Body Scaling

This module formalizes the foundational matrix and vector norms, row/column submatrix restrictions,
column/row sparsity counts, and Spencer discrepancy polytope scaling properties used in the
nearly input-sparsity time algorithm for Spencer's theorem (`arXiv:2206.04549v1`).

1. **Matrix and vector norms (`dotProd`, `matVec`, `vecL2NormSq`, `vecL2Norm`, `vecLinfNorm`,
   `maxEntryNorm`, `colL2Norm`, `maxColL2Norm`, `rowL2Norm`, `maxRowL2Norm`)**: Euclidean inner
   products, matrix-vector products, $\ell_2$ and $\ell_\infty$ vector norms, entrywise
   $\ell_1 \to \ell_\infty$ norm, column/row $\ell_2$ norms, Cauchy--Schwarz inequalities, and
   diagonal/submatrix norm monotonicity.
2. **Matrix sparsity and row/column reductions (`colNnz`, `rowNnz`, `matrixNnz`, `heavyCols`,
   `nonzeroRows`, `colRestrict`, `rowRestrict`)**: nonzero counts, double-counting equivalence,
   invariance under diagonal scaling and submatrix restriction, all-zero row removal
   (`card_nonzeroRows_le_matrixNnz`), and Markov's inequality for heavy columns.
3. **Spencer discrepancy polytope scaling (`spencerBody_add_smul_mem`, `spencerBody_smul_mem`,
   `spencerThreshold_submatrix_le`)**: additive perturbation, radial contraction closure, and
   submatrix Spencer threshold monotonicity in `Discrepancy.spencerBody`.

## Main declarations

- `Papers.arxiv_2206_04549.dotProd`, `Papers.arxiv_2206_04549.matVec`,
  `Papers.arxiv_2206_04549.vecL2NormSq`, `Papers.arxiv_2206_04549.vecL2Norm`,
  `Papers.arxiv_2206_04549.vecLinfNorm`: inner product, matrix-vector product, and norms.
- `Papers.arxiv_2206_04549.maxEntryNorm`, `Papers.arxiv_2206_04549.colL2Norm`,
  `Papers.arxiv_2206_04549.maxColL2Norm`, `Papers.arxiv_2206_04549.rowL2Norm`,
  `Papers.arxiv_2206_04549.maxRowL2Norm`, `Papers.arxiv_2206_04549.colRestrict`,
  `Papers.arxiv_2206_04549.rowRestrict`: matrix norms and submatrix restrictions.
- `Papers.arxiv_2206_04549.colNnz`, `Papers.arxiv_2206_04549.rowNnz`,
  `Papers.arxiv_2206_04549.matrixNnz`, `Papers.arxiv_2206_04549.heavyCols`,
  `Papers.arxiv_2206_04549.nonzeroRows`,
  `Papers.arxiv_2206_04549.card_filter_colNnz_ge_le`,
  `Papers.arxiv_2206_04549.card_nonzeroRows_le_matrixNnz`: sparsity counts and reductions.
- `Papers.arxiv_2206_04549.spencerBody_add_smul_mem`,
  `Papers.arxiv_2206_04549.spencerBody_smul_mem`,
  `Papers.arxiv_2206_04549.spencerThreshold_submatrix_le`: Spencer polytope scaling bounds.

## Source correspondence

Corresponds to `arXiv:2206.04549v1` (`main.tex`), Sections 1--3
and Appendix A:
- Matrix norms $\snorm{A}_{1 \to \infty}$, $\snorm{A}_{2 \to \infty}$, $\snorm{A}_{1 \to 2}$ and
  vector norms $\snorm{v}_2$, $\snorm{v}_\infty$: `maxEntryNorm`, `maxRowL2Norm`, `maxColL2Norm`,
  `vecL2Norm`, `vecLinfNorm`.
- Nonzero counts $\mathrm{nnz}(A)$ and heavy-column Markov bound for $\mathcal{C}_{\mathrm{Heavy}}$:
  `colNnz`, `rowNnz`, `matrixNnz`, `heavyCols`, `card_filter_colNnz_ge_le`.
- Discrepancy body scaling $x + \varepsilon z \in \Gamma_{A, C + C\varepsilon}$ and
  $(1 - \varepsilon) x \in \Gamma_{A, (1-\varepsilon)C}$: `spencerBody_add_smul_mem`,
  `spencerBody_smul_mem`.

## Formalization Notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Matrix and Vector Norms -/

section Norms

/-- Euclidean inner product $\sum_{j} x_j y_j$ on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
@[expose] def dotProd {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ j : Fin n, x j * y j

/-- Definitional formula for `dotProd`. -/
lemma dotProd_def {n : ℕ} (x y : Fin n → ℝ) : dotProd x y = ∑ j : Fin n, x j * y j := by rfl

/-- Pointwise evaluation for `dotProd`. -/
@[simp, grind =] lemma dotProd_apply {n : ℕ} (x y : Fin n → ℝ) :
    dotProd x y = ∑ j : Fin n, x j * y j := by rfl

/-- Matrix-vector product $A x$ on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
@[expose] def matVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ j : Fin n, A i j * x j

/-- Definitional formula for `matVec`. -/
lemma matVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    matVec A x = fun i ↦ ∑ j : Fin n, A i j * x j := by rfl

/-- Pointwise evaluation for `matVec`. -/
@[simp, grind =] lemma matVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin m) : matVec A x i = ∑ j : Fin n, A i j * x j := by rfl

@[simp] lemma matVec_zero_vec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matVec A 0 = 0 := by ext i; simp

lemma matVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x y : Fin n → ℝ) :
    matVec A (x + y) = matVec A x + matVec A y := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

lemma matVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x y : Fin n → ℝ) :
    matVec A (x - y) = matVec A x - matVec A y := by
  ext i; simp [mul_sub, Finset.sum_sub_distrib]

lemma matVec_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    matVec A (c • x) = c • matVec A x := by
  ext i; rw [matVec_apply, Pi.smul_apply, smul_eq_mul, matVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Pi.smul_apply, smul_eq_mul]; ring

lemma matVec_mul_diagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d x : Fin n → ℝ) :
    matVec (A * Matrix.diagonal d) x = matVec A (fun j ↦ d j * x j) := by
  ext i; simp [Matrix.mul_diagonal, mul_assoc]

/-- Squared Euclidean norm $\sum_j x_j^2$ on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
@[expose] def vecL2NormSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j : Fin n, (x j) ^ 2

lemma vecL2NormSq_def {n : ℕ} (x : Fin n → ℝ) : vecL2NormSq x = ∑ j : Fin n, (x j) ^ 2 := by rfl

@[simp, grind =] lemma vecL2NormSq_apply {n : ℕ} (x : Fin n → ℝ) :
    vecL2NormSq x = ∑ j : Fin n, (x j) ^ 2 := by rfl

lemma vecL2NormSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vecL2NormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma vecL2NormSq_zero (n : ℕ) : vecL2NormSq (0 : Fin n → ℝ) = 0 := by simp

/-- Euclidean $\ell_2$ norm $\sqrt{\sum_j x_j^2}$ on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
@[expose] noncomputable def vecL2Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := √(vecL2NormSq x)

lemma vecL2Norm_def {n : ℕ} (x : Fin n → ℝ) : vecL2Norm x = √(vecL2NormSq x) := by rfl

@[simp, grind =] lemma vecL2Norm_apply {n : ℕ} (x : Fin n → ℝ) :
    vecL2Norm x = √(vecL2NormSq x) := by rfl

lemma vecL2Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vecL2Norm x := Real.sqrt_nonneg _

lemma vecL2Norm_zero (n : ℕ) : vecL2Norm (0 : Fin n → ℝ) = 0 := by simp

private lemma finset_sup_nnreal_le_iff {ι : Type*} [Fintype ι] (f : ι → ℝ≥0) (c : ℝ≥0) :
    ((Finset.univ.sup f : ℝ≥0) : ℝ) ≤ (c : ℝ) ↔ ∀ i : ι, (f i : ℝ) ≤ (c : ℝ) := by
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h i ↦ NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i)),
    fun h i _ ↦ NNReal.coe_le_coe.mp (h i)⟩

/-- Supremum norm $\max_j |x_j|$ on $\mathrm{Fin}\,n \to \mathbb{R}$ (equal to $0$ when $n = 0$). -/
@[expose] noncomputable def vecLinfNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((Finset.univ.sup fun j : Fin n ↦ (⟨|x j|, abs_nonneg (x j)⟩ : ℝ≥0) : ℝ≥0) : ℝ)

lemma vecLinfNorm_def {n : ℕ} (x : Fin n → ℝ) :
    vecLinfNorm x =
      ((Finset.univ.sup fun j : Fin n ↦ (⟨|x j|, abs_nonneg (x j)⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by rfl

lemma vecLinfNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vecLinfNorm x := NNReal.coe_nonneg _

@[simp] lemma vecLinfNorm_zero_dim (x : Fin 0 → ℝ) : vecLinfNorm x = 0 := by
  simp [vecLinfNorm_def]; rfl

lemma abs_apply_le_vecLinfNorm {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : |x j| ≤ vecLinfNorm x :=
  Finset.le_sup (f := fun k : Fin n ↦ (⟨|x k|, abs_nonneg (x k)⟩ : ℝ≥0)) (Finset.mem_univ j)

lemma vecLinfNorm_le_iff {n : ℕ} (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    vecLinfNorm x ≤ c ↔ ∀ j : Fin n, |x j| ≤ c :=
  finset_sup_nnreal_le_iff (fun j : Fin n ↦ (⟨|x j|, abs_nonneg (x j)⟩ : ℝ≥0)) ⟨c, hc⟩

@[simp] lemma vecLinfNorm_zero (n : ℕ) : vecLinfNorm (0 : Fin n → ℝ) = 0 :=
  le_antisymm ((vecLinfNorm_le_iff 0 le_rfl).mpr fun _ ↦ by simp) (vecLinfNorm_nonneg 0)

lemma vecLinfNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    vecLinfNorm (x + y) ≤ vecLinfNorm x + vecLinfNorm y := by
  rw [vecLinfNorm_le_iff _ (add_nonneg (vecLinfNorm_nonneg x) (vecLinfNorm_nonneg y))]
  intro j
  exact (abs_add_le (x j) (y j)).trans
    (add_le_add (abs_apply_le_vecLinfNorm x j) (abs_apply_le_vecLinfNorm y j))

lemma vecLinfNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    vecLinfNorm (c • x) = |c| * vecLinfNorm x := by
  refine le_antisymm ?_ ?_
  · rw [vecLinfNorm_le_iff _ (mul_nonneg (abs_nonneg c) (vecLinfNorm_nonneg x))]
    intro j
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_vecLinfNorm x j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos]
      rw [vecLinfNorm_le_iff _ (div_nonneg (vecLinfNorm_nonneg (c • x)) hc_pos.le)]
      intro j
      rw [le_div_iff₀' hc_pos, ← abs_mul]
      simpa [Pi.smul_apply, smul_eq_mul] using abs_apply_le_vecLinfNorm (c • x) j

/-- Maximum entry magnitude $\max_{i, j} |A_{i, j}|$ of a matrix (equal to $0$ when $m = 0$ or
$n = 0$). -/
@[expose] noncomputable def maxEntryNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun p : Fin m × Fin n ↦
    (⟨|A p.1 p.2|, abs_nonneg (A p.1 p.2)⟩ : ℝ≥0) : ℝ≥0) : ℝ)

lemma maxEntryNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxEntryNorm A =
      ((Finset.univ.sup fun p : Fin m × Fin n ↦
        (⟨|A p.1 p.2|, abs_nonneg (A p.1 p.2)⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by rfl

lemma maxEntryNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maxEntryNorm A :=
  NNReal.coe_nonneg _

lemma abs_apply_le_maxEntryNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ maxEntryNorm A :=
  Finset.le_sup (f := fun p : Fin m × Fin n ↦ (⟨|A p.1 p.2|, abs_nonneg (A p.1 p.2)⟩ : ℝ≥0))
    (Finset.mem_univ (i, j))

lemma maxEntryNorm_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxEntryNorm A ≤ c ↔ ∀ i j, |A i j| ≤ c :=
  (finset_sup_nnreal_le_iff
    (fun p : Fin m × Fin n ↦ (⟨|A p.1 p.2|, abs_nonneg (A p.1 p.2)⟩ : ℝ≥0)) ⟨c, hc⟩).trans
    ⟨fun h i j ↦ h (i, j), fun h p ↦ h p.1 p.2⟩

/-- Restricting the columns of $A \in M_{m \times n}(\mathbb{R})$ to a finite subset $S \subseteq
\mathrm{Fin}\,n$ via its order embedding. -/
@[expose] def colRestrict {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    Matrix (Fin m) (Fin S.card) ℝ :=
  A.submatrix id (S.orderEmbOfFin rfl)

lemma colRestrict_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    colRestrict A S = A.submatrix id (S.orderEmbOfFin rfl) := by rfl

@[simp, grind =] lemma colRestrict_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : Fin m) (j : Fin S.card) :
    colRestrict A S i j = A i (S.orderEmbOfFin rfl j) := by rfl

/-- Restricting the rows of $A \in M_{m \times n}(\mathbb{R})$ to a finite subset $R \subseteq
\mathrm{Fin}\,m$ via its order embedding. -/
@[expose] def rowRestrict {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (R : Finset (Fin m)) :
    Matrix (Fin R.card) (Fin n) ℝ :=
  A.submatrix (R.orderEmbOfFin rfl) id

lemma rowRestrict_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (R : Finset (Fin m)) :
    rowRestrict A R = A.submatrix (R.orderEmbOfFin rfl) id := by rfl

@[simp, grind =] lemma rowRestrict_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) (i : Fin R.card) (j : Fin n) :
    rowRestrict A R i j = A (R.orderEmbOfFin rfl i) j := by rfl

/-- Right-multiplying $A$ by a diagonal matrix with entries in $[-1, 1]$ does not increase
`maxEntryNorm`. -/
theorem maxEntryNorm_mul_diag_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ j, |d j| ≤ 1) :
    maxEntryNorm (A * Matrix.diagonal d) ≤ maxEntryNorm A := by
  rw [maxEntryNorm_le_iff _ (maxEntryNorm_nonneg A)]
  intro i j; rw [Matrix.mul_diagonal, abs_mul]
  exact (mul_le_mul (abs_apply_le_maxEntryNorm A i j) (hd j) (abs_nonneg _)
    (maxEntryNorm_nonneg A)).trans_eq (mul_one _)

/-- Restricting $A$ to a subset of columns does not increase `maxEntryNorm`. -/
theorem maxEntryNorm_colRestrict_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) : maxEntryNorm (colRestrict A S) ≤ maxEntryNorm A := by
  rw [maxEntryNorm_le_iff _ (maxEntryNorm_nonneg A)]
  exact fun i j ↦ abs_apply_le_maxEntryNorm A i _

/-- Restricting $A$ to a subset of rows does not increase `maxEntryNorm`. -/
theorem maxEntryNorm_rowRestrict_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) : maxEntryNorm (rowRestrict A R) ≤ maxEntryNorm A := by
  rw [maxEntryNorm_le_iff _ (maxEntryNorm_nonneg A)]
  exact fun i j ↦ abs_apply_le_maxEntryNorm A _ j

private lemma sqrt_sum_sq_le_of_abs_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ t ∈ s, |f t| ≤ M) :
    √(∑ t ∈ s, (f t) ^ 2) ≤ √(s.card : ℝ) * M := by
  have hsq : ∑ t ∈ s, (f t) ^ 2 ≤ (s.card : ℝ) * M ^ 2 :=
    (Finset.sum_le_sum fun t ht ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f t)) (hf t ht) 2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  calc √(∑ t ∈ s, (f t) ^ 2) ≤ √((s.card : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(s.card : ℝ) * √(M ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = √(s.card : ℝ) * M := by rw [Real.sqrt_sq hM]

/-- Squared Euclidean norm $\sum_i A_{i, j}^2$ of column $j$ of $A$. -/
@[expose] def colL2NormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, (A i j) ^ 2

lemma colL2NormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colL2NormSq A j = ∑ i : Fin m, (A i j) ^ 2 := by rfl

@[simp, grind =] lemma colL2NormSq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colL2NormSq A j = ∑ i : Fin m, (A i j) ^ 2 := by rfl

lemma colL2NormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ colL2NormSq A j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean norm $\sqrt{\sum_i A_{i, j}^2}$ of column $j$ of $A$. -/
@[expose] noncomputable def colL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  √(colL2NormSq A j)

lemma colL2Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colL2Norm A j = √(colL2NormSq A j) := by rfl

@[simp, grind =] lemma colL2Norm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colL2Norm A j = √(colL2NormSq A j) := by rfl

lemma colL2Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ colL2Norm A j := Real.sqrt_nonneg _

/-- Maximum column $\ell_2$ norm $\max_j \|A_{\cdot, j}\|_2$ of $A$ (equal to $0$ when $n = 0$). -/
@[expose] noncomputable def maxColL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun j : Fin n ↦
    (⟨colL2Norm A j, colL2Norm_nonneg A j⟩ : ℝ≥0) : ℝ≥0) : ℝ)

lemma maxColL2Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxColL2Norm A =
      ((Finset.univ.sup fun j : Fin n ↦
        (⟨colL2Norm A j, colL2Norm_nonneg A j⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by rfl

lemma maxColL2Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maxColL2Norm A :=
  NNReal.coe_nonneg _

lemma colL2Norm_le_maxColL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colL2Norm A j ≤ maxColL2Norm A :=
  Finset.le_sup (f := fun k : Fin n ↦ (⟨colL2Norm A k, colL2Norm_nonneg A k⟩ : ℝ≥0))
    (Finset.mem_univ j)

lemma maxColL2Norm_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxColL2Norm A ≤ c ↔ ∀ j : Fin n, colL2Norm A j ≤ c :=
  finset_sup_nnreal_le_iff (fun j : Fin n ↦ (⟨colL2Norm A j, colL2Norm_nonneg A j⟩ : ℝ≥0)) ⟨c, hc⟩

/-- The maximum column $\ell_2$ norm is at most $\sqrt{m} \cdot \mathrm{maxEntryNorm}(A)$. -/
theorem maxColL2Norm_le_sqrt_mul_maxEntryNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxColL2Norm A ≤ √(m : ℝ) * maxEntryNorm A := by
  rw [maxColL2Norm_le_iff _ (mul_nonneg (Real.sqrt_nonneg _) (maxEntryNorm_nonneg A))]
  exact fun j ↦ by
    simpa [colL2Norm_apply, colL2NormSq_apply] using
      sqrt_sum_sq_le_of_abs_le Finset.univ (fun i ↦ A i j) (maxEntryNorm_nonneg A)
        (fun i _ ↦ abs_apply_le_maxEntryNorm A i j)

/-- Squared Euclidean norm $\sum_j A_{i, j}^2$ of row $i$ of $A$. -/
@[expose] def rowL2NormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, (A i j) ^ 2

lemma rowL2NormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowL2NormSq A i = ∑ j : Fin n, (A i j) ^ 2 := by rfl

@[simp, grind =] lemma rowL2NormSq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowL2NormSq A i = ∑ j : Fin n, (A i j) ^ 2 := by rfl

lemma rowL2NormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ rowL2NormSq A i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean norm $\sqrt{\sum_j A_{i, j}^2}$ of row $i$ of $A$. -/
@[expose] noncomputable def rowL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  √(rowL2NormSq A i)

lemma rowL2Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowL2Norm A i = √(rowL2NormSq A i) := by rfl

@[simp, grind =] lemma rowL2Norm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowL2Norm A i = √(rowL2NormSq A i) := by rfl

lemma rowL2Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ rowL2Norm A i := Real.sqrt_nonneg _

/-- Maximum row $\ell_2$ norm $\max_i \|A_{i, \cdot}\|_2$ of $A$ (equal to $0$ when $m = 0$). -/
@[expose] noncomputable def maxRowL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin m ↦
    (⟨rowL2Norm A i, rowL2Norm_nonneg A i⟩ : ℝ≥0) : ℝ≥0) : ℝ)

lemma maxRowL2Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxRowL2Norm A =
      ((Finset.univ.sup fun i : Fin m ↦
        (⟨rowL2Norm A i, rowL2Norm_nonneg A i⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by rfl

lemma maxRowL2Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maxRowL2Norm A :=
  NNReal.coe_nonneg _

lemma rowL2Norm_le_maxRowL2Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowL2Norm A i ≤ maxRowL2Norm A :=
  Finset.le_sup (f := fun k : Fin m ↦ (⟨rowL2Norm A k, rowL2Norm_nonneg A k⟩ : ℝ≥0))
    (Finset.mem_univ i)

lemma maxRowL2Norm_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxRowL2Norm A ≤ c ↔ ∀ i : Fin m, rowL2Norm A i ≤ c :=
  finset_sup_nnreal_le_iff (fun i : Fin m ↦ (⟨rowL2Norm A i, rowL2Norm_nonneg A i⟩ : ℝ≥0)) ⟨c, hc⟩

/-- The maximum row $\ell_2$ norm is at most $\sqrt{n} \cdot \mathrm{maxEntryNorm}(A)$. -/
theorem maxRowL2Norm_le_sqrt_mul_maxEntryNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    maxRowL2Norm A ≤ √(n : ℝ) * maxEntryNorm A := by
  rw [maxRowL2Norm_le_iff _ (mul_nonneg (Real.sqrt_nonneg _) (maxEntryNorm_nonneg A))]
  exact fun i ↦ by
    simpa [rowL2Norm_apply, rowL2NormSq_apply] using
      sqrt_sum_sq_le_of_abs_le Finset.univ (fun j ↦ A i j) (maxEntryNorm_nonneg A)
        (fun j _ ↦ abs_apply_le_maxEntryNorm A i j)

/-- When `maxEntryNorm A ≤ 1`, the maximum row $\ell_2$ norm is at most $\sqrt{n}$. -/
theorem maxRowL2Norm_le_sqrt_of_maxEntryNorm_le_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1) :
    maxRowL2Norm A ≤ √(n : ℝ) :=
  (maxRowL2Norm_le_sqrt_mul_maxEntryNorm A).trans
    (by simpa using mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg n))

/-- Cauchy--Schwarz inequality for `dotProd`: $|\langle x, y \rangle| \le \|x\|_2 \|y\|_2$. -/
theorem abs_dotProd_le_vecL2Norm {n : ℕ} (x y : Fin n → ℝ) :
    |dotProd x y| ≤ vecL2Norm x * vecL2Norm y := by
  calc |dotProd x y| ≤ ∑ j : Fin n, |x j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |x j| * |y j| := Finset.sum_congr rfl fun j _ ↦ abs_mul (x j) (y j)
    _ ≤ √(∑ j : Fin n, |x j| ^ 2) * √(∑ j : Fin n, |y j| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ |x j|) (fun j ↦ |y j|)
    _ = vecL2Norm x * vecL2Norm y := by simp [vecL2Norm_apply, vecL2NormSq_apply, sq_abs]

/-- Euclidean norm bounded by $\sqrt{n}$ times supremum norm:
$\|x\|_2 \le \sqrt{n} \|x\|_\infty$. -/
theorem vecL2Norm_le_sqrt_mul_vecLinfNorm {n : ℕ} (x : Fin n → ℝ) :
    vecL2Norm x ≤ √(n : ℝ) * vecLinfNorm x := by
  simpa [vecL2Norm_apply, vecL2NormSq_apply] using
    sqrt_sum_sq_le_of_abs_le Finset.univ x (vecLinfNorm_nonneg x)
      (fun j _ ↦ abs_apply_le_vecLinfNorm x j)

/-- Supremum norm bounded by Euclidean norm: $\|x\|_\infty \le \|x\|_2$. -/
theorem vecLinfNorm_le_vecL2Norm {n : ℕ} (x : Fin n → ℝ) :
    vecLinfNorm x ≤ vecL2Norm x := by
  rw [vecLinfNorm_le_iff _ (vecL2Norm_nonneg x)]
  exact fun j ↦ (Real.sqrt_sq_eq_abs (x j)).symm.trans_le <| Real.sqrt_le_sqrt <|
    Finset.single_le_sum (f := fun k : Fin n ↦ (x k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Coordinatewise Cauchy--Schwarz bound: $|(A x)_i| \le \|A_{i, \cdot}\|_2 \|x\|_2$. -/
theorem abs_matVec_le_rowL2Norm_mul_vecL2Norm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) :
    |matVec A x i| ≤ rowL2Norm A i * vecL2Norm x :=
  abs_dotProd_le_vecL2Norm (A i) x

/-- Operator $\ell_1 \to \ell_\infty$ bound:
$\|A x\|_\infty \le \mathrm{maxEntryNorm}(A) \sum_j |x_j|$. -/
theorem vecLinfNorm_matVec_le_maxEntryNorm_mul_sum_abs {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    vecLinfNorm (matVec A x) ≤ maxEntryNorm A * ∑ j : Fin n, |x j| := by
  rw [vecLinfNorm_le_iff _ (mul_nonneg (maxEntryNorm_nonneg A)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
  intro i
  calc |matVec A x i| ≤ ∑ j : Fin n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul (A i j) (x j)
    _ ≤ ∑ j : Fin n, maxEntryNorm A * |x j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (abs_apply_le_maxEntryNorm A i j) (abs_nonneg _)
    _ = maxEntryNorm A * ∑ j : Fin n, |x j| := (Finset.mul_sum _ _ _).symm

/-- When `maxEntryNorm A ≤ 1`, $\|A x\|_\infty \le \sum_j |x_j|$. -/
theorem vecLinfNorm_matVec_le_of_maxEntryNorm_le_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (hA : maxEntryNorm A ≤ 1) :
    vecLinfNorm (matVec A x) ≤ ∑ j : Fin n, |x j| :=
  (vecLinfNorm_matVec_le_maxEntryNorm_mul_sum_abs A x).trans
    (by simpa using mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

end Norms

/-! ### Section 2: Matrix Sparsity and Submatrix Reductions -/

section Sparsity

/-- Number of nonzero entries in column $j$ of $A \in M_{m \times n}(\mathbb{R})$. -/
@[expose] noncomputable def colNnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).card

lemma colNnz_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNnz A j = (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).card := by rfl

@[simp, grind =] lemma colNnz_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNnz A j = (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).card := by rfl

/-- Number of nonzero entries in row $i$ of $A \in M_{m \times n}(\mathbb{R})$. -/
@[expose] noncomputable def rowNnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card

lemma rowNnz_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNnz A i = (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card := by rfl

@[simp, grind =] lemma rowNnz_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNnz A i = (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card := by rfl

/-- Total number of nonzero entries $\mathrm{nnz}(A) = \sum_j \mathrm{colNnz}(A, j)$ of $A$. -/
@[expose] noncomputable def matrixNnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  ∑ j : Fin n, colNnz A j

lemma matrixNnz_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixNnz A = ∑ j : Fin n, colNnz A j := by rfl

/-- Set of heavy columns $\{j \in \mathrm{Fin}\,n \mid T \le \mathrm{colNnz}(A, j)\}$ at
threshold $T$. -/
@[expose]
noncomputable def heavyCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ T ≤ (colNnz A j : ℝ)

lemma heavyCols_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (T : ℝ) :
    heavyCols A T = Finset.univ.filter fun j : Fin n ↦ T ≤ (colNnz A j : ℝ) := by rfl

@[simp, grind =] lemma mem_heavyCols_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : ℝ) (j : Fin n) : j ∈ heavyCols A T ↔ T ≤ (colNnz A j : ℝ) := by
  rw [heavyCols_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ j)

/-- Set of rows of $A$ containing at least one nonzero entry. -/
@[expose] noncomputable def nonzeroRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ rowNnz A i ≠ 0

lemma nonzeroRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroRows A = Finset.univ.filter fun i : Fin m ↦ rowNnz A i ≠ 0 := by rfl

@[simp, grind =] lemma mem_nonzeroRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    i ∈ nonzeroRows A ↔ rowNnz A i ≠ 0 := by
  rw [nonzeroRows_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ i)

/-- Column $\ell_2$ norm bounded by $\sqrt{\mathrm{colNnz}(A, j)} \cdot
\mathrm{maxEntryNorm}(A)$. -/
theorem colL2Norm_le_sqrt_colNnz_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colL2Norm A j ≤ √(colNnz A j : ℝ) * maxEntryNorm A := by
  classical
  let nz : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0
  have hsplit : colL2NormSq A j = ∑ i ∈ nz, (A i j) ^ 2 := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ A i j ≠ 0)
      (fun i ↦ (A i j) ^ 2)).symm
    have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ A i j ≠ 0), (A i j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [Finset.mem_filter, not_not] at hi; simp [hi.2]
    rw [colL2NormSq_apply, h, hz, add_zero]
  rw [colL2Norm_apply, hsplit]
  simpa [nz, colNnz_apply] using
    sqrt_sum_sq_le_of_abs_le nz (fun i ↦ A i j) (maxEntryNorm_nonneg A)
      (fun i _ ↦ abs_apply_le_maxEntryNorm A i j)

/-- Double counting of nonzero entries: `matrixNnz A` equals the sum of `rowNnz A i` over rows. -/
theorem matrixNnz_eq_sum_rowNnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixNnz A = ∑ i : Fin m, rowNnz A i := by
  classical
  simp only [matrixNnz_def, colNnz_apply, rowNnz_apply, Finset.card_filter]
  exact Finset.sum_comm

/-- Right-multiplying $A$ by a diagonal matrix does not increase `matrixNnz`. -/
theorem matrixNnz_mul_diag_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    matrixNnz (A * Matrix.diagonal d) ≤ matrixNnz A := by
  classical
  rw [matrixNnz_def, matrixNnz_def]
  refine Finset.sum_le_sum fun j _ ↦ Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Matrix.mul_diagonal] at hi ⊢
  exact ⟨hi.1, left_ne_zero_of_mul hi.2⟩

/-- Total nonzero count of `colRestrict A S` equals the sum of `colNnz A j` over `j ∈ S`. -/
theorem matrixNnz_colRestrict_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) : matrixNnz (colRestrict A S) = ∑ j ∈ S, colNnz A j := by
  classical
  rw [matrixNnz_def, ← Finset.sum_coe_sort S (fun j ↦ colNnz A j),
    ← Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun x : S ↦ colNnz A x.1)]
  rfl

/-- Restricting $A$ to a subset of columns does not increase `matrixNnz`. -/
theorem matrixNnz_colRestrict_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) : matrixNnz (colRestrict A S) ≤ matrixNnz A := by
  rw [matrixNnz_colRestrict_eq_sum, matrixNnz_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Total nonzero count of `rowRestrict A R` equals the sum of `rowNnz A i` over `i ∈ R`. -/
theorem matrixNnz_rowRestrict_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) : matrixNnz (rowRestrict A R) = ∑ i ∈ R, rowNnz A i := by
  classical
  rw [matrixNnz_eq_sum_rowNnz, ← Finset.sum_coe_sort R (fun i ↦ rowNnz A i),
    ← Equiv.sum_comp (R.orderIsoOfFin rfl).toEquiv (fun x : R ↦ rowNnz A x.1)]
  rfl

/-- Restricting $A$ to a subset of rows does not increase `matrixNnz`. -/
theorem matrixNnz_rowRestrict_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) : matrixNnz (rowRestrict A R) ≤ matrixNnz A := by
  rw [matrixNnz_rowRestrict_eq_sum, matrixNnz_eq_sum_rowNnz]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Number of nonzero rows is at most `matrixNnz A`. -/
theorem card_nonzeroRows_le_matrixNnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (nonzeroRows A).card ≤ matrixNnz A := by
  rw [matrixNnz_eq_sum_rowNnz]
  calc (nonzeroRows A).card
      = ∑ _i ∈ nonzeroRows A, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ nonzeroRows A, rowNnz A i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hne : rowNnz A i ≠ 0 := (mem_nonzeroRows_iff A i).mp hi
        omega
    _ ≤ ∑ i : Fin m, rowNnz A i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Restricting $A$ to `nonzeroRows A` preserves `vecLinfNorm (matVec A v)` for every `v`. -/
theorem vecLinfNorm_matVec_rowRestrict_nonzeroRows {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecLinfNorm (matVec (rowRestrict A (nonzeroRows A)) v) = vecLinfNorm (matVec A v) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [vecLinfNorm_le_iff _ (vecLinfNorm_nonneg _)]
    intro i
    rw [matVec_apply]
    simpa [rowRestrict_apply] using
      abs_apply_le_vecLinfNorm (matVec A v) ((nonzeroRows A).orderEmbOfFin rfl i)
  · rw [vecLinfNorm_le_iff _ (vecLinfNorm_nonneg _)]
    intro i
    by_cases hi : i ∈ nonzeroRows A
    · obtain ⟨k, hkx⟩ := ((nonzeroRows A).orderIsoOfFin rfl).surjective ⟨i, hi⟩
      have hk : (nonzeroRows A).orderEmbOfFin rfl k = i := congrArg Subtype.val hkx
      rw [← hk]
      simpa [rowRestrict_apply] using
        abs_apply_le_vecLinfNorm (matVec (rowRestrict A (nonzeroRows A)) v) k
    · have hzero : rowNnz A i = 0 := by
        simpa [mem_nonzeroRows_iff] using hi
      have hent : ∀ j : Fin n, A i j = 0 := fun j ↦ by
        by_contra hne
        have hpos : 0 < rowNnz A i := Finset.card_pos.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
        omega
      have hmv : matVec A v i = 0 := by simp [matVec_apply, hent]
      rw [hmv, abs_zero]
      exact vecLinfNorm_nonneg _

/-- Markov's inequality for heavy columns: for `0 < T`, the number of columns with at least $T$
nonzero entries is at most $\mathrm{matrixNnz}(A) / T$. -/
theorem card_heavyCols_le_div {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) : ((heavyCols A T).card : ℝ) ≤ (matrixNnz A : ℝ) / T := by
  rw [le_div_iff₀ hT]
  calc ((heavyCols A T).card : ℝ) * T
      = ∑ _j ∈ heavyCols A T, T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ heavyCols A T, (colNnz A j : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ (mem_heavyCols_iff A T j).mp hj
    _ ≤ ∑ j : Fin n, (colNnz A j : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    _ = (matrixNnz A : ℝ) := by rw [matrixNnz_def, Nat.cast_sum]

/-- Markov product bound for heavy columns: for `0 < T`,
$|\{j \mid T \le \mathrm{colNnz}(A, j)\}| \cdot T \le \mathrm{matrixNnz}(A)$. -/
theorem card_filter_colNnz_ge_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) :
    ((Finset.univ.filter fun j : Fin n ↦ T ≤ (colNnz A j : ℝ)).card : ℝ) * T ≤
      (matrixNnz A : ℝ) :=
  (le_div_iff₀ hT).mp (card_heavyCols_le_div A hT)

end Sparsity

/-! ### Section 3: Spencer Discrepancy Polytope Scaling Helpers -/

section SpencerScaling

/-- If $x, z \in \mathrm{spencerBody}\,A\,C$, $0 \le \varepsilon$, and $x + \varepsilon z \in
[-1, 1]^n$, then $x + \varepsilon z \in \mathrm{spencerBody}\,A\,(C + C \varepsilon)$. -/
theorem spencerBody_add_smul_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C ε : ℝ}
    {x z : Fin n → ℝ} (hx : x ∈ Discrepancy.spencerBody A C)
    (hz : z ∈ Discrepancy.spencerBody A C)
    (hε : 0 ≤ ε) (hbox : ∀ j, |x j + ε * z j| ≤ 1) :
    (fun j ↦ x j + ε * z j) ∈ Discrepancy.spencerBody A (C + C * ε) := by
  rw [Discrepancy.mem_spencerBody_iff] at hx hz ⊢
  refine ⟨hbox, fun i ↦ ?_⟩
  have hlin : ∑ j : Fin n, A i j * (x j + ε * z j) =
      (∑ j : Fin n, A i j * x j) + ε * ∑ j : Fin n, A i j * z j := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin]
  calc |(∑ j : Fin n, A i j * x j) + ε * ∑ j : Fin n, A i j * z j|
      ≤ |∑ j : Fin n, A i j * x j| + |ε * ∑ j : Fin n, A i j * z j| := abs_add_le _ _
    _ = |∑ j : Fin n, A i j * x j| + ε * |∑ j : Fin n, A i j * z j| := by
        rw [abs_mul, abs_of_nonneg hε]
    _ ≤ Discrepancy.spencerThreshold m n C + ε * Discrepancy.spencerThreshold m n C :=
        add_le_add (hx.2 i) (mul_le_mul_of_nonneg_left (hz.2 i) hε)
    _ = Discrepancy.spencerThreshold m n (C + C * ε) := by
        rw [Discrepancy.spencerThreshold_apply, Discrepancy.spencerThreshold_apply]; ring

/-- If $x \in \mathrm{spencerBody}\,A\,C$ and $0 \le \alpha \le 1$, then
$\alpha x \in \mathrm{spencerBody}\,A\,(\alpha C)$. -/
theorem spencerBody_smul_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C α : ℝ}
    {x : Fin n → ℝ} (hx : x ∈ Discrepancy.spencerBody A C) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun j ↦ α * x j) ∈ Discrepancy.spencerBody A (α * C) := by
  rw [Discrepancy.mem_spencerBody_iff] at hx ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul hα1 (hx.1 j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have hlin : ∑ j : Fin n, A i j * (α * x j) = α * ∑ j : Fin n, A i j * x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul_of_nonneg_left (hx.2 i) hα0).trans_eq
      (by rw [Discrepancy.spencerThreshold_apply, Discrepancy.spencerThreshold_apply]; ring)

lemma mem_spencerBody_iff_vecLinfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (x : Fin n → ℝ) :
    x ∈ Discrepancy.spencerBody A C ↔
      vecLinfNorm x ≤ 1 ∧ vecLinfNorm (matVec A x) ≤ Discrepancy.spencerThreshold m n C := by
  rw [Discrepancy.mem_spencerBody_iff, vecLinfNorm_le_iff x zero_le_one,
    vecLinfNorm_le_iff (matVec A x) (Discrepancy.spencerThreshold_nonneg m n hC)]
  rfl

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp

private lemma log_three_lt_two : Real.log 3 < 2 := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp : (3 : ℝ) < Real.exp 2 := by
    have hsq : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * √u := by
  have hsqrt_pos : 0 < √u := Real.sqrt_pos.mpr hu
  have h1 : Real.log (√u) ≤ √u - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  have h2 : Real.log u = 2 * Real.log (√u) := by
    have hsq : u = √u ^ 2 := (Real.sq_sqrt hu.le).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    push_cast
    ring
  linarith

/-- Submatrix Spencer threshold bound: for $n_H \le n$, $m' \le m$, and $C \ge 0$,
$\mathrm{spencerThreshold}\,m'\,n_H\,C \le 3 \cdot \mathrm{spencerThreshold}\,m\,n\,C$. -/
theorem spencerThreshold_submatrix_le {m' m nH n : ℕ} (hnH : nH ≤ n) (hm : m' ≤ m)
    {C : ℝ} (hC : 0 ≤ C) :
    Discrepancy.spencerThreshold m' nH C ≤ 3 * Discrepancy.spencerThreshold m n C := by
  rw [Discrepancy.spencerThreshold_apply, Discrepancy.spencerThreshold_apply]
  have hinner : (nH : ℝ) * Real.log ((m' : ℝ) / nH + 2) ≤
      9 * ((n : ℝ) * Real.log ((m : ℝ) / n + 2)) := by
    rcases Nat.eq_zero_or_pos nH with rfl | hnH_pos
    · simp only [CharP.cast_eq_zero, zero_mul]
      have hdiv : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
      have hlog : 0 < Real.log ((m : ℝ) / n + 2) := Real.log_pos (by linarith)
      positivity
    · have hn_pos : 0 < n := lt_of_lt_of_le hnH_pos hnH
      set a : ℝ := (nH : ℝ)
      set b : ℝ := (n : ℝ)
      set r' : ℝ := (m' : ℝ)
      set r : ℝ := (m : ℝ)
      have ha : 0 < a := Nat.cast_pos.mpr hnH_pos
      have hb : 0 < b := Nat.cast_pos.mpr hn_pos
      have hab : a ≤ b := Nat.cast_le.mpr hnH
      have hr' : 0 ≤ r' := Nat.cast_nonneg m'
      have hrr : r' ≤ r := Nat.cast_le.mpr hm
      have h1_le_ba : 1 ≤ b / a := (one_le_div ha).mpr hab
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
      have hlog_rb : Real.log 2 ≤ Real.log (r / b + 2) := by
        apply Real.log_le_log zero_lt_two
        have : 0 ≤ r / b := div_nonneg (Nat.cast_nonneg m) hb.le
        linarith
      have hsqrt_ba : a * √(b / a) ≤ b := by
        have hba_pos : 0 < b / a := div_pos hb ha
        calc a * √(b / a) = √(a ^ 2) * √(b / a) := by rw [Real.sqrt_sq ha.le]
          _ = √(a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
          _ = √(a * b) := by congr 1; field_simp [ha.ne']
          _ ≤ √(b * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hab hb.le)
          _ = b := by rw [← sq, Real.sqrt_sq hb.le]
      rcases le_total r' b with hr'b | hbr'
      · have harg_pos : 0 < r' / a + 2 := by positivity
        have harg_le : r' / a + 2 ≤ 3 * (b / a) := by
          have hdiv_le : r' / a ≤ b / a := div_le_div_of_nonneg_right hr'b ha.le
          linarith
        have hlog_le : Real.log (r' / a + 2) ≤ 2 + 2 * √(b / a) := by
          calc Real.log (r' / a + 2)
              ≤ Real.log (3 * (b / a)) := Real.log_le_log harg_pos harg_le
            _ = Real.log 3 + Real.log (b / a) :=
                Real.log_mul (by norm_num) (div_pos hb ha).ne'
            _ ≤ 2 + 2 * √(b / a) :=
                add_le_add log_three_lt_two.le (log_le_two_sqrt (div_pos hb ha))
        calc a * Real.log (r' / a + 2)
            ≤ a * (2 + 2 * √(b / a)) := mul_le_mul_of_nonneg_left hlog_le ha.le
          _ = 2 * a + 2 * (a * √(b / a)) := by ring
          _ ≤ 2 * b + 2 * b := by linarith
          _ = 8 * (b * (1 / 2)) := by ring
          _ ≤ 8 * (b * Real.log (r / b + 2)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hlog2.le.trans hlog_rb) hb.le) (by norm_num)
          _ ≤ 9 * (b * Real.log (r / b + 2)) := by
              have : 0 ≤ b * Real.log (r / b + 2) :=
                mul_nonneg hb.le (le_trans (by norm_num) (hlog2.le.trans hlog_rb))
              linarith
      · have harg_pos : 0 < r' / a + 2 := by positivity
        have harg_le : r' / a + 2 ≤ (b / a) * (r / b + 2) := by
          have h1 : r' / a = (b / a) * (r' / b) := by field_simp [ha.ne', hb.ne']
          have h2 : (b / a) * (r' / b) ≤ (b / a) * (r / b) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrr hb.le) (div_pos hb ha).le
          have h3 : (2 : ℝ) ≤ (b / a) * 2 := by linarith
          linarith
        have hlog_le : Real.log (r' / a + 2) ≤ 2 * √(b / a) + Real.log (r / b + 2) := by
          calc Real.log (r' / a + 2)
              ≤ Real.log ((b / a) * (r / b + 2)) := Real.log_le_log harg_pos harg_le
            _ = Real.log (b / a) + Real.log (r / b + 2) :=
                Real.log_mul (div_pos hb ha).ne' (by positivity)
            _ ≤ 2 * √(b / a) + Real.log (r / b + 2) :=
                add_le_add (log_le_two_sqrt (div_pos hb ha)) le_rfl
        calc a * Real.log (r' / a + 2)
            ≤ a * (2 * √(b / a) + Real.log (r / b + 2)) := mul_le_mul_of_nonneg_left hlog_le ha.le
          _ = 2 * (a * √(b / a)) + a * Real.log (r / b + 2) := by ring
          _ ≤ 2 * b + b * Real.log (r / b + 2) :=
              add_le_add (by linarith)
                (mul_le_mul_of_nonneg_right hab (le_trans (by norm_num) (hlog2.le.trans hlog_rb)))
          _ ≤ 4 * (b * Real.log (r / b + 2)) + b * Real.log (r / b + 2) := by
              have : b ≤ 2 * (b * Real.log (r / b + 2)) := by
                calc b = 2 * (b * (1 / 2)) := by ring
                  _ ≤ 2 * (b * Real.log (r / b + 2)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (hlog2.le.trans hlog_rb) hb.le) zero_le_two
              linarith
          _ ≤ 9 * (b * Real.log (r / b + 2)) := by
              have : 0 ≤ b * Real.log (r / b + 2) :=
                mul_nonneg hb.le (le_trans (by norm_num) (hlog2.le.trans hlog_rb))
              linarith
  have hsqrt : √((nH : ℝ) * Real.log ((m' : ℝ) / nH + 2)) ≤
      3 * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) := by
    have h9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc √((nH : ℝ) * Real.log ((m' : ℝ) / nH + 2))
        ≤ √(9 * ((n : ℝ) * Real.log ((m : ℝ) / n + 2))) := Real.sqrt_le_sqrt hinner
      _ = √9 * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) := Real.sqrt_mul (by norm_num) _
      _ = 3 * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) := by rw [h9]
  calc C * √((nH : ℝ) * Real.log ((m' : ℝ) / nH + 2))
      ≤ C * (3 * √((n : ℝ) * Real.log ((m : ℝ) / n + 2))) :=
        mul_le_mul_of_nonneg_left hsqrt hC
    _ = 3 * (C * √((n : ℝ) * Real.log ((m : ℝ) / n + 2))) := by ring

end SpencerScaling

attribute [nolint defsWithUnderscore] dotProd matVec vecL2NormSq vecL2Norm vecLinfNorm
attribute [nolint defsWithUnderscore] maxEntryNorm colL2NormSq colL2Norm maxColL2Norm
attribute [nolint defsWithUnderscore] rowL2NormSq rowL2Norm maxRowL2Norm colNnz rowNnz matrixNnz
attribute [nolint defsWithUnderscore] heavyCols nonzeroRows rowRestrict colRestrict

end Papers.arxiv_2206_04549
