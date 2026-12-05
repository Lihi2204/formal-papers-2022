module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Restricted SVD Type CUR Decomposition for Matrix Triplets", arXiv:2204.02113 (v5),
   https://arxiv.org/abs/2204.02113, DOI: https://doi.org/10.1137/22m1500666. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import PaperLib.Analysis.Matrix.RectangularSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.ModelReduction.Deim

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Basic Matrix Blocks, Restricted SVD, Double-GSVD, and Existence

Foundational matrix block calculus, norm bridges, and Restricted SVD theory for
*A Restricted SVD Type CUR Decomposition for Matrix Triplets* (`arXiv:2204.02113v5`, §3):

1. Block-partitioning matrix algebra (`finSplitEquiv`, `leftCols`, `rightCols`, `topRows`,
   `botRows`, `subBlock11`, `subBlock12`, `subBlock21`, `subBlock22`, `mul_split`) and bridges
   between `Matrix.qOpNorm 1`, `Matrix.spectralNorm`, and submatrix spectral norms.
2. Restricted SVD (`RestrictedSVD`, `IsQuasiDiagonal`, `RestrictedSVD.IsRestrictedSVD`),
   algebraic verification of the square and rectangular double-GSVD constructions
   (`doubleGSVD_square_eq`, `doubleGSVD_rect_eq`), scaling identities (`rsvd_scaling_relations`),
   and unconditional existence (`exists_restrictedSVD`) via QR and Paige–Saunders GSVD.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2204_02113

/-! ### 1. Block-Splitting Matrix Calculus and Norm Bridges -/

section BlockCalculus

/-- Canonical equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n` for `k ≤ n`. -/
def finSplitEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

@[simp] theorem finSplitEquiv_inl {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    finSplitEquiv hk (Sum.inl j) = Fin.castLE hk j := by
  ext; simp [finSplitEquiv]

@[simp] theorem finSplitEquiv_inr {n k : ℕ} (hk : k ≤ n) (j : Fin (n - k)) :
    (finSplitEquiv hk (Sum.inr j) : ℕ) = k + j.1 := by
  simp [finSplitEquiv]

/-- Leading `k` columns of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def leftCols {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  A.submatrix id (finSplitEquiv hk ∘ Sum.inl)

/-- Unfolded definition of `leftCols`. -/
theorem leftCols_def {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    leftCols hk A = A.submatrix id (finSplitEquiv hk ∘ Sum.inl) := by rfl

@[simp] theorem leftCols_apply {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin k) :
    leftCols hk A i j = A i (Fin.castLE hk j) := by
  simp [leftCols_def]

/-- Trailing `n - k` columns of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def rightCols {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n - k)) ℝ :=
  A.submatrix id (finSplitEquiv hk ∘ Sum.inr)

/-- Unfolded definition of `rightCols`. -/
theorem rightCols_def {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    rightCols hk A = A.submatrix id (finSplitEquiv hk ∘ Sum.inr) := by rfl

@[simp] theorem rightCols_apply {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin (n - k)) :
    rightCols hk A i j = A i (finSplitEquiv hk (Sum.inr j)) := by rfl

/-- Leading `k` rows of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def topRows {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  A.submatrix (finSplitEquiv hk ∘ Sum.inl) id

/-- Unfolded definition of `topRows`. -/
theorem topRows_def {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    topRows hk A = A.submatrix (finSplitEquiv hk ∘ Sum.inl) id := by rfl

@[simp] theorem topRows_apply {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin k) (j : Fin n) :
    topRows hk A i j = A (Fin.castLE hk i) j := by
  simp [topRows_def]

/-- Trailing `m - k` rows of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def botRows {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m - k)) (Fin n) ℝ :=
  A.submatrix (finSplitEquiv hk ∘ Sum.inr) id

/-- Unfolded definition of `botRows`. -/
theorem botRows_def {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    botRows hk A = A.submatrix (finSplitEquiv hk ∘ Sum.inr) id := by rfl

@[simp] theorem botRows_apply {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (m - k)) (j : Fin n) :
    botRows hk A i j = A (finSplitEquiv hk (Sum.inr i)) j := by rfl

/-- Top-left `k × k` block of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def subBlock11 {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  A.submatrix (finSplitEquiv hm ∘ Sum.inl) (finSplitEquiv hn ∘ Sum.inl)

@[simp] theorem subBlock11_apply {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin k) :
    subBlock11 hm hn A i j = A (Fin.castLE hm i) (Fin.castLE hn j) := by
  simp [subBlock11]

/-- Top-right `k × (n - k)` block of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def subBlock12 {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n - k)) ℝ :=
  A.submatrix (finSplitEquiv hm ∘ Sum.inl) (finSplitEquiv hn ∘ Sum.inr)

@[simp] theorem subBlock12_apply {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin k) (j : Fin (n - k)) :
    subBlock12 hm hn A i j = A (Fin.castLE hm i) (finSplitEquiv hn (Sum.inr j)) := by
  simp [subBlock12]

/-- Bottom-left `(m - k) × k` block of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def subBlock21 {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m - k)) (Fin k) ℝ :=
  A.submatrix (finSplitEquiv hm ∘ Sum.inr) (finSplitEquiv hn ∘ Sum.inl)

@[simp] theorem subBlock21_apply {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m - k)) (j : Fin k) :
    subBlock21 hm hn A i j = A (finSplitEquiv hm (Sum.inr i)) (Fin.castLE hn j) := by
  simp [subBlock21]

/-- Bottom-right `(m - k) × (n - k)` block of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def subBlock22 {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m - k)) (Fin (n - k)) ℝ :=
  A.submatrix (finSplitEquiv hm ∘ Sum.inr) (finSplitEquiv hn ∘ Sum.inr)

@[simp] theorem subBlock22_apply {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m - k)) (j : Fin (n - k)) :
    subBlock22 hm hn A i j =
      A (finSplitEquiv hm (Sum.inr i)) (finSplitEquiv hn (Sum.inr j)) := by
  simp [subBlock22]

@[simp] theorem topRows_transpose {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (leftCols hk A)ᵀ = topRows hk Aᵀ := by
  ext i j; rfl

@[simp] theorem botRows_transpose {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (rightCols hk A)ᵀ = botRows hk Aᵀ := by
  ext i j; rfl

@[simp] theorem leftCols_transpose {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (topRows hk A)ᵀ = leftCols hk Aᵀ := by
  ext i j; rfl

@[simp] theorem rightCols_transpose {m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (botRows hk A)ᵀ = rightCols hk Aᵀ := by
  ext i j; rfl

/-- Block-multiplication split across inner index `k ≤ m`:
`A * B = leftCols hk A * topRows hk B + rightCols hk A * botRows hk B`. -/
theorem mul_split {l m n k : ℕ} (hk : k ≤ m) (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    A * B = leftCols hk A * topRows hk B + rightCols hk A * botRows hk B := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (finSplitEquiv hk), Fintype.sum_sum_type]
  rfl

/-- Right-transpose block split:
`A * Bᵀ = leftCols hk A * (leftCols hk B)ᵀ + rightCols hk A * (rightCols hk B)ᵀ`. -/
theorem mul_transpose_split {l m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin l) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    A * Bᵀ = leftCols hk A * (leftCols hk B)ᵀ + rightCols hk A * (rightCols hk B)ᵀ := by
  rw [mul_split hk A Bᵀ, topRows_transpose, botRows_transpose]

/-- Block-split multiplication against a matrix `M` whose off-diagonal blocks at `k` vanish:
`A * M * Bᵀ = leftCols hm A * M₁₁ * (leftCols hn B)ᵀ + rightCols hm A * M₂₂ * (rightCols hn B)ᵀ`. -/
theorem mul_blockDiag_mul_transpose {l m n p k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (A : Matrix (Fin l) (Fin m) ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (h12 : subBlock12 hm hn M = 0) (h21 : subBlock21 hm hn M = 0) :
    A * M * Bᵀ =
      leftCols hm A * subBlock11 hm hn M * (leftCols hn B)ᵀ +
        rightCols hm A * subBlock22 hm hn M * (rightCols hn B)ᵀ := by
  have hAM : A * M =
      leftCols hm A * topRows hm M + rightCols hm A * botRows hm M := mul_split hm A M
  have hL : leftCols hm A * topRows hm M * Bᵀ =
      leftCols hm A * subBlock11 hm hn M * (leftCols hn B)ᵀ := by
    rw [Matrix.mul_assoc, mul_split hn (topRows hm M) Bᵀ, ← topRows_transpose, ← botRows_transpose]
    have h1 : leftCols hn (topRows hm M) = subBlock11 hm hn M := by ext i j; simp
    have h2 : rightCols hn (topRows hm M) = subBlock12 hm hn M := by ext i j; simp
    rw [h1, h2, h12, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
  have hR : rightCols hm A * botRows hm M * Bᵀ =
      rightCols hm A * subBlock22 hm hn M * (rightCols hn B)ᵀ := by
    rw [Matrix.mul_assoc, mul_split hn (botRows hm M) Bᵀ, ← topRows_transpose, ← botRows_transpose]
    have h1 : leftCols hn (botRows hm M) = subBlock21 hm hn M := by ext i j; simp
    have h2 : rightCols hn (botRows hm M) = subBlock22 hm hn M := by ext i j; simp
    rw [h1, h2, h21, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
  rw [hAM, Matrix.add_mul, hL, hR]

/-- A square upper-triangular matrix has zero bottom-left block `subBlock21`. -/
theorem isUpperTriangular_subBlock21 {n k : ℕ} (hk : k ≤ n) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperTriangular) : subBlock21 hk hk T = 0 := by
  ext i j
  rw [subBlock21_apply]
  apply hT
  simp only [Fin.lt_def, id_eq, Fin.val_castLE, finSplitEquiv_inr]
  omega

/-- For `Q ∈ orthogonalGroup (Fin m) ℝ`, `leftCols hk Q` has orthonormal columns. -/
theorem leftCols_isOrthonormalCols {m k : ℕ} (hk : k ≤ m) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (leftCols hk Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  ext i j
  have hij := congrFun (congrFun hgram (Fin.castLE hk i)) (Fin.castLE hk j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, leftCols_apply, Matrix.one_apply,
    (Fin.castLE_injective hk).eq_iff] using hij

/-- For `Q ∈ orthogonalGroup (Fin m) ℝ`, `rightCols hk Q` has orthonormal columns. -/
theorem rightCols_isOrthonormalCols {m k : ℕ} (hk : k ≤ m) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (rightCols hk Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  ext i j
  have hij := congrFun (congrFun hgram (finSplitEquiv hk (Sum.inr i)))
    (finSplitEquiv hk (Sum.inr j))
  simpa [Matrix.mul_apply, Matrix.transpose_apply, rightCols_apply, Matrix.one_apply,
    (finSplitEquiv hk).injective.eq_iff] using hij

/-- Left and right column blocks of an orthogonal matrix are mutually orthogonal:
`(leftCols hk Q)ᵀ * rightCols hk Q = 0`. -/
theorem leftCols_transpose_mul_rightCols {m k : ℕ} (hk : k ≤ m) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (leftCols hk Q)ᵀ * rightCols hk Q = 0 := by
  have hgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  ext i j
  have hij := congrFun (congrFun hgram (Fin.castLE hk i)) (finSplitEquiv hk (Sum.inr j))
  have hne : Fin.castLE hk i ≠ finSplitEquiv hk (Sum.inr j) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castLE, finSplitEquiv_inr] at hv
    omega
  simpa [Matrix.mul_apply, Matrix.transpose_apply, leftCols_apply, rightCols_apply,
    Matrix.one_apply, hne] using hij

/-- Right and left column blocks of an orthogonal matrix are mutually orthogonal:
`(rightCols hk Q)ᵀ * leftCols hk Q = 0`. -/
theorem rightCols_transpose_mul_leftCols {m k : ℕ} (hk : k ≤ m) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (rightCols hk Q)ᵀ * leftCols hk Q = 0 := by
  have h := congrArg Matrix.transpose (leftCols_transpose_mul_rightCols hk hQ)
  simpa [Matrix.transpose_mul] using h

/-- Complementary projector identity for an orthogonal matrix:
`1 - leftCols hk Q * (leftCols hk Q)ᵀ = rightCols hk Q * (rightCols hk Q)ᵀ`. -/
theorem one_sub_leftCols_mul_transpose {m k : ℕ} (hk : k ≤ m) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    1 - leftCols hk Q * (leftCols hk Q)ᵀ = rightCols hk Q * (rightCols hk Q)ᵀ := by
  have hqq : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ
  rw [← hqq, mul_transpose_split hk Q Q]
  abel

/-- Every `U : Matrix m n ℝ` with orthonormal columns satisfies `Matrix.IsQOrthonormal 1 U`. -/
theorem isQOrthonormal_one_of_isOrthonormalCols {m n : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq n] {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) :
    Matrix.IsQOrthonormal (1 : Matrix m m ℝ) U := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
  exact (Matrix.isOrthonormalCols_iff).mp hU

/-- `Matrix.qOpNorm 1 A` coincides identically with `Matrix.spectralNorm A`. -/
theorem qOpNorm_one_eq_spectralNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Matrix.qOpNorm (1 : Matrix n n ℝ) A = Matrix.spectralNorm A := by
  have hnorm : ∀ x : n → ℝ,
      Matrix.qNorm (1 : Matrix n n ℝ) x = ‖WithLp.toLp 2 x‖ := fun x ↦ by
    rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one]
  refine le_antisymm ?_ ?_
  · refine Matrix.qOpNorm_le_of_forall_le (Matrix.spectralNorm_nonneg A) fun x ↦ ?_
    rw [hnorm, hnorm]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      Matrix.norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 x)
  · refine (Matrix.spectralNorm_le_iff (Matrix.qOpNorm_nonneg _ A)).mpr fun x ↦ ?_
    have hlhs : ‖(Matrix.toEuclideanLin A) x‖ = Matrix.qNorm (1 : Matrix n n ℝ) (A *ᵥ x.ofLp) := by
      rw [hnorm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hrhs : ‖x‖ = Matrix.qNorm (1 : Matrix n n ℝ) x.ofLp := by rw [hnorm]
    rw [hlhs, hrhs]
    exact Matrix.qNorm_mulVec_le_qOpNorm (Matrix.PosDef.one (n := n) (R := ℝ)) A x.ofLp

/-- Extracting a submatrix along injective row and column maps does not increase
`Matrix.spectralNorm`. -/
theorem spectralNorm_submatrix_le {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (A : Matrix m n ℝ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Matrix.spectralNorm (A.submatrix f g) ≤ Matrix.spectralNorm A := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.singularValue_zero_eq_spectralNorm]
  exact Matrix.singularValues_toEuclideanLin_submatrix_le A hf hg 0

/-- Orthogonal matrices have orthonormal columns (`Q ∈ orthogonalGroup → Q.IsOrthonormalCols`). -/
theorem isOrthonormalCols_of_mem_orthogonalGroup {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Q.IsOrthonormalCols :=
  (Matrix.isOrthonormalCols_iff).mpr ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ)

/-- An orthogonal matrix is invertible (`IsUnit`). -/
theorem isUnit_of_mem_orthogonalGroup {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : IsUnit Q :=
  ⟨⟨Q, Qᵀ, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ,
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ⟩, rfl⟩

/-- Left-orthonormal and right-orthonormal spectral norm invariance. -/
theorem spectralNorm_leftOrthonormal_mul_rightOrthonormal {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    {U : Matrix m₁ m₂ ℝ} {D : Matrix m₂ n₂ ℝ} {V : Matrix n₁ n₂ ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    Matrix.spectralNorm (U * D * Vᵀ) = Matrix.spectralNorm D := by
  rw [hV.spectralNorm_mul_transpose_right (U * D), hU.spectralNorm_mul_left D]

/-- Left multiplication by an invertible matrix `Q` preserves rank. -/
theorem rank_mul_of_isUnit_left {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {Q : Matrix m m ℝ} (hQ : IsUnit Q) (A : Matrix m n ℝ) : (Q * A).rank = A.rank := by
  have hle1 : (Q * A).rank ≤ A.rank := Matrix.rank_mul_le_right Q A
  have hmul : Q⁻¹ * (Q * A) = A := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ),
      Matrix.one_mul]
  have hle2 : A.rank ≤ (Q * A).rank := by
    calc A.rank = (Q⁻¹ * (Q * A)).rank := by rw [hmul]
      _ ≤ (Q * A).rank := Matrix.rank_mul_le_right Q⁻¹ (Q * A)
  exact le_antisymm hle1 hle2

end BlockCalculus

/-! ### 2. Restricted SVD, Double-GSVD Construction, and Scaling Laws (§3) -/

section RestrictedSVD

/-- A rectangular matrix `D : Matrix (Fin m) (Fin n) ℝ` is *quasi-diagonal* if every entry off the
main diagonal `(i : ℕ) ≠ (j : ℕ)` is zero (cf. `RSVD_CUR.tex` §3 footnote). -/
def IsQuasiDiagonal {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → D i j = 0

/-- Unfolded definition of `IsQuasiDiagonal`. -/
theorem isQuasiDiagonal_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) :
    IsQuasiDiagonal D ↔ ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → D i j = 0 := Iff.rfl

@[simp] theorem isQuasiDiagonal_transpose {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℝ}
    (hD : IsQuasiDiagonal D) : IsQuasiDiagonal Dᵀ :=
  fun i j hij ↦ hD j i hij.symm

/-- Off-diagonal block `subBlock12` of a quasi-diagonal matrix vanishes. -/
theorem isQuasiDiagonal_subBlock12 {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {D : Matrix (Fin m) (Fin n) ℝ} (hD : IsQuasiDiagonal D) :
    subBlock12 hm hn D = 0 := by
  ext i j
  rw [subBlock12_apply]
  apply hD
  simp only [finSplitEquiv_inr, Fin.val_castLE]
  omega

/-- Off-diagonal block `subBlock21` of a quasi-diagonal matrix vanishes. -/
theorem isQuasiDiagonal_subBlock21 {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {D : Matrix (Fin m) (Fin n) ℝ} (hD : IsQuasiDiagonal D) :
    subBlock21 hm hn D = 0 := by
  ext i j
  rw [subBlock21_apply]
  apply hD
  simp only [finSplitEquiv_inr, Fin.val_castLE]
  omega

/-- Trailing diagonal block `subBlock22` of a quasi-diagonal matrix is quasi-diagonal. -/
theorem isQuasiDiagonal_subBlock22 {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {D : Matrix (Fin m) (Fin n) ℝ} (hD : IsQuasiDiagonal D) :
    IsQuasiDiagonal (subBlock22 hm hn D) := by
  intro i j hij
  rw [subBlock22_apply]
  apply hD
  simp only [finSplitEquiv_inr]
  omega

/-- Spectral norm of a quasi-diagonal matrix whose diagonal entries satisfy `|D i j| ≤ c`
is at most `c`. -/
theorem spectralNorm_le_of_isQuasiDiagonal {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℝ}
    (hD : IsQuasiDiagonal D) {c : ℝ} (hc : 0 ≤ c)
    (hdiag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → |D i j| ≤ c) :
    Matrix.spectralNorm D ≤ c := by
  refine (Matrix.spectralNorm_le_iff hc).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  let g : Fin m → ℝ := fun i ↦
    if h : i.1 < n then c ^ 2 * ‖x.ofLp ⟨i.1, h⟩‖ ^ 2 else 0
  have hrow : ∀ i : Fin m, ‖(D.toEuclideanLin x).ofLp i‖ ^ 2 ≤ g i := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, g]
    split_ifs with hin
    · have hsum : (∑ j : Fin n, D i j * x.ofLp j) = D i ⟨i.1, hin⟩ * x.ofLp ⟨i.1, hin⟩ :=
        Finset.sum_eq_single (⟨i.1, hin⟩ : Fin n)
          (fun j _ hj ↦ by rw [hD i j (fun h ↦ hj (Fin.ext h.symm)), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [hsum, mul_pow, ← sq_abs (D i ⟨i.1, hin⟩)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hdiag i ⟨i.1, hin⟩ rfl) 2) (sq_nonneg _)
    · have hsum : (∑ j : Fin n, D i j * x.ofLp j) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rw [hD i j (fun h ↦ hin (h ▸ j.2)), zero_mul]
      rw [hsum]; simp
  have hg1 : ∑ i : Fin m, g i =
      ∑ t : Fin (min m n), c ^ 2 * ‖x.ofLp (Fin.castLE (min_le_right m n) t)‖ ^ 2 := by
    rw [← Equiv.sum_comp (finSplitEquiv (min_le_left m n)), Fintype.sum_sum_type]
    have hzero : (∑ b : Fin (m - min m n), g (finSplitEquiv (min_le_left m n) (Sum.inr b))) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        simp only [g, finSplitEquiv_inr]
        split_ifs with hlt
        · omega
        · rfl
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have htn : t.1 < n := lt_of_lt_of_le t.2 (min_le_right m n)
    simp only [g, finSplitEquiv_inl, Fin.val_castLE, htn, ↓reduceDIte]
    congr 2
  have hg2 : (∑ t : Fin (min m n), c ^ 2 * ‖x.ofLp (Fin.castLE (min_le_right m n) t)‖ ^ 2) ≤
      ∑ j : Fin n, c ^ 2 * ‖x.ofLp j‖ ^ 2 := by
    rw [← Equiv.sum_comp (finSplitEquiv (min_le_right m n)), Fintype.sum_sum_type]
    have hnonneg : 0 ≤ ∑ b : Fin (n - min m n),
        c ^ 2 * ‖x.ofLp (finSplitEquiv (min_le_right m n) (Sum.inr b))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    refine le_add_of_le_of_nonneg (le_of_eq ?_) hnonneg
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [finSplitEquiv_inl]
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans (hg1.le.trans hg2)

/-- Candidate factors of a Restricted SVD (`\eqref{eq: RSVD}`) of a matrix triplet `(A, B, G)`
with `A : m × n`, `B : m × l`, `G : d × n`. -/
structure RestrictedSVD (m n l d : ℕ) where
  /-- Orthogonal `l × l` matrix `U` for `B`. -/
  U : Matrix (Fin l) (Fin l) ℝ
  /-- Orthogonal `d × d` matrix `V` for `G`. -/
  V : Matrix (Fin d) (Fin d) ℝ
  /-- Invertible `m × m` matrix `Z` shared by `A` and `B`. -/
  Z : Matrix (Fin m) (Fin m) ℝ
  /-- Invertible `n × n` matrix `W` shared by `A` and `G`. -/
  W : Matrix (Fin n) (Fin n) ℝ
  /-- Quasi-diagonal `m × n` factor `DA` for `A`. -/
  DA : Matrix (Fin m) (Fin n) ℝ
  /-- Quasi-diagonal `m × l` factor `DB` for `B`. -/
  DB : Matrix (Fin m) (Fin l) ℝ
  /-- Quasi-diagonal `d × n` factor `DG` for `G`. -/
  DG : Matrix (Fin d) (Fin n) ℝ

/-- Validity predicate for a Restricted SVD of `(A, B, G)` (`\eqref{eq: RSVD}`). -/
def RestrictedSVD.IsRestrictedSVD {m n l d : ℕ} (R : RestrictedSVD m n l d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin l) ℝ)
    (G : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  R.U ∈ Matrix.orthogonalGroup (Fin l) ℝ ∧
    R.V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    IsUnit R.Z ∧
    IsUnit R.W ∧
    IsQuasiDiagonal R.DA ∧
    IsQuasiDiagonal R.DB ∧
    IsQuasiDiagonal R.DG ∧
    A = R.Z * R.DA * R.Wᵀ ∧
    B = R.Z * R.DB * R.Uᵀ ∧
    G = R.V * R.DG * R.Wᵀ

/-- Unfolded definition of `RestrictedSVD.IsRestrictedSVD`. -/
theorem RestrictedSVD.isRestrictedSVD_def {m n l d : ℕ} (R : RestrictedSVD m n l d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin l) ℝ)
    (G : Matrix (Fin d) (Fin n) ℝ) :
    R.IsRestrictedSVD A B G ↔
      R.U ∈ Matrix.orthogonalGroup (Fin l) ℝ ∧
        R.V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        IsUnit R.Z ∧ IsUnit R.W ∧
        IsQuasiDiagonal R.DA ∧ IsQuasiDiagonal R.DB ∧ IsQuasiDiagonal R.DG ∧
        A = R.Z * R.DA * R.Wᵀ ∧ B = R.Z * R.DB * R.Uᵀ ∧ G = R.V * R.DG * R.Wᵀ := Iff.rfl

/-- Block-matrix equivalence (`RSVD_CUR.tex` L206) implied by `\eqref{eq: RSVD}`:
`[[A, B], [G, 0]] = [[Z, 0], [0, V]] * [[DA, DB], [DG, 0]] * [[W, 0], [0, U]]ᵀ`. -/
theorem RestrictedSVD.IsRestrictedSVD.fromBlocks_eq {m n l d : ℕ} {R : RestrictedSVD m n l d}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} (hR : R.IsRestrictedSVD A B G) :
    Matrix.fromBlocks A B G (0 : Matrix (Fin d) (Fin l) ℝ) =
      Matrix.fromBlocks R.Z 0 0 R.V *
        Matrix.fromBlocks R.DA R.DB R.DG (0 : Matrix (Fin d) (Fin l) ℝ) *
        (Matrix.fromBlocks R.W 0 0 R.U)ᵀ := by
  rcases hR with ⟨_, _, _, _, _, _, _, hA, hB, hG⟩
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  congr 1 <;> simp [hA, hB, hG, Matrix.mul_assoc]

/-- Algebraic verification of the 4-step double-GSVD construction in the square case
(`RSVD_CUR.tex` §3, L221–227). -/
theorem doubleGSVD_square_eq {m : ℕ}
    (A B G U₁ V₁ Y₁ Γ₁ S₁ U₂ V₂ Y₂ Γ₂ S₂ ΓG : Matrix (Fin m) (Fin m) ℝ)
    (hU₁ : U₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV₂ : V₂ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hS₁_unit : IsUnit S₁) (hS₁_symm : S₁.IsSymm)
    (hΓG_unit : IsUnit ΓG) (hΓG_symm : ΓG.IsSymm)
    (hA : A = U₁ * Γ₁ * Y₁ᵀ) (hG : G = V₁ * S₁ * Y₁ᵀ)
    (hB₁ : U₁ᵀ * B = Y₂ * Γ₂ᵀ * U₂ᵀ) (hGS₂ : Γ₁ * S₁⁻¹ = Y₂ * S₂ᵀ * V₂ᵀ) :
    let Z := U₁ * Y₂
    let V := V₁ * V₂
    let W := Y₁ * S₁ * V₂ * ΓG⁻¹
    let U := U₂
    let DA := S₂ᵀ * ΓG
    let DB := Γ₂ᵀ
    let DG := ΓG
    A = Z * DA * Wᵀ ∧ B = Z * DB * Uᵀ ∧ G = V * DG * Wᵀ := by
  have hS₁d : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hS₁_unit
  have hΓGd : IsUnit ΓG.det := (Matrix.isUnit_iff_isUnit_det _).mp hΓG_unit
  have hΓGinvT : (ΓG⁻¹)ᵀ = ΓG⁻¹ := by rw [Matrix.transpose_nonsing_inv, hΓG_symm.eq]
  have hU₁mul : U₁ * U₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU₁
  have hV₂mul : V₂ * V₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hV₂
  intro Z V W U DA DB DG
  have hWt : Wᵀ = ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ := by
    simp only [W, Matrix.transpose_mul, hΓGinvT, hS₁_symm.eq, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have hstep1 : U₁ * (Γ₁ * S₁⁻¹) * (S₁ * Y₁ᵀ) = U₁ * Γ₁ * Y₁ᵀ := by
      calc U₁ * (Γ₁ * S₁⁻¹) * (S₁ * Y₁ᵀ)
          = U₁ * (Γ₁ * (S₁⁻¹ * S₁)) * Y₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = U₁ * Γ₁ * Y₁ᵀ := by rw [Matrix.nonsing_inv_mul S₁ hS₁d, Matrix.mul_one]
    have hstep2 : Z * (S₂ᵀ * ΓG) * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ) =
        (U₁ * Y₂) * S₂ᵀ * (V₂ᵀ * S₁ * Y₁ᵀ) := by
      calc Z * (S₂ᵀ * ΓG) * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ)
          = (U₁ * Y₂) * S₂ᵀ * ((ΓG * ΓG⁻¹) * (V₂ᵀ * S₁ * Y₁ᵀ)) := by
              simp only [Z, Matrix.mul_assoc]
        _ = (U₁ * Y₂) * S₂ᵀ * (V₂ᵀ * S₁ * Y₁ᵀ) := by
            rw [Matrix.mul_nonsing_inv ΓG hΓGd, Matrix.one_mul]
    calc A = U₁ * Γ₁ * Y₁ᵀ := hA
      _ = U₁ * (Γ₁ * S₁⁻¹) * (S₁ * Y₁ᵀ) := hstep1.symm
      _ = (U₁ * Y₂) * S₂ᵀ * (V₂ᵀ * S₁ * Y₁ᵀ) := by rw [hGS₂]; simp only [Matrix.mul_assoc]
      _ = Z * (S₂ᵀ * ΓG) * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ) := hstep2.symm
      _ = Z * DA * Wᵀ := by rw [← hWt]
  · calc B = (U₁ * U₁ᵀ) * B := by rw [hU₁mul, Matrix.one_mul]
      _ = U₁ * (Y₂ * Γ₂ᵀ * U₂ᵀ) := by rw [Matrix.mul_assoc, hB₁]
      _ = Z * DB * Uᵀ := by simp only [Z, DB, U, Matrix.mul_assoc]
  · calc G = V₁ * S₁ * Y₁ᵀ := hG
      _ = (V₁ * (V₂ * V₂ᵀ)) * (S₁ * Y₁ᵀ) := by rw [hV₂mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (V₁ * V₂) * (ΓG * ΓG⁻¹) * (V₂ᵀ * S₁ * Y₁ᵀ) := by
          rw [Matrix.mul_nonsing_inv ΓG hΓGd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * DG * Wᵀ := by simp only [V, DG, hWt, Matrix.mul_assoc]

/-- Algebraic verification of the rectangular double-GSVD construction (`RSVD_CUR.tex` L237–244)
when `l = d > m ≥ n`. -/
theorem doubleGSVD_rect_eq {m n l d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (hd : n ≤ d)
    (U₁ : Matrix (Fin m) (Fin m) ℝ)
    (V₁ : Matrix (Fin d) (Fin d) ℝ)
    (Y₁ : Matrix (Fin n) (Fin n) ℝ)
    (Γ₁ : Matrix (Fin m) (Fin n) ℝ)
    (S₁ : Matrix (Fin n) (Fin n) ℝ)
    (U₂ : Matrix (Fin l) (Fin l) ℝ)
    (V₂ : Matrix (Fin n) (Fin n) ℝ)
    (Y₂ : Matrix (Fin m) (Fin m) ℝ)
    (Γ₂ : Matrix (Fin l) (Fin m) ℝ)
    (S₂ : Matrix (Fin n) (Fin m) ℝ)
    (ΓG : Matrix (Fin n) (Fin n) ℝ)
    (hU₁ : U₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV₂ : V₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hS₁_unit : IsUnit S₁) (hS₁_symm : S₁.IsSymm)
    (hΓG_unit : IsUnit ΓG) (hΓG_symm : ΓG.IsSymm)
    (hA : A = U₁ * Γ₁ * Y₁ᵀ)
    (hG_block : G = V₁ * (Matrix.of fun i j ↦
      if h : i.1 < n then (S₁ * Y₁ᵀ) ⟨i.1, h⟩ j else 0))
    (hB₁ : U₁ᵀ * B = Y₂ * Γ₂ᵀ * U₂ᵀ)
    (hGS₂ : Γ₁ * S₁⁻¹ = Y₂ * S₂ᵀ * V₂ᵀ) :
    let V₂_hat : Matrix (Fin d) (Fin d) ℝ := Matrix.fromBlocksPad hd V₂
    let Z := U₁ * Y₂
    let V := V₁ * V₂_hat
    let W := Y₁ * S₁ * V₂ * ΓG⁻¹
    let U := U₂
    let DA := S₂ᵀ * ΓG
    let DB := Γ₂ᵀ
    let DG : Matrix (Fin d) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if h : i.1 < n then ΓG ⟨i.1, h⟩ j else 0
    A = Z * DA * Wᵀ ∧ B = Z * DB * Uᵀ ∧ G = V * DG * Wᵀ := by
  have hS₁d : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hS₁_unit
  have hΓGd : IsUnit ΓG.det := (Matrix.isUnit_iff_isUnit_det _).mp hΓG_unit
  have hΓGinvT : (ΓG⁻¹)ᵀ = ΓG⁻¹ := by rw [Matrix.transpose_nonsing_inv, hΓG_symm.eq]
  have hU₁mul : U₁ * U₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU₁
  have hV₂mul : V₂ * V₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV₂
  intro V₂_hat Z V W U DA DB DG
  have hWt : Wᵀ = ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ := by
    simp only [W, Matrix.transpose_mul, hΓGinvT, hS₁_symm.eq, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have hstep1 : U₁ * (Γ₁ * S₁⁻¹) * (S₁ * Y₁ᵀ) = U₁ * Γ₁ * Y₁ᵀ := by
      calc U₁ * (Γ₁ * S₁⁻¹) * (S₁ * Y₁ᵀ)
          = U₁ * (Γ₁ * (S₁⁻¹ * S₁)) * Y₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = U₁ * Γ₁ * Y₁ᵀ := by rw [Matrix.nonsing_inv_mul S₁ hS₁d, Matrix.mul_one]
    have hstep2 : Z * (S₂ᵀ * ΓG) * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ) =
        (U₁ * Y₂) * S₂ᵀ * (V₂ᵀ * S₁ * Y₁ᵀ) := by
      calc Z * (S₂ᵀ * ΓG) * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ)
          = (U₁ * Y₂) * S₂ᵀ * ((ΓG * ΓG⁻¹) * (V₂ᵀ * S₁ * Y₁ᵀ)) := by
              simp only [Z, Matrix.mul_assoc]
        _ = (U₁ * Y₂) * S₂ᵀ * (V₂ᵀ * S₁ * Y₁ᵀ) := by
            rw [Matrix.mul_nonsing_inv ΓG hΓGd, Matrix.one_mul]
    calc A = U₁ * Γ₁ * Y₁ᵀ := hA
      _ = U₁ * (Γ₁ * S₁⁻¹) * (S₁ * Y₁ᵀ) := hstep1.symm
      _ = (U₁ * Y₂) * S₂ᵀ * (V₂ᵀ * S₁ * Y₁ᵀ) := by rw [hGS₂]; simp only [Matrix.mul_assoc]
      _ = Z * (S₂ᵀ * ΓG) * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ) := hstep2.symm
      _ = Z * DA * Wᵀ := by rw [← hWt]
  · calc B = (U₁ * U₁ᵀ) * B := by rw [hU₁mul, Matrix.one_mul]
      _ = U₁ * (Y₂ * Γ₂ᵀ * U₂ᵀ) := by rw [Matrix.mul_assoc, hB₁]
      _ = Z * DB * Uᵀ := by simp only [Z, DB, U, Matrix.mul_assoc]
  · rw [hG_block]
    have hV₂DG : V₂_hat * DG * Wᵀ =
        Matrix.of fun i j ↦ if h : i.1 < n then (S₁ * Y₁ᵀ) ⟨i.1, h⟩ j else 0 := by
      ext i j
      rw [Matrix.mul_assoc, Matrix.mul_apply, hWt]
      by_cases hi : i.1 < n
      · simp only [hi, ↓reduceDIte, Matrix.of_apply]
        have hsum : (∑ k : Fin d, V₂_hat i k * (DG * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ)) k j) =
            ∑ k : Fin n, V₂ ⟨i.1, hi⟩ k * (ΓG * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ)) k j := by
          rw [← Equiv.sum_comp (finSplitEquiv hd), Fintype.sum_sum_type]
          have hzero : (∑ b : Fin (d - n), V₂_hat i (finSplitEquiv hd (Sum.inr b)) *
              (DG * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ)) (finSplitEquiv hd (Sum.inr b)) j) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [V₂_hat, Matrix.fromBlocksPad_apply, hi]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [finSplitEquiv_inl, Fin.val_castLE, V₂_hat, Matrix.fromBlocksPad_apply, hi,
            k.2, ↓reduceDIte, Matrix.mul_apply, DG, Matrix.of_apply]
        rw [hsum]
        have hprod : V₂ * (ΓG * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ)) = S₁ * Y₁ᵀ := by
          calc V₂ * (ΓG * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ))
              = V₂ * ((ΓG * ΓG⁻¹) * V₂ᵀ * S₁ * Y₁ᵀ) := by simp only [Matrix.mul_assoc]
            _ = (V₂ * V₂ᵀ) * (S₁ * Y₁ᵀ) := by
                rw [Matrix.mul_nonsing_inv ΓG hΓGd, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = S₁ * Y₁ᵀ := by rw [hV₂mul, Matrix.one_mul]
        simpa [Matrix.mul_apply] using congrFun (congrFun hprod ⟨i.1, hi⟩) j
      · simp only [hi, ↓reduceDIte, Matrix.of_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k.1 < n
        · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
          simp [V₂_hat, Matrix.fromBlocksPad_apply, hi, hik]
        · have hrow : (DG * (ΓG⁻¹ * V₂ᵀ * S₁ * Y₁ᵀ)) k j = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun a _ ↦ by simp [DG, hk]
          rw [hrow, mul_zero]
    rw [← hV₂DG]
    simp only [V, Matrix.mul_assoc]

/-- Scaling identities (`RSVD_CUR.tex` L257): choosing
`γ i = σ i / √(σ i ^ 2 + 1)` and `α i = σ i ^ 2 / √(σ i ^ 2 + 1)` with `β i ^ 2 + σ i ^ 2 = 1`
gives `α i ^ 2 + β i ^ 2 + γ i ^ 2 = 1`, `α i / γ i = σ i`, and nonincreasing
`α i / (β i * γ i)` when `σ` is nonincreasing positive and `β` is nondecreasing positive. -/
theorem rsvd_scaling_relations {n : ℕ} (σ α β γ : Fin n → ℝ)
    (hγ : ∀ i, γ i = σ i / Real.sqrt (σ i ^ 2 + 1))
    (hα : ∀ i, α i = σ i ^ 2 / Real.sqrt (σ i ^ 2 + 1))
    (hβσ : ∀ i, β i ^ 2 + σ i ^ 2 = 1)
    (hσ_pos : ∀ i, 0 < σ i) (hβ_pos : ∀ i, 0 < β i)
    (hσ_anti : Antitone σ) (hβ_mono : Monotone β) :
    (∀ i, α i ^ 2 + β i ^ 2 + γ i ^ 2 = 1) ∧
      (∀ i, α i / γ i = σ i) ∧
      Antitone (fun i ↦ α i / (β i * γ i)) := by
  have hsq_pos : ∀ i, 0 < σ i ^ 2 + 1 := fun i ↦ by positivity
  have hsqrt_pos : ∀ i, 0 < Real.sqrt (σ i ^ 2 + 1) := fun i ↦ Real.sqrt_pos.mpr (hsq_pos i)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hα i, hγ i, div_pow, div_pow, Real.sq_sqrt (hsq_pos i).le]
    have h1 : σ i ^ 2 / (σ i ^ 2 + 1) + (σ i ^ 2) ^ 2 / (σ i ^ 2 + 1) = σ i ^ 2 := by
      field_simp [(hsq_pos i).ne']
      ring
    linarith [hβσ i]
  · rw [hα i, hγ i]
    have hσne : σ i ≠ 0 := (hσ_pos i).ne'
    have hrtne : Real.sqrt (σ i ^ 2 + 1) ≠ 0 := (hsqrt_pos i).ne'
    field_simp [hσne, hrtne]
  · have hdiv : ∀ k, α k / (β k * γ k) = σ k / β k := fun k ↦ by
      rw [hα k, hγ k]
      have hσne : σ k ≠ 0 := (hσ_pos k).ne'
      have hβne : β k ≠ 0 := (hβ_pos k).ne'
      have hrtne : Real.sqrt (σ k ^ 2 + 1) ≠ 0 := (hsqrt_pos k).ne'
      field_simp [hσne, hβne, hrtne]
    dsimp only
    rw [hdiv i, hdiv j]
    exact div_le_div₀ (hσ_pos i).le (hσ_anti hij) (hβ_pos i) (hβ_mono hij)

private def padTopRows {d n : ℕ} (_hd : n ≤ d) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 < n then M ⟨i.1, h⟩ j else 0

private lemma padTopRows_isQuasiDiagonal_one {d n : ℕ} (hd : n ≤ d) :
    IsQuasiDiagonal (padTopRows hd (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro i j hij
  simp only [padTopRows, Matrix.of_apply]
  split_ifs with hin
  · simp [Fin.ext_iff, hij]
  · rfl

private lemma padTopRows_nonneg_one {d n : ℕ} (hd : n ≤ d) (i : Fin d) (j : Fin n) :
    0 ≤ padTopRows hd (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp only [padTopRows, Matrix.of_apply]
  split_ifs with h
  · simp [Matrix.one_apply]; split_ifs <;> norm_num
  · norm_num

private lemma mem_orthogonalGroup_of_mem_unitaryGroup' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr <| by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ

private lemma fromBlocksPad_mem_orthogonalGroup {d n : ℕ} (hd : n ≤ d)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.fromBlocksPad hd V ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.fromBlocksPad_transpose, Matrix.fromBlocksPad_mul]
  rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV, Matrix.fromBlocksPad_one]

/-- Block swap permutation on `Fin m` sending `[0, s) ↦ [r, r + s)` and `[s, r + s) ↦ [0, r)`
when `r + s = m`. -/
private def rsvdBlockSwap {m r s : ℕ} (hrs : r + s = m) : Equiv.Perm (Fin m) :=
  (finCongr (by omega : m = s + r)).trans <|
    (finSumFinEquiv (m := s) (n := r)).symm.trans <|
      (Equiv.sumComm (Fin s) (Fin r)).trans <|
        (finSumFinEquiv (m := r) (n := s)).trans (finCongr hrs)

private lemma rsvdBlockSwap_lt_s {m r s : ℕ} (hrs : r + s = m) (i : Fin m) (hi : i.1 < s) :
    (rsvdBlockSwap hrs i : ℕ) = r + i.1 := by
  have heq : (finSumFinEquiv (m := s) (n := r)).symm (finCongr (by omega : m = s + r) i) =
      Sum.inl ⟨i.1, hi⟩ :=
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
  dsimp only [rsvdBlockSwap]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, heq]
  simp

private lemma rsvdBlockSwap_ge_s {m r s : ℕ} (hrs : r + s = m) (i : Fin m) (hi : s ≤ i.1) :
    (rsvdBlockSwap hrs i : ℕ) = i.1 - s := by
  have heq : (finSumFinEquiv (m := s) (n := r)).symm (finCongr (by omega : m = s + r) i) =
      Sum.inr ⟨i.1 - s, by omega⟩ :=
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp; omega))
  dsimp only [rsvdBlockSwap]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, heq]
  simp

/-- Extended block swap permutation on `Fin l` acting as `rsvdBlockSwap hrs` on `[0, m)` and as
the identity on `[m, l)`. -/
private def rsvdExtSwap {l m r s : ℕ} (hm : m ≤ l) (hrs : r + s = m) : Equiv.Perm (Fin l) :=
  (finSplitEquiv hm).symm.trans ((Equiv.sumCongr (rsvdBlockSwap hrs) (Equiv.refl _)).trans
    (finSplitEquiv hm))

private lemma rsvdExtSwap_lt_m {l m r s : ℕ} (hm : m ≤ l) (hrs : r + s = m)
    (j : Fin l) (hj : j.1 < m) :
    (rsvdExtSwap hm hrs j : ℕ) = (rsvdBlockSwap hrs ⟨j.1, hj⟩ : ℕ) := by
  have heq : (finSplitEquiv hm).symm j = Sum.inl ⟨j.1, hj⟩ :=
    (finSplitEquiv hm).symm_apply_eq.mpr (Fin.ext rfl)
  simp [rsvdExtSwap, heq]

private lemma rsvdExtSwap_ge_m {l m r s : ℕ} (hm : m ≤ l) (hrs : r + s = m)
    (j : Fin l) (hj : m ≤ j.1) :
    (rsvdExtSwap hm hrs j : ℕ) = j.1 := by
  have heq : (finSplitEquiv hm).symm j = Sum.inr ⟨j.1 - m, by omega⟩ :=
    (finSplitEquiv hm).symm_apply_eq.mpr (Fin.ext (by simp; omega))
  simp [rsvdExtSwap, heq]; omega

/-- **Existence of the Restricted SVD (`\eqref{eq: RSVD}`)**: whenever `n ≤ m ≤ l`, `n ≤ d`,
`B` has full row rank `m`, and `G` has full column rank `n`, the matrix triplet `(A, B, G)` admits
a Restricted SVD with nonnegative quasi-diagonal factors `DA, DB, DG`. -/
theorem exists_restrictedSVD {m n l d : ℕ} (hm : m ≤ l) (hd : n ≤ d)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin l) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (hB : B.rank = m) (hG : G.rank = n) :
    ∃ R : RestrictedSVD m n l d,
      R.IsRestrictedSVD A B G ∧
        (∀ i j, 0 ≤ R.DA i j) ∧ (∀ i j, 0 ≤ R.DB i j) ∧ (∀ i j, 0 ≤ R.DG i j) := by
  obtain ⟨Q_G, hQ_G_u, R_G, hR_G_trap, _, hG_eq⟩ := Matrix.exists_qr_factorization G
  have hQ_G : Q_G ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    mem_orthogonalGroup_of_mem_unitaryGroup' hQ_G_u
  have hQ_G_unit : IsUnit Q_G := isUnit_of_mem_orthogonalGroup hQ_G
  let R₁ : Matrix (Fin n) (Fin n) ℝ := topRows hd R_G
  have hR_G_pad : R_G = padTopRows hd R₁ := by
    ext i j
    simp only [padTopRows, Matrix.of_apply]
    split_ifs with hin
    · simp [R₁, topRows_apply]
    · exact (Matrix.isUpperTrapezoidal_iff.mp hR_G_trap) i j
        (lt_of_lt_of_le j.2 (Nat.le_of_not_lt hin))
  have hR₁_unit : IsUnit R₁ := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    have hG_inj : Function.Injective G.mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective G).mp (hG.trans (Fintype.card_fin n).symm)
    have hRG_inj : Function.Injective R_G.mulVec := fun x y hxy ↦
      hG_inj (by rw [hG_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy])
    intro x y hxy
    apply hRG_inj
    ext i
    by_cases hin : i.1 < n
    · have hcongr := congrFun hxy ⟨i.1, hin⟩
      have hRG_row : ∀ v : Fin n → ℝ, (R_G *ᵥ v) i = (R₁ *ᵥ v) ⟨i.1, hin⟩ := fun v ↦ by
        rw [hR_G_pad, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [padTopRows, hin, R₁, topRows_apply]
      rw [hRG_row x, hRG_row y, hcongr]
    · simp [hR_G_pad, padTopRows, Matrix.mulVec, dotProduct, hin]
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hR₁_unit
  let A₁ : Matrix (Fin m) (Fin n) ℝ := A * R₁⁻¹
  obtain ⟨hk_le_m, r, s, β, γ, U_g, V_g, M_g, hU_g, hV_g, hM_g, hrs_k, _, hkr_n, hbg,
    _, _, hB_g, hA_g⟩ := Matrix.exists_paigeSaundersGSVD_equivM Bᵀ A₁
  let K := Matrix.stackRows Bᵀ A₁ᵀ
  change K.rank ≤ m at hk_le_m
  have hBt_inj : Function.Injective Bᵀ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Bᵀ).mp
      (by rw [Matrix.rank_transpose, hB, Fintype.card_fin])
  have hK_inj : Function.Injective K.mulVec := fun x y hxy ↦ by
    apply hBt_inj
    ext i
    have hi := congrFun hxy (Fin.castAdd n i)
    have hK_row : ∀ v : Fin m → ℝ, (K *ᵥ v) (Fin.castAdd n i) = (Bᵀ *ᵥ v) i := fun v ↦ by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [K, Matrix.stackRows_apply, i.2]
    rw [hK_row x, hK_row y] at hi
    exact hi
  have hk_eq : K.rank = m :=
    (Matrix.rank_eq_card_iff_mulVec_injective K).mpr hK_inj |>.trans (Fintype.card_fin m)
  have hBM_inj :
      Function.Injective
        (Matrix.padColsZero hk_le_m (Matrix.gsvdSigmaB l K.rank r s β)).mulVec := by
    rw [← hB_g]
    have hU_gt : IsUnit U_gᵀ := isUnit_of_mem_orthogonalGroup (by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin l) ℝ).mp hU_g)
    intro x y hxy
    apply Matrix.mulVec_injective_iff_isUnit.mpr hM_g
    apply hBt_inj
    apply Matrix.mulVec_injective_iff_isUnit.mpr hU_gt
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hxy
  have hrs_eq_k : r + s = K.rank := by
    refine le_antisymm hrs_k ?_
    by_contra hlt
    have hlt' : r + s < K.rank := Nat.lt_of_not_le hlt
    let e : Fin m → ℝ := Pi.single ⟨r + s, lt_of_lt_of_le hlt' hk_le_m⟩ 1
    have he0 : Matrix.padColsZero hk_le_m (Matrix.gsvdSigmaB l K.rank r s β) *ᵥ e = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨r + s, lt_of_lt_of_le hlt' hk_le_m⟩]
      · simp only [Matrix.padColsZero_apply, hlt', ↓reduceDIte, Matrix.gsvdSigmaB_apply]
        split_ifs <;> simp <;> omega
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hez := hBM_inj (he0.trans (Matrix.mulVec_zero _).symm)
    have h1 := congrFun hez ⟨r + s, lt_of_lt_of_le hlt' hk_le_m⟩
    simp [e] at h1
  have hrs : r + s = m := hrs_eq_k.trans hk_eq
  have hs_le_n : s ≤ n := by omega
  have hns : (n - s) + s = n := Nat.sub_add_cancel hs_le_n
  let π : Equiv.Perm (Fin m) := rsvdBlockSwap hrs
  let ρ : Equiv.Perm (Fin l) := rsvdExtSwap hm hrs
  let τ : Equiv.Perm (Fin n) := rsvdBlockSwap hns
  let Pπ : Matrix (Fin m) (Fin m) ℝ := π⁻¹.permMatrix ℝ
  let Pρ : Matrix (Fin l) (Fin l) ℝ := ρ⁻¹.permMatrix ℝ
  let Pτ : Matrix (Fin n) (Fin n) ℝ := τ⁻¹.permMatrix ℝ
  have hperm_orth : ∀ {p : ℕ} (σ : Equiv.Perm (Fin p)),
      σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin p) ℝ := fun σ ↦
    (Matrix.mem_orthogonalGroup_iff (Fin _) ℝ).mpr <| by
      rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
  have hPπ_u : Pπ ∈ Matrix.orthogonalGroup (Fin m) ℝ := hperm_orth π⁻¹
  have hPρ_u : Pρ ∈ Matrix.orthogonalGroup (Fin l) ℝ := hperm_orth ρ⁻¹
  have hPτ_u : Pτ ∈ Matrix.orthogonalGroup (Fin n) ℝ := hperm_orth τ⁻¹
  have hM_g_det : IsUnit M_g.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_g
  have hZ₀_unit : IsUnit (M_g⁻¹)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, isUnit_iff_ne_zero, Ring.inverse_eq_inv']
    exact inv_ne_zero hM_g_det.ne_zero
  let Z₀ : Matrix (Fin m) (Fin m) ℝ := (M_g⁻¹)ᵀ
  let DB₀ : Matrix (Fin m) (Fin l) ℝ :=
    (Matrix.padColsZero hk_le_m (Matrix.gsvdSigmaB l K.rank r s β))ᵀ
  let DA₀ : Matrix (Fin m) (Fin n) ℝ :=
    (Matrix.padColsZero hk_le_m (Matrix.gsvdSigmaC n K.rank r s γ))ᵀ
  let V_gτ : Matrix (Fin n) (Fin n) ℝ := V_g * Pτ
  let Z : Matrix (Fin m) (Fin m) ℝ := Z₀ * Pπ
  let U : Matrix (Fin l) (Fin l) ℝ := U_g * Pρ
  let V : Matrix (Fin d) (Fin d) ℝ := Q_G * Matrix.fromBlocksPad hd V_gτ
  let W : Matrix (Fin n) (Fin n) ℝ := R₁ᵀ * V_gτ
  let DA : Matrix (Fin m) (Fin n) ℝ := Pπᵀ * DA₀ * Pτ
  let DB : Matrix (Fin m) (Fin l) ℝ := Pπᵀ * DB₀ * Pρ
  let DG : Matrix (Fin d) (Fin n) ℝ := padTopRows hd 1
  have hDA_apply : ∀ i j, DA i j = DA₀ (π i) (τ j) := fun i j ↦ by
    have h1 : (Pπᵀ * DA₀) i (τ j) = DA₀ (π i) (τ j) := by
      change ((π⁻¹.permMatrix ℝ)ᵀ * DA₀) i (τ j) = DA₀ (π i) (τ j)
      rw [Matrix.transpose_permMatrix, inv_inv]
      exact congrFun (Matrix.permMatrix_mulVec (R := ℝ) (σ := π) (v := fun r ↦ DA₀ r (τ j))) i
    have h2 : (Pπᵀ * DA₀ * Pτ) i j = (Pπᵀ * DA₀) i (τ j) := by
      calc (Pπᵀ * DA₀ * Pτ) i j = ((Pπᵀ * DA₀ * Pτ)ᵀ) j i := rfl
        _ = (Pτᵀ * (Pπᵀ * DA₀)ᵀ) j i := by rw [Matrix.transpose_mul]
        _ = ((τ.permMatrix ℝ) *ᵥ (fun r ↦ (Pπᵀ * DA₀) i r)) j := by
            simp only [Pτ, Matrix.transpose_permMatrix, inv_inv, Matrix.mulVec, dotProduct,
              Matrix.mul_apply, Matrix.transpose_apply]
        _ = (Pπᵀ * DA₀) i (τ j) :=
            congrFun (Matrix.permMatrix_mulVec (R := ℝ) (σ := τ)
              (v := fun r ↦ (Pπᵀ * DA₀) i r)) j
    exact h2.trans h1
  have hDB_apply : ∀ i j, DB i j = DB₀ (π i) (ρ j) := fun i j ↦ by
    have h1 : (Pπᵀ * DB₀) i (ρ j) = DB₀ (π i) (ρ j) := by
      change ((π⁻¹.permMatrix ℝ)ᵀ * DB₀) i (ρ j) = DB₀ (π i) (ρ j)
      rw [Matrix.transpose_permMatrix, inv_inv]
      exact congrFun (Matrix.permMatrix_mulVec (R := ℝ) (σ := π) (v := fun r ↦ DB₀ r (ρ j))) i
    have h2 : (Pπᵀ * DB₀ * Pρ) i j = (Pπᵀ * DB₀) i (ρ j) := by
      calc (Pπᵀ * DB₀ * Pρ) i j = ((Pπᵀ * DB₀ * Pρ)ᵀ) j i := rfl
        _ = (Pρᵀ * (Pπᵀ * DB₀)ᵀ) j i := by rw [Matrix.transpose_mul]
        _ = ((ρ.permMatrix ℝ) *ᵥ (fun r ↦ (Pπᵀ * DB₀) i r)) j := by
            simp only [Pρ, Matrix.transpose_permMatrix, inv_inv, Matrix.mulVec, dotProduct,
              Matrix.mul_apply, Matrix.transpose_apply]
        _ = (Pπᵀ * DB₀) i (ρ j) :=
            congrFun (Matrix.permMatrix_mulVec (R := ℝ) (σ := ρ)
              (v := fun r ↦ (Pπᵀ * DB₀) i r)) j
    exact h2.trans h1
  have hDA_qd : IsQuasiDiagonal DA := fun i j hij ↦ by
    rw [hDA_apply]
    simp only [DA₀, Matrix.transpose_apply, Matrix.padColsZero_apply]
    have hlt : (π i : ℕ) < K.rank := hk_eq.symm ▸ (π i).2
    simp only [hlt, ↓reduceDIte, Matrix.gsvdSigmaC_apply]
    by_cases his : i.1 < s
    · have hpi := rsvdBlockSwap_lt_s hrs i his
      by_cases hjs : j.1 < s
      · have hτj := rsvdBlockSwap_lt_s hns j hjs
        have hne : (τ j : ℕ) + K.rank ≠ (π i : ℕ) + n := by
          dsimp only [π, τ] at hpi hτj ⊢; omega
        split_ifs with h1 h2 <;> first | exact False.elim (hne h1.2.2) |
          exact False.elim (hne h2.2.2) | rfl
      · have hτj := rsvdBlockSwap_ge_s hns j (Nat.le_of_not_lt hjs)
        have hne : (τ j : ℕ) + K.rank ≠ (π i : ℕ) + n := by
          dsimp only [π, τ] at hpi hτj ⊢; omega
        split_ifs with h1 h2 <;> first | exact False.elim (hne h1.2.2) |
          exact False.elim (hne h2.2.2) | rfl
    · have hpi := rsvdBlockSwap_ge_s hrs i (Nat.le_of_not_lt his)
      have hlt_r : (π i : ℕ) < r := by dsimp only [π] at hpi ⊢; omega
      split_ifs with h1 h2 <;> first | omega | rfl
  have hDA_nonneg : ∀ i j, 0 ≤ DA i j := fun i j ↦ by
    rw [hDA_apply]
    simp only [DA₀, Matrix.transpose_apply, Matrix.padColsZero_apply]
    have hlt : (π i : ℕ) < K.rank := hk_eq.symm ▸ (π i).2
    simp only [hlt, ↓reduceDIte, Matrix.gsvdSigmaC_apply]
    split_ifs
    · exact (hbg _).2.2.1.le
    · exact zero_le_one
    · exact le_rfl
  have hDB_qd : IsQuasiDiagonal DB := fun i j hij ↦ by
    rw [hDB_apply]
    simp only [DB₀, Matrix.transpose_apply, Matrix.padColsZero_apply]
    have hlt : (π i : ℕ) < K.rank := hk_eq.symm ▸ (π i).2
    simp only [hlt, ↓reduceDIte, Matrix.gsvdSigmaB_apply]
    by_cases hjm : j.1 < m
    · have hrj := rsvdExtSwap_lt_m hm hrs j hjm
      by_cases his : i.1 < s
      · have hpi := rsvdBlockSwap_lt_s hrs i his
        have hnot_eq : (ρ j : ℕ) ≠ (π i : ℕ) := by
          dsimp only [π, ρ] at hpi hrj ⊢
          rw [hrj, hpi]
          by_cases hjs : j.1 < s
          · rw [rsvdBlockSwap_lt_s hrs _ hjs]; simp; omega
          · rw [rsvdBlockSwap_ge_s hrs _ (Nat.le_of_not_lt hjs)]; simp; omega
        simp [hnot_eq]
      · have hpi := rsvdBlockSwap_ge_s hrs i (Nat.le_of_not_lt his)
        have hnot_eq : (ρ j : ℕ) ≠ (π i : ℕ) := by
          dsimp only [π, ρ] at hpi hrj ⊢
          rw [hrj, hpi]
          by_cases hjs : j.1 < s
          · rw [rsvdBlockSwap_lt_s hrs _ hjs]; simp; omega
          · rw [rsvdBlockSwap_ge_s hrs _ (Nat.le_of_not_lt hjs)]; simp; omega
        simp [hnot_eq]
    · have hrj := rsvdExtSwap_ge_m hm hrs j (Nat.le_of_not_lt hjm)
      have hnot_eq : (ρ j : ℕ) ≠ (π i : ℕ) := by dsimp only [ρ] at hrj ⊢; rw [hrj]; omega
      simp [hnot_eq]
  have hDB_nonneg : ∀ i j, 0 ≤ DB i j := fun i j ↦ by
    rw [hDB_apply]
    simp only [DB₀, Matrix.transpose_apply, Matrix.padColsZero_apply]
    have hlt : (π i : ℕ) < K.rank := hk_eq.symm ▸ (π i).2
    simp only [hlt, ↓reduceDIte, Matrix.gsvdSigmaB_apply]
    split_ifs
    · exact zero_le_one
    · exact (hbg _).1.le
    · exact le_rfl
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin l) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pρ, (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hPρ_u,
      Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hU_g]
  have hV_gτ_mem : V_gτ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pτ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hPτ_u,
      Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV_g]
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    have hpad := fromBlocksPad_mem_orthogonalGroup hd hV_gτ_mem
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.fromBlocksPad hd V_gτ),
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hpad, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ_G]
  have hZ_unit : IsUnit Z := hZ₀_unit.mul (isUnit_of_mem_orthogonalGroup hPπ_u)
  have hW_unit : IsUnit W :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact hR₁_det)).mul
      (isUnit_of_mem_orthogonalGroup hV_gτ_mem)
  have hZM : Z₀ * M_gᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M_g hM_g_det, Matrix.transpose_one]
  have hPπ_orth : Pπ * Pπᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hPπ_u
  have hPρ_orth : Pρ * Pρᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hPρ_u
  have hPτ_orth : Pτ * Pτᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hPτ_u
  have hU_g_orth : U_g * U_gᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).mp hU_g
  have hV_g_orth : V_g * V_gᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV_g
  have hV_gτ_orth : V_gτ * V_gτᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV_gτ_mem
  have hB_eq : B = Z * DB * Uᵀ := by
    have hBt := congrArg Matrix.transpose hB_g
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at hBt
    have hB₀ : B = Z₀ * DB₀ * U_gᵀ := by
      calc B = (Z₀ * M_gᵀ) * B * (U_g * U_gᵀ) := by
            rw [hZM, Matrix.one_mul, hU_g_orth, Matrix.mul_one]
        _ = Z₀ * (M_gᵀ * (B * U_g)) * U_gᵀ := by simp only [Matrix.mul_assoc]
        _ = Z₀ * DB₀ * U_gᵀ := by rw [hBt]
    calc B = Z₀ * DB₀ * U_gᵀ := hB₀
      _ = Z₀ * (Pπ * Pπᵀ) * DB₀ * (Pρ * Pρᵀ) * U_gᵀ := by
          rw [hPπ_orth, hPρ_orth, Matrix.mul_one, Matrix.mul_one]
      _ = (Z₀ * Pπ) * (Pπᵀ * DB₀ * Pρ) * (Pρᵀ * U_gᵀ) := by simp only [Matrix.mul_assoc]
      _ = Z * DB * Uᵀ := by simp [Z, DB, U, Matrix.transpose_mul, Matrix.mul_assoc]
  have hA_eq : A = Z * DA * Wᵀ := by
    have hAt := congrArg Matrix.transpose hA_g
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at hAt
    have hA₁ : A₁ = Z₀ * DA₀ * V_gᵀ := by
      calc A₁ = (Z₀ * M_gᵀ) * A₁ * (V_g * V_gᵀ) := by
            rw [hZM, Matrix.one_mul, hV_g_orth, Matrix.mul_one]
        _ = Z₀ * (M_gᵀ * (A₁ * V_g)) * V_gᵀ := by simp only [Matrix.mul_assoc]
        _ = Z₀ * DA₀ * V_gᵀ := by rw [hAt]
    calc A = A₁ * R₁ := by
          simp only [A₁, Matrix.mul_assoc, Matrix.nonsing_inv_mul R₁ hR₁_det, Matrix.mul_one]
      _ = (Z₀ * (Pπ * Pπᵀ)) * DA₀ * ((Pτ * Pτᵀ) * (V_gᵀ * R₁)) := by
          rw [hA₁, hPπ_orth, hPτ_orth, Matrix.one_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Z * DA * Wᵀ := by
          simp only [Z, DA, W, V_gτ, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
  have hG_eq' : G = V * DG * Wᵀ := by
    have hmul : Matrix.fromBlocksPad hd V_gτ * DG * Wᵀ = R_G := by
      ext i j
      rw [Matrix.mul_assoc, Matrix.mul_apply, hR_G_pad]
      simp only [padTopRows, Matrix.of_apply]
      by_cases hin : i.1 < n
      · simp only [hin, ↓reduceDIte]
        rw [← Equiv.sum_comp (finSplitEquiv hd), Fintype.sum_sum_type]
        have hzero : (∑ b : Fin (d - n), Matrix.fromBlocksPad hd V_gτ i
            (finSplitEquiv hd (Sum.inr b)) *
            (DG * Wᵀ) (finSplitEquiv hd (Sum.inr b)) j) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Matrix.fromBlocksPad_apply, hin]
        rw [hzero, add_zero]
        have hsum : (∑ k : Fin n, Matrix.fromBlocksPad hd V_gτ i
            (finSplitEquiv hd (Sum.inl k)) *
            (DG * Wᵀ) (finSplitEquiv hd (Sum.inl k)) j) =
            ∑ k : Fin n, V_gτ ⟨i.1, hin⟩ k * (V_gτᵀ * R₁) k j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [finSplitEquiv_inl, Fin.val_castLE, Matrix.fromBlocksPad_apply, hin, k.2,
            ↓reduceDIte, Matrix.mul_apply, DG, padTopRows, Matrix.of_apply, W, Matrix.transpose_mul,
            Matrix.transpose_transpose]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp [Matrix.one_apply]
          · intro a _ ha
            simp [ha.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        have hVR : V_gτ * (V_gτᵀ * R₁) = R₁ := by
          rw [← Matrix.mul_assoc, hV_gτ_orth, Matrix.one_mul]
        simpa [Matrix.mul_apply] using congrFun (congrFun hVR ⟨i.1, hin⟩) j
      · simp only [hin, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k.1 < n
        · have hik : i ≠ k := fun h ↦ hin (h ▸ hk)
          simp [Matrix.fromBlocksPad_apply, hin, hik]
        · have hrow : (DG * Wᵀ) k j = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun a _ ↦ by simp [DG, padTopRows, hk]
          rw [hrow, mul_zero]
    calc G = Q_G * R_G := hG_eq
      _ = Q_G * (Matrix.fromBlocksPad hd V_gτ * DG * Wᵀ) := by rw [hmul]
      _ = V * DG * Wᵀ := by simp only [V, Matrix.mul_assoc]
  exact ⟨⟨U, V, Z, W, DA, DB, DG⟩,
    ⟨hU_mem, hV_mem, hZ_unit, hW_unit, hDA_qd, hDB_qd, padTopRows_isQuasiDiagonal_one hd,
      hA_eq, hB_eq, hG_eq'⟩,
    hDA_nonneg, hDB_nonneg, padTopRows_nonneg_one hd⟩

end RestrictedSVD

end Papers.arxiv_2204_02113
