module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelSingularValues.Quadrature
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Hankel Matrices, Polynomial Convolution, and Strict `(ρ, π)`-Invariants

Formalization under standard Lean axioms of the Hankel-matrix infrastructure, polynomial
convolution identities, non-strict lower skew-triangular Hankel blocks, and the strict
`(ρ, π)`-characteristic from Sections 2 and 3 of Yiasemides (`arXiv:2204.04459v1`), built directly
on canonical upstream carriers `Matrix.hankelOfSeq`, `Matrix.IsHankelMatrix`, and
`Matrix.leadingPrincipalSubmatrix`.

## Main declarations

* `Papers.arxiv_2204_04459.hankelSeq`, `Papers.arxiv_2204_04459.hankelFinEquiv`,
  `Papers.arxiv_2204_04459.HasZeroSkewDiags`, `Papers.arxiv_2204_04459.leadingPrincipal`,
  `Papers.arxiv_2204_04459.bottomRightSubmatrix`, `Papers.arxiv_2204_04459.finBlockDiag2`.
* `Papers.arxiv_2204_04459.mul_eq_dotProduct_hankel_X_pow`,
  `Papers.arxiv_2204_04459.sum_coeff_mul_eq_dotProduct_hankel`.
* `Papers.arxiv_2204_04459.mainSkewDiagEntry`,
  `Papers.arxiv_2204_04459.IsLowerSkewTriangularHankel`,
  `Papers.arxiv_2204_04459.IsLowerSkewTriangularHankel.det_eq`,
  `Papers.arxiv_2204_04459.card_filter_isLowerSkewTriangularHankel`.
* `Papers.arxiv_2204_04459.strictHankelRho`, `Papers.arxiv_2204_04459.strictHankelPi`,
  `Papers.arxiv_2204_04459.structure_of_strictHankelRho_eq_zero`,
  `Papers.arxiv_2204_04459.isHankelMatrix_finBlockDiag2_zero_of_isLowerSkewTriangularHankel`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 2, lines 319–368 (`\label{statement, motivation section, AB as matrix mult}`):
    `mul_eq_dotProduct_hankel_X_pow`, `sum_coeff_mul_eq_dotProduct_hankel`, `HasZeroSkewDiags`,
    `hankelFinEquiv`, `leadingPrincipal`.
  * Section 3, lines 507–525: `mainSkewDiagEntry`, `IsLowerSkewTriangularHankel`,
    `strictHankelRho`, `strictHankelPi`, `structure_of_strictHankelRho_eq_zero`,
    `isHankelMatrix_finBlockDiag2_zero_of_isLowerSkewTriangularHankel`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_04459

/-! ### 1. Hankel Sequences, Equivalence, and Initial Zero Skew-Diagonals -/

section HankelDefs

variable {R S : Type*} {m n : ℕ}

theorem hankelOfSeq_congr {α β : ℕ → R} (h : ∀ k < m + n - 1, α k = β k) :
    Matrix.hankelOfSeq m n α = Matrix.hankelOfSeq m n β := by
  ext i j; exact h (i.1 + j.1) (by omega)

theorem isHankelMatrix_neg [Neg R] {M : Matrix (Fin m) (Fin n) R} (hM : M.IsHankelMatrix) :
    (-M).IsHankelMatrix :=
  fun i₁ i₂ j₁ j₂ h ↦ congrArg Neg.neg (hM i₁ i₂ j₁ j₂ h)

theorem isHankelMatrix_sub [Sub R] {M N : Matrix (Fin m) (Fin n) R}
    (hM : M.IsHankelMatrix) (hN : N.IsHankelMatrix) : (M - N).IsHankelMatrix :=
  fun i₁ i₂ j₁ j₂ h ↦ congrArg₂ (· - ·) (hM i₁ i₂ j₁ j₂ h) (hN i₁ i₂ j₁ j₂ h)

theorem isHankelMatrix_map {M : Matrix (Fin m) (Fin n) R} (hM : M.IsHankelMatrix) (f : R → S) :
    (M.map f).IsHankelMatrix :=
  fun i₁ i₂ j₁ j₂ h ↦ congrArg f (hM i₁ i₂ j₁ j₂ h)

/-- Canonical sequence extracted from the first row (`0 ≤ k < n`) and last column
(`n ≤ k < m + n - 1`) of `M`, extended by `0` for `m + n - 1 ≤ k` (or when `m = 0` or `n = 0`). -/
def hankelSeq [Zero R] (M : Matrix (Fin m) (Fin n) R) (k : ℕ) : R :=
  if hm : 0 < m then
    if hn : 0 < n then
      if hk : k < n then M ⟨0, hm⟩ ⟨k, hk⟩
      else if hk' : k < m + n - 1 then M ⟨k - (n - 1), by omega⟩ ⟨n - 1, by omega⟩
      else 0
    else 0
  else 0

theorem hankelSeq_def [Zero R] (M : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    hankelSeq M k =
      if hm : 0 < m then
        if hn : 0 < n then
          if hk : k < n then M ⟨0, hm⟩ ⟨k, hk⟩
          else if hk' : k < m + n - 1 then M ⟨k - (n - 1), by omega⟩ ⟨n - 1, by omega⟩
          else 0
        else 0
      else 0 := rfl

@[simp]
theorem hankelSeq_hankel_of_lt [Zero R] {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (α : ℕ → R)
    {k : ℕ} (hk : k < m + n - 1) : hankelSeq (Matrix.hankelOfSeq m n α) k = α k := by
  simp only [hankelSeq_def, hm, hn, hk, ↓reduceDIte]
  split_ifs with hkn
  · simp
  · simp only [Matrix.hankelOfSeq_apply]; congr 1; omega

theorem isHankelMatrix_apply_eq_hankelSeq [Zero R] {M : Matrix (Fin m) (Fin n) R}
    (hM : M.IsHankelMatrix)
    (i : Fin m) (j : Fin n) : M i j = hankelSeq M (i.1 + j.1) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.2
  have hn : 0 < n := Nat.zero_lt_of_lt j.2
  have hlt : i.1 + j.1 < m + n - 1 := by omega
  simp only [hankelSeq_def, hm, hn, hlt, ↓reduceDIte]
  split_ifs with hkn
  · exact hM i ⟨0, hm⟩ j ⟨i.1 + j.1, hkn⟩ (by simp)
  · exact hM i ⟨i.1 + j.1 - (n - 1), by omega⟩ j ⟨n - 1, by omega⟩ (by simp; omega)

/-- Every Hankel matrix over a type with `0` equals `Matrix.hankelOfSeq m n hankelSeq M`. -/
theorem isHankelMatrix_eq_hankelOfSeq_hankelSeq [Zero R] {M : Matrix (Fin m) (Fin n) R}
    (hM : M.IsHankelMatrix) :
    M = Matrix.hankelOfSeq m n (hankelSeq M) := by
  ext i j; exact isHankelMatrix_apply_eq_hankelSeq hM i j

/-- Every nonempty Hankel matrix is of the form `Matrix.hankelOfSeq m n α` for some sequence
`α : ℕ → R`. -/
theorem isHankelMatrix_exists_eq_hankelOfSeq {M : Matrix (Fin m) (Fin n) R}
    (hm : 0 < m) (hn : 0 < n)
    (hM : M.IsHankelMatrix) : ∃ α : ℕ → R, M = Matrix.hankelOfSeq m n α := by
  refine ⟨fun k ↦
    if hk : k < n then M ⟨0, hm⟩ ⟨k, hk⟩
    else if hk' : k < m + n - 1 then M ⟨k - (n - 1), by omega⟩ ⟨n - 1, by omega⟩
    else M ⟨0, hm⟩ ⟨0, hn⟩, ?_⟩
  ext i j; simp only [Matrix.hankelOfSeq_apply]
  split_ifs with hkn hk'
  · exact hM i ⟨0, hm⟩ j ⟨i.1 + j.1, hkn⟩ (by simp)
  · exact hM i ⟨i.1 + j.1 - (n - 1), by omega⟩ j ⟨n - 1, by omega⟩ (by simp; omega)
  · omega

/-- Canonical bijection between `m × n` Hankel matrices (`0 < m`, `0 < n`) and finite tuples
`Fin (m + n - 1) → R`. -/
def hankelFinEquiv (hm : 0 < m) (hn : 0 < n) :
    {M : Matrix (Fin m) (Fin n) R // M.IsHankelMatrix} ≃ (Fin (m + n - 1) → R) where
  toFun M k :=
    if hk : k.1 < n then M.1 ⟨0, hm⟩ ⟨k.1, hk⟩
    else M.1 ⟨k.1 - (n - 1), by omega⟩ ⟨n - 1, by omega⟩
  invFun α :=
    ⟨Matrix.of fun i j ↦ α ⟨i.1 + j.1, by omega⟩,
      fun i₁ i₂ j₁ j₂ h ↦ by simp only [Matrix.of_apply]; congr 1; ext; exact h⟩
  left_inv M := by
    ext i j; simp only [Matrix.of_apply]
    split_ifs with hkn
    · exact (M.2 i ⟨0, hm⟩ j ⟨i.1 + j.1, hkn⟩ (by simp)).symm
    · exact (M.2 i ⟨i.1 + j.1 - (n - 1), by omega⟩ j ⟨n - 1, by omega⟩ (by simp; omega)).symm
  right_inv α := by
    ext k; simp only [Matrix.of_apply]
    split_ifs with hkn
    · simp
    · congr 1; ext; simp; omega

/-- Uniqueness of the generating tuple `α : Fin (m + n - 1) → R` of a nonempty `m × n` Hankel
matrix. -/
theorem isHankelMatrix_existsUnique_fin_tuple (hm : 0 < m) (hn : 0 < n)
    {M : Matrix (Fin m) (Fin n) R} (hM : M.IsHankelMatrix) :
    ∃! α : Fin (m + n - 1) → R,
      M = Matrix.of fun i j ↦ α ⟨i.1 + j.1, by omega⟩ := by
  refine ⟨hankelFinEquiv hm hn ⟨M, hM⟩,
    congrArg Subtype.val ((hankelFinEquiv hm hn).left_inv ⟨M, hM⟩).symm, fun α hα ↦ ?_⟩
  have hsub : (⟨M, hM⟩ : {N : Matrix (Fin m) (Fin n) R // N.IsHankelMatrix}) =
      (hankelFinEquiv hm hn).symm α := by
    ext i j; exact congrFun (congrFun hα i) j
  rw [hsub]
  exact ((hankelFinEquiv hm hn).right_inv α).symm

/-- Predicate stating that the first `h` skew-diagonals (`i.1 + j.1 < h`) of `M` vanish. -/
def HasZeroSkewDiags [Zero R] (h : ℕ) (M : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (i : Fin m) (j : Fin n), i.1 + j.1 < h → M i j = 0

@[simp, grind =]
theorem hasZeroSkewDiags_def [Zero R] (h : ℕ) (M : Matrix (Fin m) (Fin n) R) :
    HasZeroSkewDiags h M ↔ ∀ (i : Fin m) (j : Fin n), i.1 + j.1 < h → M i j = 0 := Iff.rfl

theorem hasZeroSkewDiags_zero_left [Zero R] (M : Matrix (Fin m) (Fin n) R) :
    HasZeroSkewDiags 0 M := fun _ _ h ↦ by omega

theorem hasZeroSkewDiags_zero_right [Zero R] (h : ℕ) :
    HasZeroSkewDiags h (0 : Matrix (Fin m) (Fin n) R) := fun _ _ _ ↦ rfl

theorem HasZeroSkewDiags.eq_zero [Zero R] {h : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : HasZeroSkewDiags h M) {i : Fin m} {j : Fin n} (hij : i.1 + j.1 < h) :
    M i j = 0 := hM i j hij

theorem HasZeroSkewDiags.mono [Zero R] {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    {M : Matrix (Fin m) (Fin n) R} (hM : HasZeroSkewDiags h₂ M) :
    HasZeroSkewDiags h₁ M := fun i j hij ↦ hM i j (lt_of_lt_of_le hij hle)

/-- Sequence characterization of `HasZeroSkewDiags h (Matrix.hankelOfSeq m n α)` when
`0 < m` and `0 < n`. -/
theorem hasZeroSkewDiags_hankel_iff [Zero R] (hm : 0 < m) (hn : 0 < n) (h : ℕ) (α : ℕ → R) :
    HasZeroSkewDiags h (Matrix.hankelOfSeq m n α) ↔ ∀ k < min h (m + n - 1), α k = 0 := by
  constructor
  · intro hH k hk
    have hkh : k < h := (lt_min_iff.mp hk).1
    have hkm : k < m + n - 1 := (lt_min_iff.mp hk).2
    by_cases hkn : k < n
    · simpa using hH ⟨0, hm⟩ ⟨k, hkn⟩ (by simpa using hkh)
    · have hsub : (k - (n - 1)) + (n - 1) = k := by omega
      have := hH ⟨k - (n - 1), by omega⟩ ⟨n - 1, by omega⟩ (by simpa [hsub] using hkh)
      simpa [hsub] using this
  · exact fun hα i j hij ↦ hα (i.1 + j.1) (lt_min hij (by omega))

end HankelDefs

/-! ### 2. Leading Principal Submatrices, Bottom-Right Blocks, and Two-Block Diagonal Matrices -/

section SubmatrixAndBlocks

variable {R S : Type*}

/-- The leading `k × k` principal submatrix of a rectangular `m × n` matrix `M` (`k ≤ m`,
`k ≤ n`). -/
def leadingPrincipal {m n : ℕ} (k : ℕ) (hkm : k ≤ m) (hkn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) R) : Matrix (Fin k) (Fin k) R :=
  M.submatrix (Fin.castLE hkm) (Fin.castLE hkn)

theorem leadingPrincipal_def {m n : ℕ} (k : ℕ) (hkm : k ≤ m) (hkn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) R) :
    leadingPrincipal k hkm hkn M = M.submatrix (Fin.castLE hkm) (Fin.castLE hkn) := rfl

@[simp, grind =]
theorem leadingPrincipal_apply {m n : ℕ} (k : ℕ) (hkm : k ≤ m) (hkn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) R) (i j : Fin k) :
    leadingPrincipal k hkm hkn M i j = M (Fin.castLE hkm i) (Fin.castLE hkn j) := rfl

theorem leadingPrincipalSubmatrix_leadingPrincipalSubmatrix {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ k)
    (M : Matrix (Fin n) (Fin n) R) :
    (M.leadingPrincipalSubmatrix hk).leadingPrincipalSubmatrix hj =
      M.leadingPrincipalSubmatrix (hj.trans hk) := rfl

theorem leadingPrincipalSubmatrix_zero [Zero R] {n k : ℕ} (hk : k ≤ n) :
    (0 : Matrix (Fin n) (Fin n) R).leadingPrincipalSubmatrix hk = 0 := rfl

theorem leadingPrincipalSubmatrix_neg [Neg R] {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    (-M).leadingPrincipalSubmatrix hk = -M.leadingPrincipalSubmatrix hk := rfl

theorem hankelOfSeq_submatrix_castLE {m n m₁ n₁ : ℕ} (hm : m₁ ≤ m) (hn : n₁ ≤ n) (α : ℕ → R) :
    (Matrix.hankelOfSeq m n α).submatrix (Fin.castLE hm) (Fin.castLE hn) =
      Matrix.hankelOfSeq m₁ n₁ α := rfl

theorem hankelOfSeq_leadingPrincipal {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (α : ℕ → R) :
    leadingPrincipal k hkm hkn (Matrix.hankelOfSeq m n α) = Matrix.hankelOfSeq k k α := rfl

theorem hankelOfSeq_leadingPrincipalSubmatrix {n k : ℕ} (hk : k ≤ n) (α : ℕ → R) :
    (Matrix.hankelOfSeq n n α).leadingPrincipalSubmatrix hk = Matrix.hankelOfSeq k k α := rfl

theorem isHankelMatrix_submatrix_castLE {m n m₁ n₁ : ℕ} (hm : m₁ ≤ m) (hn : n₁ ≤ n)
    {M : Matrix (Fin m) (Fin n) R} (hM : M.IsHankelMatrix) :
    (M.submatrix (Fin.castLE hm) (Fin.castLE hn)).IsHankelMatrix :=
  fun i₁ i₂ j₁ j₂ h ↦
    hM (Fin.castLE hm i₁) (Fin.castLE hm i₂) (Fin.castLE hn j₁) (Fin.castLE hn j₂) h

theorem isHankelMatrix_leadingPrincipal {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {M : Matrix (Fin m) (Fin n) R} (hM : M.IsHankelMatrix) :
    (leadingPrincipal k hkm hkn M).IsHankelMatrix :=
  isHankelMatrix_submatrix_castLE hkm hkn hM

theorem isHankelMatrix_leadingPrincipalSubmatrix {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsHankelMatrix) :
    (M.leadingPrincipalSubmatrix hk).IsHankelMatrix :=
  isHankelMatrix_submatrix_castLE hk hk hM

/-- The complementary bottom-right `r × r` principal submatrix of a square `n × n` matrix `M`
(`r ≤ n`), indexed by `n - r + u`. -/
def bottomRightSubmatrix {n : ℕ} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun (u v : Fin r) ↦ M ⟨n - r + u.1, by omega⟩ ⟨n - r + v.1, by omega⟩

theorem bottomRightSubmatrix_def {n : ℕ} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    bottomRightSubmatrix r hr M =
      Matrix.of fun (u v : Fin r) ↦ M ⟨n - r + u.1, by omega⟩ ⟨n - r + v.1, by omega⟩ := rfl

@[simp, grind =]
theorem bottomRightSubmatrix_apply {n : ℕ} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) R)
    (u v : Fin r) :
    bottomRightSubmatrix r hr M u v =
      M ⟨n - r + u.1, by omega⟩ ⟨n - r + v.1, by omega⟩ := rfl

theorem isHankelMatrix_bottomRightSubmatrix {n r : ℕ} (hr : r ≤ n) {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsHankelMatrix) : (bottomRightSubmatrix r hr M).IsHankelMatrix :=
  fun _ _ _ _ h ↦ hM _ _ _ _ (by simp; omega)

/-- `2 × 2` block-diagonal concatenation `diag(A, D)` on `Fin n` for `A : Matrix (Fin m) (Fin m) R`
and `D : Matrix (Fin r) (Fin r) R` with `m + r = n`. -/
def finBlockDiag2 [Zero R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if hi : i.1 < m then
      if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < m then 0 else D ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩

theorem finBlockDiag2_def [Zero R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    finBlockDiag2 hmr A D = Matrix.of fun (i j : Fin n) ↦
      if hi : i.1 < m then
        if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : j.1 < m then 0 else D ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ := rfl

@[simp, grind =]
theorem finBlockDiag2_apply [Zero R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) (i j : Fin n) :
    finBlockDiag2 hmr A D i j =
      if hi : i.1 < m then
        if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : j.1 < m then 0 else D ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ := rfl

/-- Identification of `finBlockDiag2 hmr A D` with `Matrix.fromBlocks A 0 0 D` reindexed along
`finSumFinEquiv` and `Fin.castOrderIso hmr`. -/
theorem finBlockDiag2_eq_reindex_fromBlocks [Zero R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    finBlockDiag2 hmr A D =
      Matrix.reindex (finSumFinEquiv.trans (Fin.castOrderIso hmr).toEquiv)
        (finSumFinEquiv.trans (Fin.castOrderIso hmr).toEquiv) (Matrix.fromBlocks A 0 0 D) := by
  subst hmr
  ext i j
  rw [finBlockDiag2_apply, Matrix.reindex_apply]
  have hcast : (Fin.castOrderIso (rfl : m + r = m + r)).toEquiv.symm = Equiv.refl _ := rfl
  simp only [Equiv.symm_trans_apply, hcast, Equiv.refl_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.surjective i with ⟨i' | i', rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j' | j', rfl⟩
  · simp [finSumFinEquiv_apply_left]
  · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  · simp [finSumFinEquiv_apply_right]

@[simp]
theorem finBlockDiag2_zero [Zero R] {m r n : ℕ} (hmr : m + r = n) :
    finBlockDiag2 hmr (0 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin r) (Fin r) R) = 0 := by
  ext i j; simp only [finBlockDiag2_apply]; split_ifs <;> rfl

@[simp]
theorem finBlockDiag2_one [Zero R] [One R] {m r n : ℕ} (hmr : m + r = n) :
    finBlockDiag2 hmr (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext i j; rw [finBlockDiag2_apply]
  split_ifs with hi hj hj
  · simp [Matrix.one_apply, Fin.ext_iff]
  · rw [Matrix.one_apply_ne]; intro h; subst h; exact hj hi
  · rw [Matrix.one_apply_ne]; intro h; subst h; exact hi hj
  · simp only [Matrix.one_apply, Fin.ext_iff]
    by_cases h : i.1 = j.1
    · simp [h]
    · have hsub : i.1 - m ≠ j.1 - m := by omega
      simp [h, hsub]

@[simp]
theorem transpose_finBlockDiag2 [Zero R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    (finBlockDiag2 hmr A D)ᵀ = finBlockDiag2 hmr Aᵀ Dᵀ := by
  ext i j; simp only [Matrix.transpose_apply, finBlockDiag2_apply]; split_ifs <;> rfl

theorem finBlockDiag2_smul [Zero R] [SMulZeroClass S R] {m r n : ℕ} (hmr : m + r = n) (c : S)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    c • finBlockDiag2 hmr A D = finBlockDiag2 hmr (c • A) (c • D) := by
  ext i j
  change c • finBlockDiag2 hmr A D i j = finBlockDiag2 hmr (c • A) (c • D) i j
  simp only [finBlockDiag2_apply]; split_ifs <;> simp

theorem finBlockDiag2_neg [NegZeroClass R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    -finBlockDiag2 hmr A D = finBlockDiag2 hmr (-A) (-D) := by
  ext i j
  change -(finBlockDiag2 hmr A D i j) = finBlockDiag2 hmr (-A) (-D) i j
  simp only [finBlockDiag2_apply]; split_ifs <;> simp

theorem finBlockDiag2_mul [NonUnitalNonAssocSemiring R] {m r n : ℕ} (hmr : m + r = n)
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (D₁ D₂ : Matrix (Fin r) (Fin r) R) :
    finBlockDiag2 hmr A₁ D₁ * finBlockDiag2 hmr A₂ D₂ =
      finBlockDiag2 hmr (A₁ * A₂) (D₁ * D₂) := by
  let e := finSumFinEquiv.trans (Fin.castOrderIso hmr).toEquiv
  rw [finBlockDiag2_eq_reindex_fromBlocks hmr A₁ D₁,
    finBlockDiag2_eq_reindex_fromBlocks hmr A₂ D₂,
    finBlockDiag2_eq_reindex_fromBlocks hmr (A₁ * A₂) (D₁ * D₂)]
  change Matrix.reindex e e _ * Matrix.reindex e e _ = Matrix.reindex e e _
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply]

@[simp]
theorem det_finBlockDiag2 [CommRing R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    (finBlockDiag2 hmr A D).det = A.det * D.det := by
  rw [finBlockDiag2_eq_reindex_fromBlocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

@[simp]
theorem rank_finBlockDiag2 {F : Type*} [Field F] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) F) (D : Matrix (Fin r) (Fin r) F) :
    (finBlockDiag2 hmr A D).rank = A.rank + D.rank := by
  rw [finBlockDiag2_eq_reindex_fromBlocks, Matrix.rank_reindex, Matrix.rank_fromBlocks_zero]

@[simp]
theorem leadingPrincipalSubmatrix_finBlockDiag2_of_le [Zero R] {m r n k : ℕ} (hmr : m + r = n)
    (hk : k ≤ m) (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    (finBlockDiag2 hmr A D).leadingPrincipalSubmatrix (p := k) (by omega) =
      A.leadingPrincipalSubmatrix hk := by
  ext i j
  have hi : i.1 < m := Nat.lt_of_lt_of_le i.2 hk
  have hj : j.1 < m := Nat.lt_of_lt_of_le j.2 hk
  simp only [Matrix.leadingPrincipalSubmatrix_apply, finBlockDiag2_apply, Fin.val_castLE,
    hi, hj, ↓reduceDIte]
  rfl

theorem leadingPrincipalSubmatrix_finBlockDiag2_of_ge [Zero R] {m r n k : ℕ} (hmr : m + r = n)
    (hmk : m ≤ k) (hkn : k ≤ n) (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    (finBlockDiag2 hmr A D).leadingPrincipalSubmatrix hkn =
      finBlockDiag2 (by omega : m + (k - m) = k) A
        (D.leadingPrincipalSubmatrix (p := k - m) (by omega)) := by
  ext i j
  simp only [Matrix.leadingPrincipalSubmatrix_apply, finBlockDiag2_apply, Fin.val_castLE]
  split_ifs <;> rfl

@[simp]
theorem bottomRightSubmatrix_finBlockDiag2 [Zero R] {m r n : ℕ} (hmr : m + r = n)
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    bottomRightSubmatrix r (by omega) (finBlockDiag2 hmr A D) = D := by
  ext u v
  have hsub : n - r = m := by omega
  have hu : ¬ n - r + u.1 < m := by omega
  have hv : ¬ n - r + v.1 < m := by omega
  simp only [bottomRightSubmatrix_apply, finBlockDiag2_apply, hu, hv, ↓reduceDIte]
  congr 1 <;> apply Fin.ext <;> simp [hsub]

theorem finBlockDiag2_injective [Zero R] {m r n : ℕ} (hmr : m + r = n) :
    Function.Injective2 (finBlockDiag2 (R := R) hmr) := by
  intro A₁ A₂ D₁ D₂ h
  have hA : (finBlockDiag2 hmr A₁ D₁).leadingPrincipalSubmatrix (p := m) (by omega) =
      (finBlockDiag2 hmr A₂ D₂).leadingPrincipalSubmatrix (p := m) (by omega) := by rw [h]
  have hD : bottomRightSubmatrix r (by omega) (finBlockDiag2 hmr A₁ D₁) =
      bottomRightSubmatrix r (by omega) (finBlockDiag2 hmr A₂ D₂) := by rw [h]
  rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le hmr le_rfl,
    leadingPrincipalSubmatrix_finBlockDiag2_of_le hmr le_rfl,
    Matrix.leadingPrincipalSubmatrix_self, Matrix.leadingPrincipalSubmatrix_self] at hA
  rw [bottomRightSubmatrix_finBlockDiag2, bottomRightSubmatrix_finBlockDiag2] at hD
  exact ⟨hA, hD⟩

end SubmatrixAndBlocks

/-! ### 3. Polynomial multiplication via Hankel bilinear forms -/

section PolynomialConvolution

variable {R : Type*} [CommSemiring R]

/-- Bilinear monomial-Hankel identity for polynomial coefficient vectors `a : Fin (m + 1) → R`
and `b : Fin (n + 1) → R`. -/
theorem sum_C_mul_X_pow_mul_eq_dotProduct_hankel {m n : ℕ}
    (a : Fin (m + 1) → R) (b : Fin (n + 1) → R) :
    (∑ i : Fin (m + 1), Polynomial.C (a i) * Polynomial.X ^ i.1) *
        (∑ j : Fin (n + 1), Polynomial.C (b j) * Polynomial.X ^ j.1) =
      (fun i : Fin (m + 1) ↦ Polynomial.C (a i)) ⬝ᵥ
        (Matrix.hankelOfSeq (m + 1) (n + 1) (fun k ↦ (Polynomial.X : Polynomial R) ^ k) *ᵥ
          fun j : Fin (n + 1) ↦ Polynomial.C (b j)) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, dotProduct, Matrix.mulVec, Matrix.hankelOfSeq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]; ring

/-- **Polynomial product via the monomial Hankel matrix**: for any polynomials `p, q : R[X]`
with `p.natDegree ≤ m` and `q.natDegree ≤ n` (including `p = 0` or `q = 0`), `p * q` equals the
bilinear form of their truncated coefficient vectors against
`Matrix.hankelOfSeq (m + 1) (n + 1) (X ^ ·)`. -/
theorem mul_eq_dotProduct_hankel_X_pow {m n : ℕ} {p q : Polynomial R}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    p * q =
      (fun i : Fin (m + 1) ↦ Polynomial.C (p.coeff i.1)) ⬝ᵥ
        (Matrix.hankelOfSeq (m + 1) (n + 1) (fun k ↦ (Polynomial.X : Polynomial R) ^ k) *ᵥ
          fun j : Fin (n + 1) ↦ Polynomial.C (q.coeff j.1)) := by
  have hp_sum : p = ∑ i : Fin (m + 1), Polynomial.C (p.coeff i.1) * Polynomial.X ^ i.1 :=
    (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).trans
      (Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (p.coeff i) * Polynomial.X ^ i) (m + 1)).symm
  have hq_sum : q = ∑ j : Fin (n + 1), Polynomial.C (q.coeff j.1) * Polynomial.X ^ j.1 :=
    (q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)).trans
      (Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (q.coeff j) * Polynomial.X ^ j) (n + 1)).symm
  conv_lhs => rw [hp_sum, hq_sum]
  exact sum_C_mul_X_pow_mul_eq_dotProduct_hankel _ _

/-- **Weighted polynomial convolution via Hankel bilinear forms**: for any sequence `α : ℕ → R`
and any polynomials `p, q : R[X]` with `p.natDegree ≤ m` and `q.natDegree ≤ n`,
`∑ k ∈ Finset.range (m + n + 1), α k * (p * q).coeff k` equals `aᵀ H_{m+1, n+1}(α) b`. -/
theorem sum_coeff_mul_eq_dotProduct_hankel {m n : ℕ} (α : ℕ → R) {p q : Polynomial R}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    ∑ k ∈ Finset.range (m + n + 1), α k * (p * q).coeff k =
      (fun i : Fin (m + 1) ↦ p.coeff i.1) ⬝ᵥ
        (Matrix.hankelOfSeq (m + 1) (n + 1) α *ᵥ fun j : Fin (n + 1) ↦ q.coeff j.1) := by
  have hmul := mul_eq_dotProduct_hankel_X_pow hp hq
  have hcoeff : ∀ k : ℕ, (p * q).coeff k =
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        if k = i.1 + j.1 then p.coeff i.1 * q.coeff j.1 else 0 := by
    intro k; rw [hmul]
    simp only [dotProduct, Matrix.mulVec, Matrix.hankelOfSeq_apply, Finset.mul_sum,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm :
        Polynomial.C (p.coeff i.1) *
            ((Polynomial.X : Polynomial R) ^ (i.1 + j.1) * Polynomial.C (q.coeff j.1)) =
          Polynomial.C (p.coeff i.1 * q.coeff j.1) * Polynomial.X ^ (i.1 + j.1) := by
      rw [Polynomial.C_mul]; ring
    rw [hcomm, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hcoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Matrix.hankelOfSeq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : i.1 + j.1 ∈ Finset.range (m + n + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (i.1 + j.1)]
  · simp only [↓reduceIte]; ring
  · exact fun k _ hk ↦ by simp [hk]
  · exact fun h ↦ absurd hmem h

end PolynomialConvolution

/-! ### 4. Non-strict lower skew-triangular Hankel matrices -/

section LowerSkewTriangular

/-- The main skew-diagonal entry `M_{0, l - 1}` of an `l × l` matrix `M` (`0` when `l = 0`). -/
def mainSkewDiagEntry {R : Type*} [Zero R] {l : ℕ} (M : Matrix (Fin l) (Fin l) R) : R :=
  if hl : 0 < l then M ⟨0, hl⟩ ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ else 0

theorem mainSkewDiagEntry_def {R : Type*} [Zero R] {l : ℕ} (M : Matrix (Fin l) (Fin l) R) :
    mainSkewDiagEntry M =
      if hl : 0 < l then M ⟨0, hl⟩ ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ else 0 := rfl

@[simp, grind =]
theorem mainSkewDiagEntry_of_pos {R : Type*} [Zero R] {l : ℕ} (hl : 0 < l)
    (M : Matrix (Fin l) (Fin l) R) :
    mainSkewDiagEntry M = M ⟨0, hl⟩ ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ := by
  simp [mainSkewDiagEntry, hl]

@[simp, grind =]
theorem mainSkewDiagEntry_fin_zero {R : Type*} [Zero R] (M : Matrix (Fin 0) (Fin 0) R) :
    mainSkewDiagEntry M = 0 := rfl

@[simp, grind =]
theorem mainSkewDiagEntry_zero {R : Type*} [Zero R] {l : ℕ} :
    mainSkewDiagEntry (0 : Matrix (Fin l) (Fin l) R) = 0 := by simp [mainSkewDiagEntry]

@[simp]
theorem mainSkewDiagEntry_neg {R : Type*} [NegZeroClass R] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) R) :
    mainSkewDiagEntry (-M) = -mainSkewDiagEntry M := by
  by_cases hl : 0 < l <;> simp [mainSkewDiagEntry, hl]

@[simp]
theorem mainSkewDiagEntry_smul {S R : Type*} [Zero R] [SMulZeroClass S R] {l : ℕ} (c : S)
    (M : Matrix (Fin l) (Fin l) R) :
    mainSkewDiagEntry (c • M) = c • mainSkewDiagEntry M := by
  by_cases hl : 0 < l <;> simp [mainSkewDiagEntry, hl]

theorem mainSkewDiagEntry_hankel {R : Type*} [Zero R] {l : ℕ} (hl : 0 < l) (α : ℕ → R) :
    mainSkewDiagEntry (Matrix.hankelOfSeq l l α) = α (l - 1) := by simp [hl]

theorem isHankelMatrix_apply_eq_mainSkewDiagEntry {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : M.IsHankelMatrix) {i j : Fin l}
    (hij : i.1 + j.1 = l - 1) : M i j = mainSkewDiagEntry M := by
  have hl : 0 < l := Nat.zero_lt_of_lt i.2
  rw [mainSkewDiagEntry_of_pos hl]
  exact hM i ⟨0, hl⟩ j ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ (by simp [hij])

/-- An `l × l` matrix `M` is a non-strict lower skew-triangular Hankel matrix if `0 < l`, `M` is
Hankel, `M i j = 0` whenever `i.1 + j.1 < l - 1`, and every entry on the main skew-diagonal
`i.1 + j.1 = l - 1` is nonzero. -/
def IsLowerSkewTriangularHankel {R : Type*} [Zero R] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) R) : Prop :=
  0 < l ∧ M.IsHankelMatrix ∧ (∀ (i j : Fin l), i.1 + j.1 < l - 1 → M i j = 0) ∧
    ∀ (i j : Fin l), i.1 + j.1 = l - 1 → M i j ≠ 0

theorem isLowerSkewTriangularHankel_def {R : Type*} [Zero R] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) R) :
    IsLowerSkewTriangularHankel M ↔
      0 < l ∧ M.IsHankelMatrix ∧ (∀ (i j : Fin l), i.1 + j.1 < l - 1 → M i j = 0) ∧
        ∀ (i j : Fin l), i.1 + j.1 = l - 1 → M i j ≠ 0 := Iff.rfl

/-- Characterization of `IsLowerSkewTriangularHankel` via `mainSkewDiagEntry ≠ 0`. -/
theorem isLowerSkewTriangularHankel_iff_mainSkewDiagEntry {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} :
    IsLowerSkewTriangularHankel M ↔
      0 < l ∧ M.IsHankelMatrix ∧ HasZeroSkewDiags (l - 1) M ∧ mainSkewDiagEntry M ≠ 0 := by
  refine ⟨fun ⟨hl, hH, hzero, hne⟩ ↦ ⟨hl, hH, hzero, ?_⟩,
    fun ⟨hl, hH, hzero, hne⟩ ↦ ⟨hl, hH, hzero, ?_⟩⟩
  · rw [mainSkewDiagEntry_of_pos hl]
    exact hne ⟨0, hl⟩ ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩ (by simp)
  · intro i j hij; rwa [isHankelMatrix_apply_eq_mainSkewDiagEntry hH hij]

instance instDecidableIsLowerSkewTriangularHankel {R : Type*} [Zero R] [DecidableEq R] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) R) : Decidable (IsLowerSkewTriangularHankel M) :=
  have : Decidable M.IsHankelMatrix := by
    have : ∀ i₁ i₂ : Fin l, ∀ j₁ : Fin l, Decidable
        (∀ j₂ : Fin l, i₁.1 + j₁.1 = i₂.1 + j₂.1 → M i₁ j₁ = M i₂ j₂) :=
      fun _ _ _ ↦ inferInstance
    exact decidable_of_iff' _ (Matrix.isHankelMatrix_iff (H := M))
  have : Decidable (∀ i : Fin l, ∀ j : Fin l, i.1 + j.1 < l - 1 → M i j = 0) :=
    @Fintype.decidableForallFintype _ _ (fun _ ↦ inferInstance) _
  have : Decidable (∀ i : Fin l, ∀ j : Fin l, i.1 + j.1 = l - 1 → M i j ≠ 0) :=
    @Fintype.decidableForallFintype _ _ (fun _ ↦ inferInstance) _
  decidable_of_iff' _ (isLowerSkewTriangularHankel_def M)

theorem IsLowerSkewTriangularHankel.pos {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) : 0 < l := hM.1

theorem IsLowerSkewTriangularHankel.isHankel {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) : M.IsHankelMatrix := hM.2.1

theorem IsLowerSkewTriangularHankel.hasZeroSkewDiags {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) :
    HasZeroSkewDiags (l - 1) M := hM.2.2.1

theorem IsLowerSkewTriangularHankel.eq_zero_of_lt {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) {i j : Fin l}
    (hij : i.1 + j.1 < l - 1) : M i j = 0 := hM.2.2.1 i j hij

theorem IsLowerSkewTriangularHankel.ne_zero_of_eq {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) {i j : Fin l}
    (hij : i.1 + j.1 = l - 1) : M i j ≠ 0 := hM.2.2.2 i j hij

theorem IsLowerSkewTriangularHankel.mainSkewDiagEntry_ne_zero {R : Type*} [Zero R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) :
    mainSkewDiagEntry M ≠ 0 :=
  (isLowerSkewTriangularHankel_iff_mainSkewDiagEntry.mp hM).2.2.2

theorem IsLowerSkewTriangularHankel.neg {R : Type*} [AddGroup R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) :
    IsLowerSkewTriangularHankel (-M) := by
  rw [isLowerSkewTriangularHankel_iff_mainSkewDiagEntry]
  exact ⟨hM.pos, isHankelMatrix_neg hM.isHankel, fun i j hij ↦ by simp [hM.eq_zero_of_lt hij],
    by simp [hM.mainSkewDiagEntry_ne_zero]⟩

theorem IsLowerSkewTriangularHankel.smul {R : Type*} [Semiring R] [NoZeroDivisors R] {l : ℕ}
    {c : R} (hc : c ≠ 0) {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) :
    IsLowerSkewTriangularHankel (c • M) := by
  rw [isLowerSkewTriangularHankel_iff_mainSkewDiagEntry]
  refine ⟨hM.pos, hM.isHankel.smul c, fun i j hij ↦ by simp [hM.eq_zero_of_lt hij], ?_⟩
  rw [mainSkewDiagEntry_smul, smul_eq_mul]
  exact mul_ne_zero hc hM.mainSkewDiagEntry_ne_zero

theorem isLowerSkewTriangularHankel_hankel_iff {R : Type*} [Zero R] {l : ℕ} (hl : 0 < l)
    (α : ℕ → R) :
    IsLowerSkewTriangularHankel (Matrix.hankelOfSeq l l α) ↔
      (∀ k < l - 1, α k = 0) ∧ α (l - 1) ≠ 0 := by
  rw [isLowerSkewTriangularHankel_iff_mainSkewDiagEntry, hasZeroSkewDiags_hankel_iff hl hl,
    mainSkewDiagEntry_hankel hl]
  have hmin : min (l - 1) (l + l - 1) = l - 1 := by omega
  rw [hmin]
  exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨hl, Matrix.isHankelMatrix_hankelOfSeq l l α, h.1, h.2⟩⟩

/-- Central `(l - 2) × (l - 2)` principal submatrix of a non-strict lower skew-triangular Hankel
matrix of size `l ≥ 3` remains non-strict lower skew-triangular Hankel with the same main
skew-diagonal entry. -/
theorem IsLowerSkewTriangularHankel.centralSubmatrix {R : Type*} [Zero R] {l : ℕ} (hl : 3 ≤ l)
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) :
    IsLowerSkewTriangularHankel (M.submatrix (fun i : Fin (l - 2) ↦ (⟨i.1 + 1, by omega⟩ : Fin l))
      (fun j : Fin (l - 2) ↦ (⟨j.1 + 1, by omega⟩ : Fin l))) ∧
    mainSkewDiagEntry (M.submatrix (fun i : Fin (l - 2) ↦ (⟨i.1 + 1, by omega⟩ : Fin l))
      (fun j : Fin (l - 2) ↦ (⟨j.1 + 1, by omega⟩ : Fin l))) =
      mainSkewDiagEntry M := by
  let f : Fin (l - 2) → Fin l := fun i ↦ ⟨i.1 + 1, by omega⟩
  let N := M.submatrix f f
  have hl2 : 0 < l - 2 := by omega
  have hmain : mainSkewDiagEntry N = mainSkewDiagEntry M := by
    rw [mainSkewDiagEntry_of_pos hl2]
    exact isHankelMatrix_apply_eq_mainSkewDiagEntry hM.isHankel (by simp [f]; omega)
  refine ⟨isLowerSkewTriangularHankel_iff_mainSkewDiagEntry.mpr ⟨hl2, ?_, ?_, ?_⟩, hmain⟩
  · exact fun i₁ i₂ j₁ j₂ h ↦ hM.isHankel (f i₁) (f i₂) (f j₁) (f j₂) (by dsimp [f]; omega)
  · exact fun i j hij ↦ hM.eq_zero_of_lt (by dsimp [f]; omega)
  · rw [hmain]; exact hM.mainSkewDiagEntry_ne_zero

/-- Closed-form determinant of a non-strict lower skew-triangular Hankel matrix over any
commutative ring: `M.det = (-1) ^ (l * (l - 1) / 2) * mainSkewDiagEntry M ^ l`. -/
theorem IsLowerSkewTriangularHankel.det_eq {R : Type*} [CommRing R] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) R} (hM : IsLowerSkewTriangularHankel M) :
    M.det = (-1 : R) ^ (l * (l - 1) / 2) * mainSkewDiagEntry M ^ l := by
  let P : Matrix (Fin l) (Fin l) R := M.submatrix id Fin.revPerm
  have hlow : P.IsLowerTriangular := fun i j hij ↦ by
    simp only [P, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply]
    exact hM.eq_zero_of_lt (by rw [Fin.val_rev]; have := j.isLt; have : i.1 < j.1 := hij; omega)
  have hdiag : ∀ i : Fin l, P i i = mainSkewDiagEntry M := fun i ↦ by
    simp only [P, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply]
    exact isHankelMatrix_apply_eq_mainSkewDiagEntry hM.isHankel
      (by rw [Fin.val_rev]; have := i.isLt; omega)
  have hP_det : P.det = mainSkewDiagEntry M ^ l := by
    rw [Matrix.det_of_isLowerTriangular P hlow]; simp [hdiag]
  have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin l)) M
  rw [Fin.sign_revPerm, Nat.choose_two_right] at hperm
  have hP_sign : P.det = (-1 : R) ^ (l * (l - 1) / 2) * M.det := by
    simpa [P, Units.val_pow_eq_pow_val] using hperm
  rw [hP_det] at hP_sign
  calc
    M.det = (-1 : R) ^ (l * (l - 1) / 2) * ((-1 : R) ^ (l * (l - 1) / 2) * M.det) := by
      rw [← mul_assoc, ← mul_pow]; simp
    _ = (-1 : R) ^ (l * (l - 1) / 2) * mainSkewDiagEntry M ^ l := by rw [← hP_sign]

theorem IsLowerSkewTriangularHankel.det_ne_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] {l : ℕ} {M : Matrix (Fin l) (Fin l) R}
    (hM : IsLowerSkewTriangularHankel M) : M.det ≠ 0 := by
  rw [hM.det_eq]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ hM.mainSkewDiagEntry_ne_zero)

theorem IsLowerSkewTriangularHankel.isUnit {F : Type*} [Field F] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) F} (hM : IsLowerSkewTriangularHankel M) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr hM.det_ne_zero.isUnit

theorem IsLowerSkewTriangularHankel.rank_eq {F : Type*} [Field F] {l : ℕ}
    {M : Matrix (Fin l) (Fin l) F} (hM : IsLowerSkewTriangularHankel M) : M.rank = l := by
  simpa using Matrix.rank_of_isUnit M hM.isUnit

/-- Every proper leading `k × k` principal minor (`1 ≤ k < l`) of a non-strict lower
skew-triangular Hankel matrix vanishes because row `0` is identically zero. -/
theorem IsLowerSkewTriangularHankel.det_leadingPrincipalSubmatrix_eq_zero {R : Type*} [CommRing R]
    {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k < l) {M : Matrix (Fin l) (Fin l) R}
    (hM : IsLowerSkewTriangularHankel M) :
    (M.leadingPrincipalSubmatrix hkl.le).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk1⟩ fun j ↦ ?_
  simp only [Matrix.leadingPrincipalSubmatrix_apply]
  exact hM.eq_zero_of_lt (by simp; omega)

theorem IsLowerSkewTriangularHankel.not_isUnit_leadingPrincipalSubmatrix {R : Type*} [CommRing R]
    [Nontrivial R] {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k < l) {M : Matrix (Fin l) (Fin l) R}
    (hM : IsLowerSkewTriangularHankel M) :
    ¬ IsUnit (M.leadingPrincipalSubmatrix hkl.le) := by
  rw [Matrix.isUnit_iff_isUnit_det, hM.det_leadingPrincipalSubmatrix_eq_zero hk1 hkl]
  exact not_isUnit_zero

/-- Reconstruct an `l × l` non-strict lower skew-triangular Hankel matrix from its main
skew-diagonal unit and `(l - 1)` sub-skew-diagonal entries. -/
def lowerSkewHankelOfTuple {F : Type*} [Field F] {l : ℕ}
    (p : Fˣ × (Fin (l - 1) → F)) : Matrix (Fin l) (Fin l) F :=
  Matrix.hankelOfSeq l l fun k ↦
    if k < l - 1 then 0
    else if k = l - 1 then (p.1 : F)
    else if hk : k - l < l - 1 then p.2 ⟨k - l, hk⟩
    else 0

theorem isLowerSkewTriangularHankel_lowerSkewHankelOfTuple {F : Type*} [Field F] {l : ℕ}
    (hl : 0 < l) (p : Fˣ × (Fin (l - 1) → F)) :
    IsLowerSkewTriangularHankel (lowerSkewHankelOfTuple p) := by
  rw [lowerSkewHankelOfTuple, isLowerSkewTriangularHankel_hankel_iff hl]
  exact ⟨fun k hk ↦ by simp [hk], by simp [Units.ne_zero]⟩

/-- Explicit equivalence between `l × l` non-strict lower skew-triangular Hankel matrices over a
field `F` (`0 < l`) and `Fˣ × (Fin (l - 1) → F)`. -/
def lowerSkewTriangularHankelEquiv {F : Type*} [Field F] {l : ℕ} (hl : 0 < l) :
    {M : Matrix (Fin l) (Fin l) F // IsLowerSkewTriangularHankel M} ≃
      Fˣ × (Fin (l - 1) → F) where
  toFun M :=
    (Units.mk0 (mainSkewDiagEntry M.1) M.2.mainSkewDiagEntry_ne_zero,
      fun r ↦ M.1 ⟨r.1 + 1, by omega⟩ ⟨l - 1, by omega⟩)
  invFun p := ⟨lowerSkewHankelOfTuple p, isLowerSkewTriangularHankel_lowerSkewHankelOfTuple hl p⟩
  left_inv M := by
    ext i j
    simp only [lowerSkewHankelOfTuple, Matrix.hankelOfSeq_apply]
    rcases lt_trichotomy (i.1 + j.1) (l - 1) with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]; exact (M.2.eq_zero_of_lt hlt).symm
    · simp only [heq, lt_irrefl, ↓reduceIte, Units.val_mk0]
      exact (isHankelMatrix_apply_eq_mainSkewDiagEntry M.2.isHankel heq).symm
    · have hnl : ¬ i.1 + j.1 < l - 1 := by omega
      have hne : i.1 + j.1 ≠ l - 1 := by omega
      have hlt2 : i.1 + j.1 - l < l - 1 := by omega
      simp only [hnl, hne, hlt2, ↓reduceIte, ↓reduceDIte]
      exact (M.2.isHankel i ⟨i.1 + j.1 - l + 1, by omega⟩ j
        ⟨l - 1, by omega⟩ (by simp; omega)).symm
  right_inv p := by
    rcases p with ⟨u, tail⟩
    refine Prod.ext ?_ ?_
    · ext; simp [lowerSkewHankelOfTuple, hl]
    · funext r
      have h1 : ¬ (r.1 + 1) + (l - 1) < l - 1 := by omega
      have h2 : (r.1 + 1) + (l - 1) ≠ l - 1 := by omega
      have h3 : ((r.1 + 1) + (l - 1)) - l < l - 1 := by omega
      simp only [lowerSkewHankelOfTuple, Matrix.hankelOfSeq_apply, h1, h2, h3,
        ↓reduceIte, ↓reduceDIte]
      congr 1; apply Fin.ext; simp; omega

/-- Exact count of `l × l` non-strict lower skew-triangular Hankel matrices over a finite field `F`
(`0 < l`): `(q - 1) * q ^ (l - 1)` where `q = Fintype.card F`. -/
theorem card_filter_isLowerSkewTriangularHankel {F : Type*} [Field F] [Fintype F] {l : ℕ}
    [DecidablePred (@IsLowerSkewTriangularHankel F _ l)] (hl : 0 < l) :
    (Finset.univ.filter (fun M : Matrix (Fin l) (Fin l) F ↦
      IsLowerSkewTriangularHankel M)).card =
      (Fintype.card F - 1) * Fintype.card F ^ (l - 1) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (lowerSkewTriangularHankelEquiv hl),
    Fintype.card_prod, Fintype.card_units, Fintype.card_fun, Fintype.card_fin]

end LowerSkewTriangular

/-! ### 5. Strict `(ρ, π)`-characteristic and `ρ_s = 0` classification -/

section StrictRhoPi

variable {F : Type*} [Field F]

/-- The strict `ρ`-characteristic `ρ_s(H)` of a square matrix `H : Matrix (Fin n) (Fin n) F`:
the largest `k ∈ {1, …, n - 1}` for which `H.leadingPrincipalSubmatrix hk` is invertible, or `0`
if no such integer exists. -/
noncomputable def strictHankelRho {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : ℕ :=
  let _ := Classical.decEq F
  ((Finset.Ico 1 n).attach.filter fun k ↦
    (H.leadingPrincipalSubmatrix (Finset.mem_Ico.mp k.2).2.le).det ≠ 0).sup Subtype.val

/-- The strict `π`-characteristic `π_s(H) := H.rank - strictHankelRho H`. -/
noncomputable def strictHankelPi {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : ℕ :=
  H.rank - strictHankelRho H

theorem strictHankelPi_def {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelPi H = H.rank - strictHankelRho H := rfl

@[simp]
theorem strictHankelRho_of_le_one {n : ℕ} (hn : n ≤ 1) (H : Matrix (Fin n) (Fin n) F) :
    strictHankelRho H = 0 := by
  have hIco : Finset.Ico 1 n = ∅ := Finset.Ico_eq_empty (by omega)
  simp [strictHankelRho, hIco]

/-- When `0 < n`, `strictHankelRho H < n`. -/
theorem strictHankelRho_lt {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) F) :
    strictHankelRho H < n := by
  let _ := Classical.decEq F
  rw [strictHankelRho, Finset.sup_lt_iff hn]
  exact fun k _ ↦ (Finset.mem_Ico.mp k.2).2

theorem strictHankelRho_le {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelRho H ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (strictHankelRho_lt hn H).le

theorem strictHankelRho_lt_of_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hpos : 0 < strictHankelRho H) : strictHankelRho H < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hpos
  · exact strictHankelRho_lt hn H

theorem le_strictHankelRho_of_isUnit {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {H : Matrix (Fin n) (Fin n) F} (hu : IsUnit (H.leadingPrincipalSubmatrix hkn.le)) :
    k ≤ strictHankelRho H := by
  let _ := Classical.decEq F
  have hdet : (H.leadingPrincipalSubmatrix hkn.le).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [strictHankelRho]
  let ksub : {x // x ∈ Finset.Ico 1 n} := ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkn⟩⟩
  have hmem : ksub ∈ (Finset.Ico 1 n).attach.filter (fun x ↦
      (H.leadingPrincipalSubmatrix (Finset.mem_Ico.mp x.2).2.le).det ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hdet⟩
  exact Finset.le_sup (f := Subtype.val) hmem

private theorem det_leadingPrincipalSubmatrix_ne_zero_of_eq {n k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (heq : k₁ = k₂) {H : Matrix (Fin n) (Fin n) F}
    (hdet : (H.leadingPrincipalSubmatrix hk₁).det ≠ 0) :
    (H.leadingPrincipalSubmatrix hk₂).det ≠ 0 := by
  subst heq; exact hdet

/-- When `0 < strictHankelRho H`, the leading principal submatrix of order `strictHankelRho H`
is invertible. -/
theorem isUnit_leadingPrincipalSubmatrix_strictHankelRho {n : ℕ} {H : Matrix (Fin n) (Fin n) F}
    (hpos : 0 < strictHankelRho H) :
    IsUnit (H.leadingPrincipalSubmatrix (strictHankelRho_le H)) := by
  let _ := Classical.decEq F
  let s := (Finset.Ico 1 n).attach.filter fun k ↦
    (H.leadingPrincipalSubmatrix (Finset.mem_Ico.mp k.2).2.le).det ≠ 0
  have hs_eq : strictHankelRho H = s.sup Subtype.val := rfl
  have hs : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with hempty | hne
    · exfalso
      have hzero : strictHankelRho H = 0 := by rw [hs_eq, hempty]; rfl
      exact hpos.ne' hzero
    · exact hne
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup s hs Subtype.val
  have hdet := det_leadingPrincipalSubmatrix_ne_zero_of_eq (Finset.mem_Ico.mp k.2).2.le
    (strictHankelRho_le H) (hs_eq.trans hk_eq).symm (Finset.mem_filter.mp hk_mem).2
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit

/-- Maximality of `strictHankelRho`: every strictly larger proper leading principal submatrix is
singular. -/
theorem not_isUnit_leadingPrincipalSubmatrix_of_strictHankelRho_lt {n k : ℕ}
    {H : Matrix (Fin n) (Fin n) F} (hgt : strictHankelRho H < k) (hkn : k < n) :
    ¬ IsUnit (H.leadingPrincipalSubmatrix hkn.le) :=
  fun hu ↦ by have := le_strictHankelRho_of_isUnit (by omega) hkn hu; omega

theorem strictHankelRho_eq_zero_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) F} :
    strictHankelRho H = 0 ↔
      ∀ (k : ℕ) (hkn : k < n), 1 ≤ k → ¬ IsUnit (H.leadingPrincipalSubmatrix hkn.le) := by
  refine ⟨fun hzero k hkn _ ↦
      not_isUnit_leadingPrincipalSubmatrix_of_strictHankelRho_lt (by omega) hkn,
    fun hall ↦ ?_⟩
  by_contra hne
  have hpos : 0 < strictHankelRho H := Nat.pos_of_ne_zero hne
  exact hall (strictHankelRho H) (strictHankelRho_lt_of_pos hpos) hpos
    (isUnit_leadingPrincipalSubmatrix_strictHankelRho hpos)

theorem strictHankelRho_eq_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    {H : Matrix (Fin n) (Fin n) F} :
    strictHankelRho H = r ↔
      IsUnit (H.leadingPrincipalSubmatrix hrn.le) ∧
        ∀ (k : ℕ) (hkn : k < n), r < k → ¬ IsUnit (H.leadingPrincipalSubmatrix hkn.le) := by
  constructor
  · rintro rfl
    exact ⟨isUnit_leadingPrincipalSubmatrix_strictHankelRho hr1,
      fun k hkn hrk ↦ not_isUnit_leadingPrincipalSubmatrix_of_strictHankelRho_lt hrk hkn⟩
  · rintro ⟨hu, hmax⟩
    have hle : r ≤ strictHankelRho H := le_strictHankelRho_of_isUnit hr1 hrn hu
    by_contra hne
    have hlt : r < strictHankelRho H := lt_of_le_of_ne hle (Ne.symm hne)
    have hpos : 0 < strictHankelRho H := lt_of_lt_of_le hr1 hle
    exact hmax (strictHankelRho H) (strictHankelRho_lt_of_pos hpos) hlt
      (isUnit_leadingPrincipalSubmatrix_strictHankelRho hpos)

/-- If two matrices have unit-equivalent proper leading principal submatrices, their
`strictHankelRho` invariants coincide. -/
theorem strictHankelRho_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (h : ∀ (k : ℕ) (hkn : k < n), 1 ≤ k →
      (IsUnit (A.leadingPrincipalSubmatrix hkn.le) ↔ IsUnit (B.leadingPrincipalSubmatrix hkn.le))) :
    strictHankelRho A = strictHankelRho B := by
  rcases Nat.eq_zero_or_pos (strictHankelRho A) with hA0 | hApos
  · rw [hA0, eq_comm, strictHankelRho_eq_zero_iff]
    exact fun k hkn hk1 ↦ (h k hkn hk1).not.mp (strictHankelRho_eq_zero_iff.mp hA0 k hkn hk1)
  · have hlt : strictHankelRho A < n := strictHankelRho_lt_of_pos hApos
    symm; rw [strictHankelRho_eq_iff hApos hlt]
    exact ⟨(h _ hlt hApos).mp (isUnit_leadingPrincipalSubmatrix_strictHankelRho hApos),
      fun k hkn hgt ↦ (h k hkn (by omega)).not.mp
        (not_isUnit_leadingPrincipalSubmatrix_of_strictHankelRho_lt hgt hkn)⟩

@[simp]
theorem strictHankelRho_zero {n : ℕ} : strictHankelRho (0 : Matrix (Fin n) (Fin n) F) = 0 := by
  rw [strictHankelRho_eq_zero_iff]
  intro k hkn hk1
  let _ : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  rw [leadingPrincipalSubmatrix_zero, Matrix.isUnit_iff_isUnit_det, Matrix.det_zero]
  exact not_isUnit_zero

/-- `strictHankelRho H` never exceeds `H.rank`. -/
theorem strictHankelRho_le_rank {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelRho H ≤ H.rank := by
  rcases Nat.eq_zero_or_pos (strictHankelRho H) with h0 | hpos
  · omega
  · have hu := isUnit_leadingPrincipalSubmatrix_strictHankelRho hpos
    have hrank : (H.leadingPrincipalSubmatrix (strictHankelRho_le H)).rank =
        strictHankelRho H := by simpa using Matrix.rank_of_isUnit _ hu
    rw [← hrank, Matrix.leadingPrincipalSubmatrix_def]
    exact Matrix.rank_submatrix_le H _ _

/-- Exact decomposition `strictHankelRho H + strictHankelPi H = H.rank`. -/
@[simp]
theorem strictHankelRho_add_strictHankelPi {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelRho H + strictHankelPi H = H.rank :=
  Nat.add_sub_of_le (strictHankelRho_le_rank H)

theorem strictHankelPi_le_rank {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelPi H ≤ H.rank := Nat.sub_le _ _

theorem strictHankelPi_le_sub {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelPi H ≤ n - strictHankelRho H := by
  have hrank : H.rank ≤ n := by simpa using H.rank_le_card_width
  rw [strictHankelPi_def]; omega

theorem strictHankelPi_le {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : strictHankelPi H ≤ n :=
  (strictHankelPi_le_sub H).trans (Nat.sub_le _ _)

@[simp]
theorem strictHankelPi_zero {n : ℕ} : strictHankelPi (0 : Matrix (Fin n) (Fin n) F) = 0 := by
  simp [strictHankelPi]

/-- Nonzero scalar invariance of `strictHankelRho`. -/
theorem strictHankelRho_smul_of_ne_zero {n : ℕ} {c : F} (hc : c ≠ 0)
    (H : Matrix (Fin n) (Fin n) F) : strictHankelRho (c • H) = strictHankelRho H := by
  refine strictHankelRho_congr fun k hkn _ ↦ ?_
  rw [Matrix.leadingPrincipalSubmatrix_smul, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det,
    Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    mul_ne_zero_iff, and_iff_right (pow_ne_zero k hc)]

/-- Nonzero scalar invariance of `strictHankelPi`. -/
theorem strictHankelPi_smul_of_ne_zero {n : ℕ} {c : F} (hc : c ≠ 0)
    (H : Matrix (Fin n) (Fin n) F) : strictHankelPi (c • H) = strictHankelPi H := by
  have hsmul : c • H = (c • (1 : Matrix (Fin n) (Fin n) F)) * H := by simp
  have hdet : IsUnit (c • (1 : Matrix (Fin n) (Fin n) F)).det := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero n hc
  have hrank : (c • H).rank = H.rank := by
    rw [hsmul, Matrix.rank_mul_eq_right_of_isUnit_det _ H hdet]
  simp [strictHankelPi, hrank, strictHankelRho_smul_of_ne_zero hc]

@[simp]
theorem strictHankelRho_neg {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelRho (-H) = strictHankelRho H := by
  rw [← neg_one_smul F H]
  exact strictHankelRho_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero) H

@[simp]
theorem strictHankelPi_neg {n : ℕ} (H : Matrix (Fin n) (Fin n) F) :
    strictHankelPi (-H) = strictHankelPi H := by
  rw [← neg_one_smul F H]
  exact strictHankelPi_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero) H

private theorem rank_eq_zero_iff_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) F} :
    A.rank = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Matrix.rank_zero⟩
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearMap.ext_iff] at h
  ext i j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i

/-- When `strictHankelRho H = 0`, `strictHankelPi H = 0 ↔ H = 0`. -/
theorem strictHankelPi_eq_zero_iff_of_strictHankelRho_eq_zero {n : ℕ}
    {H : Matrix (Fin n) (Fin n) F} (hrho : strictHankelRho H = 0) :
    strictHankelPi H = 0 ↔ H = 0 := by
  rw [strictHankelPi_def, hrho, Nat.sub_zero, rank_eq_zero_iff_eq_zero]

private theorem bottomRightBlock_congr {n r₁ r₂ : ℕ} (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    (heq : r₁ = r₂) {H : Matrix (Fin n) (Fin n) F}
    (hblock : H = finBlockDiag2 (Nat.sub_add_cancel hr₁) 0 (bottomRightSubmatrix r₁ hr₁ H))
    (hskew : IsLowerSkewTriangularHankel (bottomRightSubmatrix r₁ hr₁ H)) :
    H = finBlockDiag2 (Nat.sub_add_cancel hr₂) 0 (bottomRightSubmatrix r₂ hr₂ H) ∧
      IsLowerSkewTriangularHankel (bottomRightSubmatrix r₂ hr₂ H) := by
  subst heq; exact ⟨hblock, hskew⟩

/-- **Structure of nonzero Hankel matrices with `strictHankelRho H = 0`**: when
`1 ≤ strictHankelPi H` (let `π₁ := strictHankelPi H`), the first `2 * n - 1 - π₁` skew-diagonals
vanish, skew-diagonal `2 * n - 1 - π₁` is nonzero, `H` vanishes outside its bottom-right
`π₁ × π₁` block, and that bottom-right block is a non-strict lower skew-triangular Hankel matrix. -/
theorem structure_of_strictHankelRho_eq_zero {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) F} (hH : H.IsHankelMatrix) (hrho : strictHankelRho H = 0)
    (hpi : 1 ≤ strictHankelPi H) :
    HasZeroSkewDiags (2 * n - 1 - strictHankelPi H) H ∧
      hankelSeq H (2 * n - 1 - strictHankelPi H) ≠ 0 ∧
      (∀ i j : Fin n, i.1 < n - strictHankelPi H ∨ j.1 < n - strictHankelPi H →
        H i j = 0) ∧
      H = finBlockDiag2 (Nat.sub_add_cancel (strictHankelPi_le H))
        0 (bottomRightSubmatrix (strictHankelPi H) (strictHankelPi_le H) H) ∧
      IsLowerSkewTriangularHankel (bottomRightSubmatrix (strictHankelPi H)
        (strictHankelPi_le H) H) := by
  classical
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    rw [(strictHankelPi_eq_zero_iff_of_strictHankelRho_eq_zero hrho).mpr h0] at hpi; omega
  let α := hankelSeq H
  have hH_eq : H = Matrix.hankelOfSeq n n α := isHankelMatrix_eq_hankelOfSeq_hankelSeq hH
  have hex : ∃ k, k < 2 * n - 1 ∧ α k ≠ 0 := by
    by_contra hno; push Not at hno; apply hH_ne; rw [hH_eq]
    ext i j; exact hno (i.1 + j.1) (by omega)
  let m₀ := Nat.find hex
  have hm₀_spec : m₀ < 2 * n - 1 ∧ α m₀ ≠ 0 := Nat.find_spec hex
  have hm₀_min : ∀ k < m₀, α k = 0 := fun k hk ↦ by
    have hnot := Nat.find_min hex hk
    have : k < 2 * n - 1 := lt_trans hk hm₀_spec.1
    tauto
  have hm₀_ge : n - 1 ≤ m₀ := by
    by_contra hlt
    let k := m₀ + 1
    have hk1 : 1 ≤ k := by omega
    have hkn : k < n := by omega
    have hskew : IsLowerSkewTriangularHankel (H.leadingPrincipalSubmatrix hkn.le) := by
      rw [hH_eq, hankelOfSeq_leadingPrincipalSubmatrix, isLowerSkewTriangularHankel_hankel_iff hk1]
      exact ⟨fun t ht ↦ hm₀_min t (by omega), hm₀_spec.2⟩
    exact strictHankelRho_eq_zero_iff.mp hrho k hkn hk1 hskew.isUnit
  let r := 2 * n - 1 - m₀
  have hr1 : 1 ≤ r := by omega
  have hrn : r ≤ n := by omega
  have hm₀_eq : m₀ = 2 * n - 1 - r := by omega
  have hout : ∀ i j : Fin n, i.1 < n - r ∨ j.1 < n - r → H i j = 0 := fun i j _ ↦ by
    rw [hH_eq, Matrix.hankelOfSeq_apply]; exact hm₀_min (i.1 + j.1) (by omega)
  have hB_skew : IsLowerSkewTriangularHankel (bottomRightSubmatrix r hrn H) := by
    rw [isLowerSkewTriangularHankel_iff_mainSkewDiagEntry]
    refine ⟨hr1, isHankelMatrix_bottomRightSubmatrix hrn hH, fun u v _ ↦ ?_, ?_⟩
    · rw [bottomRightSubmatrix_apply, hH_eq, Matrix.hankelOfSeq_apply]
      exact hm₀_min _ (by simp; omega)
    · rw [mainSkewDiagEntry_of_pos hr1, bottomRightSubmatrix_apply, hH_eq, Matrix.hankelOfSeq_apply]
      have hidx : (n - r + 0) + (n - r + (r - 1)) = m₀ := by omega
      change α ((n - r + 0) + (n - r + (r - 1))) ≠ 0
      rw [hidx]; exact hm₀_spec.2
  have hblock : H = finBlockDiag2 (Nat.sub_add_cancel hrn) 0 (bottomRightSubmatrix r hrn H) := by
    ext i j; rw [finBlockDiag2_apply]
    split_ifs with hi hj hj
    · exact hout i j (Or.inl hi)
    · exact hout i j (Or.inl hi)
    · exact hout i j (Or.inr hj)
    · simp only [bottomRightSubmatrix_apply]; congr 1 <;> apply Fin.ext <;> simp <;> omega
  have hrank : H.rank = r := by
    have h := congrArg Matrix.rank hblock
    rwa [rank_finBlockDiag2, Matrix.rank_zero, zero_add, hB_skew.rank_eq] at h
  have hpi_eq : strictHankelPi H = r := by rw [strictHankelPi_def, hrho, Nat.sub_zero, hrank]
  have hzero_diags : HasZeroSkewDiags (2 * n - 1 - strictHankelPi H) H := by
    rw [hpi_eq]; intro i j _; rw [hH_eq, Matrix.hankelOfSeq_apply]; exact hm₀_min _ (by omega)
  have hseq_ne : hankelSeq H (2 * n - 1 - strictHankelPi H) ≠ 0 := by
    rw [hpi_eq, ← hm₀_eq]; exact hm₀_spec.2
  exact ⟨hzero_diags, hseq_ne, by simpa only [hpi_eq] using hout,
    bottomRightBlock_congr hrn (strictHankelPi_le H) hpi_eq.symm hblock hB_skew⟩

theorem eq_finBlockDiag2_of_strictHankelRho_eq_zero {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) F} (hH : H.IsHankelMatrix) (hrho : strictHankelRho H = 0)
    (hpi : 1 ≤ strictHankelPi H) :
    H = finBlockDiag2 (Nat.sub_add_cancel (strictHankelPi_le H))
      0 (bottomRightSubmatrix (strictHankelPi H) (strictHankelPi_le H) H) :=
  (structure_of_strictHankelRho_eq_zero hn hH hrho hpi).2.2.2.1

theorem isLowerSkewTriangularHankel_bottomRight_of_strictHankelRho_eq_zero {n : ℕ}
    (hn : 0 < n) {H : Matrix (Fin n) (Fin n) F} (hH : H.IsHankelMatrix)
    (hrho : strictHankelRho H = 0)
    (hpi : 1 ≤ strictHankelPi H) :
    IsLowerSkewTriangularHankel (bottomRightSubmatrix (strictHankelPi H) (strictHankelPi_le H) H) :=
  (structure_of_strictHankelRho_eq_zero hn hH hrho hpi).2.2.2.2

/-- **Converse of the `strictHankelRho = 0` classification**: padding any `r × r` non-strict lower
skew-triangular Hankel matrix `B` (`r ≤ n`) on the top-left by `0_{n - r}` yields an `n × n`
Hankel matrix. -/
theorem isHankelMatrix_finBlockDiag2_zero_of_isLowerSkewTriangularHankel {R : Type*} [Zero R]
    {m r n : ℕ} (hmr : m + r = n) {B : Matrix (Fin r) (Fin r) R}
    (hB : IsLowerSkewTriangularHankel B) :
    (finBlockDiag2 hmr (0 : Matrix (Fin m) (Fin m) R) B).IsHankelMatrix := by
  have hr : 0 < r := hB.pos
  intro i i' j j' hsum
  have hentry : ∀ (a b : Fin n),
      finBlockDiag2 hmr (0 : Matrix (Fin m) (Fin m) R) B a b =
        if ha : a.1 < m then 0
        else if hb : b.1 < m then 0
        else B ⟨a.1 - m, by omega⟩ ⟨b.1 - m, by omega⟩ := by
    intro a b; rw [finBlockDiag2_apply]; split_ifs <;> rfl
  rw [hentry i j, hentry i' j']
  split_ifs with hi hj hi' hj' hj' hi' hj'
  · rfl
  · rfl
  · exact (hB.eq_zero_of_lt (by dsimp; omega)).symm
  · rfl
  · rfl
  · exact (hB.eq_zero_of_lt (by dsimp; omega)).symm
  · exact hB.eq_zero_of_lt (by dsimp; omega)
  · exact hB.eq_zero_of_lt (by dsimp; omega)
  · exact hB.isHankel _ _ _ _ (by dsimp; omega)

/-- Any `n × n` matrix of the form `finBlockDiag2 hmr 0 B` with `IsLowerSkewTriangularHankel B`
satisfies `strictHankelRho = 0`. -/
theorem strictHankelRho_finBlockDiag2_zero_of_isLowerSkewTriangularHankel
    {m r n : ℕ} (hmr : m + r = n) {B : Matrix (Fin r) (Fin r) F}
    (hB : IsLowerSkewTriangularHankel B) :
    strictHankelRho (finBlockDiag2 hmr (0 : Matrix (Fin m) (Fin m) F) B) = 0 := by
  rw [strictHankelRho_eq_zero_iff]
  intro k hkn hk1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hk_r : k < r := by omega
    have hlead : (finBlockDiag2 hmr (0 : Matrix (Fin 0) (Fin 0) F)
        B).leadingPrincipalSubmatrix hkn.le =
        B.leadingPrincipalSubmatrix hk_r.le := by
      ext i j; simp only [Matrix.leadingPrincipalSubmatrix_apply, finBlockDiag2_apply]
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · rfl
    rw [hlead]; exact hB.not_isUnit_leadingPrincipalSubmatrix hk1 hk_r
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet :
        ((finBlockDiag2 hmr (0 : Matrix (Fin m) (Fin m) F)
          B).leadingPrincipalSubmatrix hkn.le).det =
          0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk1⟩ fun j ↦ ?_
      simp only [Matrix.leadingPrincipalSubmatrix_apply, finBlockDiag2_apply, Fin.val_castLE]
      split_ifs <;> rfl
    rw [hdet]; exact not_isUnit_zero

/-- Any `n × n` matrix of the form `finBlockDiag2 hmr 0 B` with `IsLowerSkewTriangularHankel B`
satisfies `strictHankelPi = r`. -/
theorem strictHankelPi_finBlockDiag2_zero_of_isLowerSkewTriangularHankel
    {m r n : ℕ} (hmr : m + r = n) {B : Matrix (Fin r) (Fin r) F}
    (hB : IsLowerSkewTriangularHankel B) :
    strictHankelPi (finBlockDiag2 hmr (0 : Matrix (Fin m) (Fin m) F) B) = r := by
  rw [strictHankelPi_def, strictHankelRho_finBlockDiag2_zero_of_isLowerSkewTriangularHankel hmr hB,
    Nat.sub_zero, rank_finBlockDiag2, Matrix.rank_zero, zero_add, hB.rank_eq]

/-- Concrete finite-field benchmark over `ZMod 3`: there are `2 * 3 = 6` non-strict lower
skew-triangular `2 × 2` Hankel matrices over `𝔽₃`. -/
theorem card_isLowerSkewTriangularHankel_fin_two_zmod_three :
    (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦
      IsLowerSkewTriangularHankel M)).card = 6 := by
  rw [card_filter_isLowerSkewTriangularHankel (by decide)]
  simp [ZMod.card]

end StrictRhoPi

end Papers.arxiv_2204_04459
