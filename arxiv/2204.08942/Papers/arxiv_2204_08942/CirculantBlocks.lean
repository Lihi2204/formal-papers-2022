/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BinaryRank
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.RingTheory.AdjoinRoot

/-!
# Circulant Zero-One Matrices and Circulant Block Diagonal Preliminaries

This module formalizes the circulant `{0, 1}`-matrices `D_{n, k}`
(`Papers.arxiv_2204_08942.circulantZeros`), `(k₁, ..., kₘ ; n₁, ..., nₘ)` circulant block
diagonal matrices (`Papers.arxiv_2204_08942.circulantBlockDiag`), and their structural,
combinatorial, and linear-algebraic preliminary properties: regularity, column-shift
complementation, negation-transpose symmetry, row and column injectivity, linear rank via
Ingleton's polynomial gcd formula, full binary rank via diagonal isolation sets, block-diagonal
rank additivity, complement rank invariance for regular block-diagonal matrices, and specialization
to `2`-regular circulant block diagonal matrices.

## Main declarations

- `Papers.arxiv_2204_08942.circulantZeros`: the `n × n` row-circulant `{0, 1}`-matrix `D_{n, k}`
  whose first row has `n - k` ones followed by `k` zeros, with `isZeroOne_circulantZeros`,
  `isZeroOneRegular_circulantZeros`, `isZeroOneRegular_circulantZeros_sub`,
  `zoComplement_circulantZeros_sub_submatrix`, `transpose_circulantZeros_submatrix_neg`, and
  row/column injectivity (`row_circulantZeros_sub_injective`,
  `row_zoComplement_circulantZeros_sub_injective`).
- `Papers.arxiv_2204_08942.circulantBlockDiag`: the `(k₁, ..., kₘ ; n₁, ..., nₘ)` circulant block
  diagonal matrix, with `isZeroOne_circulantBlockDiag`, `isZeroOneRegular_circulantBlockDiag_const`,
  and complement row/column injectivity (`row_zoComplement_circulantBlockDiag_const_injective`,
  `row_transpose_zoComplement_circulantBlockDiag_const_injective`).
- `Papers.arxiv_2204_08942.rank_circulantZeros_sub`,
  `Papers.arxiv_2204_08942.rank_circulantZeros`: linear rank `n - gcd(n, k) + 1` over any field
  of characteristic zero.
- `Papers.arxiv_2204_08942.binaryRank_circulantZeros_sub`: full binary rank `n` when
  `0 < k ≤ ⌈(n : ℝ) / 2⌉₊`.
- `Papers.arxiv_2204_08942.rank_blockDiagonal'`,
  `Papers.arxiv_2204_08942.rank_eq_rank_zoComplement_iff`,
  `Papers.arxiv_2204_08942.rank_eq_rank_zoComplement_blockDiagonal'`,
  `Papers.arxiv_2204_08942.rank_circulantBlockDiag`,
  `Papers.arxiv_2204_08942.rank_zoComplement_circulantBlockDiag`,
  `Papers.arxiv_2204_08942.rank_circulantBlockDiag_and_zoComplement`,
  `Papers.arxiv_2204_08942.rank_circulantBlockDiag_two`,
  `Papers.arxiv_2204_08942.circulantBlockDiag_fin2_rat_witness`.

## Source correspondence

- `circulant_block.tex` (`arXiv:2204.08942v2`):
  - Section 1, `D_{n, k}` rank equation (`circulant_block.tex:208-213`):
    `Papers.arxiv_2204_08942.circulantZeros`, `Papers.arxiv_2204_08942.rank_circulantZeros`.
  - Definition 1.1 (`circulant_block.tex:224-228`):
    `Papers.arxiv_2204_08942.circulantBlockDiag`,
    `Papers.arxiv_2204_08942.isZeroOneRegular_circulantBlockDiag_const`.
  - Lemma 2.1 (`circulant_block.tex:311-313`):
    `Papers.arxiv_2204_08942.rank_circulantZeros_sub`.
  - Lemma 2.2 (`circulant_block.tex:316-325`):
    `Papers.arxiv_2204_08942.binaryRank_circulantZeros_sub`.
  - Lemma 2.3 (`circulant_block.tex:339-360`):
    `Papers.arxiv_2204_08942.rank_eq_rank_zoComplement_blockDiagonal'`.
  - Lemma 2.4 (`circulant_block.tex:344-350`):
    `Papers.arxiv_2204_08942.rank_eq_rank_zoComplement_iff`
    (recalling `Matrix.rank_eq_rank_zoComplement_iff` in
    `PaperLib.LinearAlgebra.Matrix.BinaryRank`).
  - Lemma 2.5 (`circulant_block.tex:367-383`):
    `Papers.arxiv_2204_08942.rank_circulantBlockDiag`,
    `Papers.arxiv_2204_08942.rank_zoComplement_circulantBlockDiag`,
    `Papers.arxiv_2204_08942.rank_circulantBlockDiag_and_zoComplement`.
  - Lemma 2.6 (`circulant_block.tex:386-397`):
    `Papers.arxiv_2204_08942.rank_circulantBlockDiag_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators Polynomial

/-! ### Circulant `{0, 1}`-matrices `D_{n, k}` -/

section CirculantZeros

/-- The `n × n` row-circulant `{0, 1}`-matrix whose first row starts with `n - k` ones followed by
`k` zeros. -/
@[nolint defsWithUnderscore]
def circulantZeros (R : Type*) [Zero R] [One R] (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  (Matrix.circulant fun j : Fin n ↦ if (j : ℕ) < n - k then 1 else 0)ᵀ

theorem circulantZeros_def (R : Type*) [Zero R] [One R] (n k : ℕ) :
    circulantZeros R n k =
      (Matrix.circulant fun j : Fin n ↦ if (j : ℕ) < n - k then 1 else 0)ᵀ := by rfl

@[simp, grind =]
theorem circulantZeros_apply (R : Type*) [Zero R] [One R] (n k : ℕ) (i j : Fin n) :
    circulantZeros R n k i j = if ((j - i : Fin n) : ℕ) < n - k then 1 else 0 := by rfl

/-- Entry formula for the `k`-regular circulant `{0, 1}`-matrix `circulantZeros R n (n - k)` when
`k ≤ n`. -/
theorem circulantZeros_sub_apply (R : Type*) [Zero R] [One R] {n k : ℕ} (hk : k ≤ n)
    (i j : Fin n) :
    circulantZeros R n (n - k) i j = if ((j - i : Fin n) : ℕ) < k then 1 else 0 := by
  rw [circulantZeros_apply, Nat.sub_sub_self hk]

/-- Entry formula for the all-ones complement of `circulantZeros R n (n - k)` when `k ≤ n`. -/
theorem zoComplement_circulantZeros_sub_apply (R : Type*) [AddCommGroupWithOne R] {n k : ℕ}
    (hk : k ≤ n) (i j : Fin n) :
    (circulantZeros R n (n - k)).zoComplement i j =
      if ((j - i : Fin n) : ℕ) < k then 0 else 1 := by
  rw [zoComplement_apply, circulantZeros_sub_apply R hk i j]
  split_ifs <;> simp

/-- Every circulant matrix `circulantZeros R n k` is a `{0, 1}`-matrix. -/
theorem isZeroOne_circulantZeros (R : Type*) [Zero R] [One R] (n k : ℕ) :
    (circulantZeros R n k).IsZeroOne := fun i j ↦ by
  rw [circulantZeros_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

@[simp]
theorem circulantZeros_zero (R : Type*) [Zero R] [One R] (n : ℕ) :
    circulantZeros R n 0 = Matrix.of fun _ _ ↦ 1 := by
  ext i j; simp [(j - i).isLt]

@[simp]
theorem circulantZeros_self (R : Type*) [Zero R] [One R] (n : ℕ) :
    circulantZeros R n n = 0 := by
  ext i j; simp

private lemma ncard_lt_fin {n k : ℕ} (hk : k ≤ n) :
    {u : Fin n | (u : ℕ) < k}.ncard = k := by
  have hset : {u : Fin n | (u : ℕ) < k} = Set.range (Fin.castLE hk) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [hset, Set.ncard_range_of_injective (Fin.castLE_injective hk), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- When `1 ≠ 0` in `R` and `k ≤ n`, `circulantZeros R n (n - k)` is a `k`-regular
`{0, 1}`-matrix. -/
theorem isZeroOneRegular_circulantZeros_sub {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n k : ℕ} (hk : k ≤ n) :
    (circulantZeros R n (n - k)).IsZeroOneRegular k := by
  rw [isZeroOneRegular_def]
  refine ⟨isZeroOne_circulantZeros R n (n - k), fun i ↦ ?_, fun j ↦ ?_⟩
  · have : NeZero n := ⟨i.pos.ne'⟩
    have hset : {c : Fin n | circulantZeros R n (n - k) i c = 1} =
        (Equiv.addRight i) '' {u : Fin n | (u : ℕ) < k} := by
      ext c
      simp only [Set.mem_ofPred_eq, circulantZeros_sub_apply R hk, Set.mem_image]
      constructor
      · intro h1
        have hlt : ((c - i : Fin n) : ℕ) < k := by
          by_contra hge; rw [ite_eq_right hge] at h1; exact zero_ne_one h1
        exact ⟨c - i, hlt, by simp⟩
      · rintro ⟨u, hu, rfl⟩
        simp [Equiv.coe_addRight, hu]
    rw [hset, Set.ncard_image_of_injective _ (Equiv.addRight i).injective, ncard_lt_fin hk]
  · have : NeZero n := ⟨j.pos.ne'⟩
    have hset : {r : Fin n | circulantZeros R n (n - k) r j = 1} =
        (Equiv.subLeft j) '' {u : Fin n | (u : ℕ) < k} := by
      ext r
      simp only [Set.mem_ofPred_eq, circulantZeros_sub_apply R hk, Set.mem_image]
      constructor
      · intro h1
        have hlt : ((j - r : Fin n) : ℕ) < k := by
          by_contra hge; rw [ite_eq_right hge] at h1; exact zero_ne_one h1
        exact ⟨j - r, hlt, by simp⟩
      · rintro ⟨u, hu, rfl⟩
        simp [hu]
    rw [hset, Set.ncard_image_of_injective _ (Equiv.subLeft j).injective, ncard_lt_fin hk]

/-- When `1 ≠ 0` in `R` and `k ≤ n`, `circulantZeros R n k` is an `(n - k)`-regular
`{0, 1}`-matrix. -/
theorem isZeroOneRegular_circulantZeros {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n k : ℕ} (hk : k ≤ n) :
    (circulantZeros R n k).IsZeroOneRegular (n - k) := by
  simpa only [Nat.sub_sub_self hk] using
    isZeroOneRegular_circulantZeros_sub (R := R) (Nat.sub_le n k)

/-- Shifting columns cyclically by `k` identifies the all-ones complement of
`circulantZeros R n (n - k)` with `circulantZeros R n k` when `k < n`. -/
theorem zoComplement_circulantZeros_sub_submatrix {R : Type*} [AddCommGroupWithOne R]
    {n k : ℕ} (hk : k < n) :
    (circulantZeros R n (n - k)).zoComplement.submatrix (Equiv.refl (Fin n))
      (have : NeZero n := ⟨((Nat.zero_le k).trans_lt hk).ne'⟩; Equiv.addRight (⟨k, hk⟩ : Fin n)) =
    circulantZeros R n k := by
  have : NeZero n := ⟨((Nat.zero_le k).trans_lt hk).ne'⟩
  ext i j
  simp only [submatrix_apply, Equiv.refl_apply, Equiv.coe_addRight,
    zoComplement_circulantZeros_sub_apply R hk.le, circulantZeros_apply]
  have hshift : j + (⟨k, hk⟩ : Fin n) - i = (j - i) + ⟨k, hk⟩ := by abel
  rw [hshift]
  set u : Fin n := j - i
  by_cases hu : (u : ℕ) < n - k
  · have hadd_lt : (u : ℕ) + k < n := by omega
    have hval : ((u + ⟨k, hk⟩ : Fin n) : ℕ) = (u : ℕ) + k := by
      rw [Fin.val_add, Nat.mod_eq_of_lt hadd_lt]
    rw [ite_eq_left hu, ite_eq_right (by omega)]
  · have hlt2 : (u : ℕ) + k - n < n := by omega
    have hval : ((u + ⟨k, hk⟩ : Fin n) : ℕ) = (u : ℕ) + k - n := by
      conv_lhs =>
        rw [Fin.val_add, show (u : ℕ) + k = ((u : ℕ) + k - n) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [ite_eq_right hu, ite_eq_left (by omega)]

/-- Over an additive commutative group with `1`, when `k < n`, the all-ones complement of
`circulantZeros R n (n - k)` has the same binary rank as `circulantZeros R n k`. -/
theorem binaryRank_zoComplement_circulantZeros_sub {R : Type*} [AddCommGroupWithOne R]
    {n k : ℕ} (hk : k < n) :
    (circulantZeros R n (n - k)).zoComplement.binaryRank = (circulantZeros R n k).binaryRank := by
  rw [← zoComplement_circulantZeros_sub_submatrix (R := R) hk, binaryRank_submatrix_equiv]

/-- Negating both row and column indices transforms the transpose of `circulantZeros R n k` back to
`circulantZeros R n k`. -/
theorem transpose_circulantZeros_submatrix_neg (R : Type*) [Zero R] [One R] (n k : ℕ) :
    (circulantZeros R n k)ᵀ.submatrix (Equiv.neg (Fin n)) (Equiv.neg (Fin n)) =
      circulantZeros R n k := by
  ext i j
  have : NeZero n := ⟨i.pos.ne'⟩
  simp only [submatrix_apply, transpose_apply, Equiv.neg_apply, circulantZeros_apply, neg_sub_neg]

private lemma injective_row_zoComplement_iff {α β R : Type*} [AddCommGroup R] [One R]
    (M : Matrix α β R) :
    Function.Injective M.zoComplement.row ↔ Function.Injective M.row := by
  have hrow : ∀ r₁ r₂ : α, M.zoComplement.row r₁ = M.zoComplement.row r₂ ↔ M.row r₁ = M.row r₂ := by
    intro r₁ r₂
    simp only [funext_iff, row_apply, zoComplement_apply, sub_right_inj]
  exact ⟨fun h r₁ r₂ heq ↦ h ((hrow r₁ r₂).mpr heq), fun h r₁ r₂ heq ↦ h ((hrow r₁ r₂).mp heq)⟩

/-- When `1 ≠ 0` in `R` and `0 < k < n`, the rows of `circulantZeros R n k` are pairwise
distinct. -/
theorem row_circulantZeros_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n k).row := by
  have : NeZero n := ⟨(hk0.trans hkn).ne'⟩
  have hn2 : 2 ≤ n := by omega
  intro r₁ r₂ hrow
  have hmem : ∀ u : Fin n,
      (((u - r₁ : Fin n) : ℕ) < n - k ↔ ((u - r₂ : Fin n) : ℕ) < n - k) := by
    intro u
    have hu := congrFun hrow u
    simp only [row_apply, circulantZeros_apply] at hu
    constructor <;> intro h
    · by_contra h'
      rw [ite_eq_left h, ite_eq_right h'] at hu
      exact one_ne_zero hu
    · by_contra h'
      rw [ite_eq_right h', ite_eq_left h] at hu
      exact zero_ne_one hu
  have hr₁_mem : ((r₁ - r₂ : Fin n) : ℕ) < n - k :=
    (hmem r₁).mp (by simp [Nat.sub_pos_of_lt hkn])
  let o : Fin n := ⟨1, by omega⟩
  have hno_left : ¬ ((((r₁ - o) - r₁ : Fin n) : ℕ) < n - k) := by
    have hsub : (r₁ - o) - r₁ = -o := by abel
    have hneg_val : ((-o : Fin n) : ℕ) = n - 1 := by
      have ho_add : o + ⟨n - 1, by omega⟩ = 0 := by
        ext
        simp only [o, Fin.val_add, Fin.val_zero]
        rw [show 1 + (n - 1) = n by omega, Nat.mod_self]
      have hneg_eq : -o = ⟨n - 1, by omega⟩ := neg_eq_of_add_eq_zero_right ho_add
      rw [hneg_eq]
    rw [hsub, hneg_val]
    omega
  have hno_right : ¬ ((((r₁ - o) - r₂ : Fin n) : ℕ) < n - k) :=
    fun h ↦ hno_left ((hmem (r₁ - o)).mpr h)
  by_contra hne
  set d : Fin n := r₁ - r₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 1 ≤ (d : ℕ) := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hd_ne)
  have hshift : (r₁ - o) - r₂ = d - o := sub_right_comm r₁ o r₂
  have hd_sub_val : ((d - o : Fin n) : ℕ) = (d : ℕ) - 1 := by
    have hadd : (⟨(d : ℕ) - 1, by omega⟩ : Fin n) + o = d := by
      ext
      simp only [o, Fin.val_add]
      rw [show (d : ℕ) - 1 + 1 = (d : ℕ) by omega, Nat.mod_eq_of_lt d.isLt]
    have hsub_eq : d - o = ⟨(d : ℕ) - 1, by omega⟩ := (eq_sub_iff_add_eq.mpr hadd).symm
    rw [hsub_eq]
  exact hno_right (by rw [hshift, hd_sub_val]; omega)

/-- When `1 ≠ 0` in `R` and `0 < k < n`, the columns of `circulantZeros R n k` are pairwise
distinct. -/
theorem col_circulantZeros_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n k).col := by
  intro c₁ c₂ hcol
  have hneg : (circulantZeros R n k).row (-c₁) = (circulantZeros R n k).row (-c₂) := by
    ext j
    rw [← transpose_circulantZeros_submatrix_neg R n k]
    simpa [row_apply, col_apply] using congrFun hcol (-j)
  exact neg_injective (row_circulantZeros_injective hk0 hkn hneg)

/-- When `1 ≠ 0` in `R` and `0 < k < n`, the rows of `circulantZeros R n (n - k)` are pairwise
distinct. -/
theorem row_circulantZeros_sub_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n (n - k)).row :=
  row_circulantZeros_injective (Nat.sub_pos_of_lt hkn) (Nat.sub_lt (hk0.trans hkn) hk0)

/-- When `1 ≠ 0` in `R` and `0 < k < n`, the columns of `circulantZeros R n (n - k)` are pairwise
distinct. -/
theorem col_circulantZeros_sub_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n (n - k)).col :=
  col_circulantZeros_injective (Nat.sub_pos_of_lt hkn) (Nat.sub_lt (hk0.trans hkn) hk0)

/-- When `1 ≠ 0` in `R` and `0 < k < n`, the rows of `(circulantZeros R n (n - k))ᵀ` are pairwise
distinct. -/
theorem row_transpose_circulantZeros_sub_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n (n - k))ᵀ.row :=
  col_circulantZeros_sub_injective hk0 hkn

/-- Over an additive commutative group with `1 ≠ 0`, when `0 < k < n`, the rows of
`(circulantZeros R n (n - k)).zoComplement` are pairwise distinct. -/
theorem row_zoComplement_circulantZeros_sub_injective {R : Type*} [AddCommGroupWithOne R]
    [NeZero (1 : R)] {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n (n - k)).zoComplement.row :=
  (injective_row_zoComplement_iff _).mpr (row_circulantZeros_sub_injective hk0 hkn)

/-- Over an additive commutative group with `1 ≠ 0`, when `0 < k < n`, the rows of
`(circulantZeros R n (n - k)).zoComplementᵀ` are pairwise distinct. -/
theorem row_transpose_zoComplement_circulantZeros_sub_injective {R : Type*} [AddCommGroupWithOne R]
    [NeZero (1 : R)] {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n (n - k)).zoComplementᵀ.row := by
  rw [← zoComplement_transpose, injective_row_zoComplement_iff]
  exact row_transpose_circulantZeros_sub_injective hk0 hkn

/-- Over an additive commutative group with `1 ≠ 0`, when `0 < k < n`, the columns of
`(circulantZeros R n (n - k)).zoComplement` are pairwise distinct. -/
theorem col_zoComplement_circulantZeros_sub_injective {R : Type*} [AddCommGroupWithOne R]
    [NeZero (1 : R)] {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (circulantZeros R n (n - k)).zoComplement.col :=
  row_transpose_zoComplement_circulantZeros_sub_injective hk0 hkn

end CirculantZeros

/-! ### Circulant block diagonal matrices -/

section CirculantBlockDiag

/-- The `(k₁, ..., kₘ ; n₁, ..., nₘ)` circulant block diagonal matrix with `m` diagonal blocks
`circulantZeros R (n i) (n i - k i)` and zeros outside the diagonal blocks. -/
@[nolint defsWithUnderscore]
def circulantBlockDiag (R : Type*) [Zero R] [One R] {m : ℕ} (k n : Fin m → ℕ) :
    Matrix (Σ i : Fin m, Fin (n i)) (Σ i : Fin m, Fin (n i)) R :=
  Matrix.blockDiagonal' fun i ↦ circulantZeros R (n i) (n i - k i)

theorem circulantBlockDiag_def (R : Type*) [Zero R] [One R] {m : ℕ} (k n : Fin m → ℕ) :
    circulantBlockDiag R k n =
      Matrix.blockDiagonal' fun i ↦ circulantZeros R (n i) (n i - k i) := by rfl

@[simp, grind =]
theorem circulantBlockDiag_apply_eq (R : Type*) [Zero R] [One R] {m : ℕ}
    (k n : Fin m → ℕ) (i : Fin m) (r c : Fin (n i)) :
    circulantBlockDiag R k n ⟨i, r⟩ ⟨i, c⟩ = circulantZeros R (n i) (n i - k i) r c := by
  rw [circulantBlockDiag_def]
  exact blockDiagonal'_apply_eq (fun i ↦ circulantZeros R (n i) (n i - k i)) i r c

/-- Entries of `circulantBlockDiag R k n` in distinct blocks `i ≠ j` vanish. -/
theorem circulantBlockDiag_apply_ne {R : Type*} [Zero R] [One R] {m : ℕ}
    {k n : Fin m → ℕ} {i j : Fin m} (r : Fin (n i)) (c : Fin (n j)) (hij : i ≠ j) :
    circulantBlockDiag R k n ⟨i, r⟩ ⟨j, c⟩ = 0 := by
  rw [circulantBlockDiag_def]
  exact blockDiagonal'_apply_ne (fun i ↦ circulantZeros R (n i) (n i - k i)) r c hij

/-- Every circulant block diagonal matrix is a `{0, 1}`-matrix. -/
theorem isZeroOne_circulantBlockDiag (R : Type*) [Zero R] [One R] {m : ℕ} (k n : Fin m → ℕ) :
    (circulantBlockDiag R k n).IsZeroOne :=
  IsZeroOne.blockDiagonal' fun i ↦ isZeroOne_circulantZeros R (n i) (n i - k i)

/-- Every `(k ; n₁, ..., nₘ)` circulant block diagonal matrix with `k ≤ n i` for all `i` is
`k`-regular when `1 ≠ 0` in `R`. -/
theorem isZeroOneRegular_circulantBlockDiag_const {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {m k : ℕ} {n : Fin m → ℕ} (hkn : ∀ i, k ≤ n i) :
    (circulantBlockDiag R (fun _ ↦ k) n).IsZeroOneRegular k :=
  IsZeroOneRegular.blockDiagonal' fun i ↦ isZeroOneRegular_circulantZeros_sub (hkn i)

/-- Blockwise negation of indices transforms `(circulantBlockDiag R k n)ᵀ` back to
`circulantBlockDiag R k n`. -/
theorem transpose_circulantBlockDiag_submatrix_sigmaNeg (R : Type*) [Zero R] [One R] {m : ℕ}
    (k n : Fin m → ℕ) :
    (circulantBlockDiag R k n)ᵀ.submatrix
      (Equiv.sigmaCongrRight fun i ↦ Equiv.neg (Fin (n i)))
      (Equiv.sigmaCongrRight fun i ↦ Equiv.neg (Fin (n i))) =
    circulantBlockDiag R k n := by
  ext ⟨i, r⟩ ⟨j, c⟩
  by_cases hij : i = j
  · subst hij
    simpa [Equiv.sigmaCongrRight] using
      congrFun (congrFun (transpose_circulantZeros_submatrix_neg R (n i) (n i - k i)) r) c
  · simp [Equiv.sigmaCongrRight, circulantBlockDiag_apply_ne _ _ hij,
      circulantBlockDiag_apply_ne _ _ (Ne.symm hij)]

private lemma row_circulantBlockDiag_const_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {m k : ℕ} {n : Fin m → ℕ} (hk0 : 0 < k) (hkn : ∀ i, k ≤ n i)
    (hlt : k = 1 ∨ ∀ i, k < n i) :
    Function.Injective (circulantBlockDiag R (fun _ ↦ k) n).row := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ hrow
  have hdiag₁ : circulantBlockDiag R (fun _ ↦ k) n ⟨i₁, r₁⟩ ⟨i₁, r₁⟩ = 1 := by
    have : NeZero (n i₁) := ⟨r₁.pos.ne'⟩
    rw [circulantBlockDiag_apply_eq, circulantZeros_sub_apply R (hkn i₁)]
    simp [hk0]
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have heq := congrFun hrow ⟨i₁, r₁⟩
    rw [row_apply, row_apply, hdiag₁, circulantBlockDiag_apply_ne r₂ r₁ (Ne.symm hne)] at heq
    exact one_ne_zero heq
  subst hi_eq
  have hblock : (circulantZeros R (n i₁) (n i₁ - k)).row r₁ =
      (circulantZeros R (n i₁) (n i₁ - k)).row r₂ := by
    ext c
    simpa [row_apply] using congrFun hrow ⟨i₁, c⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  rcases hlt with rfl | hlt_all
  · rcases eq_or_lt_of_le (hkn i₁) with hn1 | hn_gt
    · have : Subsingleton (Fin (n i₁)) := Fin.subsingleton_iff_le_one.mpr hn1.symm.le
      exact Subsingleton.elim r₁ r₂
    · exact row_circulantZeros_sub_injective hk0 hn_gt hblock
  · exact row_circulantZeros_sub_injective hk0 (hlt_all i₁) hblock

/-- Over an additive commutative group with `1 ≠ 0`, when `0 < k`, `k ≤ n i` for all `i`, and
either `k = 1` or `k < n i` for all `i`, the rows of
`(circulantBlockDiag R (fun _ ↦ k) n).zoComplement` are pairwise distinct. -/
theorem row_zoComplement_circulantBlockDiag_const_injective
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m k : ℕ} {n : Fin m → ℕ}
    (hk0 : 0 < k) (hkn : ∀ i, k ≤ n i) (hlt : k = 1 ∨ ∀ i, k < n i) :
    Function.Injective (circulantBlockDiag R (fun _ ↦ k) n).zoComplement.row :=
  (injective_row_zoComplement_iff _).mpr (row_circulantBlockDiag_const_injective hk0 hkn hlt)

/-- Over an additive commutative group with `1 ≠ 0`, when `0 < k`, `k ≤ n i` for all `i`, and
either `k = 1` or `k < n i` for all `i`, the rows of
`(circulantBlockDiag R (fun _ ↦ k) n).zoComplementᵀ` are pairwise distinct. -/
theorem row_transpose_zoComplement_circulantBlockDiag_const_injective
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m k : ℕ} {n : Fin m → ℕ}
    (hk0 : 0 < k) (hkn : ∀ i, k ≤ n i) (hlt : k = 1 ∨ ∀ i, k < n i) :
    Function.Injective (circulantBlockDiag R (fun _ ↦ k) n).zoComplementᵀ.row := by
  rw [← zoComplement_transpose, injective_row_zoComplement_iff]
  let e := Equiv.sigmaCongrRight fun i : Fin m ↦ Equiv.neg (Fin (n i))
  intro x₁ x₂ hcol
  have hneg : (circulantBlockDiag R (fun _ ↦ k) n).row (e x₁) =
      (circulantBlockDiag R (fun _ ↦ k) n).row (e x₂) := by
    ext y
    rw [← transpose_circulantBlockDiag_submatrix_sigmaNeg R (fun _ ↦ k) n]
    simpa [e, Equiv.sigmaCongrRight, row_apply] using congrFun hcol (e y)
  exact e.injective (row_circulantBlockDiag_const_injective hk0 hkn hlt hneg)

/-- Over an additive commutative group with `1 ≠ 0`, when `0 < k`, `k ≤ n i` for all `i`, and
either `k = 1` or `k < n i` for all `i`, the columns of
`(circulantBlockDiag R (fun _ ↦ k) n).zoComplement` are pairwise distinct. -/
theorem col_zoComplement_circulantBlockDiag_const_injective
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m k : ℕ} {n : Fin m → ℕ}
    (hk0 : 0 < k) (hkn : ∀ i, k ≤ n i) (hlt : k = 1 ∨ ∀ i, k < n i) :
    Function.Injective (circulantBlockDiag R (fun _ ↦ k) n).zoComplement.col :=
  row_transpose_zoComplement_circulantBlockDiag_const_injective hk0 hkn hlt

end CirculantBlockDiag

/-! ### Linear rank and binary rank of `circulantZeros` -/

section CirculantZerosRanks

private def rowCirculant {R : Type*} {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.circulant a)ᵀ

private noncomputable def circulantPoly {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) :
    R[X] :=
  ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

private lemma circulantPoly_def {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) :
    circulantPoly a = ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ) := rfl

private lemma coeff_circulantPoly {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (circulantPoly a).coeff k = if h : k < n then a ⟨k, h⟩ else 0 := by
  rw [circulantPoly_def, Polynomial.finsetSum_coeff]
  by_cases h : k < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj; simp [show k ≠ (j : ℕ) from fun heq ↦ hj (Fin.ext heq.symm)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ (j : ℕ) by omega]

private lemma natDegree_circulantPoly_lt {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n)
    (a : Fin n → R) :
    (circulantPoly a).natDegree < n := by
  by_cases h0 : circulantPoly a = 0
  · simpa [h0] using hn
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
      ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ by
        rw [coeff_circulantPoly, dite_eq_right (not_lt.mpr hm)])

private lemma circulantPoly_eq_zero_iff {R : Type*} [Semiring R] {n : ℕ} {a : Fin n → R} :
    circulantPoly a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext j
    have hc := congrArg (fun p : R[X] ↦ p.coeff (j : ℕ)) h
    rw [coeff_circulantPoly, dite_eq_left j.isLt, Polynomial.coeff_zero] at hc
    exact hc
  · rintro rfl
    simp [circulantPoly_def]

private lemma natDegree_X_pow_sub_one {K : Type*} [Field K] {n : ℕ} :
    (Polynomial.X ^ n - 1 : K[X]).natDegree = n := by
  simpa [map_one] using (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : K)))

private lemma mk_X_pow_mod {K : Type*} [Field K] {n : ℕ} (m : ℕ) :
    AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) (Polynomial.X ^ m) =
      AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) (Polynomial.X ^ (m % n)) := by
  have hroot : AdjoinRoot.root (Polynomial.X ^ n - 1 : K[X]) ^ n = 1 := by
    have h0 : AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) (Polynomial.X ^ n - 1) = 0 :=
      AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h0
    exact h0
  rw [map_pow, map_pow, AdjoinRoot.mk_X]
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hroot, one_pow, one_mul]

private lemma mul_circulantPoly_powerBasis {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (a : Fin n → K) :
    let P : K[X] := Polynomial.X ^ n - 1
    have hP : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
    have hdeg : P.natDegree = n := natDegree_X_pow_sub_one
    let b : Module.Basis (Fin n) K (AdjoinRoot P) :=
      (AdjoinRoot.powerBasis' hP).basis.reindex (finCongr hdeg)
    let T : AdjoinRoot P →ₗ[K] AdjoinRoot P :=
      LinearMap.mulLeft K (AdjoinRoot.mk P (circulantPoly a))
    LinearMap.toMatrix b b T = Matrix.circulant a := by
  intro P hP hdeg b T
  have hb_apply : ∀ k : Fin n, b k = AdjoinRoot.mk P (Polynomial.X ^ (k : ℕ)) := by
    intro k
    rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' hP).basis_eq_pow]
    change (AdjoinRoot.root P) ^ (k : ℕ) = _
    rw [← AdjoinRoot.mk_X, ← map_pow]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.circulant_apply]
  have hmul : T (b j) = ∑ k : Fin n, a (k - j) • b k := by
    change AdjoinRoot.mk P (circulantPoly a) * b j = _
    rw [hb_apply j, circulantPoly_def, map_sum, Finset.sum_mul]
    have hterm : ∀ m : Fin n,
        AdjoinRoot.mk P (Polynomial.C (a m) * Polynomial.X ^ (m : ℕ)) *
          AdjoinRoot.mk P (Polynomial.X ^ (j : ℕ)) =
          a m • b (m + j) := by
      intro m
      rw [map_mul, AdjoinRoot.mk_C, mul_assoc, ← map_mul, ← pow_add, mk_X_pow_mod,
        ← Fin.val_add, ← hb_apply (m + j), Algebra.smul_def]
      rfl
    simp_rw [hterm]
    refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun m ↦ ?_
    simp
  rw [hmul, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma finrank_ker_mulLeft_adjoinRoot {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    [NeZero n] (f : K[X]) :
    Module.finrank K
        (LinearMap.ker (LinearMap.mulLeft K
          (AdjoinRoot.mk (Polynomial.X ^ n - 1 : K[X]) f))) =
      (EuclideanDomain.gcd f (Polynomial.X ^ n - 1 : K[X])).natDegree := by
  set P : K[X] := Polynomial.X ^ n - 1
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  set u : K[X] := EuclideanDomain.gcd f P
  have hu_dvd_f : u ∣ f := EuclideanDomain.gcd_dvd_left f P
  have hu_dvd_P : u ∣ P := EuclideanDomain.gcd_dvd_right f P
  have hu_ne : u ≠ 0 := fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ hu_dvd_P))
  obtain ⟨f₁, hf₁⟩ := hu_dvd_f
  obtain ⟨h₁, hh₁⟩ := hu_dvd_P
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hP_ne (by simp [hh₁, h0])
  have hcop : IsCoprime f₁ h₁ := by
    refine ⟨EuclideanDomain.gcdA f P, EuclideanDomain.gcdB f P, ?_⟩
    have hbez : u = f * EuclideanDomain.gcdA f P + P * EuclideanDomain.gcdB f P :=
      EuclideanDomain.gcd_eq_gcd_ab f P
    have hmul :
        u * 1 = u * (EuclideanDomain.gcdA f P * f₁ + EuclideanDomain.gcdB f P * h₁) := by
      calc u * 1 = u := mul_one u
        _ = f * EuclideanDomain.gcdA f P + P * EuclideanDomain.gcdB f P := hbez
        _ = (u * f₁) * EuclideanDomain.gcdA f P + (u * h₁) * EuclideanDomain.gcdB f P := by
          rw [hf₁, hh₁]
        _ = u * (EuclideanDomain.gcdA f P * f₁ + EuclideanDomain.gcdB f P * h₁) := by ring
    exact (mul_left_cancel₀ hu_ne hmul).symm
  have hker_mem : ∀ q : K[X],
      AdjoinRoot.mk P q ∈ LinearMap.ker (LinearMap.mulLeft K (AdjoinRoot.mk P f)) ↔
        h₁ ∣ q := by
    intro q
    simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← map_mul, AdjoinRoot.mk_eq_zero]
    constructor
    · intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      have hmul : u * (f₁ * q) = u * (h₁ * c) := by
        calc u * (f₁ * q) = (u * f₁) * q := by ring
          _ = f * q := by rw [← hf₁]
          _ = P * c := hc
          _ = (u * h₁) * c := by rw [hh₁]
          _ = u * (h₁ * c) := by ring
      have h1 : h₁ ∣ f₁ * q := ⟨c, mul_left_cancel₀ hu_ne hmul⟩
      exact (IsCoprime.symm hcop).dvd_of_dvd_mul_left h1
    · rintro ⟨c, rfl⟩
      refine ⟨f₁ * c, ?_⟩
      calc f * (h₁ * c) = (u * f₁) * (h₁ * c) := by rw [hf₁]
        _ = (u * h₁) * (f₁ * c) := by ring
        _ = P * (f₁ * c) := by rw [← hh₁]
  set T : AdjoinRoot P →ₗ[K] AdjoinRoot P := LinearMap.mulLeft K (AdjoinRoot.mk P f)
  let v : Fin u.natDegree → LinearMap.ker T := fun k ↦
    ⟨AdjoinRoot.mk P (h₁ * Polynomial.X ^ (k : ℕ)), (hker_mem _).mpr (dvd_mul_right _ _)⟩
  have hsum_v : ∀ c : Fin u.natDegree → K,
      (∑ k : Fin u.natDegree, c k • v k : LinearMap.ker T).1 =
        AdjoinRoot.mk P (h₁ * circulantPoly c) := by
    intro c
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, v, circulantPoly_def, Finset.mul_sum, map_sum, map_mul,
      AdjoinRoot.mk_C, Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change AdjoinRoot.of P (c k) *
        (AdjoinRoot.mk P h₁ * AdjoinRoot.mk P (Polynomial.X ^ (k : ℕ))) =
      AdjoinRoot.mk P h₁ *
        (AdjoinRoot.of P (c k) * AdjoinRoot.mk P (Polynomial.X ^ (k : ℕ)))
    ring
  have hv_linind : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmk : AdjoinRoot.mk P (h₁ * circulantPoly c) = 0 := by
      rw [← hsum_v c]
      exact congrArg Subtype.val hc
    have hdvd : P ∣ h₁ * circulantPoly c := AdjoinRoot.mk_eq_zero.mp hmk
    have hu_dvd : u ∣ circulantPoly c := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hmul : h₁ * circulantPoly c = h₁ * (u * q) := by
        calc h₁ * circulantPoly c = P * q := hq
          _ = (u * h₁) * q := by rw [hh₁]
          _ = h₁ * (u * q) := by ring
      exact mul_left_cancel₀ hh₁_ne hmul
    have hpoly0 : circulantPoly c = 0 := by
      by_contra hne
      have hle : u.natDegree ≤ (circulantPoly c).natDegree :=
        Polynomial.natDegree_le_of_dvd hu_dvd hne
      have hpos : 0 < u.natDegree := by
        by_contra h0
        have hu0 : u.natDegree = 0 := Nat.eq_zero_of_not_pos h0
        have hc0 : c = 0 := by ext i; exact Fin.elim0 (hu0 ▸ i)
        exact hne (circulantPoly_eq_zero_iff.mpr hc0)
      exact absurd hle (not_le.mpr (natDegree_circulantPoly_lt hpos c))
    have hc0 : c = 0 := circulantPoly_eq_zero_iff.mp hpoly0
    intro i
    simp [hc0]
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨r, hr⟩ := (hker_mem q).mp hx
    let r' : K[X] := r % u
    have hmod_deg : r'.degree < u.degree := Polynomial.degree_mod_lt r hu_ne
    have hq_eq : AdjoinRoot.mk P q = AdjoinRoot.mk P (h₁ * r') := by
      rw [AdjoinRoot.mk_eq_mk, hr]
      have hdiv : u ∣ r - r' := by
        refine ⟨r / u, ?_⟩
        have h := EuclideanDomain.div_add_mod r u
        exact (eq_sub_of_add_eq h).symm
      obtain ⟨t, ht⟩ := hdiv
      refine ⟨t, ?_⟩
      calc h₁ * r - h₁ * r' = h₁ * (r - r') := by ring
        _ = h₁ * (u * t) := by rw [ht]
        _ = (u * h₁) * t := by ring
        _ = P * t := by rw [← hh₁]
    let c : Fin u.natDegree → K := fun k ↦ r'.coeff (k : ℕ)
    have hr'_eq : r' = circulantPoly c := by
      ext k
      rw [coeff_circulantPoly]
      by_cases hk : k < u.natDegree
      · simp [c, hk]
      · rw [dite_eq_right hk]
        by_cases hr'0 : r' = 0
        · simp [hr'0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hlt : r'.natDegree < u.natDegree := by
            rw [Polynomial.degree_eq_natDegree hr'0,
              Polynomial.degree_eq_natDegree hu_ne] at hmod_deg
            exact WithBot.coe_lt_coe.mp hmod_deg
          omega
    have hmem_sum : (⟨AdjoinRoot.mk P q, hx⟩ : LinearMap.ker T) =
        ∑ k : Fin u.natDegree, c k • v k := by
      apply Subtype.ext
      change AdjoinRoot.mk P q = (∑ k : Fin u.natDegree, c k • v k : LinearMap.ker T).1
      rw [hsum_v c, hq_eq, hr'_eq]
    rw [hmem_sum]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let bker : Module.Basis (Fin u.natDegree) K (LinearMap.ker T) :=
    Module.Basis.mk hv_linind hv_span
  rw [Module.finrank_eq_card_basis bker, Fintype.card_fin]

private lemma rank_circulant_eq_sub_natDegree_gcd {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    [NeZero n] (a : Fin n → K) :
    (Matrix.circulant a).rank =
      n - (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)).natDegree := by
  set P : K[X] := Polynomial.X ^ n - 1
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hdeg : P.natDegree = n := natDegree_X_pow_sub_one
  let b : Module.Basis (Fin n) K (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis' hP).basis.reindex (finCongr hdeg)
  let T : AdjoinRoot P →ₗ[K] AdjoinRoot P :=
    LinearMap.mulLeft K (AdjoinRoot.mk P (circulantPoly a))
  have hmat : LinearMap.toMatrix b b T = Matrix.circulant a := mul_circulantPoly_powerBasis a
  have hrank_T : (Matrix.circulant a).rank = Module.finrank K (LinearMap.range T) := by
    rw [Matrix.rank_eq_finrank_range_toLin (Matrix.circulant a) b b, ← hmat,
      Matrix.toLin_toMatrix]
  have : Module.Finite K (AdjoinRoot P) := hP.finite_adjoinRoot
  have hdim : Module.finrank K (AdjoinRoot P) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hdim, finrank_ker_mulLeft_adjoinRoot] at hrn
  rw [hrank_T]
  exact Nat.eq_sub_of_add_eq hrn

private lemma rank_rowCirculant_eq_sub_natDegree_gcd {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} [NeZero n] (a : Fin n → K) :
    (rowCirculant a).rank =
      n - (EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)).natDegree := by
  rw [rowCirculant, rank_transpose, rank_circulant_eq_sub_natDegree_gcd]

private lemma X_pow_sub_one_dvd_of_dvd {R : Type*} [CommRing R] {d n : ℕ} (hd : d ∣ n) :
    (Polynomial.X ^ d - 1 : R[X]) ∣ Polynomial.X ^ n - 1 := by
  obtain ⟨q, rfl⟩ := hd
  refine ⟨∑ i ∈ Finset.range q, (Polynomial.X ^ d) ^ i, ?_⟩
  rw [pow_mul, mul_comm, geom_sum_mul]

private lemma dvd_X_pow_gcd_sub_one {R : Type*} [CommRing R] {p : R[X]} {a b : ℕ}
    (ha : p ∣ Polynomial.X ^ a - 1) (hb : p ∣ Polynomial.X ^ b - 1) :
    p ∣ Polynomial.X ^ Nat.gcd a b - 1 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simpa using ha
    · have hdecomp : (Polynomial.X ^ a - 1 : R[X]) =
          Polynomial.X ^ (a % b) * (Polynomial.X ^ (b * (a / b)) - 1) +
            (Polynomial.X ^ (a % b) - 1) := by
        conv_lhs => rw [← Nat.div_add_mod a b]
        rw [pow_add]
        ring
      have hdvd_mul : p ∣ Polynomial.X ^ (a % b) * (Polynomial.X ^ (b * (a / b)) - 1) :=
        dvd_mul_of_dvd_right (hb.trans (X_pow_sub_one_dvd_of_dvd (dvd_mul_right b (a / b)))) _
      rw [hdecomp] at ha
      have hdvd_mod : p ∣ Polynomial.X ^ (a % b) - 1 := (dvd_add_right hdvd_mul).mp ha
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]
      exact ih (a % b) (Nat.mod_lt a hb_pos) hb hdvd_mod

/-- Over any field `K` of characteristic zero, for `0 < k ≤ n`, the linear rank of
`circulantZeros K n (n - k)` equals `n - Nat.gcd n k + 1`. -/
theorem rank_circulantZeros_sub {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) :
    (circulantZeros K n (n - k)).rank = n - Nat.gcd n k + 1 := by
  classical
  have hn0 : 0 < n := hk0.trans_le hkn
  have : NeZero n := ⟨hn0.ne'⟩
  let a : Fin n → K := fun j ↦ if (j : ℕ) < k then 1 else 0
  have hmat : circulantZeros K n (n - k) = rowCirculant a := by
    ext i j
    exact circulantZeros_sub_apply K hkn i j
  rw [hmat, rank_rowCirculant_eq_sub_natDegree_gcd]
  have hpoly : circulantPoly a = ∑ j ∈ Finset.range k, (Polynomial.X : K[X]) ^ j := by
    ext m
    rw [coeff_circulantPoly, Polynomial.finsetSum_coeff]
    simp only [a, Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hm : m < k
    · rw [dite_eq_left (hm.trans_le hkn), ite_eq_left hm]
    · by_cases hmn : m < n
      · rw [dite_eq_left hmn, ite_eq_right hm]
      · rw [dite_eq_right hmn, ite_eq_right hm]
  have hmul : (Polynomial.X - 1 : K[X]) * circulantPoly a = Polynomial.X ^ k - 1 := by
    rw [hpoly, mul_comm, geom_sum_mul]
  have heval : (circulantPoly a).eval 1 = (k : K) := by
    rw [hpoly, Polynomial.eval_finsetSum]
    simp
  have hnot_dvd : ¬ (Polynomial.X - 1 : K[X]) ∣ circulantPoly a := by
    rw [← map_one Polynomial.C, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, heval]
    exact Nat.cast_ne_zero.mpr hk0.ne'
  have hX1_irr : Irreducible (Polynomial.X - 1 : K[X]) := by
    simpa [map_one] using Polynomial.irreducible_X_sub_C (1 : K)
  have hcop : IsCoprime (Polynomial.X - 1 : K[X]) (circulantPoly a) :=
    hX1_irr.coprime_iff_not_dvd.mpr hnot_dvd
  set u : K[X] := EuclideanDomain.gcd (circulantPoly a) (Polynomial.X ^ n - 1)
  set g : K[X] := Polynomial.X ^ Nat.gcd n k - 1
  have hcop_u : IsCoprime (Polynomial.X - 1 : K[X]) u :=
    hcop.of_isCoprime_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _)
  have hdvd_X1 : (Polynomial.X - 1 : K[X]) ∣ Polynomial.X ^ n - 1 := by
    simpa only [pow_one] using X_pow_sub_one_dvd_of_dvd (R := K) (one_dvd n)
  have hdvd_n : (Polynomial.X - 1 : K[X]) * u ∣ Polynomial.X ^ n - 1 :=
    hcop_u.mul_dvd hdvd_X1 (EuclideanDomain.gcd_dvd_right _ _)
  have hdvd_k : (Polynomial.X - 1 : K[X]) * u ∣ Polynomial.X ^ k - 1 := by
    rw [← hmul]
    exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_left _ _)
  have h1 : (Polynomial.X - 1 : K[X]) * u ∣ g := dvd_X_pow_gcd_sub_one hdvd_n hdvd_k
  have h2 : g ∣ (Polynomial.X - 1 : K[X]) * u := by
    have hbez : (Polynomial.X - 1 : K[X]) * u =
        (Polynomial.X ^ k - 1) * EuclideanDomain.gcdA (circulantPoly a) (Polynomial.X ^ n - 1) +
          (Polynomial.X ^ n - 1) *
            ((Polynomial.X - 1) * EuclideanDomain.gcdB (circulantPoly a) (Polynomial.X ^ n - 1)) :=
      calc (Polynomial.X - 1 : K[X]) * u
          = (Polynomial.X - 1) * (circulantPoly a *
              EuclideanDomain.gcdA (circulantPoly a) (Polynomial.X ^ n - 1) +
              (Polynomial.X ^ n - 1) *
              EuclideanDomain.gcdB (circulantPoly a) (Polynomial.X ^ n - 1)) := by
            rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = ((Polynomial.X - 1) * circulantPoly a) *
              EuclideanDomain.gcdA (circulantPoly a) (Polynomial.X ^ n - 1) +
              (Polynomial.X ^ n - 1) *
              ((Polynomial.X - 1) *
                EuclideanDomain.gcdB (circulantPoly a) (Polynomial.X ^ n - 1)) := by
            ring
        _ = _ := by rw [hmul]
    rw [hbez]
    exact dvd_add
      (dvd_mul_of_dvd_left (X_pow_sub_one_dvd_of_dvd (Nat.gcd_dvd_right n k)) _)
      (dvd_mul_of_dvd_left (X_pow_sub_one_dvd_of_dvd (Nat.gcd_dvd_left n k)) _)
  have hassoc : Associated ((Polynomial.X - 1 : K[X]) * u) g := associated_of_dvd_dvd h1 h2
  have hgcd_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk0
  have hg_monic : g.Monic := by
    simpa [g, map_one] using Polynomial.monic_X_pow_sub_C (1 : K) hgcd_pos.ne'
  have hg_deg : g.natDegree = Nat.gcd n k := by
    simpa [g, map_one] using Polynomial.natDegree_X_pow_sub_C (n := Nat.gcd n k) (a := (1 : K))
  have hprod_ne : (Polynomial.X - 1 : K[X]) * u ≠ 0 :=
    fun h0 ↦ hg_monic.ne_zero (hassoc.eq_zero_iff.mp h0)
  have hX1_deg : (Polynomial.X - 1 : K[X]).natDegree = 1 := by
    simpa [map_one] using Polynomial.natDegree_X_sub_C (1 : K)
  have hdeg_eq : 1 + u.natDegree = Nat.gcd n k := by
    calc 1 + u.natDegree
        = (Polynomial.X - 1 : K[X]).natDegree + u.natDegree := by rw [hX1_deg]
      _ = ((Polynomial.X - 1 : K[X]) * u).natDegree :=
          (Polynomial.natDegree_mul (left_ne_zero_of_mul hprod_ne)
            (right_ne_zero_of_mul hprod_ne)).symm
      _ = g.natDegree := Polynomial.natDegree_eq_of_degree_eq
          (Polynomial.degree_eq_degree_of_associated hassoc)
      _ = Nat.gcd n k := hg_deg
  have hgcd_le : Nat.gcd n k ≤ n := Nat.le_of_dvd hn0 (Nat.gcd_dvd_left n k)
  omega

/-- Over any field `K` of characteristic zero, for `k < n`, the linear rank of
`circulantZeros K n k` equals `n - Nat.gcd n k + 1`. -/
theorem rank_circulantZeros {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k < n) :
    (circulantZeros K n k).rank = n - Nat.gcd n k + 1 := by
  have hsub : circulantZeros K n k = circulantZeros K n (n - (n - k)) := by
    rw [Nat.sub_sub_self hkn.le]
  have hgcd : Nat.gcd n (n - k) = Nat.gcd n k := Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (by simpa [Nat.sub_sub_self hkn.le] using
        Nat.dvd_sub (Nat.gcd_dvd_left n (n - k)) (Nat.gcd_dvd_right n (n - k))))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_sub (Nat.gcd_dvd_left n k) (Nat.gcd_dvd_right n k)))
  rw [hsub, rank_circulantZeros_sub (Nat.sub_pos_of_lt hkn) (Nat.sub_le n k), hgcd]

/-- When `1 ≠ 0` in `R` and `0 < k ≤ ⌈(n : ℝ) / 2⌉₊`, the binary rank of
`circulantZeros R n (n - k)` equals `n`. -/
theorem binaryRank_circulantZeros_sub {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {n k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ ⌈(n : ℝ) / 2⌉₊) :
    (circulantZeros R n (n - k)).binaryRank = n := by
  have h2k : 2 * k ≤ n + 1 := by
    by_contra hgt
    have hle_nat : n ≤ 2 * (k - 1) := by omega
    have hle_real : (n : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      push_cast at hcast
      linarith
    have hceil : ⌈(n : ℝ) / 2⌉₊ ≤ k - 1 := Nat.ceil_le.mpr hle_real
    omega
  have hk_le_n : k ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · exact (binaryRank_le_card_left _).trans_eq (Fintype.card_fin n)
  · let S : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n ↦ (i, i)
    have hS : (circulantZeros R n (n - k)).IsIsolationSet S := by
      rw [isIsolationSet_def]
      refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        rw [circulantZeros_sub_apply R hk_le_n, sub_self, Fin.val_zero, ite_eq_left hk0]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp₂
        have hij : i ≠ j := fun h ↦ hne (Prod.ext h h)
        by_contra! hboth
        rw [circulantZeros_sub_apply R hk_le_n, circulantZeros_sub_apply R hk_le_n] at hboth
        have hlt1 : ((j - i : Fin n) : ℕ) < k := by
          by_contra h1; exact hboth.1 (ite_eq_right h1)
        have hlt2 : ((i - j : Fin n) : ℕ) < k := by
          by_contra h2; exact hboth.2 (ite_eq_right h2)
        set u : Fin n := j - i
        have hu_ne : u ≠ 0 := sub_ne_zero.mpr hij.symm
        have hu_pos : 0 < (u : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hu_ne)
        have hneg_u : i - j = -u := (neg_sub j i).symm
        have hneg_val : ((-u : Fin n) : ℕ) = n - (u : ℕ) := by
          rw [Fin.neg_def]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hneg_u, hneg_val] at hlt2
        omega
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ,
        Fintype.card_fin]
    exact hcard.symm.trans_le hS.card_le_binaryRank

end CirculantZerosRanks

/-! ### Block-diagonal linear rank and regular complement rank -/

section BlockDiagRanks

private lemma mulVec_blockDiagonal'_apply {R ι : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype ι] [DecidableEq ι] {μ ν : ι → Type*} [∀ i, Fintype (ν i)]
    (B : ∀ i, Matrix (μ i) (ν i) R) (x : (Σ i, ν i) → R) (i : ι) (r : μ i) :
    (Matrix.blockDiagonal' B *ᵥ x) ⟨i, r⟩ = (B i *ᵥ fun c ↦ x ⟨i, c⟩) r := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [blockDiagonal'_apply_eq]
  · intro j _ hji
    exact Finset.sum_eq_zero fun c _ ↦ by simp [blockDiagonal'_apply_ne B r c hji.symm]
  · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem

/-- Over any field `K`, the linear rank of a block-diagonal matrix `Matrix.blockDiagonal' B` equals
the sum of the linear ranks of its blocks `B i`. -/
theorem rank_blockDiagonal' {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {μ ν : ι → Type*} [∀ i, Fintype (ν i)]
    (B : ∀ i, Matrix (μ i) (ν i) K) :
    (Matrix.blockDiagonal' B).rank = ∑ i : ι, (B i).rank := by
  let e : LinearMap.range (Matrix.blockDiagonal' B).mulVecLin ≃ₗ[K]
      ∀ i : ι, LinearMap.range (B i).mulVecLin :=
    { toFun := fun y i ↦ ⟨fun r ↦ y.1 ⟨i, r⟩, by
        obtain ⟨x, hx⟩ := y.2
        refine ⟨fun c ↦ x ⟨i, c⟩, funext fun r ↦ ?_⟩
        simpa [mulVec_blockDiagonal'_apply] using congrFun hx ⟨i, r⟩⟩
      invFun := fun z ↦ ⟨fun p ↦ (z p.1).1 p.2, by
        choose x hx using fun i ↦ (z i).2
        refine ⟨fun p ↦ x p.1 p.2, funext fun ⟨i, r⟩ ↦ ?_⟩
        simpa [mulVec_blockDiagonal'_apply] using congrFun (hx i) r⟩
      left_inv := fun y ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun z ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.trans (Module.finrank_pi_fintype K)

/-- **Ryser's complement rank criterion** (Lemma 2.4): over any field `K`,
`M.rank = M.zoComplement.rank` iff the all-ones vector lies in the row span of `M` exactly when it
lies in the row span of `M.zoComplement`. -/
theorem rank_eq_rank_zoComplement_iff {m n K : Type*} [Field K] [Finite m] [Fintype n]
    (M : Matrix m n K) :
    M.rank = M.zoComplement.rank ↔
      ((fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range M.row) ↔
        (fun _ : n ↦ (1 : K)) ∈ Submodule.span K (Set.range M.zoComplement.row)) :=
  Matrix.rank_eq_rank_zoComplement_iff M

/-- Over any field `K` of characteristic zero, if each `n i × n i` diagonal block `B i` is a
`k i`-regular `{0, 1}`-matrix with `0 < k i ≤ n i` and `Matrix.blockDiagonal' B` is not the
all-ones matrix, then `Matrix.blockDiagonal' B` and its all-ones complement have equal rank. -/
theorem rank_eq_rank_zoComplement_blockDiagonal' {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {n k : Fin m → ℕ} {B : ∀ i : Fin m, Matrix (Fin (n i)) (Fin (n i)) K}
    (hreg : ∀ i, (B i).IsZeroOneRegular (k i)) (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i)
    (hne : Matrix.blockDiagonal' B ≠ Matrix.of fun _ _ ↦ 1) :
    (Matrix.blockDiagonal' B).rank = (Matrix.blockDiagonal' B).zoComplement.rank := by
  set M := Matrix.blockDiagonal' B with hM_def
  have hcol : ∀ i : Fin m, ∀ c : Fin (n i), ∑ r : Fin (n i), B i r c = (k i : K) :=
    fun i ↦ ((isZeroOneRegular_iff_sum (B i) (k i)).mp (hreg i)).2.2
  have hsum_block : ∀ (i j : Fin m) (c : Fin (n j)),
      ∑ r : Fin (n i), M ⟨i, r⟩ ⟨j, c⟩ = if i = j then (k j : K) else 0 := by
    intro i j c
    by_cases hij : i = j
    · subst hij
      simpa [hM_def, blockDiagonal'_apply_eq] using hcol i c
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [hM_def, blockDiagonal'_apply_ne B r c hij]
  have hM_span : (fun _ : Σ i, Fin (n i) ↦ (1 : K)) ∈ Submodule.span K (Set.range M.row) := by
    have hlin : ∑ p : Σ i, Fin (n i), ((k p.1 : K)⁻¹) • M.row p =
        fun _ : Σ i, Fin (n i) ↦ (1 : K) := by
      ext ⟨j, c⟩
      simp only [Finset.sum_apply, Pi.smul_apply, row_apply, smul_eq_mul, Fintype.sum_sigma]
      have hinner : ∀ i : Fin m,
          ∑ r : Fin (n i), (k i : K)⁻¹ * M ⟨i, r⟩ ⟨j, c⟩ =
            (k i : K)⁻¹ * ∑ r : Fin (n i), M ⟨i, r⟩ ⟨j, c⟩ :=
        fun i ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hinner, hsum_block]
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hk0 j).ne')
      · intro i _ hij; rw [ite_eq_right hij, mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
    rw [← hlin]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hm_or : (∃ i : Fin m, k i < n i) ∨ 2 ≤ m := by
    cases m with
    | zero =>
      exfalso
      exact hne (ext fun ⟨i, _⟩ _ ↦ Fin.elim0 i)
    | succ m' =>
      rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
      · refine Or.inl ⟨0, ?_⟩
        by_contra hnot_lt
        have heq_nk : n 0 = k 0 := le_antisymm (not_lt.mp hnot_lt) (hkn 0)
        refine hne (ext fun ⟨i, r⟩ ⟨j, c⟩ ↦ ?_)
        obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [hM_def, blockDiagonal'_apply_eq, of_apply]
        have hset_eq : {x : Fin (n 0) | B 0 r x = 1} = Set.univ :=
          Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
            (by rw [(hreg 0).ncard_row r, Set.ncard_univ, Nat.card_eq_fintype_card,
              Fintype.card_fin, heq_nk])
        have hc_mem : c ∈ {x : Fin (n 0) | B 0 r x = 1} := hset_eq.symm ▸ Set.mem_univ c
        exact hc_mem
      · exact Or.inr (by omega)
  let a : Fin m → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, k j
  have ha_pos : ∀ i : Fin m, 0 < a i := fun i ↦ Finset.prod_pos fun j _ ↦ hk0 j
  have ha_mul : ∀ i : Fin m, a i * k i = ∏ j : Fin m, k j :=
    fun i ↦ Finset.prod_erase_mul Finset.univ k (Finset.mem_univ i)
  have hprod_lt : ∏ j : Fin m, k j < ∑ i : Fin m, a i * n i := by
    rcases hm_or with ⟨i₀, hlt⟩ | hm2
    · calc ∏ j : Fin m, k j
          = a i₀ * k i₀ := (ha_mul i₀).symm
        _ < a i₀ * n i₀ := Nat.mul_lt_mul_of_pos_left hlt (ha_pos i₀)
        _ ≤ ∑ i : Fin m, a i * n i :=
            Finset.single_le_sum (f := fun i ↦ a i * n i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i₀)
    · let i₁ : Fin m := ⟨0, by omega⟩
      let i₂ : Fin m := ⟨1, by omega⟩
      have hi_ne : i₁ ≠ i₂ := Fin.ne_of_val_ne zero_ne_one
      have hpair : a i₁ * n i₁ + a i₂ * n i₂ ≤ ∑ i : Fin m, a i * n i := by
        rw [← Finset.sum_pair (f := fun i ↦ a i * n i) hi_ne]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h1 : ∏ j : Fin m, k j ≤ a i₁ * n i₁ := by
        rw [← ha_mul i₁]
        exact Nat.mul_le_mul_left (a i₁) (hkn i₁)
      have h2 : 0 < a i₂ * n i₂ := Nat.mul_pos (ha_pos i₂) ((hk0 i₂).trans_le (hkn i₂))
      omega
  have hC_span : (fun _ : Σ i, Fin (n i) ↦ (1 : K)) ∈
      Submodule.span K (Set.range M.zoComplement.row) := by
    set C : K := (((∑ i : Fin m, a i * n i) - ∏ j : Fin m, k j : ℕ) : K)
    have hC_ne : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hprod_lt).ne'
    have hC_eq : C = ((∑ i : Fin m, a i * n i : ℕ) : K) - ((∏ j : Fin m, k j : ℕ) : K) := by
      have hadd := Nat.sub_add_cancel hprod_lt.le
      have hcast : ((∑ i : Fin m, a i * n i : ℕ) : K) =
          C + ((∏ j : Fin m, k j : ℕ) : K) := by
        conv_lhs => rw [← hadd]
        push_cast
        rfl
      exact eq_sub_of_add_eq hcast.symm
    have hlin : ∑ p : Σ i, Fin (n i), (a p.1 : K) • M.zoComplement.row p =
        fun _ : Σ i, Fin (n i) ↦ C := by
      ext ⟨j, c⟩
      simp only [Finset.sum_apply, Pi.smul_apply, row_apply, zoComplement_apply, smul_eq_mul,
        mul_sub, mul_one, Finset.sum_sub_distrib, Fintype.sum_sigma]
      have hfirst : ∑ i : Fin m, ∑ _r : Fin (n i), (a i : K) =
          ((∑ i : Fin m, a i * n i : ℕ) : K) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      have hsecond : ∑ i : Fin m, ∑ r : Fin (n i), (a i : K) * M ⟨i, r⟩ ⟨j, c⟩ =
          ((∏ l : Fin m, k l : ℕ) : K) := by
        have hpull : ∀ i : Fin m,
            ∑ r : Fin (n i), (a i : K) * M ⟨i, r⟩ ⟨j, c⟩ =
              (a i : K) * ∑ r : Fin (n i), M ⟨i, r⟩ ⟨j, c⟩ :=
          fun i ↦ (Finset.mul_sum _ _ _).symm
        simp_rw [hpull, hsum_block]
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl, ← Nat.cast_mul, ha_mul j]
        · intro i _ hij; rw [ite_eq_right hij, mul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
      rw [hfirst, hsecond, hC_eq]
    have hscale : C⁻¹ • ∑ p : Σ i, Fin (n i), (a p.1 : K) • M.zoComplement.row p =
        fun _ : Σ i, Fin (n i) ↦ (1 : K) := by
      rw [hlin]; ext; simp [inv_mul_cancel₀ hC_ne]
    rw [← hscale]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  exact (Papers.arxiv_2204_08942.rank_eq_rank_zoComplement_iff M).mpr
    ⟨fun _ ↦ hC_span, fun _ ↦ hM_span⟩

/-- Over any field `K` of characteristic zero, when `0 < k i ≤ n i` for all `i`, the linear rank of
`circulantBlockDiag K k n` equals `∑ i : Fin m, (n i - Nat.gcd (n i) (k i) + 1)`. -/
theorem rank_circulantBlockDiag {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {k n : Fin m → ℕ} (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i) :
    (circulantBlockDiag K k n).rank = ∑ i : Fin m, (n i - Nat.gcd (n i) (k i) + 1) := by
  rw [circulantBlockDiag_def, rank_blockDiagonal']
  exact Finset.sum_congr rfl fun i _ ↦ rank_circulantZeros_sub (hk0 i) (hkn i)

/-- Over any field `K` of characteristic zero, when `0 < k i ≤ n i` for all `i` and
`circulantBlockDiag K k n` is not the all-ones matrix, the linear rank of its all-ones complement
equals `∑ i : Fin m, (n i - Nat.gcd (n i) (k i) + 1)`. -/
theorem rank_zoComplement_circulantBlockDiag {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {k n : Fin m → ℕ} (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i)
    (hne : circulantBlockDiag K k n ≠ Matrix.of fun _ _ ↦ 1) :
    (circulantBlockDiag K k n).zoComplement.rank =
      ∑ i : Fin m, (n i - Nat.gcd (n i) (k i) + 1) :=
  (rank_eq_rank_zoComplement_blockDiagonal'
    (fun i ↦ isZeroOneRegular_circulantZeros_sub (hkn i)) hk0 hkn hne).symm.trans
    (rank_circulantBlockDiag hk0 hkn)

/-- Over any field `K` of characteristic zero, when `0 < k i ≤ n i` for all `i` and
`circulantBlockDiag K k n` is not the all-ones matrix, both `circulantBlockDiag K k n` and its
all-ones complement have linear rank `∑ i : Fin m, (n i - Nat.gcd (n i) (k i) + 1)`. -/
theorem rank_circulantBlockDiag_and_zoComplement {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {k n : Fin m → ℕ} (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i)
    (hne : circulantBlockDiag K k n ≠ Matrix.of fun _ _ ↦ 1) :
    (circulantBlockDiag K k n).rank = (circulantBlockDiag K k n).zoComplement.rank ∧
      (circulantBlockDiag K k n).rank = ∑ i : Fin m, (n i - Nat.gcd (n i) (k i) + 1) := by
  have hrank := rank_circulantBlockDiag (K := K) hk0 hkn
  have hcomp := rank_zoComplement_circulantBlockDiag hk0 hkn hne
  exact ⟨hrank.trans hcomp.symm, hrank⟩

/-- Over any field `K` of characteristic zero, for any `(2 ; n₁, ..., nₘ)` circulant block diagonal
matrix with `2 ≤ n i` for all `i` that is not the `2 × 2` all-ones matrix, both the matrix and its
all-ones complement have linear rank `(∑ i, n i) - #{i | Even (n i)}`. -/
theorem rank_circulantBlockDiag_two {K : Type*} [Field K] [CharZero K] {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 2 ≤ n i)
    (hne : ¬ (∑ i : Fin m, n i = 2 ∧
      circulantBlockDiag K (fun _ ↦ 2) n = Matrix.of fun _ _ ↦ 1)) :
    (circulantBlockDiag K (fun _ ↦ 2) n).rank =
      (circulantBlockDiag K (fun _ ↦ 2) n).zoComplement.rank ∧
    (circulantBlockDiag K (fun _ ↦ 2) n).rank =
      (∑ i : Fin m, n i) - (Finset.univ.filter fun i : Fin m ↦ Even (n i)).card := by
  cases m with
  | zero =>
    have hC0 : (circulantBlockDiag K (fun _ ↦ 2) n).zoComplement = 0 :=
      ext fun ⟨i, _⟩ _ ↦ Fin.elim0 i
    have hM0 : circulantBlockDiag K (fun _ ↦ 2) n = 0 := ext fun ⟨i, _⟩ _ ↦ Fin.elim0 i
    rw [hC0, hM0]
    simp
  | succ m' =>
    have hnot_ones : circulantBlockDiag K (fun _ ↦ 2) n ≠ Matrix.of fun _ _ ↦ 1 := by
      intro hones
      refine hne ⟨?_, hones⟩
      rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
      · rw [Fin.sum_univ_one]
        by_contra hne2
        have hgt2 : 2 < n 0 := lt_of_le_of_ne (hn 0) (Ne.symm hne2)
        have : NeZero (n 0) := ⟨by omega⟩
        have hentry := congrFun (congrFun hones ⟨0, 0⟩) ⟨0, ⟨2, hgt2⟩⟩
        rw [circulantBlockDiag_apply_eq, of_apply, circulantZeros_sub_apply K (hn 0),
          sub_zero] at hentry
        have hval2 : ¬ (((⟨2, hgt2⟩ : Fin (n 0)) : ℕ) < 2) := by simp
        rw [ite_eq_right hval2] at hentry
        exact zero_ne_one hentry
      · exfalso
        let i₀ : Fin (m' + 1) := ⟨0, by omega⟩
        let i₁ : Fin (m' + 1) := ⟨1, by omega⟩
        have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne zero_ne_one
        have hentry := congrFun (congrFun hones ⟨i₀, ⟨0, by have := hn i₀; omega⟩⟩)
          ⟨i₁, ⟨0, by have := hn i₁; omega⟩⟩
        rw [circulantBlockDiag_apply_ne _ _ h01, of_apply] at hentry
        exact zero_ne_one hentry
    obtain ⟨heq_comp, hrank⟩ :=
      rank_circulantBlockDiag_and_zoComplement (K := K) (fun _ ↦ by decide) hn hnot_ones
    refine ⟨heq_comp, hrank.trans ?_⟩
    classical
    have hterm : ∀ i : Fin (m' + 1),
        (n i - Nat.gcd (n i) 2 + 1) + (if Even (n i) then 1 else 0) = n i := by
      intro i
      have hni := hn i
      by_cases hev : Even (n i)
      · have hgcd : Nat.gcd (n i) 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp hev)
        rw [ite_eq_left hev, hgcd]
        omega
      · have hodd : n i % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (n i) with h0 | h1
          · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h0)) hev
          · exact h1
        have hgcd : Nat.gcd (n i) 2 = 1 := by
          rw [Nat.gcd_comm, Nat.gcd_rec, hodd]
          rfl
        rw [ite_eq_right hev, hgcd]
        omega
    have hsum_add :
        (∑ i : Fin (m' + 1), (n i - Nat.gcd (n i) 2 + 1)) +
          (Finset.univ.filter fun i : Fin (m' + 1) ↦ Even (n i)).card =
        ∑ i : Fin (m' + 1), n i := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    exact Nat.eq_sub_of_add_eq hsum_add

end BlockDiagRanks

/-! ### Joint non-vacuity verification -/

section NonVacuity

/-- Concrete non-vacuity witness on a two-block `2`-regular circulant block diagonal matrix of
block sizes `(4, 3)` over `ℚ`: verifies `2`-regularity, distinct complement rows and columns,
complement rank equality `rank = 6`, and strict separation `rank = 3 < 4 = binaryRank` on the
`4 × 4` block `circulantZeros ℚ 4 2`. -/
theorem circulantBlockDiag_fin2_rat_witness :
    let n : Fin 2 → ℕ := fun i ↦ if i = 0 then 4 else 3
    let M := circulantBlockDiag ℚ (fun _ ↦ 2) n
    M.IsZeroOneRegular 2 ∧
      Function.Injective M.zoComplement.row ∧
      Function.Injective M.zoComplement.col ∧
      M.rank = 6 ∧
      M.zoComplement.rank = 6 ∧
      (circulantZeros ℚ 4 2).rank = 3 ∧
      (circulantZeros ℚ 4 2).binaryRank = 4 := by
  intro n M
  have hn2 : ∀ i : Fin 2, 2 ≤ n i := fun i ↦ by fin_cases i <;> decide
  have hn_gt : ∀ i : Fin 2, 2 < n i := fun i ↦ by fin_cases i <;> decide
  have hsum : ∑ i : Fin 2, n i = 7 := by decide
  have hev : (Finset.univ.filter fun i : Fin 2 ↦ Even (n i)).card = 1 := by decide
  have hne : ¬ (∑ i : Fin 2, n i = 2 ∧ M = Matrix.of fun _ _ ↦ 1) := by
    rw [hsum]; exact fun h ↦ absurd h.1 (by decide)
  obtain ⟨hrank_eq, hrank_val⟩ := rank_circulantBlockDiag_two (K := ℚ) hn2 hne
  rw [hsum, hev] at hrank_val
  have h4_rank : (circulantZeros ℚ 4 2).rank = 3 := by
    simpa using rank_circulantZeros (K := ℚ) (n := 4) (k := 2) (by decide)
  have h4_bin : (circulantZeros ℚ 4 2).binaryRank = 4 := by
    have hceil : 2 ≤ ⌈(4 : ℝ) / 2⌉₊ := by norm_num
    simpa using binaryRank_circulantZeros_sub (R := ℚ) (n := 4) (k := 2) (by decide) hceil
  exact ⟨isZeroOneRegular_circulantBlockDiag_const hn2,
    row_zoComplement_circulantBlockDiag_const_injective (by decide) hn2 (Or.inr hn_gt),
    col_zoComplement_circulantBlockDiag_const_injective (by decide) hn2 (Or.inr hn_gt),
    hrank_val, hrank_eq.symm.trans hrank_val, h4_rank, h4_bin⟩

end NonVacuity

end Papers.arxiv_2204_08942
