module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas and Arne Winterhof,
   "Quaternary Legendre Pairs", arXiv:2212.10953 (dated 2022-12-21),
   https://arxiv.org/abs/2212.10953. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2212_10953.Defs
public import Papers.arxiv_2212_10953.FourierBalance
public import Papers.arxiv_2212_10953.ListChecker

/-!
# Quaternary and Binary Hadamard Matrices from Quaternary Legendre Pairs

Formalization of the Hadamard matrix constructions from Section 1 and Section 2 of
Ilias S. Kotsireas and Arne Winterhof, *Quaternary Legendre Pairs* (`arXiv:2212.10953`):
binary Hadamard matrices, the `2 × 2` Hadamard matrix and Kronecker closure for quaternary
Hadamard matrices, the circulant block constructions of quaternary Hadamard matrices of order
`2 * ℓ + 2` from normalized odd-length and balanced even-length quaternary Legendre pairs, Cohn's
doubling construction yielding binary Hadamard matrices of order `4 * ℓ + 4`, and the implication
from the quaternary Legendre pair conjecture to the quaternary Hadamard conjecture.

## Main declarations

1. **Binary Hadamard matrices, `2 × 2` witness, and Kronecker closure
   (`Papers.arxiv_2212_10953`)**:
   - `isBinaryHadamard_def`, `isBinaryHadamard_iff`,
     `IsBinaryHadamard.apply_mem`, `IsBinaryHadamard.mul_conjTranspose`,
     `IsBinaryHadamard.isHadamard`, `IsBinaryHadamard.reindex`,
     `IsBinaryHadamard.four_dvd_card`, `IsBinaryHadamard.card_eq_two_or_four_dvd`
     (compatibility API for `IsBinaryHadamard`).
   - `hadamardTwo`, `hadamardTwo_def`, `hadamardTwo_apply`,
     `isQuaternaryHadamard_hadamardTwo`.
   - `IsQuaternaryHadamard.kronecker`, `IsQuaternaryHadamard.kronecker_fin`.
2. **Circulant block constructions and order `2 * ℓ + 2` quaternary Hadamard matrices
   (`Papers.arxiv_2212_10953`)**:
   - `circSeq`, `circSeq_def`, `circSeq_apply`, `circSeq_conj_transpose`,
     `circSeq_mul_comm`.
   - `finTwoSumFinAddEquiv`, `finTwoSumFinAddEquiv_def`,
     `legendreBorder`, `legendreBorder_def`,
     `legendreCore`, `legendreCore_def`,
     `oddLegendreHadamard`, `oddLegendreHadamard_def`,
     `oddLegendreHadamard_apply_equiv`,
     `evenLegendreHadamard`, `evenLegendreHadamard_def`,
     `evenLegendreHadamard_apply_equiv`.
   - `isQuaternaryHadamard_oddLegendreHadamard`,
     `isQuaternaryHadamard_oddLegendreHadamard_three`,
     `isQuaternaryHadamard_evenLegendreHadamard`,
     `exists_isQuaternaryHadamard_of_isLegendrePair`,
     `isQuaternaryHadamard_evenLegendreHadamard_exTwo`.
3. **Cohn's doubling construction and conjecture implication (`Papers.arxiv_2212_10953`)**:
   - `cohnEntry`, `cohnEntry_def`, `cohnFinEquiv`,
     `cohnFinEquiv_def`, `cohnFinEquiv_apply`,
     `cohnBinaryHadamard`, `cohnBinaryHadamard_def`,
     `cohnBinaryHadamard_apply_equiv`, `isBinaryHadamard_cohnBinaryHadamard`,
     `isBinaryHadamard_cohnBinaryHadamard_hadamardTwo`,
     `exists_isBinaryHadamard_of_isLegendrePair`,
     `quaternaryHadamardConjecture_of_quaternaryLegendrePairConjecture`.

## Source correspondence

- `main.tex` (`arXiv:2212.10953`, Sections 1–2):
  - Line 81: `IsBinaryHadamard`, `IsBinaryHadamard.four_dvd_card`,
    `IsBinaryHadamard.card_eq_two_or_four_dvd`.
  - Lines 104–106: `hadamardTwo`, `isQuaternaryHadamard_hadamardTwo`,
    `IsQuaternaryHadamard.kronecker`.
  - Line 118: `quaternaryHadamardConjecture_of_quaternaryLegendrePairConjecture`.
  - Lines 158–164: `seqToFin`, `circSeq`, `circSeq_conj_transpose`, `circSeq_mul_comm`.
  - Lines 166–180: `oddLegendreHadamard`,
    `isQuaternaryHadamard_oddLegendreHadamard` (dropping the redundant `Odd ℓ` binder,
    which follows from `IsQuaternarySeq A` and `∑ j, A j = 1`),
    `isQuaternaryHadamard_oddLegendreHadamard_three`.
  - Lines 182–195: `evenLegendreHadamard`,
    `isQuaternaryHadamard_evenLegendreHadamard` (dropping the redundant `Even ℓ` binder,
    which follows from `IsQuaternarySeq A` and `∑ j, A j = 0`),
    `exists_isQuaternaryHadamard_of_isLegendrePair`,
    `isQuaternaryHadamard_evenLegendreHadamard_exTwo`.
  - Lines 204–205: `cohnEntry`, `cohnBinaryHadamard`,
    `isBinaryHadamard_cohnBinaryHadamard`,
    `isBinaryHadamard_cohnBinaryHadamard_hadamardTwo`,
    `exists_isBinaryHadamard_of_isLegendrePair`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod Matrix
open scoped BigOperators ComplexConjugate Kronecker

/-! ### Binary Hadamard Matrices, `2 × 2` Witness, and Kronecker Closure -/

section BinaryAndKronecker

/-- Definitional equality for `IsBinaryHadamard`. -/
theorem isBinaryHadamard_def {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) :
    IsBinaryHadamard H =
      ((∀ i j : n, H i j = 1 ∨ H i j = -1) ∧ H.IsHadamard) :=
  Combinatorics.isBinaryHadamard_def H

/-- Characterization of `IsBinaryHadamard`. -/
theorem isBinaryHadamard_iff {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) :
    IsBinaryHadamard H ↔
      (∀ i j : n, H i j = 1 ∨ H i j = -1) ∧
        H * Hᴴ = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) :=
  Combinatorics.isBinaryHadamard_iff_mul_conjTranspose

/-- Every entry of a binary Hadamard matrix equals `1` or `-1`. -/
theorem IsBinaryHadamard.apply_mem {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsBinaryHadamard H) (i j : n) :
    H i j = 1 ∨ H i j = -1 :=
  Combinatorics.IsBinaryHadamard.apply_eq hH i j

/-- Row orthogonality `H * Hᴴ = (Fintype.card n : ℝ) • 1` of a binary Hadamard matrix. -/
theorem IsBinaryHadamard.mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsBinaryHadamard H) :
    H * Hᴴ = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) :=
  (Combinatorics.IsBinaryHadamard.isHadamard hH).mul_conjTranspose

/-- Every binary Hadamard matrix is a Mathlib `Matrix.IsHadamard` matrix. -/
theorem IsBinaryHadamard.isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsBinaryHadamard H) : H.IsHadamard :=
  Combinatorics.IsBinaryHadamard.isHadamard hH

/-- Reindexing the rows and columns of a binary Hadamard matrix preserves `IsBinaryHadamard`. -/
theorem IsBinaryHadamard.reindex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e₁ e₂ : m ≃ n) {H : Matrix m m ℝ}
    (hH : IsBinaryHadamard H) : IsBinaryHadamard (Matrix.reindex e₁ e₂ H) :=
  Combinatorics.IsBinaryHadamard.reindex e₁ e₂ hH

/-- Any binary Hadamard matrix of order strictly greater than `2` has order divisible by `4`. -/
theorem IsBinaryHadamard.four_dvd_card {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsBinaryHadamard H) (hn : 2 < Fintype.card n) :
    4 ∣ Fintype.card n := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  rcases Combinatorics.IsBinaryHadamard.card_eq_one_or_two_or_four_dvd hH with h1 | h2 | h4
  · omega
  · omega
  · exact h4

/-- Any binary Hadamard matrix of order strictly greater than `1` has order `2` or divisible by
`4`. -/
theorem IsBinaryHadamard.card_eq_two_or_four_dvd {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsBinaryHadamard H) (hn : 1 < Fintype.card n) :
    Fintype.card n = 2 ∨ 4 ∣ Fintype.card n := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  rcases Combinatorics.IsBinaryHadamard.card_eq_one_or_two_or_four_dvd hH with h1 | h2 | h4
  · omega
  · exact Or.inl h2
  · exact Or.inr h4

/-- The standard `2 × 2` Hadamard matrix `![![1, 1], ![1, -1]]` over `ℂ`. -/
@[expose] def hadamardTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1], ![1, -1]]

/-- Definitional equality for `hadamardTwo`. -/
theorem hadamardTwo_def : hadamardTwo = Matrix.of ![![1, 1], ![1, -1]] := rfl

/-- Entrywise evaluation of `hadamardTwo`. -/
@[simp, grind =]
theorem hadamardTwo_apply (i j : Fin 2) :
    hadamardTwo i j = if i = 1 ∧ j = 1 then -1 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [hadamardTwo_def]

/-- `hadamardTwo` is a quaternary Hadamard matrix of order `2`. -/
theorem isQuaternaryHadamard_hadamardTwo : Matrix.IsQuaternaryHadamard hadamardTwo := by
  rw [Matrix.isQuaternaryHadamard_iff]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    norm_num

/-- The Kronecker product of two quaternary Hadamard matrices is a quaternary Hadamard matrix. -/
theorem IsQuaternaryHadamard.kronecker {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] {H₁ : Matrix n₁ n₁ ℂ} {H₂ : Matrix n₂ n₂ ℂ}
    (h₁ : Matrix.IsQuaternaryHadamard H₁) (h₂ : Matrix.IsQuaternaryHadamard H₂) :
    Matrix.IsQuaternaryHadamard (H₁ ⊗ₖ H₂) := by
  rw [Matrix.isQuaternaryHadamard_iff]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hm₁ := (Matrix.isQuaternaryHadamard_iff.mp h₁).1 i.1 j.1
    have hm₂ := (Matrix.isQuaternaryHadamard_iff.mp h₂).1 i.2 j.2
    rw [Matrix.isQuaternaryEntry_iff] at hm₁ hm₂ ⊢
    rcases hm₁ with h1 | h1 | h1 | h1 <;> rcases hm₂ with h2 | h2 | h2 | h2 <;>
      simp [h1, h2]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (Matrix.isQuaternaryHadamard_iff.mp h₁).2,
      (Matrix.isQuaternaryHadamard_iff.mp h₂).2, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.one_kronecker_one, Fintype.card_prod, Nat.cast_mul]

/-- The Kronecker product of two `Fin`-indexed quaternary Hadamard matrices, reindexed onto
`Fin (n₁ * n₂)`, is a quaternary Hadamard matrix. -/
theorem IsQuaternaryHadamard.kronecker_fin {n₁ n₂ : ℕ} {H₁ : Matrix (Fin n₁) (Fin n₁) ℂ}
    {H₂ : Matrix (Fin n₂) (Fin n₂) ℂ} (h₁ : Matrix.IsQuaternaryHadamard H₁)
    (h₂ : Matrix.IsQuaternaryHadamard H₂) :
    Matrix.IsQuaternaryHadamard
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (H₁ ⊗ₖ H₂)) :=
  (IsQuaternaryHadamard.kronecker h₁ h₂).reindex finProdFinEquiv finProdFinEquiv

end BinaryAndKronecker

/-! ### Circulant Block Constructions and Theorem 1 (`2 * ℓ + 2`) -/

section LegendreHadamard

/-- The `ℓ × ℓ` row-circulant matrix `C(A)` associated to a periodic sequence `A : ZMod ℓ → ℂ`,
whose `(i, j)`-entry is `A ((j.1 : ZMod ℓ) - (i.1 : ZMod ℓ))`. -/
@[expose] def circSeq {ℓ : ℕ} (A : ZMod ℓ → ℂ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  Matrix.rowCirculant (seqToFin A)

/-- Definitional unfolding of `circSeq`. -/
theorem circSeq_def {ℓ : ℕ} (A : ZMod ℓ → ℂ) :
    circSeq A = Matrix.rowCirculant (seqToFin A) := rfl

private lemma fin_sub_cast_zmod {ℓ : ℕ} (i j : Fin ℓ) :
    (((j - i : Fin ℓ).1 : ℕ) : ZMod ℓ) = (j.1 : ZMod ℓ) - (i.1 : ZMod ℓ) := by
  rw [Fin.val_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub i.isLt.le, ZMod.natCast_self]
  ring

/-- Entrywise evaluation of `circSeq`:
`(circSeq A) i j = A ((j.1 : ZMod ℓ) - (i.1 : ZMod ℓ))`. -/
@[simp, grind =]
theorem circSeq_apply {ℓ : ℕ} (A : ZMod ℓ → ℂ) (i j : Fin ℓ) :
    circSeq A i j = A ((j.1 : ZMod ℓ) - (i.1 : ZMod ℓ)) := by
  rw [circSeq_def, Matrix.rowCirculant_apply, seqToFin_apply, fin_sub_cast_zmod]

/-- Transposing `circSeq` of the entrywise conjugate sequence recovers the conjugate transpose:
`(circSeq (fun j ↦ star (B j)))ᵀ = (circSeq B)ᴴ`. -/
theorem circSeq_conj_transpose {ℓ : ℕ} (B : ZMod ℓ → ℂ) :
    (circSeq (fun j ↦ star (B j)))ᵀ = (circSeq B)ᴴ := by
  ext i j
  simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, circSeq_apply]

/-- Row-circulant matrices associated to periodic sequences commute:
`circSeq A * circSeq B = circSeq B * circSeq A`. -/
theorem circSeq_mul_comm {ℓ : ℕ} (A B : ZMod ℓ → ℂ) :
    circSeq A * circSeq B = circSeq B * circSeq A := by
  rw [circSeq_def A, circSeq_def B, Matrix.rowCirculant_mul_comm]

private def finEquivZMod (ℓ : ℕ) [NeZero ℓ] : Fin ℓ ≃ ZMod ℓ where
  toFun j := (j.1 : ZMod ℓ)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma circSeq_mul_conjTranspose_apply {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (i j : Fin ℓ) :
    (circSeq A * (circSeq A)ᴴ) i j = paf A ((i.1 : ZMod ℓ) - (j.1 : ZMod ℓ)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, circSeq_apply, paf_def]
  refine Fintype.sum_equiv ((finEquivZMod ℓ).trans (Equiv.subRight (i.1 : ZMod ℓ))) _ _
    fun k ↦ ?_
  have hk : (finEquivZMod ℓ).trans (Equiv.subRight (i.1 : ZMod ℓ)) k =
      (k.1 : ZMod ℓ) - (i.1 : ZMod ℓ) := rfl
  have harg : (k.1 : ZMod ℓ) - (j.1 : ZMod ℓ) =
      (k.1 : ZMod ℓ) - (i.1 : ZMod ℓ) + ((i.1 : ZMod ℓ) - (j.1 : ZMod ℓ)) := by ring
  rw [hk, harg]

private lemma conjTranspose_mul_circSeq_apply {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (i j : Fin ℓ) :
    ((circSeq A)ᴴ * circSeq A) i j = paf A ((i.1 : ZMod ℓ) - (j.1 : ZMod ℓ)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, circSeq_apply, paf_def]
  refine Fintype.sum_equiv ((finEquivZMod ℓ).trans (Equiv.subLeft (j.1 : ZMod ℓ))) _ _
    fun k ↦ ?_
  have hk : (finEquivZMod ℓ).trans (Equiv.subLeft (j.1 : ZMod ℓ)) k =
      (j.1 : ZMod ℓ) - (k.1 : ZMod ℓ) := rfl
  have harg : (i.1 : ZMod ℓ) - (k.1 : ZMod ℓ) =
      (j.1 : ZMod ℓ) - (k.1 : ZMod ℓ) + ((i.1 : ZMod ℓ) - (j.1 : ZMod ℓ)) := by ring
  rw [hk, mul_comm, harg]

private lemma sum_row_circSeq {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (i : Fin ℓ) :
    ∑ j : Fin ℓ, circSeq A i j = ∑ t : ZMod ℓ, A t := by
  simp only [circSeq_apply]
  exact Fintype.sum_equiv ((finEquivZMod ℓ).trans (Equiv.subRight (i.1 : ZMod ℓ))) _ _
    fun _ ↦ rfl

private lemma sum_col_circSeq {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (j : Fin ℓ) :
    ∑ i : Fin ℓ, circSeq A i j = ∑ t : ZMod ℓ, A t := by
  simp only [circSeq_apply]
  exact Fintype.sum_equiv ((finEquivZMod ℓ).trans (Equiv.subLeft (j.1 : ZMod ℓ))) _ _
    fun _ ↦ rfl

/-- Order-preserving canonical equivalence `Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ) ≃ Fin (2 * ℓ + 2)` placing
the two border indices at `0, 1`, the first `ℓ`-block at `2 .. ℓ + 1`, and the second `ℓ`-block at
`ℓ + 2 .. 2 * ℓ + 1`. -/
@[expose] def finTwoSumFinAddEquiv (ℓ : ℕ) : Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ) ≃ Fin (2 * ℓ + 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Definitional unfolding of `finTwoSumFinAddEquiv`. -/
theorem finTwoSumFinAddEquiv_def (ℓ : ℕ) :
    finTwoSumFinAddEquiv ℓ =
      (Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by omega))) := rfl

/-- Evaluation of `finTwoSumFinAddEquiv` on the left `Fin 2` summand. -/
@[simp, grind =]
theorem finTwoSumFinAddEquiv_inl (ℓ : ℕ) (i : Fin 2) :
    finTwoSumFinAddEquiv ℓ (Sum.inl i) = ⟨i.1, by omega⟩ := by
  ext
  simp [finTwoSumFinAddEquiv_def]

/-- Evaluation of `finTwoSumFinAddEquiv` on the middle `Fin ℓ` summand. -/
@[simp, grind =]
theorem finTwoSumFinAddEquiv_inr_inl (ℓ : ℕ) (i : Fin ℓ) :
    finTwoSumFinAddEquiv ℓ (Sum.inr (Sum.inl i)) = ⟨2 + i.1, by omega⟩ := by
  ext
  simp [finTwoSumFinAddEquiv_def]

/-- Evaluation of `finTwoSumFinAddEquiv` on the right `Fin ℓ` summand. -/
@[simp, grind =]
theorem finTwoSumFinAddEquiv_inr_inr (ℓ : ℕ) (i : Fin ℓ) :
    finTwoSumFinAddEquiv ℓ (Sum.inr (Sum.inr i)) = ⟨2 + ℓ + i.1, by omega⟩ := by
  ext
  simp [finTwoSumFinAddEquiv_def]
  omega

/-- Inverse evaluation of `finTwoSumFinAddEquiv` at index `0`. -/
@[simp, grind =]
theorem finTwoSumFinAddEquiv_symm_zero (ℓ : ℕ) :
    (finTwoSumFinAddEquiv ℓ).symm 0 = Sum.inl 0 := by
  rw [Equiv.symm_apply_eq]
  ext
  simp

/-- Inverse evaluation of `finTwoSumFinAddEquiv` at index `1`. -/
@[simp, grind =]
theorem finTwoSumFinAddEquiv_symm_one (ℓ : ℕ) :
    (finTwoSumFinAddEquiv ℓ).symm 1 = Sum.inl 1 := by
  rw [Equiv.symm_apply_eq]
  ext
  simp

/-- Inverse evaluation of `finTwoSumFinAddEquiv` on the middle `Fin ℓ` block. -/
theorem finTwoSumFinAddEquiv_symm_add_two_left (ℓ : ℕ) (i : Fin ℓ) :
    (finTwoSumFinAddEquiv ℓ).symm ⟨2 + i.1, by omega⟩ = Sum.inr (Sum.inl i) := by
  rw [Equiv.symm_apply_eq]
  exact (finTwoSumFinAddEquiv_inr_inl ℓ i).symm

/-- Inverse evaluation of `finTwoSumFinAddEquiv` on the right `Fin ℓ` block. -/
theorem finTwoSumFinAddEquiv_symm_add_two_right (ℓ : ℕ) (i : Fin ℓ) :
    (finTwoSumFinAddEquiv ℓ).symm ⟨2 + ℓ + i.1, by omega⟩ = Sum.inr (Sum.inr i) := by
  rw [Equiv.symm_apply_eq]
  exact (finTwoSumFinAddEquiv_inr_inr ℓ i).symm

/-- The `2 × (ℓ + ℓ)` border block `[1 ⋯ 1 | 1 ⋯ 1; 1 ⋯ 1 | -1 ⋯ -1]` used in the Hadamard
construction from quaternary Legendre pairs. -/
@[expose] def legendreBorder (ℓ : ℕ) : Matrix (Fin 2) (Fin ℓ ⊕ Fin ℓ) ℂ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl _ => 1
    | Sum.inr _ => if r = 0 then 1 else -1

/-- Definitional unfolding of `legendreBorder`. -/
theorem legendreBorder_def (ℓ : ℕ) :
    legendreBorder ℓ = Matrix.of fun r c ↦ match c with
      | Sum.inl _ => 1
      | Sum.inr _ => if r = 0 then 1 else -1 := rfl

/-- Left-half evaluation of `legendreBorder`. -/
@[simp, grind =]
theorem legendreBorder_apply_inl (ℓ : ℕ) (r : Fin 2) (j : Fin ℓ) :
    legendreBorder ℓ r (Sum.inl j) = 1 := rfl

/-- Right-half evaluation of `legendreBorder`. -/
@[simp, grind =]
theorem legendreBorder_apply_inr (ℓ : ℕ) (r : Fin 2) (j : Fin ℓ) :
    legendreBorder ℓ r (Sum.inr j) = if r = 0 then 1 else -1 := rfl

/-- The `(ℓ + ℓ) × (ℓ + ℓ)` circulant core block
`[[C(A), C(B)], [C(B^*)ᵀ, -C(A^*)ᵀ]]` used in the Hadamard construction from quaternary
Legendre pairs. -/
@[expose] def legendreCore {ℓ : ℕ} (A B : ZMod ℓ → ℂ) :
    Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℂ :=
  Matrix.fromBlocks (circSeq A) (circSeq B)
    (circSeq (fun j ↦ star (B j)))ᵀ (-(circSeq (fun j ↦ star (A j)))ᵀ)

/-- Definitional unfolding of `legendreCore`. -/
theorem legendreCore_def {ℓ : ℕ} (A B : ZMod ℓ → ℂ) :
    legendreCore A B =
      Matrix.fromBlocks (circSeq A) (circSeq B)
        (circSeq (fun j ↦ star (B j)))ᵀ (-(circSeq (fun j ↦ star (A j)))ᵀ) := rfl

/-- Top-left block evaluation of `legendreCore`. -/
@[simp, grind =]
theorem legendreCore_apply_inl_inl {ℓ : ℕ} (A B : ZMod ℓ → ℂ) (i j : Fin ℓ) :
    legendreCore A B (Sum.inl i) (Sum.inl j) = circSeq A i j := rfl

/-- Top-right block evaluation of `legendreCore`. -/
@[simp, grind =]
theorem legendreCore_apply_inl_inr {ℓ : ℕ} (A B : ZMod ℓ → ℂ) (i j : Fin ℓ) :
    legendreCore A B (Sum.inl i) (Sum.inr j) = circSeq B i j := rfl

/-- Bottom-left block evaluation of `legendreCore`. -/
@[simp, grind =]
theorem legendreCore_apply_inr_inl {ℓ : ℕ} (A B : ZMod ℓ → ℂ) (i j : Fin ℓ) :
    legendreCore A B (Sum.inr i) (Sum.inl j) = (circSeq B)ᴴ i j := by
  rw [legendreCore_def, Matrix.fromBlocks_apply₂₁, circSeq_conj_transpose]

/-- Bottom-right block evaluation of `legendreCore`. -/
@[simp, grind =]
theorem legendreCore_apply_inr_inr {ℓ : ℕ} (A B : ZMod ℓ → ℂ) (i j : Fin ℓ) :
    legendreCore A B (Sum.inr i) (Sum.inr j) = -(circSeq A)ᴴ i j := by
  rw [legendreCore_def, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, circSeq_conj_transpose]

private lemma legendreCore_mem_quat {ℓ : ℕ} (A B : ZMod ℓ → ℂ)
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (i j : Fin ℓ ⊕ Fin ℓ) :
    Matrix.IsQuaternaryEntry (legendreCore A B i j) := by
  rw [Matrix.isQuaternaryEntry_iff]
  have hmem_of : ∀ (S : ZMod ℓ → ℂ), IsQuaternarySeq S → ∀ x : ZMod ℓ,
      S x = -Complex.I ∨ S x = -1 ∨ S x = 1 ∨ S x = Complex.I := by
    intro S hS x
    rcases hS x with h | h | h | h <;> simp [h]
  rcases i with i | i <;> rcases j with j | j
  · exact hmem_of A hA _
  · exact hmem_of B hB _
  · simpa [legendreCore_def, circSeq_conj_transpose] using hmem_of _ hB.star _
  · have hz := hmem_of _ hA.star ((i.1 : ZMod ℓ) - (j.1 : ZMod ℓ))
    simp only [legendreCore_def, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
      circSeq_conj_transpose, Matrix.conjTranspose_apply, circSeq_apply]
    rcases hz with hz | hz | hz | hz <;> simp [hz]

private lemma legendreBorder_mem_quat (ℓ : ℕ) (i : Fin 2) (j : Fin ℓ ⊕ Fin ℓ) :
    Matrix.IsQuaternaryEntry (legendreBorder ℓ i j) := by
  rw [Matrix.isQuaternaryEntry_iff]
  rcases j with j | j
  · simp
  · fin_cases i <;> simp

private lemma legendreBorder_mul_core_conjTranspose {ℓ : ℕ} [NeZero ℓ]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (A B : ZMod ℓ → ℂ)
    (h0 : U 0 0 + U 0 1 + (star (∑ j : ZMod ℓ, A j) + star (∑ j : ZMod ℓ, B j)) = 0)
    (h1 : U 0 0 - U 0 1 + ((∑ j : ZMod ℓ, B j) - (∑ j : ZMod ℓ, A j)) = 0)
    (h2 : U 1 0 + U 1 1 + (star (∑ j : ZMod ℓ, A j) - star (∑ j : ZMod ℓ, B j)) = 0)
    (h3 : U 1 0 - U 1 1 + ((∑ j : ZMod ℓ, B j) + (∑ j : ZMod ℓ, A j)) = 0) :
    U * legendreBorder ℓ + legendreBorder ℓ * (legendreCore A B)ᴴ = 0 := by
  let R := legendreBorder ℓ
  let M := legendreCore A B
  have hRMH_left (r : Fin 2) (j : Fin ℓ) :
      (R * Mᴴ) r (Sum.inl j) =
        (if r = 0 then star (∑ t : ZMod ℓ, A t) + star (∑ t : ZMod ℓ, B t)
          else star (∑ t : ZMod ℓ, A t) - star (∑ t : ZMod ℓ, B t)) := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply, R,
      legendreBorder_apply_inl, legendreBorder_apply_inr, M, legendreCore_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    rcases hr with rfl | rfl
    · simp only [↓reduceIte, one_mul, ← star_sum]
      rw [sum_row_circSeq A j, sum_row_circSeq B j]
    · simp only [h10, ↓reduceIte, one_mul, neg_one_mul, Finset.sum_neg_distrib,
        ← sub_eq_add_neg, ← star_sum]
      rw [sum_row_circSeq A j, sum_row_circSeq B j]
  have hRMH_right (r : Fin 2) (j : Fin ℓ) :
      (R * Mᴴ) r (Sum.inr j) =
        (if r = 0 then (∑ t : ZMod ℓ, B t) - (∑ t : ZMod ℓ, A t)
          else (∑ t : ZMod ℓ, B t) + (∑ t : ZMod ℓ, A t)) := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply, R,
      legendreBorder_apply_inl, legendreBorder_apply_inr, M, legendreCore_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
      circSeq_conj_transpose, Matrix.conjTranspose_apply, star_neg, star_star]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    rcases hr with rfl | rfl
    · simp only [↓reduceIte, one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rw [sum_col_circSeq B j, sum_col_circSeq A j]
    · simp only [h10, ↓reduceIte, one_mul, neg_one_mul, neg_neg]
      rw [sum_col_circSeq B j, sum_col_circSeq A j]
  ext r c
  simp only [Matrix.add_apply, Matrix.zero_apply]
  rcases c with j | j
  · have hUR : (U * R) r (Sum.inl j) = U r 0 + U r 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, R]
    rw [hUR, hRMH_left r j]
    fin_cases r
    · simpa using h0
    · simpa using h2
  · have hUR : (U * R) r (Sum.inr j) = U r 0 - U r 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, R, sub_eq_add_neg]
    rw [hUR, hRMH_right r j]
    fin_cases r
    · simpa using h1
    · simpa using h3

private lemma legendreBorder_gram_add_core_gram {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → ℂ)
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) :
    (legendreBorder ℓ)ᴴ * legendreBorder ℓ + legendreCore A B * (legendreCore A B)ᴴ =
      (2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℂ) := by
  let R := legendreBorder ℓ
  let M := legendreCore A B
  have hRHR : Rᴴ * R =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin ℓ ↦ (2 : ℂ)) 0 0
        (Matrix.of fun _ _ : Fin ℓ ↦ (2 : ℂ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, R]
    norm_num
  have hMMH : M * Mᴴ =
      Matrix.fromBlocks
        (circSeq A * (circSeq A)ᴴ + circSeq B * (circSeq B)ᴴ) 0 0
        ((circSeq B)ᴴ * circSeq B + (circSeq A)ᴴ * circSeq A) := by
    have hM_eq : M =
        Matrix.fromBlocks (circSeq A) (circSeq B) (circSeq B)ᴴ (-(circSeq A)ᴴ) := by
      rw [show M = legendreCore A B from rfl, legendreCore_def,
        circSeq_conj_transpose B, circSeq_conj_transpose A]
    have hMH_eq : Mᴴ =
        Matrix.fromBlocks (circSeq A)ᴴ (circSeq B) (circSeq B)ᴴ (-circSeq A) := by
      rw [hM_eq, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose]
    rw [congrArg₂ (· * ·) hM_eq hMH_eq, Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.mul_neg]
      rw [circSeq_def A, circSeq_def B, Matrix.rowCirculant_mul_comm]
      simp
    · simp only [Matrix.neg_mul]
      have hcomm : circSeq A * circSeq B = circSeq B * circSeq A := by
        rw [circSeq_def A, circSeq_def B, Matrix.rowCirculant_mul_comm]
      have hcommH := congrArg Matrix.conjTranspose hcomm
      simp only [Matrix.conjTranspose_mul] at hcommH
      rw [hcommH]
      simp
    · simp
  have hdiag_block :
      Matrix.of (fun _ _ : Fin ℓ ↦ (2 : ℂ)) +
          (circSeq A * (circSeq A)ᴴ + circSeq B * (circSeq B)ᴴ) =
        (2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, circSeq_mul_conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, hA.paf_zero, hB.paf_zero, ↓reduceIte, mul_one]
      ring
    · have hne : (i.1 : ZMod ℓ) - (j.1 : ZMod ℓ) ≠ 0 := fun hzero ↦
        hij ((finEquivZMod ℓ).injective (sub_eq_zero.mp hzero))
      have hpaf := (isLegendrePair_iff_forall_ne_zero A B).mp hAB _ hne
      simp only [hij, ↓reduceIte, mul_zero, hpaf]
      ring
  have hdiag_block2 :
      Matrix.of (fun _ _ : Fin ℓ ↦ (2 : ℂ)) +
          ((circSeq B)ᴴ * circSeq B + (circSeq A)ᴴ * circSeq A) =
        (2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, conjTranspose_mul_circSeq_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, hA.paf_zero, hB.paf_zero, ↓reduceIte, mul_one]
      ring
    · have hne : (i.1 : ZMod ℓ) - (j.1 : ZMod ℓ) ≠ 0 := fun hzero ↦
        hij ((finEquivZMod ℓ).injective (sub_eq_zero.mp hzero))
      have hpaf := (isLegendrePair_iff_forall_ne_zero A B).mp hAB _ hne
      simp only [hij, ↓reduceIte, mul_zero]
      rw [add_comm (paf B _) (paf A _), hpaf]
      ring
  calc
    Rᴴ * R + M * Mᴴ =
        Matrix.fromBlocks ((2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)) 0 0
          ((2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ)) := by
      rw [hRHR, hMMH, Matrix.fromBlocks_add, add_zero, hdiag_block, hdiag_block2]
    _ = (2 * (ℓ : ℂ) + 2) • Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) 0 0 1 := by
      rw [Matrix.fromBlocks_smul, smul_zero]
    _ = (2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℂ) := by
      rw [Matrix.fromBlocks_one]

private lemma isQuaternaryHadamard_legendreBlock {ℓ : ℕ} [NeZero ℓ]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (A B : ZMod ℓ → ℂ)
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B)
    (hU_mem : ∀ i j : Fin 2, Matrix.IsQuaternaryEntry (U i j))
    (hU_orth : U * Uᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (h0 : U 0 0 + U 0 1 + (star (∑ j : ZMod ℓ, A j) + star (∑ j : ZMod ℓ, B j)) = 0)
    (h1 : U 0 0 - U 0 1 + ((∑ j : ZMod ℓ, B j) - (∑ j : ZMod ℓ, A j)) = 0)
    (h2 : U 1 0 + U 1 1 + (star (∑ j : ZMod ℓ, A j) - star (∑ j : ZMod ℓ, B j)) = 0)
    (h3 : U 1 0 - U 1 1 + ((∑ j : ZMod ℓ, B j) + (∑ j : ZMod ℓ, A j)) = 0) :
    Matrix.IsQuaternaryHadamard
      (Matrix.fromBlocks U (legendreBorder ℓ) (legendreBorder ℓ)ᴴ (legendreCore A B)) := by
  let R := legendreBorder ℓ
  let M := legendreCore A B
  have hmem : ∀ i j : Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ),
      Matrix.IsQuaternaryEntry (Matrix.fromBlocks U R Rᴴ M i j) := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact hU_mem i j
    · exact legendreBorder_mem_quat ℓ i j
    · exact (legendreBorder_mem_quat ℓ j i).star
    · exact legendreCore_mem_quat A B hA hB i j
  have hRRH : R * Rᴴ = (2 * (ℓ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, R,
      legendreBorder_apply_inl, legendreBorder_apply_inr, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    fin_cases r₁ <;> fin_cases r₂ <;> simp <;> ring
  have hUR_RMH : U * R + R * Mᴴ = 0 :=
    legendreBorder_mul_core_conjTranspose U A B h0 h1 h2 h3
  have hRHUH_MRH : Rᴴ * Uᴴ + M * Rᴴ = 0 := by
    have hconj := congrArg Matrix.conjTranspose hUR_RMH
    simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul] using hconj
  have hRHR_MMH :
      Rᴴ * R + M * Mᴴ = (2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℂ) :=
    legendreBorder_gram_add_core_gram A B hA hB hAB
  rw [Matrix.isQuaternaryHadamard_iff]
  refine ⟨hmem, ?_⟩
  have hcard : (Fintype.card (Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ)) : ℂ) = 2 * (ℓ : ℂ) + 2 := by
    simp; ring
  have h2l : (2 : ℂ) + 2 * (ℓ : ℂ) = 2 * (ℓ : ℂ) + 2 := add_comm _ _
  calc
    Matrix.fromBlocks U R Rᴴ M * (Matrix.fromBlocks U R Rᴴ M)ᴴ
        = Matrix.fromBlocks ((2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
            ((2 * (ℓ : ℂ) + 2) • (1 : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℂ)) := by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.fromBlocks_multiply, hUR_RMH, hRHUH_MRH, hRHR_MMH, hU_orth, hRRH, ← add_smul, h2l]
    _ = (2 * (ℓ : ℂ) + 2) •
          Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
            (1 : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) ℂ) := by
      rw [Matrix.fromBlocks_smul, smul_zero, smul_zero]
    _ = (Fintype.card (Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ)) : ℂ) •
          (1 : Matrix (Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ)) (Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ)) ℂ) := by
      rw [Matrix.fromBlocks_one, hcard]

/-- The `(2 * ℓ + 2) × (2 * ℓ + 2)` complex matrix constructed from a normalized odd-length-type
quaternary Legendre pair `(A, B)` with `∑ j, A j = 1` and `∑ j, B j = 1`. -/
@[expose] def oddLegendreHadamard {ℓ : ℕ} (A B : ZMod ℓ → ℂ) :
    Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ :=
  Matrix.reindex (finTwoSumFinAddEquiv ℓ) (finTwoSumFinAddEquiv ℓ)
    (Matrix.fromBlocks (Matrix.of ![![-1, -1], ![-1, 1]])
      (legendreBorder ℓ) (legendreBorder ℓ)ᴴ (legendreCore A B))

/-- Definitional unfolding of `oddLegendreHadamard`. -/
theorem oddLegendreHadamard_def {ℓ : ℕ} (A B : ZMod ℓ → ℂ) :
    oddLegendreHadamard A B =
      Matrix.reindex (finTwoSumFinAddEquiv ℓ) (finTwoSumFinAddEquiv ℓ)
        (Matrix.fromBlocks (Matrix.of ![![-1, -1], ![-1, 1]])
          (legendreBorder ℓ) (legendreBorder ℓ)ᴴ (legendreCore A B)) := rfl

/-- Block-coordinate evaluation of `oddLegendreHadamard`. -/
theorem oddLegendreHadamard_apply_equiv {ℓ : ℕ} (A B : ZMod ℓ → ℂ)
    (x y : Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ)) :
    oddLegendreHadamard A B (finTwoSumFinAddEquiv ℓ x) (finTwoSumFinAddEquiv ℓ y) =
      Matrix.fromBlocks (Matrix.of ![![-1, -1], ![-1, 1]])
        (legendreBorder ℓ) (legendreBorder ℓ)ᴴ (legendreCore A B) x y := by
  simp [oddLegendreHadamard_def]

/-- The `(2 * ℓ + 2) × (2 * ℓ + 2)` complex matrix constructed from a balanced even-length-type
quaternary Legendre pair `(A, B)` with `∑ j, A j = 0` and `∑ j, B j = 1 + Complex.I`. -/
@[expose] def evenLegendreHadamard {ℓ : ℕ} (A B : ZMod ℓ → ℂ) :
    Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ :=
  Matrix.reindex (finTwoSumFinAddEquiv ℓ) (finTwoSumFinAddEquiv ℓ)
    (Matrix.fromBlocks (Matrix.of ![![-1, Complex.I], ![-Complex.I, 1]])
      (legendreBorder ℓ) (legendreBorder ℓ)ᴴ (legendreCore A B))

/-- Definitional unfolding of `evenLegendreHadamard`. -/
theorem evenLegendreHadamard_def {ℓ : ℕ} (A B : ZMod ℓ → ℂ) :
    evenLegendreHadamard A B =
      Matrix.reindex (finTwoSumFinAddEquiv ℓ) (finTwoSumFinAddEquiv ℓ)
        (Matrix.fromBlocks (Matrix.of ![![-1, Complex.I], ![-Complex.I, 1]])
          (legendreBorder ℓ) (legendreBorder ℓ)ᴴ (legendreCore A B)) := rfl

/-- Block-coordinate evaluation of `evenLegendreHadamard`. -/
theorem evenLegendreHadamard_apply_equiv {ℓ : ℕ} (A B : ZMod ℓ → ℂ)
    (x y : Fin 2 ⊕ (Fin ℓ ⊕ Fin ℓ)) :
    evenLegendreHadamard A B (finTwoSumFinAddEquiv ℓ x) (finTwoSumFinAddEquiv ℓ y) =
      Matrix.fromBlocks (Matrix.of ![![-1, Complex.I], ![-Complex.I, 1]])
        (legendreBorder ℓ) (legendreBorder ℓ)ᴴ (legendreCore A B) x y := by
  simp [evenLegendreHadamard_def]

/-- **Odd-normalized Legendre–Hadamard construction**: if `(A, B)` is a quaternary Legendre pair of
positive length `ℓ` normalized so that `∑ j, A j = 1` and `∑ j, B j = 1` (which forces `ℓ` to be
odd), then `oddLegendreHadamard A B` is a quaternary Hadamard matrix of order `2 * ℓ + 2`. -/
theorem isQuaternaryHadamard_oddLegendreHadamard {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B)
    (hsumA : ∑ j : ZMod ℓ, A j = 1) (hsumB : ∑ j : ZMod ℓ, B j = 1) :
    Matrix.IsQuaternaryHadamard (oddLegendreHadamard A B) := by
  rw [oddLegendreHadamard_def]
  refine Matrix.IsQuaternaryHadamard.reindex ?_ (finTwoSumFinAddEquiv ℓ) (finTwoSumFinAddEquiv ℓ)
  refine isQuaternaryHadamard_legendreBlock _ A B hA hB hAB ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  · simp [hsumA, hsumB]
  · simp [hsumA, hsumB]
  · simp [hsumA, hsumB]
  · simp [hsumA, hsumB]

/-- Concrete `8 × 8` odd-length sanity witness (`ℓ = 3`): scaling `oddExThreeB` by `-i` yields a
normalized quaternary Legendre pair `(oddExThreeA, B')` with `∑ oddExThreeA = 1`, `∑ B' = 1`,
and a quaternary Hadamard matrix `oddLegendreHadamard oddExThreeA B'`. -/
theorem isQuaternaryHadamard_oddLegendreHadamard_three :
    let B' : ZMod 3 → ℂ := fun j ↦ (-Complex.I) * oddExThreeB j
    IsQuaternarySeq oddExThreeA ∧ IsQuaternarySeq B' ∧ IsLegendrePair oddExThreeA B' ∧
      ∑ j : ZMod 3, oddExThreeA j = 1 ∧ ∑ j : ZMod 3, B' j = 1 ∧
      Matrix.IsQuaternaryHadamard (oddLegendreHadamard oddExThreeA B') := by
  intro B'
  have hB' : IsQuaternarySeq B' :=
    isQuaternarySeq_oddExThreeB.const_mul (Or.inr (Or.inr (Or.inl rfl)))
  have hAB' : IsLegendrePair oddExThreeA B' :=
    isLegendrePair_oddExThree.const_mul_right (by rw [norm_neg, Complex.norm_I])
  have hsumB' : ∑ j : ZMod 3, B' j = 1 := by
    change ∑ j : ZMod 3, (-Complex.I) * oddExThreeB j = 1
    rw [← Finset.mul_sum, sum_oddExThreeB, neg_mul, Complex.I_mul_I, neg_neg]
  exact ⟨isQuaternarySeq_oddExThreeA, hB', hAB', sum_oddExThreeA, hsumB',
    isQuaternaryHadamard_oddLegendreHadamard isQuaternarySeq_oddExThreeA hB' hAB'
      sum_oddExThreeA hsumB'⟩

/-- **Even-balanced Legendre–Hadamard construction**: if `(A, B)` is a quaternary Legendre pair of
positive length `ℓ` balanced so that `∑ j, A j = 0` and `∑ j, B j = 1 + Complex.I` (which forces
`ℓ` to be even), then `evenLegendreHadamard A B` is a quaternary Hadamard matrix of order
`2 * ℓ + 2`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B)
    (hsumA : ∑ j : ZMod ℓ, A j = 0) (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) :
    Matrix.IsQuaternaryHadamard (evenLegendreHadamard A B) := by
  rw [evenLegendreHadamard_def]
  refine Matrix.IsQuaternaryHadamard.reindex ?_ (finTwoSumFinAddEquiv ℓ) (finTwoSumFinAddEquiv ℓ)
  refine isQuaternaryHadamard_legendreBlock _ A B hA hB hAB ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring_nf
  · simp [hsumA, hsumB]; ring
  · simp [hsumA, hsumB]
  · simp [hsumA, hsumB]; ring
  · simp [hsumA, hsumB]; ring

/-- Every quaternary Legendre pair `(A, B)` of positive length `ℓ` yields a quaternary Hadamard
matrix of order `2 * ℓ + 2` via balance normalization and circulant block embedding. -/
theorem exists_isQuaternaryHadamard_of_isLegendrePair {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ, Matrix.IsQuaternaryHadamard H := by
  rcases Nat.even_or_odd ℓ with hℓ | hℓ
  · obtain ⟨A', B', hA', hB', hAB', hsumA, hsumB⟩ := hAB.exists_balanced_of_even hA hB hℓ
    exact ⟨evenLegendreHadamard A' B',
      isQuaternaryHadamard_evenLegendreHadamard hA' hB' hAB' hsumA hsumB⟩
  · obtain ⟨A', B', hA', hB', hAB', hsumA, hsumB⟩ := hAB.exists_normalized_of_odd hA hB hℓ
    exact ⟨oddLegendreHadamard A' B',
      isQuaternaryHadamard_oddLegendreHadamard hA' hB' hAB' hsumA hsumB⟩

/-- Concrete `6 × 6` sanity witness: applying `evenLegendreHadamard` to the `ℓ = 2`
quaternary Legendre pair `(exTwoA, exTwoB)` yields a quaternary Hadamard matrix. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_exTwo :
    Matrix.IsQuaternaryHadamard (evenLegendreHadamard exTwoA exTwoB) := by
  have hsumA : ∑ j : ZMod 2, exTwoA j = 0 := by
    have hsum := sum_ofListSeq_eq (ℓ := 2) (xs := [(1, 0), (-1, 0)]) rfl
    rw [exTwoA_def, hsum]
    have hpair : listPairSum [(1, 0), (-1, 0)] = (0, 0) := rfl
    rw [hpair]
    simp
  have hsumB : ∑ j : ZMod 2, exTwoB j = 1 + Complex.I := by
    have hsum := sum_ofListSeq_eq (ℓ := 2) (xs := [(1, 0), (0, 1)]) rfl
    rw [exTwoB_def, hsum]
    have hpair : listPairSum [(1, 0), (0, 1)] = (1, 1) := rfl
    rw [hpair]
    simp
  exact isQuaternaryHadamard_evenLegendreHadamard
    isQuaternarySeq_exTwoA isQuaternarySeq_exTwoB isLegendrePair_exTwo
    hsumA hsumB

end LegendreHadamard

/-! ### Cohn's 1965 Construction and Conjecture Implication -/

section CohnAndConjecture

/-- Entry of Cohn's `2 × 2` real block replacement for a complex number `z`, mapping
`1 ↦ [[1, 1], [-1, 1]]`, `-1 ↦ [[-1, -1], [1, -1]]`, `i ↦ [[-1, 1], [-1, -1]]`, and
`-i ↦ [[1, -1], [1, 1]]`. -/
@[expose] def cohnEntry (z : ℂ) (a b : Fin 2) : ℝ :=
  if a = 0 then
    if b = 0 then z.re - z.im else z.re + z.im
  else
    if b = 0 then -(z.re + z.im) else z.re - z.im

/-- Definitional unfolding of `cohnEntry`. -/
theorem cohnEntry_def (z : ℂ) (a b : Fin 2) :
    cohnEntry z a b =
      if a = 0 then
        if b = 0 then z.re - z.im else z.re + z.im
      else
        if b = 0 then -(z.re + z.im) else z.re - z.im := rfl

/-- Evaluation of `cohnEntry` at `(0, 0)`. -/
@[simp, grind =]
theorem cohnEntry_zero_zero (z : ℂ) : cohnEntry z 0 0 = z.re - z.im := rfl

/-- Evaluation of `cohnEntry` at `(0, 1)`. -/
@[simp, grind =]
theorem cohnEntry_zero_one (z : ℂ) : cohnEntry z 0 1 = z.re + z.im := rfl

/-- Evaluation of `cohnEntry` at `(1, 0)`. -/
@[simp, grind =]
theorem cohnEntry_one_zero (z : ℂ) : cohnEntry z 1 0 = -(z.re + z.im) := rfl

/-- Evaluation of `cohnEntry` at `(1, 1)`. -/
@[simp, grind =]
theorem cohnEntry_one_one (z : ℂ) : cohnEntry z 1 1 = z.re - z.im := rfl

/-- Canonical product-to-linear equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` used in Cohn's block
replacement. -/
@[expose] def cohnFinEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (mul_comm n 2))

/-- Definitional unfolding of `cohnFinEquiv`. -/
theorem cohnFinEquiv_def (n : ℕ) :
    cohnFinEquiv n = finProdFinEquiv.trans (finCongr (mul_comm n 2)) := rfl

/-- Coordinate evaluation of `cohnFinEquiv`. -/
@[simp, grind =]
theorem cohnFinEquiv_apply (n : ℕ) (i : Fin n) (a : Fin 2) :
    cohnFinEquiv n (i, a) = ⟨a.1 + 2 * i.1, by omega⟩ := by
  ext
  simp [cohnFinEquiv_def]

/-- Cohn's `(2 * n) × (2 * n)` binary matrix constructed from an `n × n` quaternary matrix `H` by
replacing each entry `H i j` with its `2 × 2` real block `cohnEntry (H i j)`. -/
@[expose] def cohnBinaryHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (cohnFinEquiv n) (cohnFinEquiv n)
    (Matrix.of fun ia jb : Fin n × Fin 2 ↦ cohnEntry (H ia.1 jb.1) ia.2 jb.2)

/-- Definitional unfolding of `cohnBinaryHadamard`. -/
theorem cohnBinaryHadamard_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    cohnBinaryHadamard H =
      Matrix.reindex (cohnFinEquiv n) (cohnFinEquiv n)
        (Matrix.of fun ia jb : Fin n × Fin 2 ↦ cohnEntry (H ia.1 jb.1) ia.2 jb.2) := rfl

/-- Block-coordinate evaluation of `cohnBinaryHadamard`. -/
theorem cohnBinaryHadamard_apply_equiv {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) (a b : Fin 2) :
    cohnBinaryHadamard H (cohnFinEquiv n (i, a)) (cohnFinEquiv n (j, b)) =
      cohnEntry (H i j) a b := by
  simp only [cohnBinaryHadamard_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.of_apply]

private lemma cohnEntry_mem_pm_one {z : ℂ}
    (hz : Matrix.IsQuaternaryEntry z) (a b : Fin 2) :
    cohnEntry z a b = 1 ∨ cohnEntry z a b = -1 := by
  rw [Matrix.isQuaternaryEntry_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> fin_cases a <;> fin_cases b <;> norm_num

private lemma sum_cohnEntry_mul (z w : ℂ) (a b : Fin 2) :
    ∑ c : Fin 2, cohnEntry z a c * cohnEntry w b c =
      if a = b then 2 * (z * star w).re
      else if a = 0 then 2 * (z * star w).im
      else -2 * (z * star w).im := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- **Cohn's 1965 doubling theorem**: if `H` is a quaternary Hadamard matrix of order `n`, then
`cohnBinaryHadamard H` is a binary Hadamard matrix of order `2 * n`. -/
theorem isBinaryHadamard_cohnBinaryHadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : Matrix.IsQuaternaryHadamard H) : IsBinaryHadamard (cohnBinaryHadamard H) := by
  rw [cohnBinaryHadamard_def]
  refine IsBinaryHadamard.reindex (cohnFinEquiv n) (cohnFinEquiv n)
    ((isBinaryHadamard_iff _).mpr ⟨?_, ?_⟩)
  · intro ⟨i, a⟩ ⟨j, b⟩
    exact cohnEntry_mem_pm_one ((Matrix.isQuaternaryHadamard_iff.mp hH).1 i j) a b
  · ext ⟨i, a⟩ ⟨k, b⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    have hinner :
        ∑ j : Fin n, ∑ c : Fin 2, cohnEntry (H i j) a c * cohnEntry (H k j) b c =
          if a = b then 2 * ((H * Hᴴ) i k).re
          else if a = 0 then 2 * ((H * Hᴴ) i k).im
          else -2 * ((H * Hᴴ) i k).im := by
      simp_rw [sum_cohnEntry_mul]
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.mul_sum,
          Complex.re_sum, Complex.im_sum]
    rw [hinner, (Matrix.isQuaternaryHadamard_iff.mp hH).2]
    by_cases hik : i = k
    · subst hik
      fin_cases a <;> fin_cases b <;>
        simp [mul_comm (n : ℝ) 2]
    · fin_cases a <;> fin_cases b <;> simp [hik]

/-- Concrete `4 × 4` sanity witness: Cohn's construction applied to `hadamardTwo` yields a
binary Hadamard matrix of order `4`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_hadamardTwo :
    IsBinaryHadamard (cohnBinaryHadamard hadamardTwo) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_hadamardTwo

/-- Every quaternary Legendre pair `(A, B)` of positive length `ℓ` yields a binary Hadamard
matrix of order `4 * ℓ + 4`. -/
theorem exists_isBinaryHadamard_of_isLegendrePair {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) :
    ∃ H : Matrix (Fin (4 * ℓ + 4)) (Fin (4 * ℓ + 4)) ℝ, IsBinaryHadamard H := by
  obtain ⟨H, hH⟩ := exists_isQuaternaryHadamard_of_isLegendrePair hA hB hAB
  have heq : 2 * (2 * ℓ + 2) = 4 * ℓ + 4 := by ring
  exact ⟨Matrix.reindex (finCongr heq) (finCongr heq) (cohnBinaryHadamard H),
    (isBinaryHadamard_cohnBinaryHadamard hH).reindex (finCongr heq) (finCongr heq)⟩

/-- The quaternary Legendre pair conjecture implies the quaternary (complex) Hadamard conjecture:
for every positive even integer `n`, a quaternary Hadamard matrix of order `n` exists. -/
theorem quaternaryHadamardConjecture_of_quaternaryLegendrePairConjecture
    (hconj : QuaternaryLegendrePairConjecture) :
    Matrix.QuaternaryHadamardConjecture := by
  rw [quaternaryHadamardConjecture_iff_pos]
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn_pos hn_even
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn_even
  have hm_pos : 0 < m := by omega
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨hadamardTwo, isQuaternaryHadamard_hadamardTwo⟩
  · rcases Nat.even_or_odd m with hm_even | hm_odd
    · obtain ⟨H, hH⟩ := ih m (by omega) hm_pos hm_even
      exact ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (hadamardTwo ⊗ₖ H),
        IsQuaternaryHadamard.kronecker_fin isQuaternaryHadamard_hadamardTwo hH⟩
    · let ℓ : ℕ := m - 1
      have hℓ_pos : 0 < ℓ := by omega
      have : NeZero ℓ := ⟨hℓ_pos.ne'⟩
      have hℓ_even : Even ℓ := by
        obtain ⟨k, hk⟩ := hm_odd
        refine ⟨k, ?_⟩
        omega
      obtain ⟨A, B, hA, hB, hAB⟩ :=
        (quaternaryLegendrePairConjecture_iff.mp hconj) ℓ hℓ_even
      obtain ⟨H, hH⟩ := exists_isQuaternaryHadamard_of_isLegendrePair hA hB hAB
      have heq : 2 * ℓ + 2 = 2 * m := by omega
      exact ⟨Matrix.reindex (finCongr heq) (finCongr heq) H,
        hH.reindex (finCongr heq) (finCongr heq)⟩

end CohnAndConjecture

end Papers.arxiv_2212_10953
