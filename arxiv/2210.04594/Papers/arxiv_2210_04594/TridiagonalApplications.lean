module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño, "Matrices similar to centrosymmetric
matrices", arXiv:2210.04594 (v1), https://arxiv.org/abs/2210.04594 (published in J. Korean Math.
Soc. 59 (2022), no. 5, 997-1013, DOI: 10.4134/JKMS.j220108). Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric

/-!
# Determinant Factorizations for Periodic and Border-Perturbed Tridiagonal Matrices

This module formalizes Section 3 of Benjamín A. Itzá-Ortiz and Rubén A.
Martínez-Avendaño, "Matrices similar to centrosymmetric matrices" (`arXiv:2210.04594v1`), over an
arbitrary commutative ring `K`:

1. **General tridiagonal matrices (`Papers.arxiv_2210_04594.tridiag`)**:
   canonical `k × k` tridiagonal matrix constructor with entrywise evaluation lemmas.
2. **Corner-perturbed symmetric tridiagonal matrices `A^±`**
   (`Papers.arxiv_2210_04594.cyclicTridiag`): conjugation by
   `Papers.arxiv_2210_04594.signedCycleShift` into the centrosymmetric shifted matrix
   `Papers.arxiv_2210_04594.shiftedCyclicTridiag`, yielding odd- and even-dimension determinant
   factorizations (`Papers.arxiv_2210_04594.det_cyclicTridiag_odd`,
   `Papers.arxiv_2210_04594.det_cyclicTridiag_even`) and the `3 × 3` case
   (`Papers.arxiv_2210_04594.det_cyclicTridiag_three`).
3. **Border-perturbed symmetric tridiagonal matrices `B^±`**
   (`Papers.arxiv_2210_04594.borderTridiag`): direct centrosymmetry and odd- and even-dimension
   determinant factorizations (`Papers.arxiv_2210_04594.det_borderTridiag_odd`,
   `Papers.arxiv_2210_04594.det_borderTridiag_even`) and the `3 × 3` case
   (`Papers.arxiv_2210_04594.det_borderTridiag_three`).
4. **Counterexample to the printed subdiagonal entry in the even case of **:
   explicit `4 × 4` witness (`Papers.arxiv_2210_04594.corApm_even_printed_counterexample`) over
   any nontrivial commutative ring showing that the printed bottom subdiagonal entry `r_{(n+1)/2}`
   in the second factor does not match the determinant, whereas `r_{(n+1)/2 - 1}` does.

## Main declarations

* `Papers.arxiv_2210_04594.tridiag`: general `k × k` tridiagonal matrix with diagonal `d`,
  superdiagonal `u`, and subdiagonal `l`.
* `Papers.arxiv_2210_04594.cyclicTridiag`, `Papers.arxiv_2210_04594.signedCycleShift`,
  `Papers.arxiv_2210_04594.shiftedCyclicTridiag`: corner-perturbed tridiagonal matrix `A^±`,
  signed cyclic shift `Q`, and conjugated matrix `Q * A^± * Qᵀ`.
* `Papers.arxiv_2210_04594.signedCycleShift_mul_cyclicTridiag_mul_transpose`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_shiftedCyclicTridiag`: similarity reduction to a
  centrosymmetric matrix.
* `Papers.arxiv_2210_04594.det_cyclicTridiag_odd`,
  `Papers.arxiv_2210_04594.det_cyclicTridiag_three`,
  `Papers.arxiv_2210_04594.det_cyclicTridiag_even`: odd-dimension, `3 × 3`, and repaired
  even-dimension determinant factorizations for `A^±`.
* `Papers.arxiv_2210_04594.corApm_even_printed_counterexample`: `4 × 4` counterexample over any
  nontrivial commutative ring separating the printed even-case right factor from `det A^±`.
* `Papers.arxiv_2210_04594.borderTridiag`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_borderTridiag`,
  `Papers.arxiv_2210_04594.det_borderTridiag_odd`,
  `Papers.arxiv_2210_04594.det_borderTridiag_three`,
  `Papers.arxiv_2210_04594.det_borderTridiag_even`: border-perturbed tridiagonal matrix `B^±`,
  its centrosymmetry, and its odd-dimension, `3 × 3`, and even-dimension determinant factorizations.

## Source correspondence

Compiled LaTeX source: `main.tex` (`arXiv:2210.04594v1`),
Section 3:
* : `Papers.arxiv_2210_04594.cyclicTridiag`,
  `Papers.arxiv_2210_04594.signedCycleShift`, `Papers.arxiv_2210_04594.shiftedCyclicTridiag`,
  `Papers.arxiv_2210_04594.signedCycleShift_mul_cyclicTridiag_mul_transpose`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_shiftedCyclicTridiag`,
  `Papers.arxiv_2210_04594.det_cyclicTridiag_odd`,
  `Papers.arxiv_2210_04594.det_cyclicTridiag_three`,
  `Papers.arxiv_2210_04594.det_cyclicTridiag_even` (repaired even case),
  `Papers.arxiv_2210_04594.corApm_even_printed_counterexample`.
* : `Papers.arxiv_2210_04594.borderTridiag`,
  `Papers.arxiv_2210_04594.isCentrosymmetric_borderTridiag`,
  `Papers.arxiv_2210_04594.det_borderTridiag_odd`,
  `Papers.arxiv_2210_04594.det_borderTridiag_three`,
  `Papers.arxiv_2210_04594.det_borderTridiag_even`.

## Formalization Notes

In `arXiv:2210.04594v1`, in the even-dimension item of  (compiled line 1578), the
bottom subdiagonal entry of the second factor matrix is printed as `r_{(n+1)/2}` rather than
`r_{(n+1)/2 - 1}` (matching the superdiagonal entry `r_{(n+1)/2 - 1}` in the same factor and the
corresponding block `A - B J`). `Papers.arxiv_2210_04594.det_cyclicTridiag_even` proves the
repaired identity with `r_{(n+1)/2 - 1}`, and
`Papers.arxiv_2210_04594.corApm_even_printed_counterexample` exhibits a `4 × 4` counterexample to
the printed formula satisfying all hypotheses of .
-/

public section

namespace Papers.arxiv_2210_04594

open Matrix
open PaperLib.Matrix (reversal mul_reversal_apply)

/-! ### 1. General tridiagonal matrices -/

section Tridiag

variable {K : Type*} [Zero K]

/-- The `k × k` tridiagonal matrix with main diagonal `d`, superdiagonal `u` at `(i, i + 1)`, and
subdiagonal `l` at `(i + 1, i)`. -/
@[expose] def tridiag {k : ℕ} (d : Fin k → K) (u l : Fin (k - 1) → K) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j ↦
    if i = j then d i
    else if h : j.1 = i.1 + 1 then u ⟨i.1, by omega⟩
    else if h : i.1 = j.1 + 1 then l ⟨j.1, by omega⟩
    else 0

/-- Definitional expansion of `Papers.arxiv_2210_04594.tridiag`. -/
theorem tridiag_def {k : ℕ} (d : Fin k → K) (u l : Fin (k - 1) → K) (i j : Fin k) :
    tridiag d u l i j =
      if i = j then d i
      else if h : j.1 = i.1 + 1 then u ⟨i.1, by omega⟩
      else if h : i.1 = j.1 + 1 then l ⟨j.1, by omega⟩
      else 0 :=
  rfl

/-- Diagonal entry of `Papers.arxiv_2210_04594.tridiag`. -/
@[simp]
theorem tridiag_apply_diag {k : ℕ} (d : Fin k → K) (u l : Fin (k - 1) → K) (i : Fin k) :
    tridiag d u l i i = d i := by
  simp [tridiag_def]

/-- Superdiagonal entry of `Papers.arxiv_2210_04594.tridiag`. -/
theorem tridiag_apply_super {k : ℕ} (d : Fin k → K) (u l : Fin (k - 1) → K) {i j : Fin k}
    (h : j.1 = i.1 + 1) :
    tridiag d u l i j = u ⟨i.1, by omega⟩ := by
  have hij : i ≠ j := fun h' ↦ by subst h'; omega
  rw [tridiag_def, ite_eq_right hij, dite_eq_left h]

/-- Subdiagonal entry of `Papers.arxiv_2210_04594.tridiag`. -/
theorem tridiag_apply_sub {k : ℕ} (d : Fin k → K) (u l : Fin (k - 1) → K) {i j : Fin k}
    (h : i.1 = j.1 + 1) :
    tridiag d u l i j = l ⟨j.1, by omega⟩ := by
  have hij : i ≠ j := fun h' ↦ by subst h'; omega
  have hsup : j.1 ≠ i.1 + 1 := by omega
  rw [tridiag_def, ite_eq_right hij, dite_eq_right hsup, dite_eq_left h]

/-- Off-tridiagonal entry of `Papers.arxiv_2210_04594.tridiag` vanishes. -/
theorem tridiag_apply_of_not_adj {k : ℕ} (d : Fin k → K) (u l : Fin (k - 1) → K) {i j : Fin k}
    (h0 : i ≠ j) (h1 : j.1 ≠ i.1 + 1) (h2 : i.1 ≠ j.1 + 1) :
    tridiag d u l i j = 0 := by
  rw [tridiag_def, ite_eq_right h0, dite_eq_right h1, dite_eq_right h2]

end Tridiag

private lemma tridiag_add_diagonal {K : Type*} [AddCommGroup K] {k : ℕ}
    (d δ : Fin k → K) (u l : Fin (k - 1) → K) :
    tridiag d u l + Matrix.diagonal δ = tridiag (fun i ↦ d i + δ i) u l := by
  ext i j
  rw [Matrix.add_apply, tridiag_def, tridiag_def, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma tridiag_sub_diagonal {K : Type*} [AddCommGroup K] {k : ℕ}
    (d δ : Fin k → K) (u l : Fin (k - 1) → K) :
    tridiag d u l - Matrix.diagonal δ = tridiag (fun i ↦ d i - δ i) u l := by
  ext i j
  rw [Matrix.sub_apply, tridiag_def, tridiag_def, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma submatrix_eq_tridiag {K : Type*} [Zero K] {N k : ℕ}
    (M : Matrix (Fin N) (Fin N) K) (f : Fin k → Fin N)
    (d : Fin k → K) (u l : Fin (k - 1) → K)
    (hdiag : ∀ i : Fin k, M (f i) (f i) = d i)
    (hsup : ∀ (i j : Fin k) (h : j.1 = i.1 + 1), M (f i) (f j) = u ⟨i.1, by omega⟩)
    (hsub : ∀ (i j : Fin k) (h : i.1 = j.1 + 1), M (f i) (f j) = l ⟨j.1, by omega⟩)
    (hoff : ∀ i j : Fin k, i ≠ j → j.1 ≠ i.1 + 1 → i.1 ≠ j.1 + 1 → M (f i) (f j) = 0) :
    M.submatrix f f = tridiag d u l := by
  ext i j
  rw [submatrix_apply, tridiag_def]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, hdiag]
  · rw [ite_eq_right hij]
    by_cases hsup' : j.1 = i.1 + 1
    · rw [dite_eq_left hsup', hsup i j hsup']
    · rw [dite_eq_right hsup']
      by_cases hsub' : i.1 = j.1 + 1
      · rw [dite_eq_left hsub', hsub i j hsub']
      · rw [dite_eq_right hsub', hoff i j hij hsup' hsub']

/-! ### 2. Corner-perturbed symmetric tridiagonal matrices and cyclic shift similarity -/

section CyclicTridiagDefs

variable {K : Type*}

/-- The `(n + 1) × (n + 1)` corner-perturbed symmetric tridiagonal matrix with diagonal `t`,
super- and subdiagonal entries `r 0, ..., r (n - 1)`, and corners `(0, n)` and `(n, 0)` equal to
`ε * r (Fin.last n)`. Taking `ε = 1` gives `A^+` and taking `ε = -1` gives `A^-`. -/
@[expose] def cyclicTridiag [Zero K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    if i = j then t
    else if j.1 = i.1 + 1 then r i
    else if i.1 = j.1 + 1 then r j
    else if (i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0) then ε * r (Fin.last n)
    else 0

/-- Definitional expansion of `Papers.arxiv_2210_04594.cyclicTridiag`. -/
theorem cyclicTridiag_def [Zero K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K)
    (i j : Fin (n + 1)) :
    cyclicTridiag n t ε r i j =
      if i = j then t
      else if j.1 = i.1 + 1 then r i
      else if i.1 = j.1 + 1 then r j
      else if (i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0) then ε * r (Fin.last n)
      else 0 :=
  rfl

/-- Diagonal entry of `Papers.arxiv_2210_04594.cyclicTridiag`. -/
@[simp]
theorem cyclicTridiag_apply_diag [Zero K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K)
    (i : Fin (n + 1)) :
    cyclicTridiag n t ε r i i = t := by
  simp [cyclicTridiag_def]

/-- The `(n + 1) × (n + 1)` signed cyclic shift matrix with `1` on the superdiagonal `(i, i + 1)`
and `ε` in the bottom-left corner `(n, 0)`. -/
@[expose] def signedCycleShift [Zero K] [One K] (n : ℕ) (ε : K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then 1
    else if i.1 = n ∧ j.1 = 0 then ε
    else 0

/-- Definitional expansion of `Papers.arxiv_2210_04594.signedCycleShift`. -/
theorem signedCycleShift_def [Zero K] [One K] (n : ℕ) (ε : K) (i j : Fin (n + 1)) :
    signedCycleShift n ε i j =
      if j.1 = i.1 + 1 then 1
      else if i.1 = n ∧ j.1 = 0 then ε
      else 0 :=
  rfl

/-- The `(n + 1) × (n + 1)` shifted corner-perturbed symmetric tridiagonal matrix with diagonal `t`,
super- and subdiagonal entries `r 1, ..., r n`, and corners `(0, n)` and `(n, 0)` equal to
`ε * r 0`. -/
@[expose] def shiftedCyclicTridiag [Zero K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    if i = j then t
    else if j.1 = i.1 + 1 then r j
    else if i.1 = j.1 + 1 then r i
    else if (i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0) then ε * r 0
    else 0

/-- Definitional expansion of `Papers.arxiv_2210_04594.shiftedCyclicTridiag`. -/
theorem shiftedCyclicTridiag_def [Zero K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K)
    (i j : Fin (n + 1)) :
    shiftedCyclicTridiag n t ε r i j =
      if i = j then t
      else if j.1 = i.1 + 1 then r j
      else if i.1 = j.1 + 1 then r i
      else if (i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0) then ε * r 0
      else 0 :=
  rfl

/-- Diagonal entry of `Papers.arxiv_2210_04594.shiftedCyclicTridiag`. -/
@[simp]
theorem shiftedCyclicTridiag_apply_diag [Zero K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K)
    (i : Fin (n + 1)) :
    shiftedCyclicTridiag n t ε r i i = t := by
  simp [shiftedCyclicTridiag_def]

end CyclicTridiagDefs

section CyclicShiftAlgebra

variable {K : Type*}

/-- Left multiplication by `Papers.arxiv_2210_04594.signedCycleShift n ε` shifts rows upward by
one and scales the wrapped-around row by `ε`. -/
theorem signedCycleShift_mul_apply [Semiring K] (n : ℕ) (ε : K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) :
    (signedCycleShift n ε * M) i j =
      if h : i.1 < n then M ⟨i.1 + 1, by omega⟩ j else ε * M 0 j := by
  rw [Matrix.mul_apply]
  by_cases h : i.1 < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
    · simp [signedCycleShift_def]
    · intro k _ hk
      have hkne : k.1 ≠ i.1 + 1 := fun h' ↦ hk (Fin.ext h')
      have hin : i.1 ≠ n := by omega
      simp [signedCycleShift_def, hkne, hin]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hin : i.1 = n := by omega
    rw [dite_eq_right h, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [signedCycleShift_def, hin]
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h' ↦ hk (Fin.ext h')
      have hkn : k.1 ≠ i.1 + 1 := by omega
      simp [signedCycleShift_def, hkn, hk0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Right multiplication by `(Papers.arxiv_2210_04594.signedCycleShift n ε)ᵀ` shifts columns
leftward by one and scales the wrapped-around column by `ε`. -/
theorem mul_signedCycleShift_transpose_apply [Semiring K] (n : ℕ) (ε : K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1)) :
    (M * (signedCycleShift n ε)ᵀ) i j =
      if h : j.1 < n then M i ⟨j.1 + 1, by omega⟩ else M i 0 * ε := by
  rw [Matrix.mul_apply]
  by_cases h : j.1 < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
    · simp [signedCycleShift_def]
    · intro k _ hk
      have hkne : k.1 ≠ j.1 + 1 := fun h' ↦ hk (Fin.ext h')
      have hjn : j.1 ≠ n := by omega
      simp [signedCycleShift_def, hkne, hjn]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hjn : j.1 = n := by omega
    rw [dite_eq_right h, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [signedCycleShift_def, hjn]
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h' ↦ hk (Fin.ext h')
      have hkn : k.1 ≠ j.1 + 1 := by omega
      simp [signedCycleShift_def, hkn, hk0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- When `ε ^ 2 = 1`, `Papers.arxiv_2210_04594.signedCycleShift n ε` satisfies `Q * Qᵀ = 1`. -/
theorem signedCycleShift_mul_transpose [Semiring K] (n : ℕ) {ε : K} (hε : ε ^ 2 = 1) :
    signedCycleShift n ε * (signedCycleShift n ε)ᵀ = 1 := by
  have hε2 : ε * ε = 1 := by simpa [sq] using hε
  ext i j
  rw [signedCycleShift_mul_apply, Matrix.one_apply]
  by_cases hi : i.1 < n
  · rw [dite_eq_left hi, transpose_apply, signedCycleShift_def]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)).1 ≠ j.1 + 1 := by
        simp only [ne_eq, Nat.add_right_cancel_iff]
        exact fun h ↦ hij (Fin.ext h)
      have hnz : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)).1 ≠ 0 := by simp
      rw [ite_eq_right hij, ite_eq_right hne, ite_eq_right (fun h ↦ hnz h.2)]
  · have hin : i.1 = n := by omega
    rw [dite_eq_right hi, transpose_apply, signedCycleShift_def]
    have h0ne : (0 : Fin (n + 1)).1 ≠ j.1 + 1 := by simp
    rw [ite_eq_right h0ne]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left ⟨hin, rfl⟩, ite_eq_left rfl, hε2]
    · have hjn : j.1 ≠ n := fun h ↦ hij (Fin.ext (by omega))
      rw [ite_eq_right (fun h ↦ hjn h.1), ite_eq_right hij, mul_zero]

/-- When `ε ^ 2 = 1`, `Papers.arxiv_2210_04594.signedCycleShift n ε` satisfies `Qᵀ * Q = 1`. -/
theorem transpose_mul_signedCycleShift [Semiring K] (n : ℕ) {ε : K} (hε : ε ^ 2 = 1) :
    (signedCycleShift n ε)ᵀ * signedCycleShift n ε = 1 := by
  have hε2 : ε * ε = 1 := by simpa [sq] using hε
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : i.1 = 0
  · rw [Finset.sum_eq_single (Fin.last n)]
    · rw [transpose_apply, signedCycleShift_def, signedCycleShift_def]
      have h1 : i.1 ≠ (Fin.last n).1 + 1 := by simp; omega
      have h2 : j.1 ≠ (Fin.last n).1 + 1 := by simp; omega
      rw [ite_eq_right h1, ite_eq_left ⟨Fin.val_last n, hi0⟩, ite_eq_right h2]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left ⟨Fin.val_last n, hi0⟩, ite_eq_left rfl, hε2]
      · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
        rw [ite_eq_right (fun h ↦ hj0 h.2), ite_eq_right hij, mul_zero]
    · intro k _ hk
      have hkn : k.1 ≠ n := fun h' ↦ hk (Fin.ext h')
      rw [transpose_apply, signedCycleShift_def]
      have h1 : i.1 ≠ k.1 + 1 := by omega
      rw [ite_eq_right h1, ite_eq_right (fun h ↦ hkn h.1), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · let k₀ : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · rw [transpose_apply, signedCycleShift_def, signedCycleShift_def]
      have h1 : i.1 = k₀.1 + 1 := by simp [k₀]; omega
      rw [ite_eq_left h1, one_mul]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left h1, ite_eq_left rfl]
      · have h2 : j.1 ≠ k₀.1 + 1 := by
          intro h; exact hij (Fin.ext (by simp [k₀] at h; omega))
        have hkn : k₀.1 ≠ n := by simp [k₀]; omega
        rw [ite_eq_right h2, ite_eq_right (fun h ↦ hkn h.1), ite_eq_right hij]
    · intro k _ hk
      have hkne : i.1 ≠ k.1 + 1 := fun h' ↦ hk (Fin.ext (by simp [k₀]; omega))
      rw [transpose_apply, signedCycleShift_def, ite_eq_right hkne,
        ite_eq_right (fun h ↦ hi0 h.2), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Over a commutative ring, conjugating any matrix by `Papers.arxiv_2210_04594.signedCycleShift
n ε` with `ε ^ 2 = 1` preserves its determinant. -/
theorem det_signedCycleShift_mul_mul_transpose [CommRing K] (n : ℕ) {ε : K} (hε : ε ^ 2 = 1)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (signedCycleShift n ε * M * (signedCycleShift n ε)ᵀ).det = M.det := by
  rw [det_mul, det_mul, mul_comm _ M.det, mul_assoc, ← det_mul,
    signedCycleShift_mul_transpose n hε, det_one, mul_one]

/-- Conjugating `Papers.arxiv_2210_04594.cyclicTridiag n t ε r` by
`Papers.arxiv_2210_04594.signedCycleShift n ε` yields
`Papers.arxiv_2210_04594.shiftedCyclicTridiag n t ε r` whenever `2 ≤ n` and `ε ^ 2 = 1`. -/
theorem signedCycleShift_mul_cyclicTridiag_mul_transpose [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (t : K) {ε : K} (hε : ε ^ 2 = 1) (r : Fin (n + 1) → K) :
    signedCycleShift n ε * cyclicTridiag n t ε r * (signedCycleShift n ε)ᵀ =
      shiftedCyclicTridiag n t ε r := by
  have hε2 : ε * ε = 1 := by simpa [sq] using hε
  ext i j
  rw [mul_signedCycleShift_transpose_apply]
  by_cases hj : j.1 < n
  · rw [dite_eq_left hj, signedCycleShift_mul_apply]
    by_cases hi : i.1 < n
    · rw [dite_eq_left hi, cyclicTridiag_def, shiftedCyclicTridiag_def]
      let i' : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      let j' : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      change (if i' = j' then t
        else if j'.1 = i'.1 + 1 then r i'
        else if i'.1 = j'.1 + 1 then r j'
        else if (i'.1 = 0 ∧ j'.1 = n) ∨ (i'.1 = n ∧ j'.1 = 0) then ε * r (Fin.last n)
        else 0) = _
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (by
          have := congrArg Fin.val h; simp [i', j'] at this; omega))
        rw [ite_eq_right hij', ite_eq_right hij]
        by_cases hsup : j.1 = i.1 + 1
        · have hsup' : j'.1 = i'.1 + 1 := by simp [i', j']; omega
          rw [ite_eq_left hsup', ite_eq_left hsup]
          exact congrArg r (Fin.ext (by simp [i', hsup]))
        · have hsup' : j'.1 ≠ i'.1 + 1 := by simp [i', j']; omega
          rw [ite_eq_right hsup', ite_eq_right hsup]
          by_cases hsub : i.1 = j.1 + 1
          · have hsub' : i'.1 = j'.1 + 1 := by simp [i', j']; omega
            rw [ite_eq_left hsub', ite_eq_left hsub]
            exact congrArg r (Fin.ext (by simp [j', hsub]))
          · have hsub' : i'.1 ≠ j'.1 + 1 := by simp [i', j']; omega
            have hcor' : ¬ ((i'.1 = 0 ∧ j'.1 = n) ∨ (i'.1 = n ∧ j'.1 = 0)) := by
              simp [i', j']
            have hcor : ¬ ((i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0)) := by omega
            rw [ite_eq_right hsub', ite_eq_right hsub, ite_eq_right hcor', ite_eq_right hcor]
    · have hin : i.1 = n := by omega
      rw [dite_eq_right hi, cyclicTridiag_def, shiftedCyclicTridiag_def]
      let j' : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      have h0val : (0 : Fin (n + 1)).1 = 0 := Fin.val_zero _
      have hj' : j'.1 = j.1 + 1 := rfl
      change ε * (if (0 : Fin (n + 1)) = j' then t
        else if j'.1 = (0 : Fin (n + 1)).1 + 1 then r 0
        else if (0 : Fin (n + 1)).1 = j'.1 + 1 then r j'
        else if ((0 : Fin (n + 1)).1 = 0 ∧ j'.1 = n) ∨ ((0 : Fin (n + 1)).1 = n ∧ j'.1 = 0) then
          ε * r (Fin.last n)
        else 0) = _
      have hij : i ≠ j := fun h ↦ by subst h; omega
      have h0j : (0 : Fin (n + 1)) ≠ j' := fun h ↦ by
        have := congrArg Fin.val h; rw [h0val, hj'] at this; omega
      have hsup : j.1 ≠ i.1 + 1 := by omega
      rw [ite_eq_right h0j, ite_eq_right hij, ite_eq_right hsup]
      by_cases hj0 : j.1 = 0
      · have hsup' : j'.1 = (0 : Fin (n + 1)).1 + 1 := by rw [hj', h0val, hj0]
        have hsub : i.1 ≠ j.1 + 1 := by omega
        rw [ite_eq_left hsup', ite_eq_right hsub, ite_eq_left (Or.inr ⟨hin, hj0⟩)]
      · have hsup' : j'.1 ≠ (0 : Fin (n + 1)).1 + 1 := by rw [hj', h0val]; omega
        have hsub' : (0 : Fin (n + 1)).1 ≠ j'.1 + 1 := by rw [h0val]; omega
        rw [ite_eq_right hsup', ite_eq_right hsub']
        by_cases hjm : j.1 + 1 = n
        · have hcor' : ((0 : Fin (n + 1)).1 = 0 ∧ j'.1 = n) ∨
              ((0 : Fin (n + 1)).1 = n ∧ j'.1 = 0) :=
            Or.inl ⟨h0val, by rw [hj', hjm]⟩
          have hsub : i.1 = j.1 + 1 := by omega
          rw [ite_eq_left hcor', ite_eq_left hsub, ← mul_assoc, hε2, one_mul]
          exact congrArg r (Fin.ext (by simp [Fin.val_last, hin]))
        · have hcor' : ¬ (((0 : Fin (n + 1)).1 = 0 ∧ j'.1 = n) ∨
              ((0 : Fin (n + 1)).1 = n ∧ j'.1 = 0)) := by rw [h0val, hj']; omega
          have hsub : i.1 ≠ j.1 + 1 := by omega
          have hcor : ¬ ((i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0)) := by omega
          rw [ite_eq_right hcor', ite_eq_right hsub, ite_eq_right hcor, mul_zero]
  · have hjn : j.1 = n := by omega
    rw [dite_eq_right hj, signedCycleShift_mul_apply]
    by_cases hi : i.1 < n
    · rw [dite_eq_left hi, cyclicTridiag_def, shiftedCyclicTridiag_def]
      let i' : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      have h0val : (0 : Fin (n + 1)).1 = 0 := Fin.val_zero _
      have hi' : i'.1 = i.1 + 1 := rfl
      change (if i' = (0 : Fin (n + 1)) then t
        else if (0 : Fin (n + 1)).1 = i'.1 + 1 then r i'
        else if i'.1 = (0 : Fin (n + 1)).1 + 1 then r 0
        else if (i'.1 = 0 ∧ (0 : Fin (n + 1)).1 = n) ∨ (i'.1 = n ∧ (0 : Fin (n + 1)).1 = 0) then
          ε * r (Fin.last n)
        else 0) * ε = _
      have hij : i ≠ j := fun h ↦ by subst h; omega
      have hi0' : i' ≠ (0 : Fin (n + 1)) := fun h ↦ by
        have := congrArg Fin.val h; rw [hi', h0val] at this; omega
      have hsup' : (0 : Fin (n + 1)).1 ≠ i'.1 + 1 := by rw [h0val]; omega
      rw [ite_eq_right hi0', ite_eq_right hsup', ite_eq_right hij]
      by_cases hi0 : i.1 = 0
      · have hsub' : i'.1 = (0 : Fin (n + 1)).1 + 1 := by rw [hi', h0val, hi0]
        have hsup : j.1 ≠ i.1 + 1 := by omega
        have hsub : i.1 ≠ j.1 + 1 := by omega
        rw [ite_eq_left hsub', ite_eq_right hsup, ite_eq_right hsub,
          ite_eq_left (Or.inl ⟨hi0, hjn⟩), mul_comm]
      · have hsub' : i'.1 ≠ (0 : Fin (n + 1)).1 + 1 := by rw [hi', h0val]; omega
        rw [ite_eq_right hsub']
        by_cases him : i.1 + 1 = n
        · have hcor' : (i'.1 = 0 ∧ (0 : Fin (n + 1)).1 = n) ∨
              (i'.1 = n ∧ (0 : Fin (n + 1)).1 = 0) :=
            Or.inr ⟨by rw [hi', him], h0val⟩
          have hsup : j.1 = i.1 + 1 := by omega
          rw [ite_eq_left hcor', ite_eq_left hsup, mul_comm _ ε, ← mul_assoc, hε2, one_mul]
          exact congrArg r (Fin.ext (by simp [Fin.val_last, hjn]))
        · have hcor' : ¬ ((i'.1 = 0 ∧ (0 : Fin (n + 1)).1 = n) ∨
              (i'.1 = n ∧ (0 : Fin (n + 1)).1 = 0)) := by rw [hi', h0val]; omega
          have hsup : j.1 ≠ i.1 + 1 := by omega
          have hsub : i.1 ≠ j.1 + 1 := by omega
          have hcor : ¬ ((i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0)) := by omega
          rw [ite_eq_right hcor', ite_eq_right hsup, ite_eq_right hsub, ite_eq_right hcor, zero_mul]
    · have hin : i.1 = n := by omega
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rw [dite_eq_right hi, cyclicTridiag_apply_diag, shiftedCyclicTridiag_apply_diag, mul_comm,
        ← mul_assoc, hε2, one_mul]

end CyclicShiftAlgebra

/-! ### 3. Symmetry helpers and centrosymmetry -/

section CentrosymmetryHelpers

private lemma full_symm_of_half_odd {K : Type*} {m : ℕ} {r : Fin (2 * m + 1) → K}
    (hr : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ m) → r ⟨j, by omega⟩ = r ⟨2 * m - j + 1, by omega⟩)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * m) :
    r ⟨k, by omega⟩ = r ⟨2 * m - k + 1, by omega⟩ := by
  by_cases hkm : k ≤ m
  · exact hr k hk1 hkm
  · have h := hr (2 * m - k + 1) (by omega) (by omega)
    have hidx : (⟨2 * m - (2 * m - k + 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨k, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx] at h
    exact h.symm

private lemma full_symm_of_half_even {K : Type*} {m : ℕ} {r : Fin (2 * (m + 1)) → K}
    (hr : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ m) →
      r ⟨j, by omega⟩ = r ⟨2 * (m + 1) - j, by omega⟩)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * m + 1) :
    r ⟨k, by omega⟩ = r ⟨(2 * m + 1) - k + 1, by omega⟩ := by
  by_cases hkm : k ≤ m
  · have h := hr k hk1 hkm
    have hidx :
        (⟨2 * (m + 1) - k, by omega⟩ : Fin (2 * (m + 1))) = ⟨(2 * m + 1) - k + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    exact hidx ▸ h
  · by_cases hmid : k = m + 1
    · exact congrArg r (Fin.ext (by simp; omega))
    · have h := hr (2 * (m + 1) - k) (by omega) (by omega)
      have h1 :
          (⟨2 * (m + 1) - (2 * (m + 1) - k), by omega⟩ : Fin (2 * (m + 1))) = ⟨k, by omega⟩ :=
        Fin.ext (by simp; omega)
      have h2 :
          (⟨2 * (m + 1) - k, by omega⟩ : Fin (2 * (m + 1))) = ⟨(2 * m + 1) - k + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, h2] at h
      exact h.symm

/-- `Papers.arxiv_2210_04594.shiftedCyclicTridiag n t ε r` is centrosymmetric whenever
`r k = r (n - k + 1)` for all `1 ≤ k ≤ n`. -/
theorem isCentrosymmetric_shiftedCyclicTridiag {K : Type*} [Zero K] [Mul K] {n : ℕ} (t ε : K)
    (r : Fin (n + 1) → K)
    (hr : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk : k ≤ n) → r ⟨k, by omega⟩ = r ⟨n - k + 1, by omega⟩) :
    (shiftedCyclicTridiag n t ε r).IsCentrosymmetric := by
  intro i j
  rw [shiftedCyclicTridiag_def, shiftedCyclicTridiag_def]
  have hi : i.rev.1 = n - i.1 := by simp [Fin.val_rev]
  have hj : j.rev.1 = n - j.1 := by simp [Fin.val_rev]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_inj.mp h)
    rw [ite_eq_right hij, ite_eq_right hrev]
    by_cases hsup : j.1 = i.1 + 1
    · have hsup' : j.rev.1 ≠ i.rev.1 + 1 := by omega
      have hsub' : i.rev.1 = j.rev.1 + 1 := by omega
      rw [ite_eq_left hsup, ite_eq_right hsup', ite_eq_left hsub']
      have hreq := hr j.1 (by omega) (by omega)
      have h1 : (⟨j.1, by omega⟩ : Fin (n + 1)) = j := Fin.ext rfl
      have h2 : (⟨n - j.1 + 1, by omega⟩ : Fin (n + 1)) = i.rev := Fin.ext (by simp; omega)
      rw [h1, h2] at hreq
      exact hreq
    · rw [ite_eq_right hsup]
      by_cases hsub : i.1 = j.1 + 1
      · have hsup' : j.rev.1 = i.rev.1 + 1 := by omega
        rw [ite_eq_left hsub, ite_eq_left hsup']
        have hreq := hr i.1 (by omega) (by omega)
        have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        have h2 : (⟨n - i.1 + 1, by omega⟩ : Fin (n + 1)) = j.rev := Fin.ext (by simp; omega)
        rw [h1, h2] at hreq
        exact hreq
      · have hsup' : j.rev.1 ≠ i.rev.1 + 1 := by omega
        have hsub' : i.rev.1 ≠ j.rev.1 + 1 := by omega
        have hcor :
            ((i.1 = 0 ∧ j.1 = n) ∨ (i.1 = n ∧ j.1 = 0)) ↔
              ((i.rev.1 = 0 ∧ j.rev.1 = n) ∨ (i.rev.1 = n ∧ j.rev.1 = 0)) := by
          omega
        rw [ite_eq_right hsub, ite_eq_right hsup', ite_eq_right hsub']
        simp only [hcor]

end CentrosymmetryHelpers

/-! ### 4. Determinant factorizations for `A^±` and counterexample to the printed even factor -/

section CyclicTridiagDeterminant

variable {K : Type*} [CommRing K]

private lemma shiftedCyclicTridiag_submatrix_tridiag {n k : ℕ} (hk : k ≤ n) (t ε : K)
    (r : Fin (n + 1) → K) (f : Fin k → Fin (n + 1)) (hf : ∀ i : Fin k, (f i).1 = i.1) :
    (shiftedCyclicTridiag n t ε r).submatrix f f =
      tridiag (fun _ : Fin k ↦ t)
        (fun i : Fin (k - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (k - 1) ↦ r ⟨i.1 + 1, by omega⟩) := by
  refine submatrix_eq_tridiag _ f _ _ _
    (fun i ↦ shiftedCyclicTridiag_apply_diag n t ε r (f i)) ?_ ?_ ?_
  · intro i j hij
    have hne : f i ≠ f j := fun h ↦ by have := congrArg Fin.val h; rw [hf, hf] at this; omega
    have hsup : (f j).1 = (f i).1 + 1 := by rw [hf, hf, hij]
    rw [shiftedCyclicTridiag_def, ite_eq_right hne, ite_eq_left hsup]
    exact congrArg r (Fin.ext (by rw [hf, hij]))
  · intro i j hij
    have hne : f i ≠ f j := fun h ↦ by have := congrArg Fin.val h; rw [hf, hf] at this; omega
    have hsup : (f j).1 ≠ (f i).1 + 1 := by rw [hf, hf]; omega
    have hsub : (f i).1 = (f j).1 + 1 := by rw [hf, hf, hij]
    rw [shiftedCyclicTridiag_def, ite_eq_right hne, ite_eq_right hsup, ite_eq_left hsub]
    exact congrArg r (Fin.ext (by rw [hf, hij]))
  · intro i j hij hsup' hsub'
    have hi : i.1 < k := i.isLt
    have hj : j.1 < k := j.isLt
    have hne : f i ≠ f j := fun h ↦
      hij (Fin.ext (by have := congrArg Fin.val h; rw [hf, hf] at this; exact this))
    have hsup : (f j).1 ≠ (f i).1 + 1 := by rw [hf, hf]; exact hsup'
    have hsub : (f i).1 ≠ (f j).1 + 1 := by rw [hf, hf]; exact hsub'
    have hcor : ¬ (((f i).1 = 0 ∧ (f j).1 = n) ∨ ((f i).1 = n ∧ (f j).1 = 0)) := by
      rw [hf, hf]; omega
    rw [shiftedCyclicTridiag_def, ite_eq_right hne, ite_eq_right hsup, ite_eq_right hsub,
      ite_eq_right hcor]

private lemma shiftedCyclicTridiag_odd_A {m : ℕ} (t ε : K)
    (r : Fin (2 * m + 1) → K) :
    let M := shiftedCyclicTridiag (2 * m) t ε r
    let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
    N.toBlocks₁₁.toBlocks₁₁ =
      tridiag (fun _ : Fin m ↦ t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩) :=
  shiftedCyclicTridiag_submatrix_tridiag (by omega) t ε r
    (fun i ↦ oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv_inl_inl_val m)

private lemma shiftedCyclicTridiag_odd_BJ {m : ℕ} (t ε : K)
    (r : Fin (2 * m + 1) → K) :
    let M := shiftedCyclicTridiag (2 * m) t ε r
    let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
    N.toBlocks₁₂.toRows₁ * reversal m K =
      Matrix.diagonal (fun i : Fin m ↦ if i.1 = 0 then ε * r 0 else 0) := by
  intro M N
  ext i j
  rw [mul_reversal_apply, Matrix.diagonal_apply]
  change M (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inr j.rev)) = _
  dsimp only [M]
  rw [shiftedCyclicTridiag_def]
  have hi : i.1 < m := i.isLt
  have hj : j.1 < m := j.isLt
  have hneq : oddBlockEquiv m (Sum.inl (Sum.inl i)) ≠ oddBlockEquiv m (Sum.inr j.rev) := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
  have h1 : (oddBlockEquiv m (Sum.inr j.rev)).1 ≠
      (oddBlockEquiv m (Sum.inl (Sum.inl i))).1 + 1 := by
    simp only [oddBlockEquiv_inr_val, oddBlockEquiv_inl_inl_val, Fin.val_rev]; omega
  have h2 : (oddBlockEquiv m (Sum.inl (Sum.inl i))).1 ≠
      (oddBlockEquiv m (Sum.inr j.rev)).1 + 1 := by
    simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inr_val, Fin.val_rev]; omega
  rw [ite_eq_right hneq, ite_eq_right h1, ite_eq_right h2]
  simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inr_val, Fin.val_rev]
  have hcor : ((i.1 = 0 ∧ m + 1 + (m - (j.1 + 1)) = 2 * m) ∨
      (i.1 = 2 * m ∧ m + 1 + (m - (j.1 + 1)) = 0)) ↔ (i = j ∧ i.1 = 0) := by
    constructor
    · rintro (⟨h0, hj0⟩ | ⟨h0, _⟩)
      · exact ⟨Fin.ext (by omega), h0⟩
      · omega
    · rintro ⟨rfl, h0⟩
      exact Or.inl ⟨h0, by omega⟩
  simp only [hcor]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left ⟨rfl, hi0⟩, ite_eq_left rfl, ite_eq_left hi0]
    · rw [ite_eq_right (fun h ↦ hi0 h.2), ite_eq_left rfl, ite_eq_right hi0]
  · rw [ite_eq_right (fun h ↦ hij h.1), ite_eq_right hij]

private lemma oddFactor_submatrix_finSumFinEquiv {m : ℕ} (a t : K) (r : Fin (2 * m + 1) → K)
    (A : Matrix (Fin m) (Fin m) K) (x : Matrix (Fin m) (Fin 1) K) (y : Matrix (Fin 1) (Fin m) K)
    (μ : K)
    (hA : A = tridiag (fun i : Fin m ↦ if i.1 = 0 then a else t)
      (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
      (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩))
    (hx : ∀ (i : Fin m) (j : Fin 1),
      x i j = if i.1 + 1 = m then r ⟨m, by omega⟩ else 0)
    (hy : ∀ (i : Fin 1) (j : Fin m),
      y i j = if j.1 + 1 = m then r ⟨m, by omega⟩ else 0)
    (hμ : μ = if m = 0 then a else t) :
    (tridiag (fun i : Fin (m + 1) ↦ if i.1 = 0 then a else t)
      (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
      (fun i : Fin m ↦ if i.1 + 1 = m then 2 * r ⟨i.1 + 1, by omega⟩
        else r ⟨i.1 + 1, by omega⟩)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A x ((2 : K) • y) (Matrix.of fun _ _ ↦ μ) := by
  ext (i | i) (j | j)
  · simp only [submatrix_apply, fromBlocks_apply₁₁, hA, finSumFinEquiv_apply_left]
    rw [tridiag_def, tridiag_def]
    simp only [Fin.val_castAdd]
    have hi : i.1 < m := i.isLt
    have hj : j.1 < m := j.isLt
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hij' : Fin.castAdd 1 i ≠ Fin.castAdd 1 j :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      rw [ite_eq_right hij', ite_eq_right hij]
      by_cases hsup : j.1 = i.1 + 1
      · rw [dite_eq_left hsup, dite_eq_left hsup]
      · rw [dite_eq_right hsup, dite_eq_right hsup]
        by_cases hsub : i.1 = j.1 + 1
        · have hjne : j.1 + 1 ≠ m := by omega
          rw [dite_eq_left hsub, dite_eq_left hsub, ite_eq_right hjne]
        · rw [dite_eq_right hsub, dite_eq_right hsub]
  · simp only [submatrix_apply, fromBlocks_apply₁₂, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, hx]
    rw [tridiag_def]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    have hi : i.1 < m := i.isLt
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have h0val : (0 : Fin 1).1 = 0 := rfl
    have hne : Fin.castAdd 1 i ≠ Fin.natAdd m 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [ite_eq_right hne]
    by_cases him : i.1 + 1 = m
    · have hsup : m + (0 : Fin 1).1 = i.1 + 1 := by rw [h0val]; omega
      rw [dite_eq_left hsup, ite_eq_left him]
      exact congrArg r (Fin.ext (by simp [him]))
    · have hsup : m + (0 : Fin 1).1 ≠ i.1 + 1 := by rw [h0val]; omega
      have hsub : i.1 ≠ m + (0 : Fin 1).1 + 1 := by rw [h0val]; omega
      rw [dite_eq_right hsup, dite_eq_right hsub, ite_eq_right him]
  · simp only [submatrix_apply, fromBlocks_apply₂₁, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right]
    rw [tridiag_def, Matrix.smul_apply, smul_eq_mul, hy]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hj : j.1 < m := j.isLt
    have h0val : (0 : Fin 1).1 = 0 := rfl
    have hne : Fin.natAdd m 0 ≠ Fin.castAdd 1 j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hsup : j.1 ≠ m + (0 : Fin 1).1 + 1 := by rw [h0val]; omega
    rw [ite_eq_right hne, dite_eq_right hsup]
    by_cases hjm : j.1 + 1 = m
    · have hsub : m + (0 : Fin 1).1 = j.1 + 1 := by rw [h0val]; omega
      rw [dite_eq_left hsub, ite_eq_left hjm, ite_eq_left hjm]
      exact congrArg (fun z ↦ 2 * r z) (Fin.ext (by simp [hjm]))
    · have hsub : m + (0 : Fin 1).1 ≠ j.1 + 1 := by rw [h0val]; omega
      rw [dite_eq_right hsub, ite_eq_right hjm, mul_zero]
  · simp only [submatrix_apply, fromBlocks_apply₂₂, Matrix.of_apply, finSumFinEquiv_apply_right,
      hμ]
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    have hval : (Fin.natAdd m (0 : Fin 1)).1 = m := by simp [Fin.val_natAdd]
    rw [tridiag_apply_diag]
    simp only [hval]

/-- **Odd-dimension determinant factorization for `A^±`**: for `n = 2m` with `m ≥ 1`, `ε ^ 2 = 1`
(in particular `ε = 1` for `A^+` and `ε = -1` for `A^-`), and symmetric off-diagonal parameters
`r j = r (2m - j + 1)` for `1 ≤ j ≤ m`, the determinant of
`Papers.arxiv_2210_04594.cyclicTridiag (2 * m) t ε r` factors as the product of the determinants
of an `(m + 1) × (m + 1)` and an `m × m` tridiagonal matrix. -/
theorem det_cyclicTridiag_odd {m : ℕ} (hm : 1 ≤ m) (t : K) {ε : K} (hε : ε ^ 2 = 1)
    (r : Fin (2 * m + 1) → K)
    (hr : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ m) →
      r ⟨j, by omega⟩ = r ⟨2 * m - j + 1, by omega⟩) :
    (cyclicTridiag (2 * m) t ε r).det =
      (tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ if i.1 + 1 = m then 2 * r ⟨i.1 + 1, by omega⟩
          else r ⟨i.1 + 1, by omega⟩)).det *
      (tridiag
        (fun i : Fin m ↦ if i.1 = 0 then t - ε * r 0 else t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)).det := by
  have hconj :
      (cyclicTridiag (2 * m) t ε r).det = (shiftedCyclicTridiag (2 * m) t ε r).det := by
    rw [← det_signedCycleShift_mul_mul_transpose (2 * m) hε,
      signedCycleShift_mul_cyclicTridiag_mul_transpose (by omega) t hε r]
  rw [hconj]
  let M := shiftedCyclicTridiag (2 * m) t ε r
  have hM : M.IsCentrosymmetric :=
    isCentrosymmetric_shiftedCyclicTridiag t ε r (full_symm_of_half_odd hr)
  let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
  have hMeq : M = oddBlockMatrix N.toBlocks₁₁.toBlocks₁₁ N.toBlocks₁₂.toRows₁
      N.toBlocks₂₁.toCols₁ N.toBlocks₂₂ N.toBlocks₁₁.toBlocks₁₂ N.toBlocks₂₁.toCols₂
      N.toBlocks₁₁.toBlocks₂₁ N.toBlocks₁₂.toRows₂ (N.toBlocks₁₁.toBlocks₂₂ 0 0) :=
    oddBlockMatrix_toBlocks M
  have hdet := det_oddBlockMatrix_of_isCentrosymmetric (hMeq ▸ hM)
  rw [← hMeq] at hdet
  rw [hdet]
  have hA := shiftedCyclicTridiag_odd_A t ε r
  have hBJ := shiftedCyclicTridiag_odd_BJ t ε r
  have hadd : N.toBlocks₁₁.toBlocks₁₁ + N.toBlocks₁₂.toRows₁ * reversal m K =
      tridiag (fun i : Fin m ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hA, hBJ, tridiag_add_diagonal]
    congr 1; ext i; split_ifs <;> simp
  have hsub : N.toBlocks₁₁.toBlocks₁₁ - N.toBlocks₁₂.toRows₁ * reversal m K =
      tridiag (fun i : Fin m ↦ if i.1 = 0 then t - ε * r 0 else t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hA, hBJ, tridiag_sub_diagonal]
    congr 1; ext i; split_ifs <;> simp
  have hx : ∀ (i : Fin m) (j : Fin 1),
      N.toBlocks₁₁.toBlocks₁₂ i j = if i.1 + 1 = m then r ⟨m, by omega⟩ else 0 := by
    intro i j
    change M (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inl (Sum.inr j))) = _
    dsimp only [M]
    rw [shiftedCyclicTridiag_def]
    simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inl_inr_val]
    have hi : i.1 < m := i.isLt
    have hne : oddBlockEquiv m (Sum.inl (Sum.inl i)) ≠
        oddBlockEquiv m (Sum.inl (Sum.inr j)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hsub' : i.1 ≠ m + 1 := by omega
    have hcor : ¬ ((i.1 = 0 ∧ m = 2 * m) ∨ (i.1 = 2 * m ∧ m = 0)) := by omega
    rw [ite_eq_right hne]
    by_cases him : i.1 + 1 = m
    · rw [ite_eq_left him.symm, ite_eq_left him]
      exact congrArg r (Fin.ext (by simp))
    · rw [ite_eq_right (fun h ↦ him h.symm), ite_eq_right hsub', ite_eq_right hcor,
        ite_eq_right him]
  have hy : ∀ (i : Fin 1) (j : Fin m),
      N.toBlocks₁₁.toBlocks₂₁ i j = if j.1 + 1 = m then r ⟨m, by omega⟩ else 0 := by
    intro i j
    change M (oddBlockEquiv m (Sum.inl (Sum.inr i))) (oddBlockEquiv m (Sum.inl (Sum.inl j))) = _
    dsimp only [M]
    rw [shiftedCyclicTridiag_def]
    simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inl_inr_val]
    have hj : j.1 < m := j.isLt
    have hne : oddBlockEquiv m (Sum.inl (Sum.inr i)) ≠
        oddBlockEquiv m (Sum.inl (Sum.inl j)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hsup' : j.1 ≠ m + 1 := by omega
    have hcor : ¬ ((m = 0 ∧ j.1 = 2 * m) ∨ (m = 2 * m ∧ j.1 = 0)) := by omega
    rw [ite_eq_right hne, ite_eq_right hsup']
    by_cases hjm : j.1 + 1 = m
    · rw [ite_eq_left hjm.symm, ite_eq_left hjm]
      exact congrArg r (Fin.ext (by simp))
    · rw [ite_eq_right (fun h ↦ hjm h.symm), ite_eq_right hcor, ite_eq_right hjm]
  have hμ : N.toBlocks₁₁.toBlocks₂₂ 0 0 = if m = 0 then t + ε * r 0 else t := by
    have hm0 : m ≠ 0 := by omega
    change M (oddBlockEquiv m (Sum.inl (Sum.inr 0))) (oddBlockEquiv m (Sum.inl (Sum.inr 0))) = _
    simp [M, shiftedCyclicTridiag_apply_diag, hm0]
  have hleft := oddFactor_submatrix_finSumFinEquiv (t + ε * r 0) t r
    (N.toBlocks₁₁.toBlocks₁₁ + N.toBlocks₁₂.toRows₁ * reversal m K)
    N.toBlocks₁₁.toBlocks₁₂ N.toBlocks₁₁.toBlocks₂₁ (N.toBlocks₁₁.toBlocks₂₂ 0 0)
    hadd hx hy hμ
  rw [← hleft, det_submatrix_equiv_self, hsub]

/-- Explicit `3 × 3` specialization of `Papers.arxiv_2210_04594.det_cyclicTridiag_odd`
(`n + 1 = 3`): the right factor is the `1 × 1` determinant `t - ε * r 0`. -/
theorem det_cyclicTridiag_three (t : K) {ε : K} (hε : ε ^ 2 = 1) (r : Fin 3 → K)
    (hr : r 1 = r 2) :
    (cyclicTridiag 2 t ε r).det =
      (tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun _ : Fin 1 ↦ r 1)
        (fun _ : Fin 1 ↦ 2 * r 1)).det * (t - ε * r 0) := by
  have hr' : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ 1) →
      r ⟨j, by omega⟩ = r ⟨2 * 1 - j + 1, by omega⟩ := by
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    exact hr
  have h := det_cyclicTridiag_odd (m := 1) le_rfl t hε r hr'
  have h1 :
      (tridiag
        (fun i : Fin 1 ↦ if i.1 = 0 then t - ε * r 0 else t)
        (fun i : Fin (1 - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (1 - 1) ↦ r ⟨i.1 + 1, by omega⟩)).det = t - ε * r 0 := by
    rw [det_unique]
    simp
  have h2 :
      tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin 1 ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin 1 ↦ if i.1 + 1 = 1 then 2 * r ⟨i.1 + 1, by omega⟩
          else r ⟨i.1 + 1, by omega⟩) =
      tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun _ : Fin 1 ↦ r 1)
        (fun _ : Fin 1 ↦ 2 * r 1) := by
    congr 1 <;> ext i <;> fin_cases i <;> simp
  rw [h, h1, h2]

private lemma shiftedCyclicTridiag_even_A {m : ℕ} (t ε : K) (r : Fin (2 * (m + 1)) → K) :
    let M := shiftedCyclicTridiag (2 * m + 1) t ε r
    let N := M.submatrix (evenBlockEquiv (m + 1)) (evenBlockEquiv (m + 1))
    N.toBlocks₁₁ =
      tridiag (fun _ : Fin (m + 1) ↦ t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩) :=
  shiftedCyclicTridiag_submatrix_tridiag (n := 2 * m + 1) (k := m + 1) (by omega) t ε r
    (fun i ↦ evenBlockEquiv (m + 1) (Sum.inl i)) (evenBlockEquiv_inl_val (m + 1))

private lemma shiftedCyclicTridiag_even_BJ {m : ℕ} (hm : 1 ≤ m) (t ε : K)
    (r : Fin (2 * (m + 1)) → K) :
    let M := shiftedCyclicTridiag (2 * m + 1) t ε r
    let N := M.submatrix (evenBlockEquiv (m + 1)) (evenBlockEquiv (m + 1))
    N.toBlocks₁₂ * reversal (m + 1) K =
      Matrix.diagonal (fun i : Fin (m + 1) ↦
        if i.1 = 0 then ε * r 0 else if i.1 = m then r ⟨m + 1, by omega⟩ else 0) := by
  intro M N
  ext i j
  rw [mul_reversal_apply, Matrix.diagonal_apply]
  change M (evenBlockEquiv (m + 1) (Sum.inl i)) (evenBlockEquiv (m + 1) (Sum.inr j.rev)) = _
  dsimp only [M]
  rw [shiftedCyclicTridiag_def]
  have hi : i.1 < m + 1 := i.isLt
  have hj : j.1 < m + 1 := j.isLt
  have hneq : evenBlockEquiv (m + 1) (Sum.inl i) ≠ evenBlockEquiv (m + 1) (Sum.inr j.rev) := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
  have hsubB : (evenBlockEquiv (m + 1) (Sum.inl i)).1 ≠
      (evenBlockEquiv (m + 1) (Sum.inr j.rev)).1 + 1 := by
    simp only [evenBlockEquiv_inl_val, evenBlockEquiv_inr_val, Fin.val_rev]; omega
  rw [ite_eq_right hneq]
  have hsupB : (m + 1 + (m + 1 - (j.1 + 1)) = i.1 + 1) ↔ (i = j ∧ i.1 = m) := by
    constructor
    · intro h
      exact ⟨Fin.ext (by omega), by omega⟩
    · rintro ⟨rfl, him⟩
      omega
  have hcorB : ((i.1 = 0 ∧ m + 1 + (m + 1 - (j.1 + 1)) = 2 * m + 1) ∨
      (i.1 = 2 * m + 1 ∧ m + 1 + (m + 1 - (j.1 + 1)) = 0)) ↔ (i = j ∧ i.1 = 0) := by
    constructor
    · rintro (⟨h0, hj0⟩ | ⟨h0, _⟩)
      · exact ⟨Fin.ext (by omega), h0⟩
      · omega
    · rintro ⟨rfl, h0⟩
      exact Or.inl ⟨h0, by omega⟩
  rw [ite_eq_right hsubB]
  simp only [evenBlockEquiv_inl_val, evenBlockEquiv_inr_val, Fin.val_rev, hsupB, hcorB]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.1 = 0
    · have him : i.1 ≠ m := by omega
      rw [ite_eq_right (fun h ↦ him h.2), ite_eq_left ⟨rfl, hi0⟩, ite_eq_left rfl,
        ite_eq_left hi0]
    · by_cases him : i.1 = m
      · rw [ite_eq_left ⟨rfl, him⟩, ite_eq_left rfl, ite_eq_right hi0, ite_eq_left him]
        exact congrArg r (Fin.ext (by simp [Fin.val_rev]; omega))
      · rw [ite_eq_right (fun h ↦ him h.2), ite_eq_right (fun h ↦ hi0 h.2), ite_eq_left rfl,
          ite_eq_right hi0, ite_eq_right him]
  · rw [ite_eq_right (fun h ↦ hij h.1), ite_eq_right (fun h ↦ hij h.1), ite_eq_right hij]

/-- **Repaired even-dimension determinant factorization for `A^±`**: for `n = 2m + 1` with `m ≥ 1`
(so `n + 1 = 2(m + 1)` is even), `ε ^ 2 = 1` (in particular `ε = 1` for `A^+` and `ε = -1` for
`A^-`), and symmetric off-diagonal parameters `r j = r (2(m + 1) - j)` for `1 ≤ j ≤ m`, the
determinant of `Papers.arxiv_2210_04594.cyclicTridiag (2 * m + 1) t ε r` factors as the product
of the determinants of two `(m + 1) × (m + 1)` symmetric tridiagonal matrices whose subdiagonal
entries are `r 1, ..., r m` in both factors. -/
theorem det_cyclicTridiag_even {m : ℕ} (hm : 1 ≤ m) (t : K) {ε : K} (hε : ε ^ 2 = 1)
    (r : Fin (2 * (m + 1)) → K)
    (hr : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ m) →
      r ⟨j, by omega⟩ = r ⟨2 * (m + 1) - j, by omega⟩) :
    (cyclicTridiag (2 * m + 1) t ε r).det =
      (tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0
          else if i.1 = m then t + r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)).det *
      (tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t - ε * r 0
          else if i.1 = m then t - r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)).det := by
  have hconj :
      (cyclicTridiag (2 * m + 1) t ε r).det = (shiftedCyclicTridiag (2 * m + 1) t ε r).det := by
    rw [← det_signedCycleShift_mul_mul_transpose (2 * m + 1) hε,
      signedCycleShift_mul_cyclicTridiag_mul_transpose (n := 2 * m + 1) (by omega) t hε r]
  rw [hconj]
  let M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
    shiftedCyclicTridiag (2 * m + 1) t ε r
  have hM : M.IsCentrosymmetric :=
    isCentrosymmetric_shiftedCyclicTridiag t ε r (full_symm_of_half_even hr)
  let N := M.submatrix (evenBlockEquiv (m + 1)) (evenBlockEquiv (m + 1))
  have hMeq : M = evenBlockMatrix N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂ :=
    evenBlockMatrix_toBlocks (m := m + 1) M
  have hdet := det_evenBlockMatrix_of_isCentrosymmetric (hMeq ▸ hM)
  rw [← hMeq] at hdet
  have hA := shiftedCyclicTridiag_even_A t ε r
  have hBJ := shiftedCyclicTridiag_even_BJ hm t ε r
  have hadd : N.toBlocks₁₁ + N.toBlocks₁₂ * reversal (m + 1) K =
      tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0
          else if i.1 = m then t + r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hA, hBJ, tridiag_add_diagonal]
    congr 1; ext i; split_ifs <;> simp
  have hsub : N.toBlocks₁₁ - N.toBlocks₁₂ * reversal (m + 1) K =
      tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t - ε * r 0
          else if i.1 = m then t - r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hA, hBJ, tridiag_sub_diagonal]
    congr 1; ext i; split_ifs <;> simp
  rw [hdet, hadd, hsub]

/-- **Counterexample to the printed even-dimension right factor for `A^±`**: over any nontrivial
commutative ring `K` (in particular `ℂ`, `ℝ`, `ℚ`, or `ℤ`), for `n = 3` (`4 × 4`), `t = 0`,
`ε ^ 2 = 1` (covering both `A^+` and `A^-`), and `r = ![0, 1, 2, 1]`, the symmetry condition
`r 1 = r 3` holds, `det (cyclicTridiag 3 0 ε r) = 1`, the repaired product equals `1`, and the
printed product with subdiagonal entry `r 2` in the second factor equals `2 ≠ 1`. -/
theorem corApm_even_printed_counterexample [Nontrivial K] {ε : K} (hε : ε ^ 2 = 1) :
    let r : Fin 4 → K := ![0, 1, 2, 1]
    let F₁ : Matrix (Fin 2) (Fin 2) K :=
      tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then 0 + ε * r 0 else 0 + r 2)
        (fun _ : Fin 1 ↦ r 1)
        (fun _ : Fin 1 ↦ r 1)
    let F₂_repaired : Matrix (Fin 2) (Fin 2) K :=
      tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then 0 - ε * r 0 else 0 - r 2)
        (fun _ : Fin 1 ↦ r 1)
        (fun _ : Fin 1 ↦ r 1)
    let F₂_printed : Matrix (Fin 2) (Fin 2) K :=
      tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then 0 - ε * r 0 else 0 - r 2)
        (fun _ : Fin 1 ↦ r 1)
        (fun _ : Fin 1 ↦ r 2)
    (∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ 1) →
        r ⟨j, by omega⟩ = r ⟨2 * (1 + 1) - j, by omega⟩) ∧
      (cyclicTridiag 3 0 ε r).det = 1 ∧
      F₁.det * F₂_repaired.det = 1 ∧
      F₁.det * F₂_printed.det = 2 ∧
      (cyclicTridiag 3 0 ε r).det ≠ F₁.det * F₂_printed.det := by
  intro r F₁ F₂_repaired F₂_printed
  have hsym : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ 1) →
      r ⟨j, by omega⟩ = r ⟨2 * (1 + 1) - j, by omega⟩ := by
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    rfl
  have hF₁ : F₁.det = -1 := by
    rw [det_fin_two]
    simp [F₁, tridiag_def, r]
  have hF₂r : F₂_repaired.det = -1 := by
    rw [det_fin_two]
    simp [F₂_repaired, tridiag_def, r]
  have hF₂p : F₂_printed.det = -2 := by
    rw [det_fin_two]
    simp [F₂_printed, tridiag_def, r]
  have hdetA : (cyclicTridiag 3 0 ε r).det = 1 := by
    rw [det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl]
    have h00 : cyclicTridiag 3 0 ε r 0 0 = 0 := by simp
    have h01 : cyclicTridiag 3 0 ε r 0 1 = 0 := by simp [cyclicTridiag_def, r]
    have h02 : cyclicTridiag 3 0 ε r 0 2 = 0 := by simp [cyclicTridiag_def]
    have h03 : cyclicTridiag 3 0 ε r 0 3 = ε := by simp [cyclicTridiag_def, r, Fin.last]
    rw [h00, h01, h02, h03]
    simp only [zero_mul, mul_zero, zero_add]
    rw [det_fin_three]
    have hsub :
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 0 0 = 0 ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 0 1 = 0 ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 0 2 = 1 ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 1 0 = 0 ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 1 1 = 1 ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 1 2 = 0 ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 2 0 = ε ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 2 1 = 0 ∧
        (cyclicTridiag 3 0 ε r).submatrix Fin.succ (Fin.succAbove (3 : Fin 4)) 2 2 = 2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [submatrix_apply, Fin.succAbove, cyclicTridiag_def, r, Fin.last]
    rcases hsub with ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    have hcalc : (-1 : K) ^ (3 : ℕ) * ε *
        (0 * 1 * 2 - 0 * 0 * 0 - 0 * 0 * 2 + 0 * 0 * ε + 1 * 0 * 0 - 1 * 1 * ε) = ε ^ 2 := by
      ring
    rw [hcalc, hε]
  have h12 : (1 : K) ≠ 2 := by
    intro h
    have h01 : (0 : K) = 1 := by
      have h' : (1 : K) + 0 = 1 + 1 := by simpa [one_add_one_eq_two] using h
      exact add_left_cancel h'
    exact zero_ne_one h01
  refine ⟨hsym, hdetA, ?_, ?_, ?_⟩
  · rw [hF₁, hF₂r]; ring
  · rw [hF₁, hF₂p]; ring
  · rw [hdetA, hF₁, hF₂p]
    simpa [show (-1 : K) * -2 = 2 by ring] using h12

end CyclicTridiagDeterminant

/-! ### 5. Border-perturbed symmetric tridiagonal matrices `B^±` -/

section BorderTridiag

variable {K : Type*}

/-- The `(n + 1) × (n + 1)` border-perturbed symmetric tridiagonal matrix with diagonal entries
`t + ε * r 0` at `(0, 0)` and `(n, n)`, diagonal entry `t` elsewhere, and super- and subdiagonal
entries `r 1, ..., r n`. Taking `ε = 1` gives `B^+` and taking `ε = -1` gives `B^-`. -/
@[expose] def borderTridiag [Zero K] [Add K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 = 0 ∨ i.1 = n then t + ε * r 0 else t)
    else if j.1 = i.1 + 1 then r j
    else if i.1 = j.1 + 1 then r i
    else 0

/-- Definitional expansion of `Papers.arxiv_2210_04594.borderTridiag`. -/
theorem borderTridiag_def [Zero K] [Add K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K)
    (i j : Fin (n + 1)) :
    borderTridiag n t ε r i j =
      if i = j then (if i.1 = 0 ∨ i.1 = n then t + ε * r 0 else t)
      else if j.1 = i.1 + 1 then r j
      else if i.1 = j.1 + 1 then r i
      else 0 :=
  rfl

/-- Diagonal entry of `Papers.arxiv_2210_04594.borderTridiag`. -/
@[simp]
theorem borderTridiag_apply_diag [Zero K] [Add K] [Mul K] (n : ℕ) (t ε : K) (r : Fin (n + 1) → K)
    (i : Fin (n + 1)) :
    borderTridiag n t ε r i i = if i.1 = 0 ∨ i.1 = n then t + ε * r 0 else t := by
  simp [borderTridiag_def]

/-- `Papers.arxiv_2210_04594.borderTridiag n t ε r` is centrosymmetric whenever
`r k = r (n - k + 1)` for all `1 ≤ k ≤ n`. -/
theorem isCentrosymmetric_borderTridiag [Zero K] [Add K] [Mul K] {n : ℕ} (t ε : K)
    (r : Fin (n + 1) → K)
    (hr : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk : k ≤ n) → r ⟨k, by omega⟩ = r ⟨n - k + 1, by omega⟩) :
    (borderTridiag n t ε r).IsCentrosymmetric := by
  intro i j
  rw [borderTridiag_def, borderTridiag_def]
  have hi : i.rev.1 = n - i.1 := by simp [Fin.val_rev]
  have hj : j.rev.1 = n - j.1 := by simp [Fin.val_rev]
  by_cases hij : i = j
  · subst hij
    have hend : (i.1 = 0 ∨ i.1 = n) ↔ (i.rev.1 = 0 ∨ i.rev.1 = n) := by omega
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [hend]
  · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_inj.mp h)
    rw [ite_eq_right hij, ite_eq_right hrev]
    by_cases hsup : j.1 = i.1 + 1
    · have hsup' : j.rev.1 ≠ i.rev.1 + 1 := by omega
      have hsub' : i.rev.1 = j.rev.1 + 1 := by omega
      rw [ite_eq_left hsup, ite_eq_right hsup', ite_eq_left hsub']
      have hreq := hr j.1 (by omega) (by omega)
      have h1 : (⟨j.1, by omega⟩ : Fin (n + 1)) = j := Fin.ext rfl
      have h2 : (⟨n - j.1 + 1, by omega⟩ : Fin (n + 1)) = i.rev := Fin.ext (by simp; omega)
      rw [h1, h2] at hreq
      exact hreq
    · rw [ite_eq_right hsup]
      by_cases hsub : i.1 = j.1 + 1
      · have hsup' : j.rev.1 = i.rev.1 + 1 := by omega
        rw [ite_eq_left hsub, ite_eq_left hsup']
        have hreq := hr i.1 (by omega) (by omega)
        have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
        have h2 : (⟨n - i.1 + 1, by omega⟩ : Fin (n + 1)) = j.rev := Fin.ext (by simp; omega)
        rw [h1, h2] at hreq
        exact hreq
      · have hsup' : j.rev.1 ≠ i.rev.1 + 1 := by omega
        have hsub' : i.rev.1 ≠ j.rev.1 + 1 := by omega
        rw [ite_eq_right hsub, ite_eq_right hsup', ite_eq_right hsub']

end BorderTridiag

section BorderTridiagDeterminant

variable {K : Type*} [CommRing K]

private lemma borderTridiag_submatrix_tridiag {n k : ℕ} (hk : k ≤ n) (t ε : K)
    (r : Fin (n + 1) → K) (f : Fin k → Fin (n + 1)) (hf : ∀ i : Fin k, (f i).1 = i.1) :
    (borderTridiag n t ε r).submatrix f f =
      tridiag (fun i : Fin k ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin (k - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (k - 1) ↦ r ⟨i.1 + 1, by omega⟩) := by
  refine submatrix_eq_tridiag _ f _ _ _ ?_ ?_ ?_ ?_
  · intro i
    have hi : i.1 < k := i.isLt
    have hne : i.1 ≠ n := by omega
    rw [borderTridiag_apply_diag, hf]
    simp only [hne, or_false]
  · intro i j hij
    have hne : f i ≠ f j := fun h ↦ by have := congrArg Fin.val h; rw [hf, hf] at this; omega
    have hsup : (f j).1 = (f i).1 + 1 := by rw [hf, hf, hij]
    rw [borderTridiag_def, ite_eq_right hne, ite_eq_left hsup]
    exact congrArg r (Fin.ext (by rw [hf, hij]))
  · intro i j hij
    have hne : f i ≠ f j := fun h ↦ by have := congrArg Fin.val h; rw [hf, hf] at this; omega
    have hsup : (f j).1 ≠ (f i).1 + 1 := by rw [hf, hf]; omega
    have hsub : (f i).1 = (f j).1 + 1 := by rw [hf, hf, hij]
    rw [borderTridiag_def, ite_eq_right hne, ite_eq_right hsup, ite_eq_left hsub]
    exact congrArg r (Fin.ext (by rw [hf, hij]))
  · intro i j hij hsup' hsub'
    have hne : f i ≠ f j := fun h ↦
      hij (Fin.ext (by have := congrArg Fin.val h; rw [hf, hf] at this; exact this))
    have hsup : (f j).1 ≠ (f i).1 + 1 := by rw [hf, hf]; exact hsup'
    have hsub : (f i).1 ≠ (f j).1 + 1 := by rw [hf, hf]; exact hsub'
    rw [borderTridiag_def, ite_eq_right hne, ite_eq_right hsup, ite_eq_right hsub]

private lemma borderTridiag_odd_A {m : ℕ} (t ε : K) (r : Fin (2 * m + 1) → K) :
    let M := borderTridiag (2 * m) t ε r
    let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
    N.toBlocks₁₁.toBlocks₁₁ =
      tridiag (fun i : Fin m ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩) :=
  borderTridiag_submatrix_tridiag (by omega) t ε r
    (fun i ↦ oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv_inl_inl_val m)

private lemma borderTridiag_odd_B {m : ℕ} (t ε : K) (r : Fin (2 * m + 1) → K) :
    let M := borderTridiag (2 * m) t ε r
    let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
    N.toBlocks₁₂.toRows₁ = 0 := by
  intro M N
  ext i j
  change M (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inr j)) = 0
  dsimp only [M]
  rw [borderTridiag_def]
  have hi : i.1 < m := i.isLt
  have hneq : oddBlockEquiv m (Sum.inl (Sum.inl i)) ≠ oddBlockEquiv m (Sum.inr j) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h1 : (oddBlockEquiv m (Sum.inr j)).1 ≠
      (oddBlockEquiv m (Sum.inl (Sum.inl i))).1 + 1 := by
    simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inr_val]; omega
  have h2 : (oddBlockEquiv m (Sum.inl (Sum.inl i))).1 ≠
      (oddBlockEquiv m (Sum.inr j)).1 + 1 := by
    simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inr_val]; omega
  rw [ite_eq_right hneq, ite_eq_right h1, ite_eq_right h2]

/-- **Odd-dimension determinant factorization for `B^±`**: for `n = 2m`, any scalar `ε` (in
particular `ε = 1` for `B^+` and `ε = -1` for `B^-`), and symmetric off-diagonal parameters
`r j = r (2m - j + 1)` for `1 ≤ j ≤ m`, the determinant of
`Papers.arxiv_2210_04594.borderTridiag (2 * m) t ε r` factors as the product of the determinants
of an `m × m` and an `(m + 1) × (m + 1)` tridiagonal matrix. -/
theorem det_borderTridiag_odd {m : ℕ} (t ε : K) (r : Fin (2 * m + 1) → K)
    (hr : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ m) →
      r ⟨j, by omega⟩ = r ⟨2 * m - j + 1, by omega⟩) :
    (borderTridiag (2 * m) t ε r).det =
      (tridiag
        (fun i : Fin m ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)).det *
      (tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ if i.1 + 1 = m then 2 * r ⟨i.1 + 1, by omega⟩
          else r ⟨i.1 + 1, by omega⟩)).det := by
  let M := borderTridiag (2 * m) t ε r
  have hM : M.IsCentrosymmetric :=
    isCentrosymmetric_borderTridiag t ε r (full_symm_of_half_odd hr)
  let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
  have hMeq : M = oddBlockMatrix N.toBlocks₁₁.toBlocks₁₁ N.toBlocks₁₂.toRows₁
      N.toBlocks₂₁.toCols₁ N.toBlocks₂₂ N.toBlocks₁₁.toBlocks₁₂ N.toBlocks₂₁.toCols₂
      N.toBlocks₁₁.toBlocks₂₁ N.toBlocks₁₂.toRows₂ (N.toBlocks₁₁.toBlocks₂₂ 0 0) :=
    oddBlockMatrix_toBlocks M
  have hdet := det_oddBlockMatrix_of_isCentrosymmetric (hMeq ▸ hM)
  rw [← hMeq] at hdet
  rw [hdet, mul_comm]
  have hA := borderTridiag_odd_A t ε r
  have hB := borderTridiag_odd_B t ε r
  have hadd : N.toBlocks₁₁.toBlocks₁₁ + N.toBlocks₁₂.toRows₁ * reversal m K =
      tridiag (fun i : Fin m ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hB, Matrix.zero_mul, add_zero, hA]
  have hsub : N.toBlocks₁₁.toBlocks₁₁ - N.toBlocks₁₂.toRows₁ * reversal m K =
      tridiag (fun i : Fin m ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (m - 1) ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hB, Matrix.zero_mul, sub_zero, hA]
  have hx : ∀ (i : Fin m) (j : Fin 1),
      N.toBlocks₁₁.toBlocks₁₂ i j = if i.1 + 1 = m then r ⟨m, by omega⟩ else 0 := by
    intro i j
    change M (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inl (Sum.inr j))) = _
    dsimp only [M]
    rw [borderTridiag_def]
    simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inl_inr_val]
    have hi : i.1 < m := i.isLt
    have hne : oddBlockEquiv m (Sum.inl (Sum.inl i)) ≠
        oddBlockEquiv m (Sum.inl (Sum.inr j)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hsub' : i.1 ≠ m + 1 := by omega
    rw [ite_eq_right hne]
    by_cases him : i.1 + 1 = m
    · rw [ite_eq_left him.symm, ite_eq_left him]
      exact congrArg r (Fin.ext (by simp))
    · rw [ite_eq_right (fun h ↦ him h.symm), ite_eq_right hsub', ite_eq_right him]
  have hy : ∀ (i : Fin 1) (j : Fin m),
      N.toBlocks₁₁.toBlocks₂₁ i j = if j.1 + 1 = m then r ⟨m, by omega⟩ else 0 := by
    intro i j
    change M (oddBlockEquiv m (Sum.inl (Sum.inr i))) (oddBlockEquiv m (Sum.inl (Sum.inl j))) = _
    dsimp only [M]
    rw [borderTridiag_def]
    simp only [oddBlockEquiv_inl_inl_val, oddBlockEquiv_inl_inr_val]
    have hj : j.1 < m := j.isLt
    have hne : oddBlockEquiv m (Sum.inl (Sum.inr i)) ≠
        oddBlockEquiv m (Sum.inl (Sum.inl j)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hsup' : j.1 ≠ m + 1 := by omega
    rw [ite_eq_right hne, ite_eq_right hsup']
    by_cases hjm : j.1 + 1 = m
    · rw [ite_eq_left hjm.symm, ite_eq_left hjm]
      exact congrArg r (Fin.ext (by simp))
    · rw [ite_eq_right (fun h ↦ hjm h.symm), ite_eq_right hjm]
  have hμ : N.toBlocks₁₁.toBlocks₂₂ 0 0 = if m = 0 then t + ε * r 0 else t := by
    change M (oddBlockEquiv m (Sum.inl (Sum.inr 0))) (oddBlockEquiv m (Sum.inl (Sum.inr 0))) = _
    simp only [M, borderTridiag_apply_diag, oddBlockEquiv_inl_inr_val]
    have hcond : (m = 0 ∨ m = 2 * m) ↔ m = 0 := by omega
    simp only [hcond]
  have hright := oddFactor_submatrix_finSumFinEquiv (t + ε * r 0) t r
    (N.toBlocks₁₁.toBlocks₁₁ + N.toBlocks₁₂.toRows₁ * reversal m K)
    N.toBlocks₁₁.toBlocks₁₂ N.toBlocks₁₁.toBlocks₂₁ (N.toBlocks₁₁.toBlocks₂₂ 0 0)
    hadd hx hy hμ
  rw [← hright, det_submatrix_equiv_self, hsub]

/-- Explicit `3 × 3` specialization of `Papers.arxiv_2210_04594.det_borderTridiag_odd`
(`n + 1 = 3`): the left factor is the `1 × 1` determinant `t + ε * r 0`. -/
theorem det_borderTridiag_three (t ε : K) (r : Fin 3 → K) (hr : r 1 = r 2) :
    (borderTridiag 2 t ε r).det =
      (t + ε * r 0) *
      (tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun _ : Fin 1 ↦ r 1)
        (fun _ : Fin 1 ↦ 2 * r 1)).det := by
  have hr' : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ 1) →
      r ⟨j, by omega⟩ = r ⟨2 * 1 - j + 1, by omega⟩ := by
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    exact hr
  have h := det_borderTridiag_odd (m := 1) t ε r hr'
  have h1 :
      (tridiag
        (fun i : Fin 1 ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin (1 - 1) ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (1 - 1) ↦ r ⟨i.1 + 1, by omega⟩)).det = t + ε * r 0 := by
    rw [det_unique]
    simp
  have h2 :
      tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin 1 ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin 1 ↦ if i.1 + 1 = 1 then 2 * r ⟨i.1 + 1, by omega⟩
          else r ⟨i.1 + 1, by omega⟩) =
      tridiag
        (fun i : Fin 2 ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun _ : Fin 1 ↦ r 1)
        (fun _ : Fin 1 ↦ 2 * r 1) := by
    congr 1 <;> ext i <;> fin_cases i <;> simp
  rw [h, h1, h2]

private lemma borderTridiag_even_A {m : ℕ} (t ε : K) (r : Fin (2 * (m + 1)) → K) :
    let M := borderTridiag (2 * m + 1) t ε r
    let N := M.submatrix (evenBlockEquiv (m + 1)) (evenBlockEquiv (m + 1))
    N.toBlocks₁₁ =
      tridiag (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0 else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩) :=
  borderTridiag_submatrix_tridiag (n := 2 * m + 1) (k := m + 1) (by omega) t ε r
    (fun i ↦ evenBlockEquiv (m + 1) (Sum.inl i)) (evenBlockEquiv_inl_val (m + 1))

private lemma borderTridiag_even_BJ {m : ℕ} (t ε : K) (r : Fin (2 * (m + 1)) → K) :
    let M := borderTridiag (2 * m + 1) t ε r
    let N := M.submatrix (evenBlockEquiv (m + 1)) (evenBlockEquiv (m + 1))
    N.toBlocks₁₂ * reversal (m + 1) K =
      Matrix.diagonal (fun i : Fin (m + 1) ↦ if i.1 = m then r ⟨m + 1, by omega⟩ else 0) := by
  intro M N
  ext i j
  rw [mul_reversal_apply, Matrix.diagonal_apply]
  change M (evenBlockEquiv (m + 1) (Sum.inl i)) (evenBlockEquiv (m + 1) (Sum.inr j.rev)) = _
  dsimp only [M]
  rw [borderTridiag_def]
  have hi : i.1 < m + 1 := i.isLt
  have hj : j.1 < m + 1 := j.isLt
  have hneq : evenBlockEquiv (m + 1) (Sum.inl i) ≠ evenBlockEquiv (m + 1) (Sum.inr j.rev) := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
  have hsubB : (evenBlockEquiv (m + 1) (Sum.inl i)).1 ≠
      (evenBlockEquiv (m + 1) (Sum.inr j.rev)).1 + 1 := by
    simp only [evenBlockEquiv_inl_val, evenBlockEquiv_inr_val, Fin.val_rev]; omega
  rw [ite_eq_right hneq, ite_eq_right hsubB]
  simp only [evenBlockEquiv_inl_val, evenBlockEquiv_inr_val, Fin.val_rev]
  have hsupB : (m + 1 + (m + 1 - (j.1 + 1)) = i.1 + 1) ↔ (i = j ∧ i.1 = m) := by
    constructor
    · intro h
      exact ⟨Fin.ext (by omega), by omega⟩
    · rintro ⟨rfl, him⟩
      omega
  simp only [hsupB]
  by_cases hij : i = j
  · subst hij
    by_cases him : i.1 = m
    · rw [ite_eq_left ⟨rfl, him⟩, ite_eq_left rfl, ite_eq_left him]
      exact congrArg r (Fin.ext (by simp [Fin.val_rev]; omega))
    · rw [ite_eq_right (fun h ↦ him h.2), ite_eq_left rfl, ite_eq_right him]
  · rw [ite_eq_right (fun h ↦ hij h.1), ite_eq_right hij]

/-- **Even-dimension determinant factorization for `B^±`**: for `n = 2m + 1` with `m ≥ 1`
(so `n + 1 = 2(m + 1)` is even), any scalar `ε` (in particular `ε = 1` for `B^+` and `ε = -1` for
`B^-`), and symmetric off-diagonal parameters `r j = r (2(m + 1) - j)` for `1 ≤ j ≤ m`, the
determinant of `Papers.arxiv_2210_04594.borderTridiag (2 * m + 1) t ε r` factors as the product of
the determinants of two `(m + 1) × (m + 1)` symmetric tridiagonal matrices. -/
theorem det_borderTridiag_even {m : ℕ} (hm : 1 ≤ m) (t ε : K) (r : Fin (2 * (m + 1)) → K)
    (hr : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ m) →
      r ⟨j, by omega⟩ = r ⟨2 * (m + 1) - j, by omega⟩) :
    (borderTridiag (2 * m + 1) t ε r).det =
      (tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0
          else if i.1 = m then t + r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)).det *
      (tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0
          else if i.1 = m then t - r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)).det := by
  let M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
    borderTridiag (2 * m + 1) t ε r
  have hM : M.IsCentrosymmetric :=
    isCentrosymmetric_borderTridiag t ε r (full_symm_of_half_even hr)
  let N := M.submatrix (evenBlockEquiv (m + 1)) (evenBlockEquiv (m + 1))
  have hMeq : M = evenBlockMatrix N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂ :=
    evenBlockMatrix_toBlocks (m := m + 1) M
  have hdet := det_evenBlockMatrix_of_isCentrosymmetric (hMeq ▸ hM)
  rw [← hMeq] at hdet
  have hA := borderTridiag_even_A t ε r
  have hBJ := borderTridiag_even_BJ t ε r
  have hm0 : m ≠ 0 := by omega
  have h0m : 0 ≠ m := hm0.symm
  have hadd : N.toBlocks₁₁ + N.toBlocks₁₂ * reversal (m + 1) K =
      tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0
          else if i.1 = m then t + r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hA, hBJ, tridiag_add_diagonal]
    congr 1; ext i
    by_cases hi0 : i.1 = 0
    · simp [hi0, h0m]
    · by_cases him : i.1 = m
      · simp [him, hm0]
      · simp [hi0, him]
  have hsub : N.toBlocks₁₁ - N.toBlocks₁₂ * reversal (m + 1) K =
      tridiag
        (fun i : Fin (m + 1) ↦ if i.1 = 0 then t + ε * r 0
          else if i.1 = m then t - r ⟨m + 1, by omega⟩ else t)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩)
        (fun i : Fin m ↦ r ⟨i.1 + 1, by omega⟩) := by
    rw [hA, hBJ, tridiag_sub_diagonal]
    congr 1; ext i
    by_cases hi0 : i.1 = 0
    · simp [hi0, h0m]
    · by_cases him : i.1 = m
      · simp [him, hm0]
      · simp [hi0, him]
  rw [hdet, hadd, hsub]

end BorderTridiagDeterminant

end Papers.arxiv_2210_04594
