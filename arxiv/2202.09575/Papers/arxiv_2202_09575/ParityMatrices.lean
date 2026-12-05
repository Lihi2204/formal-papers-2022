module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, "Quadratic decomposition of bivariate
orthogonal polynomials", arXiv:2202.09575 (2022-02-19), https://arxiv.org/abs/2202.09575.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.Recurrence
public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.Christoffel

/-!
# Parity Extraction Matrices, Short Christoffel Relations, and Banded Block Algebra

Foundational matrix, Christoffel, and graded block-operator infrastructure for the quadratic
decomposition of bivariate orthogonal polynomial systems in Branquinho, Foulquié Moreno, and
Pérez (`arXiv:2202.09575`).

## Main declarations

* **Parity extraction matrices**: `extractParityMat`,
  `extractParityMat_def`, `extractParityMat_apply`,
  `map_extractParityMat`, `extractParityMat_mul_transpose`,
  `extractParityMat_rank`, `exists_two_mul_add_iff_mod_two_eq`,
  `transpose_mul_extractParityMat_apply`,
  `transpose_mul_extractParityMat_diag_two_mul_add`,
  `transpose_mul_extractParityMat_add_even_odd`,
  `transpose_mul_extractParityMat_add_succ_even_odd`,
  `extractParityMat_mul_apply`, `mul_extractParityMat_transpose_apply`,
  `extractParityMat_mul_mul_transpose_apply`,
  `extractParityMat_mulVec_apply`,
  `transpose_extractParityMat_mulVec_apply`,
  `extractParityMat_one_zero_mul_zero_one_transpose`,
  `extractParityMat_zero_one_mul_one_zero_transpose`,
  `extractParityMat_zero_zero_succ_mul_one_one_transpose`,
  `extractParityMat_one_one_mul_zero_zero_succ_transpose`.
* **Parity-shift commutation identities (Lemma `J-L`)**:
  `extractParityMat_zero_zero_mul_bivariateShiftMat₁`,
  `extractParityMat_zero_zero_mul_bivariateShiftMat₂`,
  `extractParityMat_one_one_mul_bivariateShiftMat₁`,
  `extractParityMat_one_one_mul_bivariateShiftMat₂`,
  `extractParityMat_zero_one_mul_bivariateShiftMat₁`,
  `extractParityMat_one_zero_mul_bivariateShiftMat₂`,
  `extractParityMat_one_zero_mul_bivariateShiftMat₁`,
  `extractParityMat_zero_one_mul_bivariateShiftMat₂`,
  `extractParityMat_zero_zero_mul_bivariateShiftMat`,
  `extractParityMat_one_one_mul_bivariateShiftMat`,
  `extractParityMat_self_one_sub_mul_bivariateShiftMat`,
  `extractParityMat_one_sub_self_mul_bivariateShiftMat`, and double-shift forms
  `extractParityMat_zero_zero_mul_bivariateShiftMat_sq`,
  `extractParityMat_one_one_mul_bivariateShiftMat_sq`,
  `extractParityMat_one_zero_mul_bivariateShiftMat_sq`,
  `extractParityMat_zero_one_mul_bivariateShiftMat_sq`.
* **Linear Christoffel short relations (Lemma `shortRel`)**:
  `christoffel_shortRel_summary`.
* **Graded block algebra and block Jacobi operator**: `GradedBlockVec`,
  `GradedBlockMat`, `bandedBlockMulVec`,
  `bandedBlockMulVec_def`, `bandedBlockMulVec_apply`,
  `bandedBlockMulVec_zero`, `bandedBlockMulVec_add`,
  `bandedBlockMulVec_mul_left`, `bandedBlockMulVec_eq_of_band_subset`,
  `bandedBlockMul`, `bandedBlockMul_def`,
  `bandedBlockMul_apply`, `bandedBlockMul_eq_of_band_subset`,
  `bandedBlockMul_mulVec_of_band`, `bandedBlockMul_mulVec_of_subset`,
  `bandedBlockMul_mulVec`, `blockJacobiMat`,
  `blockJacobiMat_def`, `blockJacobiMat_super`,
  `blockJacobiMat_diag`, `blockJacobiMat_sub`,
  `blockJacobiMat_eq_zero`, `blockJacobiMat_eq_zero_of_not_mem_Icc`,
  `bandedBlockMulVec_blockJacobiMat_eq`.

## Source correspondence

`Quad_22_02_04.tex` (`arXiv:2202.09575`):
* Section 2 (lines 203–241) & Section 5 Remark (lines 649–651): parity extraction matrices
  $\mathrm{J}_n^{(i,j)}$ and row/column selection properties.
* Section 2, Lemma  (lines 245–253): commutation relations between $\mathrm{J}$ and
  shift matrices $\mathrm{L}$.
* Section 2.1, Lemma  (lines 316–337): linear Christoffel short relations,
  full rank, and invertibility (`christoffel_shortRel_summary`).
* Section 5 (lines 955–1010): graded block matrices, banded block multiplication, and block Jacobi
  matrix realization of the bivariate three-term recurrence.

## Formalization Notes

* Section 2 (line 206): the matrix bracket displays upper column index $2n - 1 + i + j$ instead of
  $2n + i + j$, whereas line 203, the explicit block forms (lines 210–239), and all matrix
  products use dimension $(n + 1) \times (2n + 1 + i + j)$ ($0 \le k \le 2n + i + j$).
* Lemma  (line 251): the fourth relation prints
  $\mathrm{J}_n^{(2-k, k)} \mathrm{L}_{2n+1, k} = \mathrm{L}_{n, k} \mathrm{J}_{n+1}^{(0, 0)}$.
  For $k = 1$ (0-based `k = 0`), $\mathrm{J}_n^{(1, 1)}$ has $2n + 3$ columns while
  $\mathrm{L}_{2n+1, 1}$ has $2n + 2$ rows; for $k = 2$ (0-based `k = 1`), the second
  superscript $k = 2$ falls outside $\{0, 1\}$. The repaired superscript is $(2-k, k-1)$, i.e.,
  `(1 - k, k)` in 0-based `Fin 2` indexing (`extractParityMat_one_sub_self_mul_bivariateShiftMat`).
* Section 5 Remark (lines 649–651): describes $\mathrm{J}_n^{(i,0)}$ (resp. $\mathrm{J}_n^{(i,1)}$)
  as eliminating even (resp. odd) rows under 1-based counting (`1, 2, ...`); in 0-based `Fin`
  indexing (`0, 1, ...`), $\mathrm{J}_n^{(i,0)}$ selects even-indexed rows $2h$ and
  $\mathrm{J}_n^{(i,1)}$ selects odd-indexed rows $2h + 1$ (and similarly for columns under
  right multiplication by transposes).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2202_09575

open BivariateOrthogonal

open Finset MvPolynomial
open scoped Matrix

/-! ### 1. Parity Extraction Matrices -/

section ParityExtractionMatrices

private lemma two_mul_add_lt (i j : Fin 2) (n : ℕ) (h : Fin (n + 1)) :
    2 * h.1 + j.1 < 2 * n + 1 + i.1 + j.1 := by
  have hh := h.2
  have hi := i.2
  have hj := j.2
  omega

/-- Parity extraction matrix `J_n^{(i,j)}` of size `(n + 1) × (2 * n + 1 + i.1 + j.1)` over `R`,
having entry `1` at `(h, k)` iff `k.1 = 2 * h.1 + j.1` and `0` otherwise. -/
def extractParityMat (R : Type*) [Semiring R] (i j : Fin 2) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (2 * n + 1 + i.1 + j.1)) R :=
  Matrix.of fun h k ↦ if k.1 = 2 * h.1 + j.1 then 1 else 0

theorem extractParityMat_def (R : Type*) [Semiring R] (i j : Fin 2) (n : ℕ) :
    extractParityMat R i j n =
      Matrix.of fun h k ↦ if k.1 = 2 * h.1 + j.1 then 1 else 0 := rfl

@[simp, grind =] theorem extractParityMat_apply {R : Type*} [Semiring R] (i j : Fin 2) (n : ℕ)
    (h : Fin (n + 1)) (k : Fin (2 * n + 1 + i.1 + j.1)) :
    extractParityMat R i j n h k = if k.1 = 2 * h.1 + j.1 then 1 else 0 := rfl

/-- Mapping `extractParityMat R i j n` through a semiring homomorphism `f : R →+* S` yields
`extractParityMat S i j n`. -/
@[simp] theorem map_extractParityMat {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (i j : Fin 2) (n : ℕ) :
    (extractParityMat R i j n).map f = extractParityMat S i j n := by
  ext h k
  simp only [Matrix.map_apply, extractParityMat_apply]
  split_ifs <;> simp

/-- Right-pseudoinverse identity `J_n^{(i,j)} * (J_n^{(i,j)})ᵀ = 1`. -/
@[simp] theorem extractParityMat_mul_transpose (R : Type*) [Semiring R] (i j : Fin 2) (n : ℕ) :
    extractParityMat R i j n * (extractParityMat R i j n)ᵀ = 1 := by
  ext h₁ h₂
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * h₁.1 + j.1, two_mul_add_lt i j n h₁⟩]
  · simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  · intro r _ hr
    have hne : r.1 ≠ 2 * h₁.1 + j.1 := fun heq ↦ hr (Fin.ext heq)
    simp [hne]
  · simp

/-- Every parity extraction matrix `extractParityMat R i j n` has full row rank `n + 1`. -/
theorem extractParityMat_rank (R : Type*) [CommSemiring R] [StrongRankCondition R]
    (i j : Fin 2) (n : ℕ) : (extractParityMat R i j n).rank = n + 1 := by
  classical
  refine le_antisymm (by simpa using (extractParityMat R i j n).rank_le_height) ?_
  calc n + 1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).rank := by simp
    _ = (extractParityMat R i j n * (extractParityMat R i j n)ᵀ).rank := by
      rw [extractParityMat_mul_transpose]
    _ ≤ (extractParityMat R i j n).rank := Matrix.rank_mul_le_left _ _

/-- An index `r : Fin (2 * n + 1 + i.1 + j.1)` has the form `2 * h.1 + j.1` for some
`h : Fin (n + 1)` iff `r.1 % 2 = j.1`. -/
theorem exists_two_mul_add_iff_mod_two_eq (i j : Fin 2) (n : ℕ)
    (r : Fin (2 * n + 1 + i.1 + j.1)) :
    (∃ h : Fin (n + 1), r.1 = 2 * h.1 + j.1) ↔ r.1 % 2 = j.1 := by
  have hr := r.2
  have hi := i.2
  have hj := j.2
  refine ⟨fun ⟨h, hh⟩ ↦ by omega, fun hmod ↦ ?_⟩
  have hdiv : r.1 / 2 < n + 1 := by omega
  have hrep : r.1 = 2 * (r.1 / 2) + j.1 := by omega
  exact ⟨⟨r.1 / 2, hdiv⟩, hrep⟩

/-- The product `(J_n^{(i,j)})ᵀ * J_n^{(i,j)}` is the diagonal projector onto indices
`r.1 = 2 * h.1 + j.1` (equivalently `r.1 % 2 = j.1`). -/
theorem transpose_mul_extractParityMat_apply (R : Type*) [Semiring R] (i j : Fin 2) (n : ℕ)
    (r s : Fin (2 * n + 1 + i.1 + j.1)) :
    ((extractParityMat R i j n)ᵀ * extractParityMat R i j n) r s =
      if r = s ∧ r.1 % 2 = j.1 then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hr := r.2
  have hi := i.2
  have hj := j.2
  by_cases hmod : r.1 % 2 = j.1
  · have hlt : r.1 / 2 < n + 1 := by omega
    have hrs : r.1 = 2 * (r.1 / 2) + j.1 := by omega
    rw [Finset.sum_eq_single ⟨r.1 / 2, hlt⟩]
    · by_cases heq : r = s
      · subst heq; simp [← hrs, hmod]
      · have hsne : s.1 ≠ 2 * (r.1 / 2) + j.1 := fun h ↦ heq (Fin.ext (hrs.trans h.symm))
        simp [heq, hsne]
    · intro h _ hne
      have hne' : r.1 ≠ 2 * h.1 + j.1 := by
        intro heq
        apply hne
        ext
        change h.1 = r.1 / 2
        omega
      simp [hne']
    · simp
  · have hzero : ∀ h : Fin (n + 1),
        (extractParityMat R i j n)ᵀ r h * extractParityMat R i j n h s = 0 := fun h ↦ by
      have hne : r.1 ≠ 2 * h.1 + j.1 := by omega
      simp [hne]
    rw [Finset.sum_eq_zero fun h _ ↦ hzero h]
    simp [hmod]

/-- On indices `2 * h.1 + j.1`, the diagonal entry of `(J_n^{(i,j)})ᵀ * J_n^{(i,j)}` is `1`. -/
theorem transpose_mul_extractParityMat_diag_two_mul_add (R : Type*) [Semiring R]
    (i j : Fin 2) (n : ℕ) (h : Fin (n + 1)) :
    ((extractParityMat R i j n)ᵀ * extractParityMat R i j n)
      ⟨2 * h.1 + j.1, by omega⟩ ⟨2 * h.1 + j.1, by omega⟩ = 1 := by
  rw [transpose_mul_extractParityMat_apply]
  have hmod : (2 * h.1 + j.1) % 2 = j.1 := by have hj := j.2; omega
  simp [hmod]

/-- Partition of unity at size `2 * n + 2`: `(J_n^{(1,0)})ᵀ J_n^{(1,0)} + (J_n^{(0,1)})ᵀ J_n^{(0,1)}
= 1`. -/
theorem transpose_mul_extractParityMat_add_even_odd (R : Type*) [Semiring R] (n : ℕ) :
    (extractParityMat R 1 0 n)ᵀ * extractParityMat R 1 0 n +
      (extractParityMat R 0 1 n)ᵀ * extractParityMat R 0 1 n = 1 := by
  ext r s
  rw [Matrix.add_apply, transpose_mul_extractParityMat_apply,
    transpose_mul_extractParityMat_apply, Matrix.one_apply]
  by_cases heq : r = s
  · subst heq
    rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm <;> simp [hm]
  · simp [heq]

/-- Partition of unity at size `2 * n + 3`:
`(J_{n+1}^{(0,0)})ᵀ J_{n+1}^{(0,0)} + (J_n^{(1,1)})ᵀ J_n^{(1,1)} = 1`. -/
theorem transpose_mul_extractParityMat_add_succ_even_odd (R : Type*) [Semiring R] (n : ℕ) :
    (extractParityMat R 0 0 (n + 1))ᵀ * extractParityMat R 0 0 (n + 1) +
      (extractParityMat R 1 1 n)ᵀ * extractParityMat R 1 1 n = 1 := by
  ext r s
  rw [Matrix.add_apply, transpose_mul_extractParityMat_apply,
    transpose_mul_extractParityMat_apply, Matrix.one_apply]
  by_cases heq : r = s
  · subst heq
    rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm <;> simp [hm]
  · simp [heq]

/-- Left multiplication by `extractParityMat R i j n` selects rows `2 * h + j` (even 0-based rows
for `j = 0`, odd 0-based rows for `j = 1`). -/
theorem extractParityMat_mul_apply {R α : Type*} [Semiring R] (i j : Fin 2) (n : ℕ)
    (A : Matrix (Fin (2 * n + 1 + i.1 + j.1)) α R) (h : Fin (n + 1)) (c : α) :
    (extractParityMat R i j n * A) h c = A ⟨2 * h.1 + j.1, by omega⟩ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * h.1 + j.1, two_mul_add_lt i j n h⟩]
  · simp
  · intro r _ hr
    have hne : r.1 ≠ 2 * h.1 + j.1 := fun heq ↦ hr (Fin.ext heq)
    simp [hne]
  · simp

/-- Right multiplication by `(extractParityMat R i j n)ᵀ` selects columns `2 * h + j` (even
0-based columns for `j = 0`, odd 0-based columns for `j = 1`). -/
theorem mul_extractParityMat_transpose_apply {R α : Type*} [Semiring R] (i j : Fin 2) (n : ℕ)
    (A : Matrix α (Fin (2 * n + 1 + i.1 + j.1)) R) (r : α) (h : Fin (n + 1)) :
    (A * (extractParityMat R i j n)ᵀ) r h = A r ⟨2 * h.1 + j.1, by omega⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * h.1 + j.1, two_mul_add_lt i j n h⟩]
  · simp
  · intro k _ hk
    have hne : k.1 ≠ 2 * h.1 + j.1 := fun heq ↦ hk (Fin.ext heq)
    simp [hne]
  · simp

/-- Sandwiched extraction `J_m^{(i₁,j₁)} * A * (J_n^{(i₂,j₂)})ᵀ` selects entry
`(2 * h₁ + j₁, 2 * h₂ + j₂)`. -/
theorem extractParityMat_mul_mul_transpose_apply {R : Type*} [Semiring R]
    (i₁ j₁ i₂ j₂ : Fin 2) (m n : ℕ)
    (A : Matrix (Fin (2 * m + 1 + i₁.1 + j₁.1)) (Fin (2 * n + 1 + i₂.1 + j₂.1)) R)
    (h₁ : Fin (m + 1)) (h₂ : Fin (n + 1)) :
    (extractParityMat R i₁ j₁ m * A * (extractParityMat R i₂ j₂ n)ᵀ) h₁ h₂ =
      A ⟨2 * h₁.1 + j₁.1, by omega⟩ ⟨2 * h₂.1 + j₂.1, by omega⟩ := by
  rw [Matrix.mul_assoc, extractParityMat_mul_apply, mul_extractParityMat_transpose_apply]

/-- Left matrix-vector multiplication by `extractParityMat R i j n` extracts the entries at
indices `2 * h + j`. -/
theorem extractParityMat_mulVec_apply {R : Type*} [Semiring R] (i j : Fin 2) (n : ℕ)
    (v : Fin (2 * n + 1 + i.1 + j.1) → R) (h : Fin (n + 1)) :
    (extractParityMat R i j n *ᵥ v) h = v ⟨2 * h.1 + j.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single ⟨2 * h.1 + j.1, two_mul_add_lt i j n h⟩]
  · simp
  · intro k _ hk
    have hne : k.1 ≠ 2 * h.1 + j.1 := fun heq ↦ hk (Fin.ext heq)
    simp [hne]
  · simp

/-- Left matrix-vector multiplication by `(extractParityMat R i j n)ᵀ` places `v (k / 2)` at
indices with `k.1 % 2 = j.1` and `0` in the opposite parity. -/
theorem transpose_extractParityMat_mulVec_apply {R : Type*} [Semiring R] (i j : Fin 2) (n : ℕ)
    (v : Fin (n + 1) → R) (k : Fin (2 * n + 1 + i.1 + j.1)) :
    ((extractParityMat R i j n)ᵀ *ᵥ v) k =
      if hk : k.1 % 2 = j.1 then v ⟨k.1 / 2, by omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hlt := k.2
  have hi := i.2
  have hj := j.2
  by_cases hk : k.1 % 2 = j.1
  · have hdiv : k.1 / 2 < n + 1 := by omega
    have hrep : k.1 = 2 * (k.1 / 2) + j.1 := by omega
    rw [Finset.sum_eq_single ⟨k.1 / 2, hdiv⟩]
    · simp [hk, ← hrep]
    · intro h _ hne
      have hne' : k.1 ≠ 2 * h.1 + j.1 := by
        intro heq
        apply hne
        ext
        change h.1 = k.1 / 2
        omega
      simp [hne']
    · simp
  · have hzero : ∀ h : Fin (n + 1), (extractParityMat R i j n)ᵀ k h * v h = 0 := fun h ↦ by
      have hne : k.1 ≠ 2 * h.1 + j.1 := by omega
      simp [hne]
    rw [Finset.sum_eq_zero fun h _ ↦ hzero h]
    simp [hk]

/-- Cross-parity orthogonality: `J_n^{(1,0)} * (J_n^{(0,1)})ᵀ = 0`. -/
@[simp] theorem extractParityMat_one_zero_mul_zero_one_transpose (R : Type*) [Semiring R]
    (n : ℕ) : extractParityMat R 1 0 n * (extractParityMat R 0 1 n)ᵀ = 0 := by
  ext h₁ h₂
  rw [extractParityMat_mul_apply]
  simp only [Matrix.transpose_apply, extractParityMat_apply, Fin.val_zero, Fin.val_one, add_zero,
    Matrix.zero_apply]
  split_ifs with h
  · omega
  · rfl

/-- Cross-parity orthogonality: `J_n^{(0,1)} * (J_n^{(1,0)})ᵀ = 0`. -/
@[simp] theorem extractParityMat_zero_one_mul_one_zero_transpose (R : Type*) [Semiring R]
    (n : ℕ) : extractParityMat R 0 1 n * (extractParityMat R 1 0 n)ᵀ = 0 := by
  ext h₁ h₂
  rw [extractParityMat_mul_apply]
  simp only [Matrix.transpose_apply, extractParityMat_apply, Fin.val_one, Fin.val_zero, add_zero,
    Matrix.zero_apply]
  split_ifs with h
  · omega
  · rfl

/-- Cross-parity orthogonality: `J_{n+1}^{(0,0)} * (J_n^{(1,1)})ᵀ = 0`. -/
@[simp] theorem extractParityMat_zero_zero_succ_mul_one_one_transpose (R : Type*) [Semiring R]
    (n : ℕ) : extractParityMat R 0 0 (n + 1) * (extractParityMat R 1 1 n)ᵀ = 0 := by
  ext h₁ h₂
  rw [extractParityMat_mul_apply]
  simp only [Matrix.transpose_apply, extractParityMat_apply, Fin.val_zero, Fin.val_one, add_zero,
    Matrix.zero_apply]
  split_ifs with h
  · omega
  · rfl

/-- Cross-parity orthogonality: `J_n^{(1,1)} * (J_{n+1}^{(0,0)})ᵀ = 0`. -/
@[simp] theorem extractParityMat_one_one_mul_zero_zero_succ_transpose (R : Type*) [Semiring R]
    (n : ℕ) : extractParityMat R 1 1 n * (extractParityMat R 0 0 (n + 1))ᵀ = 0 := by
  ext h₁ h₂
  rw [extractParityMat_mul_apply]
  simp only [Matrix.transpose_apply, extractParityMat_apply, Fin.val_one, Fin.val_zero, add_zero,
    Matrix.zero_apply]
  split_ifs with h
  · omega
  · rfl

end ParityExtractionMatrices

/-! ### 2. Parity-Shift Commutation Identities (Lemma `J-L`) -/

section ParityShiftCommutation

private lemma bivariateShiftMat₁_mul_apply {R α : Type*} [Semiring R] (n : ℕ)
    (A : Matrix (Fin (n + 2)) α R) (h : Fin (n + 1)) (c : α) :
    (bivariateShiftMat₁ R n * A) h c = A h.castSucc c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single h.castSucc]
  · simp
  · intro r _ hr
    have hne : h.1 ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
    simp [hne]
  · simp

private lemma bivariateShiftMat₂_mul_apply {R α : Type*} [Semiring R] (n : ℕ)
    (A : Matrix (Fin (n + 2)) α R) (h : Fin (n + 1)) (c : α) :
    (bivariateShiftMat₂ R n * A) h c = A h.succ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single h.succ]
  · simp
  · intro r _ hr
    have hne : h.1 + 1 ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
    simp [hne]
  · simp

/-- First `J-L` identity for `k = 0`: `J_n^{(0,0)} * L_{2n,1} = J_n^{(1,0)}`. -/
theorem extractParityMat_zero_zero_mul_bivariateShiftMat₁ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 0 0 n * bivariateShiftMat₁ R (2 * n) = extractParityMat R 1 0 n := by
  ext h c
  rw [extractParityMat_mul_apply]
  simp only [bivariateShiftMat₁_apply, extractParityMat_apply, Fin.val_zero, add_zero]
  simp [eq_comm]

/-- First `J-L` identity for `k = 1`: `J_n^{(0,0)} * L_{2n,2} = J_n^{(0,1)}`. -/
theorem extractParityMat_zero_zero_mul_bivariateShiftMat₂ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 0 0 n * bivariateShiftMat₂ R (2 * n) = extractParityMat R 0 1 n := by
  ext h c
  rw [extractParityMat_mul_apply]
  simp only [bivariateShiftMat₂_apply, extractParityMat_apply, Fin.val_zero, Fin.val_one, add_zero]
  simp [eq_comm]

/-- Second `J-L` identity for `k = 0`: `J_n^{(1,1)} * L_{2n+2,1} = L_{n,1} * J_{n+1}^{(0,1)}`. -/
theorem extractParityMat_one_one_mul_bivariateShiftMat₁ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 1 1 n * bivariateShiftMat₁ R (2 * n + 2) =
      bivariateShiftMat₁ R n * extractParityMat R 0 1 (n + 1) := by
  ext h c
  rw [extractParityMat_mul_apply, bivariateShiftMat₁_mul_apply]
  simp [eq_comm]

/-- Second `J-L` identity for `k = 1`: `J_n^{(1,1)} * L_{2n+2,2} = L_{n,2} * J_{n+1}^{(1,0)}`. -/
theorem extractParityMat_one_one_mul_bivariateShiftMat₂ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 1 1 n * bivariateShiftMat₂ R (2 * n + 2) =
      bivariateShiftMat₂ R n * extractParityMat R 1 0 (n + 1) := by
  ext h c
  rw [extractParityMat_mul_apply, bivariateShiftMat₂_mul_apply]
  simp only [bivariateShiftMat₂_apply, extractParityMat_apply, Fin.val_one, Fin.val_zero,
    Fin.val_succ, add_zero]
  have heq : (2 * h.1 + 1 + 1 = c.1) ↔ (c.1 = 2 * (h.1 + 1)) := by omega
  simp [heq]

/-- Third `J-L` identity for `k = 0`: `J_n^{(0,1)} * L_{2n+1,1} = J_n^{(1,1)}`. -/
theorem extractParityMat_zero_one_mul_bivariateShiftMat₁ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 0 1 n * bivariateShiftMat₁ R (2 * n + 1) = extractParityMat R 1 1 n := by
  ext h c
  rw [extractParityMat_mul_apply]
  simp [eq_comm]

/-- Third `J-L` identity for `k = 1`: `J_n^{(1,0)} * L_{2n+1,2} = J_n^{(1,1)}`. -/
theorem extractParityMat_one_zero_mul_bivariateShiftMat₂ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 1 0 n * bivariateShiftMat₂ R (2 * n + 1) = extractParityMat R 1 1 n := by
  ext h c
  rw [extractParityMat_mul_apply]
  simp [eq_comm]

/-- Repaired fourth `J-L` identity for `k = 0`:
`J_n^{(1,0)} * L_{2n+1,1} = L_{n,1} * J_{n+1}^{(0,0)}`. -/
theorem extractParityMat_one_zero_mul_bivariateShiftMat₁ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 1 0 n * bivariateShiftMat₁ R (2 * n + 1) =
      bivariateShiftMat₁ R n * extractParityMat R 0 0 (n + 1) := by
  ext h c
  rw [extractParityMat_mul_apply, bivariateShiftMat₁_mul_apply]
  simp [eq_comm]

/-- Repaired fourth `J-L` identity for `k = 1`:
`J_n^{(0,1)} * L_{2n+1,2} = L_{n,2} * J_{n+1}^{(0,0)}`. -/
theorem extractParityMat_zero_one_mul_bivariateShiftMat₂ (R : Type*) [Semiring R] (n : ℕ) :
    extractParityMat R 0 1 n * bivariateShiftMat₂ R (2 * n + 1) =
      bivariateShiftMat₂ R n * extractParityMat R 0 0 (n + 1) := by
  ext h c
  rw [extractParityMat_mul_apply, bivariateShiftMat₂_mul_apply]
  simp only [bivariateShiftMat₂_apply, extractParityMat_apply, Fin.val_one, Fin.val_zero,
    Fin.val_succ, add_zero]
  have heq : (2 * h.1 + 1 + 1 = c.1) ↔ (c.1 = 2 * (h.1 + 1)) := by omega
  simp [heq]

/-- Unified first `J-L` identity for `k : Fin 2`:
`J_n^{(0,0)} * L_{2n,k} = J_n^{(1-k, k)}` (up to the column dimension cast
`2 * n + 2 = 2 * n + 1 + (1 - k).1 + k.1`). -/
theorem extractParityMat_zero_zero_mul_bivariateShiftMat (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    extractParityMat R 0 0 n * bivariateShiftMat R k (2 * n) =
      (extractParityMat R (1 - k) k n).submatrix id (Fin.cast (by fin_cases k <;> rfl)) := by
  fin_cases k
  · simpa using extractParityMat_zero_zero_mul_bivariateShiftMat₁ R n
  · simpa using extractParityMat_zero_zero_mul_bivariateShiftMat₂ R n

/-- Unified second `J-L` identity for `k : Fin 2`:
`J_n^{(1,1)} * L_{2n+2,k} = L_{n,k} * J_{n+1}^{(k, 1-k)}` (up to the column dimension cast
`2 * n + 4 = 2 * (n + 1) + 1 + k.1 + (1 - k).1`). -/
theorem extractParityMat_one_one_mul_bivariateShiftMat (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    extractParityMat R 1 1 n * bivariateShiftMat R k (2 * n + 2) =
      bivariateShiftMat R k n *
        (extractParityMat R k (1 - k) (n + 1)).submatrix id
          (Fin.cast (by fin_cases k <;> rfl)) := by
  fin_cases k
  · simpa using extractParityMat_one_one_mul_bivariateShiftMat₁ R n
  · simpa using extractParityMat_one_one_mul_bivariateShiftMat₂ R n

/-- Unified third `J-L` identity for `k : Fin 2`:
`J_n^{(k, 1-k)} * L_{2n+1,k} = J_n^{(1,1)}` (up to the column dimension cast
`2 * n + 2 = 2 * n + 1 + k.1 + (1 - k).1`). -/
theorem extractParityMat_self_one_sub_mul_bivariateShiftMat (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    (extractParityMat R k (1 - k) n).submatrix id (Fin.cast (by fin_cases k <;> rfl)) *
        bivariateShiftMat R k (2 * n + 1) =
      extractParityMat R 1 1 n := by
  fin_cases k
  · simpa using extractParityMat_zero_one_mul_bivariateShiftMat₁ R n
  · simpa using extractParityMat_one_zero_mul_bivariateShiftMat₂ R n

/-- Unified repaired fourth `J-L` identity for `k : Fin 2`:
`J_n^{(1-k, k)} * L_{2n+1,k} = L_{n,k} * J_{n+1}^{(0,0)}` (up to the column dimension cast
`2 * n + 2 = 2 * n + 1 + (1 - k).1 + k.1`). -/
theorem extractParityMat_one_sub_self_mul_bivariateShiftMat (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    (extractParityMat R (1 - k) k n).submatrix id (Fin.cast (by fin_cases k <;> rfl)) *
        bivariateShiftMat R k (2 * n + 1) =
      bivariateShiftMat R k n * extractParityMat R 0 0 (n + 1) := by
  fin_cases k
  · simpa using extractParityMat_one_zero_mul_bivariateShiftMat₁ R n
  · simpa using extractParityMat_zero_one_mul_bivariateShiftMat₂ R n

/-- Cast-free double-shift commutation for `(0, 0)`:
`J_n^{(0,0)} * L_{2n,k} * L_{2n+1,k} = L_{n,k} * J_{n+1}^{(0,0)}`. -/
theorem extractParityMat_zero_zero_mul_bivariateShiftMat_sq (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    extractParityMat R 0 0 n * bivariateShiftMat R k (2 * n) *
        bivariateShiftMat R k (2 * n + 1) =
      bivariateShiftMat R k n * extractParityMat R 0 0 (n + 1) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · rw [bivariateShiftMat_zero, bivariateShiftMat_zero, bivariateShiftMat_zero,
      extractParityMat_zero_zero_mul_bivariateShiftMat₁,
      extractParityMat_one_zero_mul_bivariateShiftMat₁]
  · rw [bivariateShiftMat_one, bivariateShiftMat_one, bivariateShiftMat_one,
      extractParityMat_zero_zero_mul_bivariateShiftMat₂,
      extractParityMat_zero_one_mul_bivariateShiftMat₂]

/-- Cast-free double-shift commutation for `(1, 1)`:
`J_n^{(1,1)} * L_{2n+2,k} * L_{2n+3,k} = L_{n,k} * J_{n+1}^{(1,1)}`. -/
theorem extractParityMat_one_one_mul_bivariateShiftMat_sq (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    extractParityMat R 1 1 n * bivariateShiftMat R k (2 * n + 2) *
        bivariateShiftMat R k (2 * n + 3) =
      bivariateShiftMat R k n * extractParityMat R 1 1 (n + 1) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · rw [bivariateShiftMat_zero, bivariateShiftMat_zero, bivariateShiftMat_zero,
      extractParityMat_one_one_mul_bivariateShiftMat₁, Matrix.mul_assoc]
    exact congrArg (bivariateShiftMat₁ R n * ·)
      (extractParityMat_zero_one_mul_bivariateShiftMat₁ R (n + 1))
  · rw [bivariateShiftMat_one, bivariateShiftMat_one, bivariateShiftMat_one,
      extractParityMat_one_one_mul_bivariateShiftMat₂, Matrix.mul_assoc]
    exact congrArg (bivariateShiftMat₂ R n * ·)
      (extractParityMat_one_zero_mul_bivariateShiftMat₂ R (n + 1))

/-- Cast-free double-shift commutation for `(1, 0)`:
`J_n^{(1,0)} * L_{2n+1,k} * L_{2n+2,k} = L_{n,k} * J_{n+1}^{(1,0)}`. -/
theorem extractParityMat_one_zero_mul_bivariateShiftMat_sq (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    extractParityMat R 1 0 n * bivariateShiftMat R k (2 * n + 1) *
        bivariateShiftMat R k (2 * n + 2) =
      bivariateShiftMat R k n * extractParityMat R 1 0 (n + 1) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · rw [bivariateShiftMat_zero, bivariateShiftMat_zero, bivariateShiftMat_zero,
      extractParityMat_one_zero_mul_bivariateShiftMat₁, Matrix.mul_assoc]
    exact congrArg (bivariateShiftMat₁ R n * ·)
      (extractParityMat_zero_zero_mul_bivariateShiftMat₁ R (n + 1))
  · rw [bivariateShiftMat_one, bivariateShiftMat_one, bivariateShiftMat_one,
      extractParityMat_one_zero_mul_bivariateShiftMat₂,
      extractParityMat_one_one_mul_bivariateShiftMat₂]

/-- Cast-free double-shift commutation for `(0, 1)`:
`J_n^{(0,1)} * L_{2n+1,k} * L_{2n+2,k} = L_{n,k} * J_{n+1}^{(0,1)}`. -/
theorem extractParityMat_zero_one_mul_bivariateShiftMat_sq (R : Type*) [Semiring R]
    (k : Fin 2) (n : ℕ) :
    extractParityMat R 0 1 n * bivariateShiftMat R k (2 * n + 1) *
        bivariateShiftMat R k (2 * n + 2) =
      bivariateShiftMat R k n * extractParityMat R 0 1 (n + 1) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · rw [bivariateShiftMat_zero, bivariateShiftMat_zero, bivariateShiftMat_zero,
      extractParityMat_zero_one_mul_bivariateShiftMat₁,
      extractParityMat_one_one_mul_bivariateShiftMat₁]
  · rw [bivariateShiftMat_one, bivariateShiftMat_one, bivariateShiftMat_one,
      extractParityMat_zero_one_mul_bivariateShiftMat₂, Matrix.mul_assoc]
    exact congrArg (bivariateShiftMat₂ R n * ·)
      (extractParityMat_zero_zero_mul_bivariateShiftMat₂ R (n + 1))

end ParityShiftCommutation

/-! ### 3. Linear Christoffel Short Relations Summary -/

section ChristoffelShortRel

/-- Paper-facing summary of the linear Christoffel short relations for `W^*(x, y) = (a x + b y) W`
with `|a| + |b| > 0`: packages the direct and inverse short relations, full column rank of
`christoffelShortM`, and invertibility of `christoffelShortN` and of both Gram sequences. -/
theorem christoffel_shortRel_summary {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {P PStar : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G GStar : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {a b : ℝ}
    (hP : IsBivariateMonicOPS Ω W P G)
    (hPStar : IsBivariateMonicOPS Ω (fun z ↦ (a * z.1 + b * z.2) * W z) PStar GStar)
    (hab : 0 < |a| + |b|) :
    (∀ n : ℕ,
      P (n + 1) = PStar (n + 1) + ((christoffelShortM G GStar a b n).map C) *ᵥ PStar n) ∧
    (∀ n : ℕ, (fun i ↦ (C a * X 0 + C b * X 1) * PStar n i) =
      ((a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n).map C) *ᵥ P (n + 1) +
        ((christoffelShortN G GStar n).map C) *ᵥ P n) ∧
    (∀ n : ℕ, (christoffelShortM G GStar a b n).rank = n + 1) ∧
    (∀ n : ℕ, IsUnit (christoffelShortN G GStar n)) ∧
    (∀ n : ℕ, IsUnit (G n) ∧ IsUnit (GStar n)) := by
  have hab' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    simp [h.1, h.2] at hab
  exact ⟨christoffel_linear_rel hP hPStar, christoffel_linear_mul_rel hP hPStar,
    rank_christoffelShortM hP hPStar hab', isUnit_christoffelShortN hP hPStar,
    fun n ↦ ⟨hP.isUnit_gram n, hPStar.isUnit_gram n⟩⟩

end ChristoffelShortRel

/-! ### 4. Graded Block-Matrix Algebra and Block Jacobi Matrix -/

section GradedBlockAlgebra

/-- Graded block vector whose `n`-th block has length `n + 1`. -/
abbrev GradedBlockVec (α : Type*) := ∀ n : ℕ, Fin (n + 1) → α

/-- Graded block matrix whose `(m, n)` block has dimension `(m + 1) × (n + 1)`. -/
abbrev GradedBlockMat (α : Type*) := ∀ m n : ℕ, Matrix (Fin (m + 1)) (Fin (n + 1)) α

/-- Banded block matrix-vector product `A * v`, summing `(A m n).map C *ᵥ v n` over
`n ∈ Finset.Icc (lo m) (hi m)`. -/
def bandedBlockMulVec (A : GradedBlockMat ℝ) (lo hi : ℕ → ℕ)
    (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) :
    GradedBlockVec (MvPolynomial (Fin 2) ℝ) :=
  fun m ↦ ∑ n ∈ Finset.Icc (lo m) (hi m), (A m n).map C *ᵥ v n

theorem bandedBlockMulVec_def (A : GradedBlockMat ℝ) (lo hi : ℕ → ℕ)
    (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) :
    bandedBlockMulVec A lo hi v =
      fun m ↦ ∑ n ∈ Finset.Icc (lo m) (hi m), (A m n).map C *ᵥ v n := rfl

@[simp, grind =] theorem bandedBlockMulVec_apply (A : GradedBlockMat ℝ) (lo hi : ℕ → ℕ)
    (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) (m : ℕ) :
    bandedBlockMulVec A lo hi v m =
      ∑ n ∈ Finset.Icc (lo m) (hi m), (A m n).map C *ᵥ v n := rfl

/-- `bandedBlockMulVec` maps the zero graded vector to `0`. -/
@[simp] theorem bandedBlockMulVec_zero (A : GradedBlockMat ℝ) (lo hi : ℕ → ℕ) :
    bandedBlockMulVec A lo hi 0 = 0 := by
  funext m
  simp [bandedBlockMulVec_apply]

/-- Right additivity of `bandedBlockMulVec` in the graded vector argument. -/
theorem bandedBlockMulVec_add (A : GradedBlockMat ℝ) (lo hi : ℕ → ℕ)
    (v w : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) :
    bandedBlockMulVec A lo hi (v + w) =
      bandedBlockMulVec A lo hi v + bandedBlockMulVec A lo hi w := by
  funext m
  simp only [bandedBlockMulVec_apply, Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]

/-- Scalar polynomial multiplication commutes with `bandedBlockMulVec`. -/
theorem bandedBlockMulVec_mul_left (A : GradedBlockMat ℝ) (lo hi : ℕ → ℕ)
    (p : MvPolynomial (Fin 2) ℝ) (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) (m : ℕ) :
    bandedBlockMulVec A lo hi (fun n i ↦ p * v n i) m =
      fun i ↦ p * bandedBlockMulVec A lo hi v m i := by
  funext i
  simp only [bandedBlockMulVec_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Restricting or enlarging the summation band preserves `bandedBlockMulVec` when `A` vanishes on
the extra indices. -/
theorem bandedBlockMulVec_eq_of_band_subset (A : GradedBlockMat ℝ)
    {lo₁ hi₁ lo₂ hi₂ : ℕ → ℕ}
    (hsub : ∀ m, Finset.Icc (lo₁ m) (hi₁ m) ⊆ Finset.Icc (lo₂ m) (hi₂ m))
    (hzero : ∀ m n, n ∈ Finset.Icc (lo₂ m) (hi₂ m) → n ∉ Finset.Icc (lo₁ m) (hi₁ m) →
      A m n = 0)
    (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) :
    bandedBlockMulVec A lo₁ hi₁ v = bandedBlockMulVec A lo₂ hi₂ v := by
  funext m
  simp only [bandedBlockMulVec_apply]
  refine Finset.sum_subset (hsub m) fun n hn₂ hn₁ ↦ ?_
  rw [hzero m n hn₂ hn₁, Matrix.map_zero C (map_zero C), Matrix.zero_mulVec]

/-- Banded block matrix multiplication `A * B`, summing `A m r * B r n` over
`r ∈ Finset.Icc (lo m) (hi m)`. -/
def bandedBlockMul (A B : GradedBlockMat ℝ) (lo hi : ℕ → ℕ) : GradedBlockMat ℝ :=
  fun m n ↦ ∑ r ∈ Finset.Icc (lo m) (hi m), A m r * B r n

theorem bandedBlockMul_def (A B : GradedBlockMat ℝ) (lo hi : ℕ → ℕ) :
    bandedBlockMul A B lo hi =
      fun m n ↦ ∑ r ∈ Finset.Icc (lo m) (hi m), A m r * B r n := rfl

@[simp, grind =] theorem bandedBlockMul_apply (A B : GradedBlockMat ℝ) (lo hi : ℕ → ℕ)
    (m n : ℕ) :
    bandedBlockMul A B lo hi m n = ∑ r ∈ Finset.Icc (lo m) (hi m), A m r * B r n := rfl

/-- Restricting or enlarging the summation band preserves `bandedBlockMul` when `A` vanishes on
the extra indices. -/
theorem bandedBlockMul_eq_of_band_subset (A B : GradedBlockMat ℝ)
    {lo₁ hi₁ lo₂ hi₂ : ℕ → ℕ}
    (hsub : ∀ m, Finset.Icc (lo₁ m) (hi₁ m) ⊆ Finset.Icc (lo₂ m) (hi₂ m))
    (hzero : ∀ m r, r ∈ Finset.Icc (lo₂ m) (hi₂ m) → r ∉ Finset.Icc (lo₁ m) (hi₁ m) →
      A m r = 0) :
    bandedBlockMul A B lo₁ hi₁ = bandedBlockMul A B lo₂ hi₂ := by
  funext m n
  simp only [bandedBlockMul_apply]
  refine Finset.sum_subset (hsub m) fun r hr₂ hr₁ ↦ ?_
  rw [hzero m r hr₂ hr₁, Matrix.zero_mul]

private lemma map_C_sum_mulVec {m r : ℕ} (s : Finset ℕ)
    (F : ℕ → Matrix (Fin (m + 1)) (Fin (r + 1)) ℝ) (w : Fin (r + 1) → MvPolynomial (Fin 2) ℝ) :
    ((∑ k ∈ s, F k).map C) *ᵥ w = ∑ k ∈ s, ((F k).map C) *ᵥ w := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.map_zero C (map_zero C)]
  | insert a s ha ih =>
    have hadd : (F a + ∑ k ∈ s, F k).map (C (σ := Fin 2)) =
        (F a).map C + (∑ k ∈ s, F k).map C := by
      ext i j; simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Matrix.add_mulVec, ih]

private lemma map_C_mul_mulVec {m r n : ℕ} (M : Matrix (Fin (m + 1)) (Fin (r + 1)) ℝ)
    (N : Matrix (Fin (r + 1)) (Fin (n + 1)) ℝ) (w : Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    ((M * N).map C) *ᵥ w = (M.map C) *ᵥ ((N.map C) *ᵥ w) := by
  have hmul : (M * N).map (C (σ := Fin 2)) = M.map C * N.map C := by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmul, Matrix.mulVec_mulVec]

private lemma map_C_mulVec_sum {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin (r + 1)) ℝ)
    (s : Finset ℕ) (g : ℕ → Fin (r + 1) → MvPolynomial (Fin 2) ℝ) :
    (M.map C) *ᵥ (∑ k ∈ s, g k) = ∑ k ∈ s, (M.map C) *ᵥ g k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Matrix.mulVec_add, ih]

/-- General banded block associativity `(A * B) *ᵥ v = A *ᵥ (B *ᵥ v)` with separate bands
`[loA, hiA]` for `A`, `[loB, hiB]` for `B`, and `[loC, hiC]` for `A * B`, assuming `B` vanishes
outside `[loB, hiB]` and `bandedBlockMul A B loA hiA` vanishes outside `[loC, hiC]`. -/
theorem bandedBlockMul_mulVec_of_band (A B : GradedBlockMat ℝ)
    (loA hiA loB hiB loC hiC : ℕ → ℕ)
    (hB : ∀ r n, n ∉ Finset.Icc (loB r) (hiB r) → B r n = 0)
    (hAB : ∀ m n, n ∉ Finset.Icc (loC m) (hiC m) → bandedBlockMul A B loA hiA m n = 0)
    (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) :
    bandedBlockMulVec (bandedBlockMul A B loA hiA) loC hiC v =
      bandedBlockMulVec A loA hiA (bandedBlockMulVec B loB hiB v) := by
  funext m
  let U : Finset ℕ :=
    Finset.Icc (loC m) (hiC m) ∪ (Finset.Icc (loA m) (hiA m)).biUnion fun r ↦
      Finset.Icc (loB r) (hiB r)
  have hL : bandedBlockMulVec (bandedBlockMul A B loA hiA) loC hiC v m =
      ∑ n ∈ U, ((bandedBlockMul A B loA hiA m n).map C) *ᵥ v n := by
    rw [bandedBlockMulVec_apply]
    refine Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ ?_
    rw [hAB m n hn, Matrix.map_zero C (map_zero C), Matrix.zero_mulVec]
  have hR : bandedBlockMulVec A loA hiA (bandedBlockMulVec B loB hiB v) m =
      ∑ r ∈ Finset.Icc (loA m) (hiA m), ∑ n ∈ U, ((A m r * B r n).map C) *ᵥ v n := by
    rw [bandedBlockMulVec_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [bandedBlockMulVec_apply, map_C_mulVec_sum]
    have hsub : Finset.Icc (loB r) (hiB r) ⊆ U := fun x hx ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, hr, hx⟩)
    symm
    calc ∑ n ∈ U, ((A m r * B r n).map C) *ᵥ v n
        = ∑ n ∈ Finset.Icc (loB r) (hiB r), ((A m r * B r n).map C) *ᵥ v n := by
          symm
          refine Finset.sum_subset hsub fun n _ hn ↦ ?_
          rw [hB r n hn, Matrix.mul_zero, Matrix.map_zero C (map_zero C), Matrix.zero_mulVec]
      _ = ∑ n ∈ Finset.Icc (loB r) (hiB r), (A m r).map C *ᵥ ((B r n).map C *ᵥ v n) :=
          Finset.sum_congr rfl fun n _ ↦ map_C_mul_mulVec (A m r) (B r n) (v n)
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [bandedBlockMul_apply, map_C_sum_mulVec]

/-- Banded block associativity `(A * B) *ᵥ v = A *ᵥ (B *ᵥ v)` when `[loB r, hiB r] ⊆ [loC m, hiC m]`
for all `r ∈ [loA m, hiA m]` and `B` vanishes outside `[loB, hiB]`. -/
theorem bandedBlockMul_mulVec_of_subset (A B : GradedBlockMat ℝ)
    (loA hiA loB hiB loC hiC : ℕ → ℕ)
    (hB : ∀ r n, n ∉ Finset.Icc (loB r) (hiB r) → B r n = 0)
    (hsub : ∀ m r, r ∈ Finset.Icc (loA m) (hiA m) →
      Finset.Icc (loB r) (hiB r) ⊆ Finset.Icc (loC m) (hiC m))
    (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) :
    bandedBlockMulVec (bandedBlockMul A B loA hiA) loC hiC v =
      bandedBlockMulVec A loA hiA (bandedBlockMulVec B loB hiB v) :=
  bandedBlockMul_mulVec_of_band A B loA hiA loB hiB loC hiC hB (fun m n hn ↦ by
    rw [bandedBlockMul_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [hB r n fun hn' ↦ hn (hsub m r hr hn'), Matrix.mul_zero]) v

/-- Banded block associativity `(A * B) *ᵥ v = A *ᵥ (B *ᵥ v)` on a common band `[lo, hi]`,
assuming `B` and the banded product `bandedBlockMul A B lo hi` vanish outside `[lo, hi]`. -/
theorem bandedBlockMul_mulVec (A B : GradedBlockMat ℝ) (lo hi : ℕ → ℕ)
    (hB : ∀ r n, n ∉ Finset.Icc (lo r) (hi r) → B r n = 0)
    (hAB : ∀ m n, n ∉ Finset.Icc (lo m) (hi m) → bandedBlockMul A B lo hi m n = 0)
    (v : GradedBlockVec (MvPolynomial (Fin 2) ℝ)) :
    bandedBlockMulVec (bandedBlockMul A B lo hi) lo hi v =
      bandedBlockMulVec A lo hi (bandedBlockMulVec B lo hi v) :=
  bandedBlockMul_mulVec_of_band A B lo hi lo hi lo hi hB hAB v

/-- Block-tridiagonal Jacobi matrix whose `(m, n)` block is `bivariateShiftMat ℝ k m` for
`n = m + 1`, `D m` for `n = m`, `C (n + 1)` for `m = n + 1`, and `0` otherwise. -/
def blockJacobiMat (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin 2) : GradedBlockMat ℝ :=
  fun m n ↦
    if h₁ : n = m + 1 then
      (bivariateShiftMat ℝ k m).submatrix id (Fin.cast (by rw [h₁]))
    else if h₂ : m = n then
      (D m).submatrix id (Fin.cast (by rw [h₂]))
    else if h₃ : m = n + 1 then
      (C (n + 1)).submatrix (Fin.cast (by rw [h₃])) id
    else 0

theorem blockJacobiMat_def (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin 2) (m n : ℕ) :
    blockJacobiMat D C k m n =
      if h₁ : n = m + 1 then
        (bivariateShiftMat ℝ k m).submatrix id (Fin.cast (by rw [h₁]))
      else if h₂ : m = n then
        (D m).submatrix id (Fin.cast (by rw [h₂]))
      else if h₃ : m = n + 1 then
        (C (n + 1)).submatrix (Fin.cast (by rw [h₃])) id
      else 0 := rfl

/-- Super-diagonal block `(m, m + 1)` of `blockJacobiMat D C k` equals `bivariateShiftMat ℝ k m`. -/
@[simp] theorem blockJacobiMat_super (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin 2) (m : ℕ) :
    blockJacobiMat D C k m (m + 1) = bivariateShiftMat ℝ k m := by
  simp only [blockJacobiMat_def, ↓reduceDIte]
  ext i j
  rfl

/-- Diagonal block `(m, m)` of `blockJacobiMat D C k` equals `D m`. -/
@[simp] theorem blockJacobiMat_diag (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin 2) (m : ℕ) :
    blockJacobiMat D C k m m = D m := by
  have hne : m ≠ m + 1 := by omega
  simp only [blockJacobiMat_def, hne, ↓reduceDIte]
  ext i j
  rfl

/-- Sub-diagonal block `(n + 1, n)` of `blockJacobiMat D C k` equals `C (n + 1)`. -/
@[simp] theorem blockJacobiMat_sub (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin 2) (n : ℕ) :
    blockJacobiMat D C k (n + 1) n = C (n + 1) := by
  have h1 : n ≠ n + 1 + 1 := by omega
  have h2 : n + 1 ≠ n := by omega
  simp only [blockJacobiMat_def, h1, h2, ↓reduceDIte]
  ext i j
  rfl

/-- All blocks of `blockJacobiMat D C k` outside the tridiagonal band vanish. -/
theorem blockJacobiMat_eq_zero (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin 2) {m n : ℕ}
    (h1 : n ≠ m + 1) (h2 : m ≠ n) (h3 : m ≠ n + 1) :
    blockJacobiMat D C k m n = 0 := by
  simp only [blockJacobiMat_def, h1, h2, h3, ↓reduceDIte]

/-- Blocks of `blockJacobiMat D C k` outside `[m - 1, m + 1]` vanish. -/
theorem blockJacobiMat_eq_zero_of_not_mem_Icc
    (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin 2) {m n : ℕ}
    (hn : n ∉ Finset.Icc (m - 1) (m + 1)) :
    blockJacobiMat D C k m n = 0 := by
  rw [Finset.mem_Icc] at hn
  exact blockJacobiMat_eq_zero D C k (by omega) (by omega) (by omega)

/-- For any bivariate monic OPS `(P, G)`, the block Jacobi matrix `blockJacobiMat` formed from
`(bivariateShiftMat, bivariateRecD, bivariateRecC)` satisfies the block recurrence
`J_k *ᵥ P = X k * P` on every degree slice `m : ℕ`. -/
theorem bandedBlockMulVec_blockJacobiMat_eq {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (m : ℕ) :
    bandedBlockMulVec (blockJacobiMat (bivariateRecD Ω W P G k) (bivariateRecC G k) k)
        (fun n ↦ n - 1) (fun n ↦ n + 1) P m =
      fun i ↦ X k * P m i := by
  cases m with
  | zero =>
    simp only [bandedBlockMulVec_apply, Nat.zero_sub, zero_add]
    rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    simp only [blockJacobiMat_diag, blockJacobiMat_super, hP.three_term_recurrence_zero k]
    abel
  | succ s =>
    simp only [bandedBlockMulVec_apply, Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [blockJacobiMat_sub, blockJacobiMat_diag, blockJacobiMat_super,
      hP.three_term_recurrence_succ k s]
    abel

end GradedBlockAlgebra

end Papers.arxiv_2202_09575
