module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus P. Albion, "Universal characters
   twisted by roots of unity", arXiv:2212.07343, https://arxiv.org/abs/2212.07343, DOI:
   https://doi.org/10.5802/alco.320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07343.Defs

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Fin

/-!
# Rational Character Factorizations (Theorem 6.3)

This module formalizes Section 6.3 (`\label{Sec_CK}`, Theorem `\label{Thm_CK}` and its remarks
and Footnote 2) of Seamus P. Albion, *Universal characters twisted by roots of unity*,
`arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved under standard Lean axioms.

Because `univSymplecticMatrix` omits the scalar factor of `2` in its `0`-th column, Albion's
block row and column operations establish all four rational-character factorization identities
`(Eq_CK1)`–`(Eq_CK4)` integrally over any commutative ring `R` without requiring `2` to be
invertible.

## Main declarations

- `Papers.arxiv_2212_07343.univRational_self_eq_mul`: Identity `(Eq_CK1)` asserting
  $\mathrm{rs}_{\lambda,\lambda} = \mathrm{so}_\lambda \mathrm{so}_\lambda^-$.
- `Papers.arxiv_2212_07343.univRational_shiftOnesDiagram_eq_mul`: Identity `(Eq_CK2)` asserting
  $\mathrm{rs}_{\lambda + 1^n, \lambda} = \mathrm{o}_{\lambda + 1^n} \mathrm{sp}_\lambda$.
- `Papers.arxiv_2212_07343.univRational_takeRows_add_predRows_eq_mul`,
  `Papers.arxiv_2212_07343.univRationalTuple_predRowsTuple_eq_zero_of_rowLen_eq_zero`,
  `Papers.arxiv_2212_07343.univRational_eq_univSymplectic_mul_univOrthogonal_of_colLen_le`,
  `Papers.arxiv_2212_07343.univRationalTuple_predRowsTuple_eq_univRational`,
  `Papers.arxiv_2212_07343.univRational_takeRows_add_predRowsDiagram_eq_mul`:
  Identity `(Eq_CK3)`, Footnote 2 vanishing when $\lambda_n = 0$, and diagram form when
  $\lambda_n \ge 1$.
- `Papers.arxiv_2212_07343.univRational_shiftOnes_takeRows_add_eq_mul`: Identity `(Eq_CK4)`
  asserting $\mathrm{rs}_{\lambda_{[0,n)} + 1^n, \lambda_{[1,n]}} +
  \mathrm{rs}_{\lambda, \lambda_{[1,n)} + 1^{n-1}} =
  \mathrm{so}_{\lambda_{[0,n)} + 1^n} \mathrm{so}^-_{\lambda_{[1,n]}}$.
- `Papers.arxiv_2212_07343.bcLaurentSpecialization`,
  `Papers.arxiv_2212_07343.bcCollapseLaurent`,
  `Papers.arxiv_2212_07343.bcLaurentSpecialization_univRational`, and
  `Papers.arxiv_2212_07343.rationalFactorization_threeTwoOne_witness`:
  the $\mathrm{BC}_n$ reciprocal Laurent specialization $(x_0^\pm, \dots, x_{n-1}^\pm)$ on
  rational characters, its evaluation of `(Eq_CK1)`–`(Eq_CK4)`, and a non-degenerate witness on
  `n = 2`, $\lambda = (3, 2, 1)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Section 6.3 `\label{Sec_CK}`, Theorem `\label{Thm_CK}` (`main.tex:1704–1848`):
  - `(Eq_CK1)` (`main.tex:1714–1715`, proof `1756–1780`): `univRational_self_eq_mul`.
  - `(Eq_CK2)` (`main.tex:1717`, proof `1781–1805`): `univRational_shiftOnesDiagram_eq_mul`.
  - `(Eq_CK3)` (`main.tex:1723–1726`, proof `1806–1846`) and Footnote 2 (`1739–1741`):
    `univRational_takeRows_add_predRows_eq_mul`,
    `univRationalTuple_predRowsTuple_eq_zero_of_rowLen_eq_zero`,
    `univRational_eq_univSymplectic_mul_univOrthogonal_of_colLen_le`,
    `univRationalTuple_predRowsTuple_eq_univRational`,
    `univRational_takeRows_add_predRowsDiagram_eq_mul`.
  - `(Eq_CK4)` (`main.tex:1729–1732`, proof `1847`): `univRational_shiftOnes_takeRows_add_eq_mul`.
  - Remark (`main.tex:1736–1739`): `bcLaurentSpecialization`, `bcCollapseLaurent`,
    `bcCollapseLaurent_laurentBiSpecialization`, `bcLaurentSpecialization_univRational`,
    `bcCollapseLaurent_schurLaurent_add_const`, `bcLaurentSpecialization_eq_CK1`,
    `bcLaurentSpecialization_eq_CK2`, `bcLaurentSpecialization_eq_CK3`,
    `bcLaurentSpecialization_eq_CK4`, `rationalFactorization_threeTwoOne_witness`.
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction Matrix
open YoungDiagram (rationalStaircase)

/-! ### 1. Block unitriangular elimination helpers and `(Eq_CK1)`–`(Eq_CK2)` -/

section BasicFactorizations

private noncomputable def shiftAddOneMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
  Matrix.of fun p q ↦ if (p : ℕ) + 1 = (q : ℕ) then 1 else 0

variable {R : Type*} [CommRing R]

private lemma det_fromBlocks_one_zero_one_one {A : Type*} [CommRing A] (n : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) A) 0 (1 : Matrix (Fin n) (Fin n) A)
      (1 : Matrix (Fin n) (Fin n) A)).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma det_fromBlocks_one_zero_neg_one_one {A : Type*} [CommRing A] (n : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) A) 0 (-1 : Matrix (Fin n) (Fin n) A)
      (1 : Matrix (Fin n) (Fin n) A)).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma det_fromBlocks_one_neg_one_zero_one {A : Type*} [CommRing A] (n : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) A) (-1 : Matrix (Fin n) (Fin n) A) 0
      (1 : Matrix (Fin n) (Fin n) A)).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private lemma det_fromBlocks_one_shiftAddOne_zero_one (n : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (SymmetricFunction R))
      (shiftAddOneMatrix R n) 0 (1 : Matrix (Fin n) (Fin n) (SymmetricFunction R))).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private lemma det_fromBlocks_one_zero_shiftAddOne_one (n : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (SymmetricFunction R))
      0 (shiftAddOneMatrix R n) (1 : Matrix (Fin n) (Fin n) (SymmetricFunction R))).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma det_fromBlocks_one_zero_neg_shiftAddOne_one (n : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (SymmetricFunction R))
      0 (-shiftAddOneMatrix R n) (1 : Matrix (Fin n) (Fin n) (SymmetricFunction R))).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma mul_shiftAddOneMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) (SymmetricFunction R))
    (i j : Fin n) :
    (M * shiftAddOneMatrix R n) i j =
      if hj : (j : ℕ) = 0 then 0 else M i ⟨(j : ℕ) - 1, by omega⟩ := by
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) = 0
  · rw [dite_eq_left hj]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [shiftAddOneMatrix, hj]
  · rw [dite_eq_right hj]
    let k₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [shiftAddOneMatrix, Matrix.of_apply, k₀]
      have hk : (j : ℕ) - 1 + 1 = (j : ℕ) := by omega
      simp [hk]
    · intro k _ hk
      have hne : (k : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
      simp [shiftAddOneMatrix, hne]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot

private lemma shiftAddOneMatrix_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) (SymmetricFunction R))
    (i j : Fin n) :
    (shiftAddOneMatrix R n * M) i j =
      if hi : (i : ℕ) + 1 < n then M ⟨(i : ℕ) + 1, hi⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) + 1 < n
  · rw [dite_eq_left hi]
    let k₀ : Fin n := ⟨(i : ℕ) + 1, hi⟩
    rw [Finset.sum_eq_single k₀]
    · simp [shiftAddOneMatrix, k₀]
    · intro k _ hk
      have hne : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))
      simp [shiftAddOneMatrix, hne]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := k.isLt
    have hne : (i : ℕ) + 1 ≠ (k : ℕ) := by omega
    simp [shiftAddOneMatrix, hne]

/-- **Theorem 6.3 `(Eq_CK1)` (`main.tex:1714–1715`)**: for every Young diagram `lam` and
commutative ring `R`,
$\mathrm{rs}_{\lambda,\lambda} = \mathrm{so}_\lambda \mathrm{so}_\lambda^-$. -/
theorem univRational_self_eq_mul (lam : YoungDiagram) :
    univRational R lam lam = univOddOrthogonal R lam * univOddOrthogonalMinus R lam := by
  let n := lam.colLen 0
  let α : Fin n → ℤ := fun i ↦ (lam.rowLen i : ℤ)
  let M := univRationalTupleMatrix R α α
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 0 (-1) 1
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 0 1 1
  let A : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
    Matrix.of fun i j ↦ hsymmZ R (α i - i + j)
  let B : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
    Matrix.of fun i j ↦ hsymmZ R (α i - i - j - 1)
  have hM : M = Matrix.fromBlocks A B B A := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [M, A, B]
  have hprod : L * M * U =
      Matrix.fromBlocks (univOddOrthogonalMatrix R lam n) B 0
        (univOddOrthogonalMinusMatrix R lam n) := by
    rw [hM]
    simp only [L, U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, A, B, Matrix.of_apply, α,
        univOddOrthogonalMatrix_apply]
    · simp [B]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
        Matrix.zero_apply, A, B, Matrix.of_apply]
      ring
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, A, B,
        Matrix.of_apply, α, univOddOrthogonalMinusMatrix_apply]
      ring
  have hdet : (L * M * U).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_fromBlocks_one_zero_neg_one_one n,
      det_fromBlocks_one_zero_one_one n, one_mul, mul_one]
  rw [univRational_eq_det lam lam (le_refl n) (le_refl n),
    show (univRationalTupleMatrix R (fun i : Fin n ↦ (lam.rowLen i : ℤ))
      (fun i : Fin n ↦ (lam.rowLen i : ℤ))) = M from rfl,
    ← hdet, hprod, Matrix.det_fromBlocks_zero₂₁,
    univOddOrthogonal_eq_det lam (le_refl n),
    univOddOrthogonalMinus_eq_det lam (le_refl n)]

/-- **Theorem 6.3 `(Eq_CK2)` (`main.tex:1717`)**: for every Young diagram `lam` and `n ≥ ℓ(lam)`
over any commutative ring `R`,
$\mathrm{rs}_{\lambda + 1^n, \lambda} = \mathrm{o}_{\lambda + 1^n} \mathrm{sp}_\lambda$. -/
theorem univRational_shiftOnesDiagram_eq_mul (lam : YoungDiagram) {n : ℕ}
    (hlam : lam.colLen 0 ≤ n) :
    univRational R (shiftOnesDiagram n lam) lam =
      univOrthogonal R (shiftOnesDiagram n lam) * univSymplectic R lam := by
  let μ := shiftOnesDiagram n lam
  have hμ : μ.colLen 0 ≤ n := colLen_shiftOnesDiagram_le n lam
  let α : Fin n → ℤ := fun i ↦ (μ.rowLen i : ℤ)
  let β : Fin n → ℤ := fun i ↦ (lam.rowLen i : ℤ)
  have hμ_row : ∀ i : Fin n, (μ.rowLen i : ℤ) = (lam.rowLen i : ℤ) + 1 := fun i ↦ by
    simp [μ, rowLen_shiftOnesDiagram]
  have hα : ∀ i : Fin n, α i = (lam.rowLen i : ℤ) + 1 := hμ_row
  let M := univRationalTupleMatrix R α β
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 (-1) 0 1
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 (shiftAddOneMatrix R n) 0 1
  let A : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
    Matrix.of fun i j ↦ hsymmZ R (α i - i + j)
  let B : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
    Matrix.of fun i j ↦ hsymmZ R (α i - i - j - 1)
  let C : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
    Matrix.of fun i j ↦ hsymmZ R (β i - i - j - 1)
  let D : Matrix (Fin n) (Fin n) (SymmetricFunction R) :=
    Matrix.of fun i j ↦ hsymmZ R (β i - i + j)
  have hM : M = Matrix.fromBlocks A B C D := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [M, A, B, C, D]
  have hprod : L * M * U =
      Matrix.fromBlocks (univOrthogonalMatrix R μ n) 0 C (univSymplecticMatrix R lam n) := by
    rw [hM]
    simp only [L, U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.neg_apply,
        A, C, Matrix.of_apply, β, univOrthogonalMatrix_apply, hα i, hμ_row i]
      rw [← sub_eq_add_neg]
      congr 1; exact congrArg (hsymmZ R) (by ring)
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.zero_apply,
        mul_shiftAddOneMatrix]
      by_cases hj : (j : ℕ) = 0
      · rw [dite_eq_left hj, zero_add]
        simp only [Matrix.neg_apply, B, D, Matrix.of_apply, hα, β, hj, Nat.cast_zero, sub_zero]
        rw [show (lam.rowLen i : ℤ) + 1 - i - 1 = (lam.rowLen i : ℤ) - i + 0 by ring,
          add_neg_cancel]
      · rw [dite_eq_right hj]
        simp only [Matrix.neg_apply, A, B, C, D, Matrix.of_apply, hα, β]
        have h1 : (lam.rowLen i : ℤ) + 1 - i - j - 1 = (lam.rowLen i : ℤ) - i - j := by ring
        have h2 : (lam.rowLen i : ℤ) + 1 - i + ((⟨(j : ℕ) - 1, by omega⟩ : Fin n) : ℕ) =
            (lam.rowLen i : ℤ) - i + j := by dsimp; omega
        have h3 : (lam.rowLen i : ℤ) - i - ((⟨(j : ℕ) - 1, by omega⟩ : Fin n) : ℕ) - 1 =
            (lam.rowLen i : ℤ) - i - j := by dsimp; omega
        rw [h1, h2, h3]
        ring
    · simp only [Matrix.fromBlocks_apply₂₁]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, mul_shiftAddOneMatrix,
        univSymplecticMatrix_apply]
      by_cases hj : (j : ℕ) = 0
      · rw [dite_eq_left hj, zero_add, ite_eq_left hj]
        simp [D, β, hj]
      · rw [dite_eq_right hj, ite_eq_right hj]
        simp only [C, D, Matrix.of_apply, β]
        have harg : (lam.rowLen i : ℤ) - i - ((⟨(j : ℕ) - 1, by omega⟩ : Fin n) : ℕ) - 1 =
            (lam.rowLen i : ℤ) - i - j := by dsimp; omega
        rw [harg, add_comm]
  have hdet : (L * M * U).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_fromBlocks_one_neg_one_zero_one n,
      det_fromBlocks_one_shiftAddOne_zero_one n, one_mul, mul_one]
  rw [univRational_eq_det μ lam hμ hlam,
    show (univRationalTupleMatrix R (fun i : Fin n ↦ (μ.rowLen i : ℤ))
      (fun i : Fin n ↦ (lam.rowLen i : ℤ))) = M from rfl,
    ← hdet, hprod, Matrix.det_fromBlocks_zero₁₂,
    univOrthogonal_eq_det μ hμ, univSymplectic_eq_det lam hlam]

end BasicFactorizations

/-! ### 2. Index re-indexing, `(Eq_CK3)` + Footnote 2, and `(Eq_CK4)` -/

section ExtendedFactorizations

private noncomputable def ckColShiftEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin (n + 1) ⊕ Fin (n - 1) ≃ Fin n ⊕ Fin n where
  toFun
    | Sum.inl j =>
      if hj : (j : ℕ) = 0 then Sum.inr ⟨0, hn⟩
      else Sum.inl ⟨(j : ℕ) - 1, by omega⟩
    | Sum.inr j => Sum.inr ⟨(j : ℕ) + 1, by omega⟩
  invFun
    | Sum.inl j => Sum.inl ⟨(j : ℕ) + 1, by omega⟩
    | Sum.inr j =>
      if hj : (j : ℕ) = 0 then Sum.inl ⟨0, by omega⟩
      else Sum.inr ⟨(j : ℕ) - 1, by omega⟩
  left_inv x := by
    rcases x with j | j
    · by_cases hj : (j : ℕ) = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        simp [hj0]
      · simp only [hj, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp
  right_inv x := by
    rcases x with j | j
    · simp
    · by_cases hj : (j : ℕ) = 0
      · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
        simp [hj0]
      · simp only [hj, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private def ckRowShiftEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin (n + 1) ⊕ Fin (n - 1) ≃ Fin n ⊕ Fin n where
  toFun
    | Sum.inl i =>
      if hi : (i : ℕ) < n then Sum.inl ⟨i, hi⟩
      else Sum.inr ⟨n - 1, by omega⟩
    | Sum.inr i => Sum.inr ⟨i, by omega⟩
  invFun
    | Sum.inl i => Sum.inl ⟨i, by omega⟩
    | Sum.inr i =>
      if hi : (i : ℕ) + 1 < n then Sum.inr ⟨i, by omega⟩
      else Sum.inl (Fin.last n)
  left_inv x := by
    rcases x with i | i
    · by_cases hi : (i : ℕ) < n
      · simp [hi]
      · have hilast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        have hlt : ¬ (n - 1 : ℕ) + 1 < n := by omega
        simp [hilast, hlt]
    · have hi : (i : ℕ) + 1 < n := by omega
      simp [hi]
  right_inv x := by
    rcases x with i | i
    · simp
    · by_cases hi : (i : ℕ) + 1 < n
      · simp [hi]
      · have hilast : (i : ℕ) = n - 1 := by omega
        simp only [hi, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private lemma val_ck_sigmaCol {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + n)) :
    (((finCongr (by omega : (n + 1) + (n - 1) = n + n)).symm.trans
      (finSumFinEquiv.symm.trans ((ckColShiftEquiv n hn).trans finSumFinEquiv))) k : ℕ) =
    if (k : ℕ) = 0 then n else if (k : ℕ) < n + 1 then (k : ℕ) - 1 else (k : ℕ) := by
  have hk := k.isLt
  simp only [Equiv.trans_apply]
  by_cases hkn : (k : ℕ) < n + 1
  · have hcast : (finCongr (by omega : (n + 1) + (n - 1) = n + n)).symm k =
        Fin.castAdd (n - 1) ⟨k, hkn⟩ := Fin.ext rfl
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]
    by_cases hk0 : (k : ℕ) = 0
    · simp [ckColShiftEquiv, hk0, finSumFinEquiv_apply_right]
    · simp [ckColShiftEquiv, hk0, hkn, finSumFinEquiv_apply_left]
  · have hnat : (finCongr (by omega : (n + 1) + (n - 1) = n + n)).symm k =
        Fin.natAdd (n + 1) ⟨(k : ℕ) - (n + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hnat, finSumFinEquiv_symm_apply_natAdd]
    simp only [ckColShiftEquiv, Equiv.coe_fn_mk, finSumFinEquiv_apply_right, Fin.val_natAdd]
    have hk0 : (k : ℕ) ≠ 0 := by omega
    rw [ite_eq_right hk0, ite_eq_right hkn]
    omega

private lemma val_ck_sigmaRow {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + n)) :
    (((finCongr (by omega : (n + 1) + (n - 1) = n + n)).symm.trans
      (finSumFinEquiv.symm.trans ((ckRowShiftEquiv n hn).trans finSumFinEquiv))) k : ℕ) =
    if (k : ℕ) < n then (k : ℕ) else if (k : ℕ) = n then n + n - 1 else (k : ℕ) - 1 := by
  have hk := k.isLt
  simp only [Equiv.trans_apply]
  by_cases hkn : (k : ℕ) < n
  · have hcast : (finCongr (by omega : (n + 1) + (n - 1) = n + n)).symm k =
        Fin.castAdd (n - 1) ⟨k, by omega⟩ := Fin.ext rfl
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]
    simp [ckRowShiftEquiv, hkn, finSumFinEquiv_apply_left]
  · by_cases hkeq : (k : ℕ) = n
    · have hcast : (finCongr (by omega : (n + 1) + (n - 1) = n + n)).symm k =
          Fin.castAdd (n - 1) ⟨k, by omega⟩ := Fin.ext rfl
      rw [hcast, finSumFinEquiv_symm_apply_castAdd]
      simp only [ckRowShiftEquiv, Equiv.coe_fn_mk, dite_eq_right hkn,
        finSumFinEquiv_apply_right, Fin.val_natAdd, ite_eq_right hkn, ite_eq_left hkeq]
      omega
    · have hnat : (finCongr (by omega : (n + 1) + (n - 1) = n + n)).symm k =
          Fin.natAdd (n + 1) ⟨(k : ℕ) - (n + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hnat, finSumFinEquiv_symm_apply_natAdd]
      simp only [ckRowShiftEquiv, Equiv.coe_fn_mk, finSumFinEquiv_apply_right, Fin.val_natAdd,
        ite_eq_right hkn, ite_eq_right hkeq]
      omega

private noncomputable def ckMergedMatrix (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a : ℕ → ℤ) (d : ℤ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
  let α₁ : Fin n → ℤ := fun i ↦ a i + d
  let β₁ : Fin n → ℤ := fun i ↦ a ((i : ℕ) + 1)
  let α₂ : Fin (n + 1) → ℤ := fun i ↦ a i + d - 1
  let β₂ : Fin (n - 1) → ℤ := fun i ↦ a ((i : ℕ) + 1) + 1
  let r₀ : Fin n ⊕ Fin n := Sum.inr ⟨n - 1, by omega⟩
  let M₁ := univRationalTupleMatrix R α₁ β₁
  let M₂ := univRationalTupleMatrix R α₂ β₂
  let M₂' := M₂.submatrix (ckRowShiftEquiv n hn).symm (ckColShiftEquiv n hn).symm
  M₁.updateRow r₀ (M₁ r₀ - M₂' r₀)

variable {R : Type*} [CommRing R]

private lemma det_ckRow_ckCol_submatrix {n : ℕ} (hn : 1 ≤ n)
    (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R)) :
    (N.submatrix (ckRowShiftEquiv n hn) (ckColShiftEquiv n hn)).det = -N.det := by
  let eFin : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let eSplit : Fin ((n + 1) + (n - 1)) ≃ Fin (n + 1) ⊕ Fin (n - 1) := finSumFinEquiv.symm
  let ec : Fin ((n + 1) + (n - 1)) ≃ Fin (n + n) := finCongr (by omega)
  let σCol : Equiv.Perm (Fin (n + n)) :=
    (ec.symm.trans eSplit).trans ((ckColShiftEquiv n hn).trans eFin.symm)
  let σRow : Equiv.Perm (Fin (n + n)) :=
    (ec.symm.trans eSplit).trans ((ckRowShiftEquiv n hn).trans eFin.symm)
  let Mfin := N.submatrix eFin eFin
  have hsub : (N.submatrix (ckRowShiftEquiv n hn) (ckColShiftEquiv n hn)).submatrix
      (ec.symm.trans eSplit) (ec.symm.trans eSplit) = Mfin.submatrix σRow σCol := by
    ext i j : 2
    simp [Mfin, σRow, σCol, Matrix.submatrix_apply]
  let cCol : Equiv.Perm (Fin (n + n)) := (⟨n, by omega⟩ : Fin (n + n)).cycleRange
  have hσCol : σCol.symm = cCol := by
    rw [Equiv.ext_iff]
    intro k
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    have h1 := val_ck_sigmaCol hn (cCol k)
    change (σCol (cCol k) : ℕ) = _ at h1
    have hcr : (cCol k : ℕ) =
        if (k : ℕ) < n then (k : ℕ) + 1 else if (k : ℕ) = n then 0 else (k : ℕ) :=
      Fin.coe_cycleRange ⟨n, by omega⟩ k
    rw [hcr] at h1
    have hk := k.isLt
    rcases lt_trichotomy (k : ℕ) n with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        add_lt_add_iff_right, Nat.add_sub_cancel] at h1
      omega
    · simp only [heq, lt_self_iff_false, ↓reduceIte] at h1
      omega
    · have hne : (k : ℕ) ≠ n := ne_of_gt hgt
      have hnotlt : ¬ (k : ℕ) < n := not_lt.mpr (le_of_lt hgt)
      simp only [hnotlt, hne, ↓reduceIte] at h1
      split_ifs at h1 <;> omega
  let cRow : Equiv.Perm (Fin (n + n)) := (⟨n - 1, by omega⟩ : Fin (n + n)).cycleRange
  have hσRow : Fin.revPerm.permCongr σRow = cRow := by
    ext k
    simp only [Equiv.permCongr_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev, cRow,
      Fin.coe_cycleRange]
    have h1 := val_ck_sigmaRow hn (Fin.rev k)
    change (σRow (Fin.rev k) : ℕ) = _ at h1
    simp only [Fin.val_rev] at h1
    have hk := k.isLt
    split_ifs at h1 ⊢ <;> omega
  have hsignCol : Equiv.Perm.sign σCol = (-1 : ℤˣ) ^ n := by
    rw [← Equiv.Perm.sign_symm, hσCol, Fin.sign_cycleRange]
  have hsignRow : Equiv.Perm.sign σRow = (-1 : ℤˣ) ^ (n - 1) := by
    rw [← Equiv.Perm.sign_permCongr Fin.revPerm, hσRow, Fin.sign_cycleRange]
  have hsignProd : Equiv.Perm.sign σRow * Equiv.Perm.sign σCol = -1 := by
    rw [hsignRow, hsignCol, ← pow_add, show (n - 1) + n = 2 * (n - 1) + 1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hdetMfin : Mfin.det = N.det := Matrix.det_submatrix_equiv_self eFin N
  rw [← Matrix.det_submatrix_equiv_self (ec.symm.trans eSplit), hsub,
    show Mfin.submatrix σRow σCol = (Mfin.submatrix id σCol).submatrix σRow id from by
      rw [Matrix.submatrix_submatrix]; rfl,
    Matrix.det_permute, Matrix.det_permute', ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    hsignProd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, hdetMfin]

private lemma det_ckTuple_add_shifted {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) (d : ℤ) :
    univRationalTuple R (fun i : Fin n ↦ a i + d) (fun i : Fin n ↦ a ((i : ℕ) + 1)) +
      univRationalTuple R (fun i : Fin (n + 1) ↦ a i + d - 1)
        (fun i : Fin (n - 1) ↦ a ((i : ℕ) + 1) + 1) =
      (ckMergedMatrix R hn a d).det := by
  let α₁ : Fin n → ℤ := fun i ↦ a i + d
  let β₁ : Fin n → ℤ := fun i ↦ a ((i : ℕ) + 1)
  let α₂ : Fin (n + 1) → ℤ := fun i ↦ a i + d - 1
  let β₂ : Fin (n - 1) → ℤ := fun i ↦ a ((i : ℕ) + 1) + 1
  let r₀ : Fin n ⊕ Fin n := Sum.inr ⟨n - 1, by omega⟩
  let M₁ := univRationalTupleMatrix R α₁ β₁
  let M₂ := univRationalTupleMatrix R α₂ β₂
  let M₂' := M₂.submatrix (ckRowShiftEquiv n hn).symm (ckColShiftEquiv n hn).symm
  have hM₂_det : M₂.det = -M₂'.det := by
    have heq : M₂ = M₂'.submatrix (ckRowShiftEquiv n hn) (ckColShiftEquiv n hn) := by
      ext i j : 2
      simp [M₂']
    rw [heq, det_ckRow_ckCol_submatrix hn M₂']
  have hrows : ∀ r : Fin n ⊕ Fin n, r ≠ r₀ → M₂' r = M₁ r := by
    intro r hr
    ext c : 1
    rcases r with i | i
    · have hrow : (ckRowShiftEquiv n hn).symm (Sum.inl i) = Sum.inl ⟨i, by omega⟩ := rfl
      rcases c with j | j
      · have hcol : (ckColShiftEquiv n hn).symm (Sum.inl j) =
            Sum.inl ⟨(j : ℕ) + 1, by omega⟩ := rfl
        simp only [M₂', Matrix.submatrix_apply, hrow, hcol, M₂, M₁,
          univRationalTupleMatrix_inl_inl, α₂, α₁]
        exact congrArg (hsymmZ R) (by dsimp; ring)
      · by_cases hj : (j : ℕ) = 0
        · have hcol : (ckColShiftEquiv n hn).symm (Sum.inr j) = Sum.inl ⟨0, by omega⟩ := by
            simp [ckColShiftEquiv, hj]
          simp only [M₂', Matrix.submatrix_apply, hrow, hcol, M₂, M₁,
            univRationalTupleMatrix_inl_inl, univRationalTupleMatrix_inl_inr, α₂, α₁, hj,
            Nat.cast_zero]
          exact congrArg (hsymmZ R) (by ring)
        · have hcol : (ckColShiftEquiv n hn).symm (Sum.inr j) =
              Sum.inr ⟨(j : ℕ) - 1, by omega⟩ := by
            simp [ckColShiftEquiv, hj]
          simp only [M₂', Matrix.submatrix_apply, hrow, hcol, M₂, M₁,
            univRationalTupleMatrix_inl_inr, α₂, α₁]
          exact congrArg (hsymmZ R) (by omega)
    · have hi : (i : ℕ) + 1 < n := by
        have hilt := i.isLt
        by_contra hnot
        exact hr (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
      have hrow : (ckRowShiftEquiv n hn).symm (Sum.inr i) = Sum.inr ⟨i, by omega⟩ := by
        simp [ckRowShiftEquiv, hi]
      rcases c with j | j
      · have hcol : (ckColShiftEquiv n hn).symm (Sum.inl j) =
            Sum.inl ⟨(j : ℕ) + 1, by omega⟩ := rfl
        simp only [M₂', Matrix.submatrix_apply, hrow, hcol, M₂, M₁,
          univRationalTupleMatrix_inr_inl, β₂, β₁]
        exact congrArg (hsymmZ R) (by dsimp; ring)
      · by_cases hj : (j : ℕ) = 0
        · have hcol : (ckColShiftEquiv n hn).symm (Sum.inr j) = Sum.inl ⟨0, by omega⟩ := by
            simp [ckColShiftEquiv, hj]
          simp only [M₂', Matrix.submatrix_apply, hrow, hcol, M₂, M₁,
            univRationalTupleMatrix_inr_inl, univRationalTupleMatrix_inr_inr, β₂, β₁, hj,
            Nat.cast_zero]
          exact congrArg (hsymmZ R) (by ring)
        · have hcol : (ckColShiftEquiv n hn).symm (Sum.inr j) =
              Sum.inr ⟨(j : ℕ) - 1, by omega⟩ := by
            simp [ckColShiftEquiv, hj]
          simp only [M₂', Matrix.submatrix_apply, hrow, hcol, M₂, M₁,
            univRationalTupleMatrix_inr_inr, β₂, β₁]
          exact congrArg (hsymmZ R) (by omega)
  have hM₂'_upd : M₂' = M₁.updateRow r₀ (M₂' r₀) := by
    ext r c : 2
    by_cases hr : r = r₀
    · subst hr; simp
    · simp [hr, hrows r hr]
  have hadd : (M₁.updateRow r₀ (M₁ r₀ - M₂' r₀)).det + M₂'.det = M₁.det := by
    conv_rhs => rw [← Matrix.updateRow_eq_self M₁ r₀]
    rw [hM₂'_upd, ← Matrix.det_updateRow_add]
    simp
  rw [univRationalTuple_eq_det, univRationalTuple_eq_det]
  change M₁.det + M₂.det = (M₁.updateRow r₀ (M₁ r₀ - M₂' r₀)).det
  rw [hM₂_det, ← sub_eq_add_neg, ← hadd, add_sub_cancel_right]

private lemma ckMergedMatrix_inl_inl {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) (d : ℤ) (i j : Fin n) :
    ckMergedMatrix R hn a d (Sum.inl i) (Sum.inl j) = hsymmZ R (a i + d - i + j) := by
  simp [ckMergedMatrix]

private lemma ckMergedMatrix_inl_inr {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) (d : ℤ) (i j : Fin n) :
    ckMergedMatrix R hn a d (Sum.inl i) (Sum.inr j) = hsymmZ R (a i + d - i - j - 1) := by
  simp [ckMergedMatrix]

private lemma ckMergedMatrix_inr_inl {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) (d : ℤ) (i j : Fin n) :
    ckMergedMatrix R hn a d (Sum.inr i) (Sum.inl j) =
      if (i : ℕ) + 1 < n then hsymmZ R (a ((i : ℕ) + 1) - i - j - 1)
      else hsymmZ R (a n - n - j) - hsymmZ R (a n + d - n + j) := by
  dsimp only [ckMergedMatrix]
  by_cases hi : (i : ℕ) + 1 < n
  · have hne : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr ⟨n - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega
    rw [ite_eq_left hi, Matrix.updateRow_ne hne]
    simp
  · have heq : (Sum.inr i : Fin n ⊕ Fin n) = Sum.inr ⟨n - 1, by omega⟩ :=
      congrArg Sum.inr (Fin.ext (by dsimp; omega))
    have hidx : n - 1 + 1 = n := by omega
    rw [ite_eq_right hi, heq, Matrix.updateRow_self]
    simp only [Pi.sub_apply, Matrix.submatrix_apply, ckRowShiftEquiv, Equiv.coe_fn_symm_mk,
      hidx, Nat.lt_irrefl, ↓reduceDIte, ckColShiftEquiv, univRationalTupleMatrix_inr_inl,
      univRationalTupleMatrix_inl_inl, Fin.val_last]
    congr 1
    · exact congrArg (hsymmZ R) (by omega)
    · exact congrArg (hsymmZ R) (by push_cast; ring)

private lemma ckMergedMatrix_inr_inr {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) (d : ℤ) (i j : Fin n) :
    ckMergedMatrix R hn a d (Sum.inr i) (Sum.inr j) =
      if (i : ℕ) + 1 < n then hsymmZ R (a ((i : ℕ) + 1) - i + j)
      else hsymmZ R (a n - n + 1 + j) - hsymmZ R (a n + d - 1 - n - j) := by
  dsimp only [ckMergedMatrix]
  by_cases hi : (i : ℕ) + 1 < n
  · have hne : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr ⟨n - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega
    rw [ite_eq_left hi, Matrix.updateRow_ne hne]
    simp
  · have heq : (Sum.inr i : Fin n ⊕ Fin n) = Sum.inr ⟨n - 1, by omega⟩ :=
      congrArg Sum.inr (Fin.ext (by dsimp; omega))
    have hidx : n - 1 + 1 = n := by omega
    rw [ite_eq_right hi, heq, Matrix.updateRow_self]
    by_cases hj : (j : ℕ) = 0
    · simp only [Pi.sub_apply, Matrix.submatrix_apply, ckRowShiftEquiv, Equiv.coe_fn_symm_mk,
        hidx, Nat.lt_irrefl, ↓reduceDIte, ckColShiftEquiv, hj, ↓reduceDIte,
        univRationalTupleMatrix_inr_inr, univRationalTupleMatrix_inl_inl, Fin.val_last,
        Nat.cast_zero]
      congr 1; exact congrArg (hsymmZ R) (by omega)
    · simp only [Pi.sub_apply, Matrix.submatrix_apply, ckRowShiftEquiv, Equiv.coe_fn_symm_mk,
        hidx, Nat.lt_irrefl, ↓reduceDIte, ckColShiftEquiv, hj, ↓reduceDIte,
        univRationalTupleMatrix_inr_inr, univRationalTupleMatrix_inl_inr, Fin.val_last]
      congr 1
      · exact congrArg (hsymmZ R) (by omega)
      · exact congrArg (hsymmZ R) (by omega)

/-- **Theorem 6.3 `(Eq_CK3)` (`main.tex:1723–1726`)**: for `1 ≤ n` and any Young diagram `lam`
over any commutative ring `R` (specializing to `main.tex:1720` when `lam.colLen 0 ≤ n + 1`),
$\mathrm{rs}_{(\lambda_0,\dots,\lambda_{n-1}), (\lambda_1,\dots,\lambda_n)} +
\mathrm{rs}^{\mathrm{tup}}_{(\lambda_0-1,\dots,\lambda_n-1),
(\lambda_1+1,\dots,\lambda_{n-1}+1)} =
\mathrm{sp}_{(\lambda_0,\dots,\lambda_{n-1})} \mathrm{o}_{(\lambda_1,\dots,\lambda_n)}$. -/
theorem univRational_takeRows_add_predRows_eq_mul (lam : YoungDiagram) {n : ℕ} (hn : 1 ≤ n) :
    univRational R (takeRowsDiagram n lam) (dropFirstRowDiagram n lam) +
      univRationalTuple R (predRowsTuple (n + 1) lam)
        (fun i : Fin (n - 1) ↦ (lam.rowLen ((i : ℕ) + 1) : ℤ) + 1) =
      univSymplectic R (takeRowsDiagram n lam) *
        univOrthogonal R (dropFirstRowDiagram n lam) := by
  let μ₁ := takeRowsDiagram n lam
  let ν₁ := dropFirstRowDiagram n lam
  have hμ₁ : μ₁.colLen 0 ≤ n := colLen_takeRowsDiagram_le n lam
  have hν₁ : ν₁.colLen 0 ≤ n := colLen_dropFirstRowDiagram_le n lam
  let a : ℕ → ℤ := fun i ↦ (lam.rowLen i : ℤ)
  have hμ₁_row : ∀ i : Fin n, (μ₁.rowLen i : ℤ) = a i := fun i ↦ by
    simp [μ₁, a, rowLen_takeRowsDiagram]
  have hν₁_row : ∀ i : Fin n, (ν₁.rowLen i : ℤ) = a ((i : ℕ) + 1) := fun i ↦ by
    simp [ν₁, a, rowLen_dropFirstRowDiagram]
  let S := ckMergedMatrix R hn a 0
  let A : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₁₁
  let B : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₁₂
  let C : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₂₁
  let D : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₂₂
  have hS : S = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks S).symm
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 0 (-shiftAddOneMatrix R n) 1
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 0 (shiftAddOneMatrix R n) 1
  have hA : ∀ i j : Fin n, A i j = hsymmZ R (a i - i + j) := fun i j ↦ by
    simpa [A, Matrix.toBlocks₁₁, S] using ckMergedMatrix_inl_inl (R := R) hn a 0 i j
  have hB : ∀ i j : Fin n, B i j = hsymmZ R (a i - i - j - 1) := fun i j ↦ by
    simpa [B, Matrix.toBlocks₁₂, S] using ckMergedMatrix_inl_inr (R := R) hn a 0 i j
  have hC : ∀ i j : Fin n, C i j =
      if (i : ℕ) + 1 < n then hsymmZ R (a ((i : ℕ) + 1) - i - j - 1)
      else hsymmZ R (a n - n - j) - hsymmZ R (a n - n + j) := fun i j ↦ by
    simpa [C, Matrix.toBlocks₂₁, S] using ckMergedMatrix_inr_inl (R := R) hn a 0 i j
  have hD : ∀ i j : Fin n, D i j =
      if (i : ℕ) + 1 < n then hsymmZ R (a ((i : ℕ) + 1) - i + j)
      else hsymmZ R (a n - n + 1 + j) - hsymmZ R (a n - 1 - n - j) := fun i j ↦ by
    simpa [D, Matrix.toBlocks₂₂, S] using ckMergedMatrix_inr_inr (R := R) hn a 0 i j
  have hprod : L * S * U =
      Matrix.fromBlocks (univSymplecticMatrix R μ₁ n) B 0 (univOrthogonalMatrix R ν₁ n) := by
    rw [hS]
    simp only [L, U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, mul_shiftAddOneMatrix,
        univSymplecticMatrix_apply, hμ₁_row i]
      by_cases hj : (j : ℕ) = 0
      · rw [dite_eq_left hj, add_zero, ite_eq_left hj]
        simp [hA i j, hj]
      · rw [dite_eq_right hj, ite_eq_right hj, hA i j, hB i ⟨(j : ℕ) - 1, by omega⟩]
        congr 1; exact congrArg (hsymmZ R) (by dsimp; omega)
    · simp only [Matrix.fromBlocks_apply₁₂]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
        Matrix.zero_apply, shiftAddOneMatrix_mul, mul_shiftAddOneMatrix]
      by_cases hj : (j : ℕ) = 0
      · rw [dite_eq_left hj, add_zero]
        by_cases hi : (i : ℕ) + 1 < n
        · rw [dite_eq_left hi, hC i j, ite_eq_left hi, hA ⟨(i : ℕ) + 1, hi⟩ j]
          dsimp only
          have harg : a ((i : ℕ) + 1) - (((i : ℕ) + 1 : ℕ) : ℤ) + (j : ℕ) =
              a ((i : ℕ) + 1) - (i : ℤ) - (j : ℕ) - 1 := by
            rw [hj, Nat.cast_zero]; push_cast; ring
          rw [harg, neg_add_cancel]
        · rw [dite_eq_right hi, neg_zero, zero_add, hC i j, ite_eq_right hi,
            hj, Nat.cast_zero, sub_zero, add_zero, sub_self]
      · rw [dite_eq_right hj]
        by_cases hi : (i : ℕ) + 1 < n
        · rw [dite_eq_left hi, dite_eq_left hi, hC i j, ite_eq_left hi,
            hD i ⟨(j : ℕ) - 1, by omega⟩, ite_eq_left hi,
            hA ⟨(i : ℕ) + 1, hi⟩ j, hB ⟨(i : ℕ) + 1, hi⟩ ⟨(j : ℕ) - 1, by omega⟩]
          dsimp only
          have h1 : a ((i : ℕ) + 1) - (i : ℤ) + ((j : ℕ) - 1 : ℕ) =
              a ((i : ℕ) + 1) - (((i : ℕ) + 1 : ℕ) : ℤ) + (j : ℕ) := by omega
          have h2 : a ((i : ℕ) + 1) - (((i : ℕ) + 1 : ℕ) : ℤ) - ((j : ℕ) - 1 : ℕ) - 1 =
              a ((i : ℕ) + 1) - (i : ℤ) - (j : ℕ) - 1 := by omega
          rw [h1, h2]; ring
        · rw [dite_eq_right hi, dite_eq_right hi, neg_zero, zero_add, hC i j, ite_eq_right hi,
            hD i ⟨(j : ℕ) - 1, by omega⟩, ite_eq_right hi]
          dsimp only
          have h1 : a n - (n : ℤ) + 1 + ((j : ℕ) - 1 : ℕ) = a n - n + j := by omega
          have h2 : a n - 1 - (n : ℤ) - ((j : ℕ) - 1 : ℕ) = a n - n - j := by omega
          rw [h1, h2]; ring
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply,
        shiftAddOneMatrix_mul, univOrthogonalMatrix_apply, hν₁_row i, hD i j]
      by_cases hi : (i : ℕ) + 1 < n
      · rw [dite_eq_left hi, ite_eq_left hi, hB ⟨(i : ℕ) + 1, hi⟩ j]
        dsimp only
        rw [neg_add_eq_sub]
        have harg : a ((i : ℕ) + 1) - (((i : ℕ) + 1 : ℕ) : ℤ) - (j : ℕ) - 1 =
            a ((i : ℕ) + 1) - (i : ℤ) - (j : ℕ) - 2 := by push_cast; ring
        rw [harg]
      · rw [dite_eq_right hi, ite_eq_right hi, neg_zero, zero_add]
        have hidx : (i : ℕ) + 1 = n := by omega
        rw [hidx]; congr 1 <;> exact congrArg (hsymmZ R) (by omega)
  have hdet : (L * S * U).det = S.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_fromBlocks_one_zero_neg_shiftAddOne_one n,
      det_fromBlocks_one_zero_shiftAddOne_one n, one_mul, mul_one]
  rw [univRational_eq_univRationalTuple μ₁ ν₁ hμ₁ hν₁,
    show (fun i : Fin n ↦ (μ₁.rowLen i : ℤ)) = fun i : Fin n ↦ a i + 0 from
      funext fun i ↦ by simp [hμ₁_row i],
    show (fun i : Fin n ↦ (ν₁.rowLen i : ℤ)) = fun i : Fin n ↦ a ((i : ℕ) + 1) from
      funext hν₁_row,
    show predRowsTuple (n + 1) lam = fun i : Fin (n + 1) ↦ a i + 0 - 1 from
      funext fun i ↦ by simp [predRowsTuple_apply, a],
    det_ckTuple_add_shifted hn a 0]
  change S.det = _
  rw [← hdet, hprod, Matrix.det_fromBlocks_zero₂₁,
    univSymplectic_eq_det μ₁ hμ₁, univOrthogonal_eq_det ν₁ hν₁]

/-- **Theorem 6.3 Footnote 2 (`main.tex:1739–1741`)**: when $\lambda_n = 0$, the second summand
in `(Eq_CK3)` vanishes identically because row $n$ of `predRowsTuple (n + 1) lam` equals $-1$. -/
theorem univRationalTuple_predRowsTuple_eq_zero_of_rowLen_eq_zero (lam : YoungDiagram) (n : ℕ)
    (hrow : lam.rowLen n = 0) (β : Fin (n - 1) → ℤ) :
    univRationalTuple R (predRowsTuple (n + 1) lam) β = 0 := by
  refine univRationalTuple_eq_zero_of_last_eq_neg_one ?_ β
  simp [predRowsTuple_apply, hrow]

/-- **Theorem 6.3 `(Eq_CK3)` when $\ell(\lambda) \le n$ (`main.tex:1739–1741`)**: when
$\lambda_n = 0$ (equivalently $\ell(\lambda) \le n$), `(Eq_CK3)` collapses to the single-term
factorization $\mathrm{rs}_{\lambda, (\lambda_1, \dots, \lambda_n)} =
\mathrm{sp}_\lambda \mathrm{o}_{(\lambda_1, \dots, \lambda_n)}$. -/
theorem univRational_eq_univSymplectic_mul_univOrthogonal_of_colLen_le (lam : YoungDiagram)
    {n : ℕ} (hlam : lam.colLen 0 ≤ n) :
    univRational R lam (dropFirstRowDiagram n lam) =
      univSymplectic R lam * univOrthogonal R (dropFirstRowDiagram n lam) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : lam = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), YoungDiagram.rowLen_bot])
    have hdrop : dropFirstRowDiagram 0 lam = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      simp [rowLen_dropFirstRowDiagram])
    rw [hdrop, hbot, univRational_bot_bot, univSymplectic_bot, univOrthogonal_bot, mul_one]
  · have hrow : lam.rowLen n = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hlam
    have htake : takeRowsDiagram n lam = lam := takeRowsDiagram_eq_self hlam
    have h := univRational_takeRows_add_predRows_eq_mul (R := R) lam hn
    rw [htake, univRationalTuple_predRowsTuple_eq_zero_of_rowLen_eq_zero lam n hrow, add_zero]
      at h
    exact h

/-- **Diagram form of the second summand in `(Eq_CK3)`**: whenever $1 \le \lambda_n$ (so all
$n + 1$ entries of $(\lambda_0 - 1, \dots, \lambda_n - 1)$ are nonnegative), the tuple rational
character in `(Eq_CK3)` agrees with `univRational` on genuine Young diagrams. -/
theorem univRationalTuple_predRowsTuple_eq_univRational (lam : YoungDiagram) {n : ℕ}
    (hpos : 1 ≤ lam.rowLen n) :
    univRationalTuple R (predRowsTuple (n + 1) lam)
        (fun i : Fin (n - 1) ↦ (lam.rowLen ((i : ℕ) + 1) : ℤ) + 1) =
      univRational R (predRowsDiagram (n + 1) lam)
        (shiftOnesDiagram (n - 1) (dropFirstRowDiagram (n - 1) lam)) := by
  let μ := predRowsDiagram (n + 1) lam
  let ν := shiftOnesDiagram (n - 1) (dropFirstRowDiagram (n - 1) lam)
  have hμ : μ.colLen 0 ≤ n + 1 := colLen_predRowsDiagram_le (n + 1) lam
  have hν : ν.colLen 0 ≤ n - 1 := colLen_shiftOnesDiagram_le (n - 1) _
  rw [univRational_eq_univRationalTuple μ ν hμ hν]
  congr 1
  · ext i
    have hge : 1 ≤ lam.rowLen i :=
      hpos.trans (lam.rowLen_anti i n (Nat.lt_succ_iff.mp i.isLt))
    simp only [predRowsTuple_apply, μ, rowLen_predRowsDiagram, i.isLt, ↓reduceIte]
    omega
  · ext i
    simp [ν, rowLen_shiftOnesDiagram, rowLen_dropFirstRowDiagram, i.isLt]

/-- **Theorem 6.3 `(Eq_CK3)` in Young-diagram form (`main.tex:1723–1726`)**: when $1 \le n$
and $1 \le \lambda_n$, both summands of `(Eq_CK3)` are genuine Young-diagram universal rational
characters (specializing to `main.tex:1720` when $\ell(\lambda) \le n + 1$). -/
theorem univRational_takeRows_add_predRowsDiagram_eq_mul (lam : YoungDiagram) {n : ℕ}
    (hn : 1 ≤ n) (hpos : 1 ≤ lam.rowLen n) :
    univRational R (takeRowsDiagram n lam) (dropFirstRowDiagram n lam) +
      univRational R (predRowsDiagram (n + 1) lam)
        (shiftOnesDiagram (n - 1) (dropFirstRowDiagram (n - 1) lam)) =
      univSymplectic R (takeRowsDiagram n lam) *
        univOrthogonal R (dropFirstRowDiagram n lam) := by
  rw [← univRationalTuple_predRowsTuple_eq_univRational lam hpos]
  exact univRational_takeRows_add_predRows_eq_mul lam hn

/-- **Theorem 6.3 `(Eq_CK4)` (`main.tex:1729–1732`)**: for $1 \le n$ and any Young diagram `lam`
with `lam.colLen 0 ≤ n + 1` over any commutative ring `R`,
$\mathrm{rs}_{(\lambda_0+1,\dots,\lambda_{n-1}+1), (\lambda_1,\dots,\lambda_n)} +
\mathrm{rs}_{\lambda, (\lambda_1+1,\dots,\lambda_{n-1}+1)} =
\mathrm{so}_{(\lambda_0+1,\dots,\lambda_{n-1}+1)} \mathrm{so}^-_{(\lambda_1,\dots,\lambda_n)}$. -/
theorem univRational_shiftOnes_takeRows_add_eq_mul (lam : YoungDiagram) {n : ℕ}
    (hn : 1 ≤ n) (hlam : lam.colLen 0 ≤ n + 1) :
    univRational R (shiftOnesDiagram n (takeRowsDiagram n lam)) (dropFirstRowDiagram n lam) +
      univRational R lam (shiftOnesDiagram (n - 1) (dropFirstRowDiagram (n - 1) lam)) =
      univOddOrthogonal R (shiftOnesDiagram n (takeRowsDiagram n lam)) *
        univOddOrthogonalMinus R (dropFirstRowDiagram n lam) := by
  let μ₁ := shiftOnesDiagram n (takeRowsDiagram n lam)
  let ν₁ := dropFirstRowDiagram n lam
  let ν₂ := shiftOnesDiagram (n - 1) (dropFirstRowDiagram (n - 1) lam)
  have hμ₁ : μ₁.colLen 0 ≤ n := colLen_shiftOnesDiagram_le n _
  have hν₁ : ν₁.colLen 0 ≤ n := colLen_dropFirstRowDiagram_le n lam
  have hν₂ : ν₂.colLen 0 ≤ n - 1 := colLen_shiftOnesDiagram_le (n - 1) _
  let a : ℕ → ℤ := fun i ↦ (lam.rowLen i : ℤ)
  have hμ₁_row : ∀ i : Fin n, (μ₁.rowLen i : ℤ) = a i + 1 := fun i ↦ by
    simp [μ₁, a, rowLen_shiftOnesDiagram, rowLen_takeRowsDiagram, i.isLt]
  have hν₁_row : ∀ i : Fin n, (ν₁.rowLen i : ℤ) = a ((i : ℕ) + 1) := fun i ↦ by
    simp [ν₁, a, rowLen_dropFirstRowDiagram]
  have hν₂_row : ∀ i : Fin (n - 1), (ν₂.rowLen i : ℤ) = a ((i : ℕ) + 1) + 1 := fun i ↦ by
    simp [ν₂, a, rowLen_shiftOnesDiagram, rowLen_dropFirstRowDiagram, i.isLt]
  let S := ckMergedMatrix R hn a 1
  let A : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₁₁
  let B : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₁₂
  let C : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₂₁
  let D : Matrix (Fin n) (Fin n) (SymmetricFunction R) := S.toBlocks₂₂
  have hS : S = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks S).symm
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 0 (-shiftAddOneMatrix R n) 1
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (SymmetricFunction R) :=
    Matrix.fromBlocks 1 0 1 1
  have hA : ∀ i j : Fin n, A i j = hsymmZ R (a i + 1 - i + j) := fun i j ↦ by
    simpa [A, Matrix.toBlocks₁₁, S] using ckMergedMatrix_inl_inl (R := R) hn a 1 i j
  have hB : ∀ i j : Fin n, B i j = hsymmZ R (a i - i - j) := fun i j ↦ by
    have hb : S (Sum.inl i) (Sum.inr j) = hsymmZ R (a i + 1 - i - j - 1) :=
      ckMergedMatrix_inl_inr (R := R) hn a 1 i j
    simp only [B, Matrix.toBlocks₁₂, Matrix.of_apply]
    rw [hb]
    exact congrArg (hsymmZ R) (by ring)
  have hC : ∀ i j : Fin n, C i j =
      if (i : ℕ) + 1 < n then hsymmZ R (a ((i : ℕ) + 1) - i - j - 1)
      else hsymmZ R (a n - n - j) - hsymmZ R (a n + 1 - n + j) := fun i j ↦ by
    simpa [C, Matrix.toBlocks₂₁, S] using ckMergedMatrix_inr_inl (R := R) hn a 1 i j
  have hD : ∀ i j : Fin n, D i j =
      if (i : ℕ) + 1 < n then hsymmZ R (a ((i : ℕ) + 1) - i + j)
      else hsymmZ R (a n - n + 1 + j) - hsymmZ R (a n - n - j) := fun i j ↦ by
    simpa [D, Matrix.toBlocks₂₂, S] using ckMergedMatrix_inr_inr (R := R) hn a 1 i j
  have hprod : L * S * U =
      Matrix.fromBlocks (univOddOrthogonalMatrix R μ₁ n) B 0
        (univOddOrthogonalMinusMatrix R ν₁ n) := by
    rw [hS]
    simp only [L, U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, univOddOrthogonalMatrix_apply,
        hμ₁_row i, hA i j, hB i j]
      congr 1; exact congrArg (hsymmZ R) (by ring)
    · simp only [Matrix.fromBlocks_apply₁₂]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_apply,
        Matrix.zero_apply, shiftAddOneMatrix_mul]
      by_cases hi : (i : ℕ) + 1 < n
      · rw [dite_eq_left hi, dite_eq_left hi, hC i j, ite_eq_left hi, hD i j, ite_eq_left hi,
          hA ⟨(i : ℕ) + 1, hi⟩ j, hB ⟨(i : ℕ) + 1, hi⟩ j]
        have h1 : a ((i : ℕ) + 1) + 1 - ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) + (j : ℕ) =
            a ((i : ℕ) + 1) - (i : ℤ) + (j : ℕ) := by dsimp; omega
        have h2 : a ((i : ℕ) + 1) - ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) - (j : ℕ) =
            a ((i : ℕ) + 1) - (i : ℤ) - (j : ℕ) - 1 := by dsimp; omega
        rw [h1, h2]; ring
      · rw [dite_eq_right hi, dite_eq_right hi, neg_zero, zero_add, zero_add,
          hC i j, ite_eq_right hi, hD i j, ite_eq_right hi]
        rw [show a n + 1 - (n : ℤ) + (j : ℕ) = a n - n + 1 + j by ring]
        ring
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply,
        shiftAddOneMatrix_mul, univOddOrthogonalMinusMatrix_apply, hν₁_row i, hD i j]
      by_cases hi : (i : ℕ) + 1 < n
      · rw [dite_eq_left hi, ite_eq_left hi, hB ⟨(i : ℕ) + 1, hi⟩ j, neg_add_eq_sub]
        congr 1; exact congrArg (hsymmZ R) (by dsimp; omega)
      · rw [dite_eq_right hi, ite_eq_right hi, neg_zero, zero_add]
        have hidx : (i : ℕ) + 1 = n := by omega
        rw [hidx]; congr 1 <;> exact congrArg (hsymmZ R) (by omega)
  have hdet : (L * S * U).det = S.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_fromBlocks_one_zero_neg_shiftAddOne_one n,
      det_fromBlocks_one_zero_one_one n, one_mul, mul_one]
  rw [univRational_eq_univRationalTuple μ₁ ν₁ hμ₁ hν₁,
    univRational_eq_univRationalTuple lam ν₂ hlam hν₂,
    show (fun i : Fin n ↦ (μ₁.rowLen i : ℤ)) = fun i : Fin n ↦ a i + 1 from funext hμ₁_row,
    show (fun i : Fin n ↦ (ν₁.rowLen i : ℤ)) = fun i : Fin n ↦ a ((i : ℕ) + 1) from
      funext hν₁_row,
    show (fun i : Fin (n + 1) ↦ (lam.rowLen i : ℤ)) = fun i : Fin (n + 1) ↦ a i + 1 - 1 from
      funext fun i ↦ by simp [a],
    show (fun i : Fin (n - 1) ↦ (ν₂.rowLen i : ℤ)) = fun i : Fin (n - 1) ↦ a ((i : ℕ) + 1) + 1
      from funext hν₂_row,
    det_ckTuple_add_shifted hn a 1]
  change S.det = _
  rw [← hdet, hprod, Matrix.det_fromBlocks_zero₂₁,
    univOddOrthogonal_eq_det μ₁ hμ₁, univOddOrthogonalMinus_eq_det ν₁ hν₁]

end ExtendedFactorizations

/-! ### 3. $\mathrm{BC}_n$ reciprocal Laurent specialization and non-degenerate witness -/

section BCLaurentAndWitness

variable (R : Type*) [CommRing R]

/-- The $2n$-tuple of Laurent units $(x_0, \dots, x_{n-1}, x_0^{-1}, \dots, x_{n-1}^{-1})$ in
$\mathrm{AddMonoidAlgebra}\;R\;(\mathrm{Fin}\;n \to_0 \mathbb{Z})$. -/
noncomputable def bcLaurentUnit (n : ℕ) :
    Fin (n + n) → (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ :=
  fun k ↦ match finSumFinEquiv.symm k with
    | Sum.inl i => laurentVarUnit (R := R) i
    | Sum.inr i => (laurentVarUnit (R := R) i)⁻¹

/-- The $\mathrm{BC}_n$ reciprocal Laurent specialization
`SymmetricFunction R →ₐ[R] AddMonoidAlgebra R (Fin n →₀ ℤ)` evaluating a symmetric function at
$(x_0, \dots, x_{n-1}, x_0^{-1}, \dots, x_{n-1}^{-1})$ (`main.tex:456–460`, `1736–1739`). -/
noncomputable def bcLaurentSpecialization (n : ℕ) :
    SymmetricFunction R →ₐ[R] AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  (MvPolynomial.aeval fun k : Fin (n + n) ↦
    ((bcLaurentUnit R n k : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
      AddMonoidAlgebra R (Fin n →₀ ℤ))).comp
    (specialization R (n + n))

theorem bcLaurentSpecialization_def (n : ℕ) :
    bcLaurentSpecialization R n =
      (MvPolynomial.aeval fun k : Fin (n + n) ↦
        ((bcLaurentUnit R n k : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
          AddMonoidAlgebra R (Fin n →₀ ℤ))).comp
        (specialization R (n + n)) :=
  (rfl)

/-- The $R$-algebra homomorphism collapsing $2n$-variable Laurent polynomials to $n$-variable
Laurent polynomials via $(X_0, \dots, X_{2n-1}) \mapsto (x_0, \dots, x_{n-1}, x_0^{-1}, \dots,
x_{n-1}^{-1})$. -/
noncomputable def bcCollapseLaurent (n : ℕ) :
    AddMonoidAlgebra R (Fin (n + n) →₀ ℤ) →ₐ[R] AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  AlgHom.mk' (evalLaurent (R := R) (bcLaurentUnit R n)) fun r f ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, evalLaurent_single, Finsupp.prod_zero_index, mul_one]

variable {R}

@[simp, grind =]
theorem bcCollapseLaurent_laurentVar (n : ℕ) (k : Fin (n + n)) (m : ℤ) :
    bcCollapseLaurent R n (laurentVar (R := R) k m) =
      ((bcLaurentUnit R n k ^ m : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
        AddMonoidAlgebra R (Fin n →₀ ℤ)) :=
  evalLaurent_laurentVar (bcLaurentUnit R n) k m

@[simp, grind =]
theorem bcCollapseLaurent_toLaurentAlgHom (n : ℕ) (p : MvPolynomial (Fin (n + n)) R) :
    bcCollapseLaurent R n (toLaurentAlgHom p) =
      MvPolynomial.aeval (fun k : Fin (n + n) ↦
        ((bcLaurentUnit R n k : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
          AddMonoidAlgebra R (Fin n →₀ ℤ))) p :=
  evalLaurent_toLaurentAlgHom (bcLaurentUnit R n) p

/-- Factoring the $\mathrm{BC}_n$ reciprocal specialization through `laurentBiSpecialization`:
collapsing $2n$-variable Laurent polynomials along $(x_0^\pm, \dots, x_{n-1}^\pm)$ intertwines
`laurentBiSpecialization R (n + n)` with `evalYEqX R`. -/
theorem bcCollapseLaurent_laurentBiSpecialization (n : ℕ) (z : BiSym R) :
    bcCollapseLaurent R n (laurentBiSpecialization R (n + n) z) =
      bcLaurentSpecialization R n (evalYEqX R z) := by
  have hinv_alg :
      (bcCollapseLaurent R n).comp
        ((invertLaurent (R := R) (n := n + n)).toAlgHom.comp
          ((toLaurentAlgHom (R := R) (n := n + n)).comp (specialization R (n + n)))) =
      bcLaurentSpecialization R n := by
    let τ : Equiv.Perm (Fin (n + n)) :=
      finSumFinEquiv.permCongr (Equiv.sumComm (Fin n) (Fin n))
    have hunit_inv :
        (fun k : Fin (n + n) ↦
          (((bcLaurentUnit R n k)⁻¹ : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
            AddMonoidAlgebra R (Fin n →₀ ℤ))) =
        (fun k : Fin (n + n) ↦
          ((bcLaurentUnit R n k : (AddMonoidAlgebra R (Fin n →₀ ℤ))ˣ) :
            AddMonoidAlgebra R (Fin n →₀ ℤ))) ∘ τ := by
      funext k
      obtain ⟨k', hk'⟩ := finSumFinEquiv.surjective k
      subst hk'
      rcases k' with i | i
      · have hτ : τ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := by
          dsimp only [τ, Equiv.permCongr_apply]
          rw [finSumFinEquiv.symm_apply_apply]
          rfl
        dsimp only [Function.comp_apply, bcLaurentUnit]
        rw [hτ, finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
      · have hτ : τ (finSumFinEquiv (Sum.inr i)) = finSumFinEquiv (Sum.inl i) := by
          dsimp only [τ, Equiv.permCongr_apply]
          rw [finSumFinEquiv.symm_apply_apply]
          rfl
        dsimp only [Function.comp_apply, bcLaurentUnit]
        rw [hτ, finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply, inv_inv]
    refine SymmetricFunction.algHom_ext fun r ↦ ?_
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, specialization_of,
      coe_stableSymmetricProj_stableEsymm, bcLaurentSpecialization_def]
    change evalLaurent (R := R) (bcLaurentUnit R n)
      (invertLaurent (toLaurentAlgHom (MvPolynomial.esymm (Fin (n + n)) R (r + 1)))) = _
    rw [evalLaurent_invertLaurent, evalLaurent_toLaurentAlgHom, hunit_inv,
      ← MvPolynomial.aeval_rename, MvPolynomial.rename_esymm]
  have heq : (bcCollapseLaurent R n).comp (laurentBiSpecialization R (n + n)) =
      (bcLaurentSpecialization R n).comp (evalYEqX R) := by
    refine Algebra.TensorProduct.ext' fun f g ↦ ?_
    simp only [AlgHom.comp_apply, laurentBiSpecialization_tmul, map_mul, evalYEqX_tmul,
      bcCollapseLaurent_toLaurentAlgHom]
    have hg := DFunLike.congr_fun hinv_alg g
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hg
    rw [hg, bcLaurentSpecialization_def]
    rfl
  exact DFunLike.congr_fun heq z

/-- **$\mathrm{BC}_n$ specialization of `univRational` (`main.tex:1736–1739`)**: whenever
$\ell(\mu) + \ell(\nu) \le 2n$, specializing `univRational R μ ν` at
$(x_0^\pm, \dots, x_{n-1}^\pm)$ equals the $\mathrm{BC}_n$ specialization of
`schurLaurent (n + n) R (rationalStaircase (n + n) μ ν)`. -/
theorem bcLaurentSpecialization_univRational (n : ℕ) (μ ν : YoungDiagram)
    (hμν : μ.colLen 0 + ν.colLen 0 ≤ n + n) :
    bcLaurentSpecialization R n (univRational R μ ν) =
      bcCollapseLaurent R n (schurLaurent (n + n) R (rationalStaircase (n + n) μ ν)) := by
  rw [univRational_def, ← bcCollapseLaurent_laurentBiSpecialization,
    laurentBiSpecialization_univRationalBi μ ν hμν]

/-- **Staircase shift invariance under $\mathrm{BC}_n$ specialization
(`main.tex:522`, `1736–1739`)**: since $\prod_{k = 0}^{2n - 1} z_k = 1$ at
$z = (x_0^\pm, \dots, x_{n-1}^\pm)$, shifting all entries of $\kappa \in \mathbb{Z}^{2n}$ by
$c \in \mathbb{Z}$ leaves its $\mathrm{BC}_n$-specialized extended Schur Laurent polynomial
invariant. -/
theorem bcCollapseLaurent_schurLaurent_add_const (n : ℕ) (κ : Fin (n + n) → ℤ) (c : ℤ) :
    bcCollapseLaurent R n (schurLaurent (n + n) R (fun k ↦ κ k + c)) =
      bcCollapseLaurent R n (schurLaurent (n + n) R κ) := by
  rw [schurLaurent_add_const, map_mul, map_prod]
  have hprod :
      (∏ k : Fin (n + n), bcCollapseLaurent R n (laurentVar (R := R) k c)) = 1 := by
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [bcCollapseLaurent_laurentVar, bcCollapseLaurent_laurentVar]
    dsimp only [bcLaurentUnit]
    rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply, _root_.inv_zpow,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hprod, one_mul]

/-- **$\mathrm{BC}_n$ specialization of `(Eq_CK1)` (`main.tex:1736–1739`)**. -/
theorem bcLaurentSpecialization_eq_CK1 (n : ℕ) (lam : YoungDiagram) :
    bcLaurentSpecialization R n (univRational R lam lam) =
      bcLaurentSpecialization R n (univOddOrthogonal R lam) *
        bcLaurentSpecialization R n (univOddOrthogonalMinus R lam) := by
  rw [univRational_self_eq_mul, map_mul]

/-- **$\mathrm{BC}_n$ specialization of `(Eq_CK2)` (`main.tex:1736–1739`)**. -/
theorem bcLaurentSpecialization_eq_CK2 (n : ℕ) (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ n) :
    bcLaurentSpecialization R n (univRational R (shiftOnesDiagram n lam) lam) =
      bcLaurentSpecialization R n (univOrthogonal R (shiftOnesDiagram n lam)) *
        bcLaurentSpecialization R n (univSymplectic R lam) := by
  rw [univRational_shiftOnesDiagram_eq_mul lam hlam, map_mul]

/-- **$\mathrm{BC}_n$ specialization of `(Eq_CK3)` (`main.tex:1736–1739`)**. -/
theorem bcLaurentSpecialization_eq_CK3 (n : ℕ) (lam : YoungDiagram) (hn : 1 ≤ n) :
    bcLaurentSpecialization R n
        (univRational R (takeRowsDiagram n lam) (dropFirstRowDiagram n lam)) +
      bcLaurentSpecialization R n
        (univRationalTuple R (predRowsTuple (n + 1) lam)
          (fun i : Fin (n - 1) ↦ (lam.rowLen ((i : ℕ) + 1) : ℤ) + 1)) =
      bcLaurentSpecialization R n (univSymplectic R (takeRowsDiagram n lam)) *
        bcLaurentSpecialization R n (univOrthogonal R (dropFirstRowDiagram n lam)) := by
  rw [← map_add, univRational_takeRows_add_predRows_eq_mul lam hn, map_mul]

/-- **$\mathrm{BC}_n$ specialization of `(Eq_CK4)` (`main.tex:1736–1739`)**. -/
theorem bcLaurentSpecialization_eq_CK4 (n : ℕ) (lam : YoungDiagram) (hn : 1 ≤ n)
    (hlam : lam.colLen 0 ≤ n + 1) :
    bcLaurentSpecialization R n
        (univRational R (shiftOnesDiagram n (takeRowsDiagram n lam))
          (dropFirstRowDiagram n lam)) +
      bcLaurentSpecialization R n
        (univRational R lam (shiftOnesDiagram (n - 1) (dropFirstRowDiagram (n - 1) lam))) =
      bcLaurentSpecialization R n
        (univOddOrthogonal R (shiftOnesDiagram n (takeRowsDiagram n lam))) *
        bcLaurentSpecialization R n (univOddOrthogonalMinus R (dropFirstRowDiagram n lam)) := by
  rw [← map_add, univRational_shiftOnes_takeRows_add_eq_mul lam hn hlam, map_mul]

private lemma coeff_diagramSchurPoly_mul_rowLenWeight {N : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) :
    (diagramSchurPoly N R μ * diagramSchurPoly N R ν).coeff
        (rowLenWeight N μ + rowLenWeight N ν) = 1 := by
  classical
  let w₁ := rowLenWeight N μ
  let w₂ := rowLenWeight N ν
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (w₁, w₂)]
  · rw [coeff_diagramSchurPoly_rowLenWeight hμ, coeff_diagramSchurPoly_rowLenWeight hν, mul_one]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    by_contra hmul_ne
    have hp_ne : (diagramSchurPoly N R μ).coeff p ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hq_ne : (diagramSchurPoly N R ν).coeff q ≠ 0 := right_ne_zero_of_mul hmul_ne
    have hsum_le : ∀ {ξ : YoungDiagram} {u : Fin N →₀ ℕ},
        (diagramSchurPoly N R ξ).coeff u ≠ 0 → ∀ k : ℕ,
          ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i ≤
            ∑ i ∈ Finset.range k, ξ.rowLen i := by
      intro ξ u hu k
      have hnot : ¬ (ξ.rowLens.take k).sum <
          ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i :=
        fun hlt ↦ hu (coeff_diagramSchurPoly_eq_zero_of_sum_lt hlt)
      have htake : (ξ.rowLens.take k).sum = ∑ i ∈ Finset.range k, ξ.rowLen i := by
        rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
          YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
      omega
    have hp_eq : ∀ k : ℕ,
        ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val p i =
          ∑ i ∈ Finset.range k, μ.rowLen i := by
      intro k
      have h1 := hsum_le hp_ne k
      have h2 := hsum_le hq_ne k
      have htot : (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val p i) +
          (∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val q i) =
          (∑ i ∈ Finset.range k, μ.rowLen i) + (∑ i ∈ Finset.range k, ν.rowLen i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmap_add := DFunLike.congr_fun
          (congrArg (Finsupp.mapDomain Fin.val) hpq) i
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.add_apply,
          Finsupp.add_apply, congrFun (mapDomain_rowLenWeight hμ) i,
          congrFun (mapDomain_rowLenWeight hν) i] at hmap_add
        exact hmap_add
      omega
    have hp_w₁ : p = w₁ := by
      ext j
      have hs1 := hp_eq ((j : ℕ) + 1)
      have hs0 := hp_eq (j : ℕ)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hs1
      have hmj : Finsupp.mapDomain Fin.val p (j : ℕ) = p j :=
        Finsupp.mapDomain_apply_of_injective Fin.val_injective p j
      rw [hmj] at hs1
      rw [rowLenWeight_apply]
      omega
    have hq_w₂ : q = w₂ := by
      rw [hp_w₁] at hpq
      exact add_left_cancel hpq
    exact hne (Prod.ext hp_w₁ hq_w₂)
  · intro hnot
    rw [Finset.mem_antidiagonal] at hnot
    exact (hnot rfl).elim

private lemma top_deg_eq_sum_of {x : SymmetricFunction R} {a : ℕ}
    (hgt : ∀ d : ℕ, a < d → x d = 0) :
    x = ∑ p ∈ Finset.range (a + 1), DirectSum.of _ p (x p) := by
  ext d : 1
  rw [DirectSum.sum_apply]
  by_cases hd : d ≤ a
  · rw [Finset.sum_eq_single d]
    · rw [DirectSum.of_eq_same]
    · intro p _ hpd
      rw [DirectSum.of_eq_of_ne (β := fun k ↦ ↥(stableSymmetricSubmodule R k)) p d (x p) hpd.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
  · have hda : a < d := Nat.lt_of_not_ge hd
    rw [hgt d hda]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpd : d ≠ p := by have := Finset.mem_range.mp hp; omega
    rw [DirectSum.of_eq_of_ne (β := fun k ↦ ↥(stableSymmetricSubmodule R k)) p d (x p) hpd]

private lemma mul_ne_zero_of_top_stableSchur [Nontrivial R] {x y : SymmetricFunction R}
    {μ ν : YoungDiagram} (hx_gt : ∀ d, μ.card < d → x d = 0)
    (hx_top : x μ.card = stableSchur R (shapePartition μ))
    (hy_gt : ∀ d, ν.card < d → y d = 0)
    (hy_top : y ν.card = stableSchur R (shapePartition ν)) :
    x * y ≠ 0 := by
  intro h0
  let N := max (μ.colLen 0) (ν.colLen 0)
  have hμN : μ.colLen 0 ≤ N := le_max_left _ _
  have hνN : ν.colLen 0 ≤ N := le_max_right _ _
  have hxy_top : (x * y) (μ.card + ν.card) =
      (((DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) : SymmetricFunction R) *
        DirectSum.of _ ν.card (stableSchur R (shapePartition ν)) : SymmetricFunction R)
          (μ.card + ν.card)) := by
    conv_lhs => rw [top_deg_eq_sum_of hx_gt, top_deg_eq_sum_of hy_gt]
    rw [Finset.sum_mul, DirectSum.sum_apply, Finset.sum_eq_single μ.card]
    · rw [Finset.mul_sum, DirectSum.sum_apply, Finset.sum_eq_single ν.card]
      · rw [hx_top, hy_top]
      · intro q _ hq
        rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    · intro p hp hpμ
      rw [Finset.mul_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hp_le : p ≤ μ.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hq_le : q ≤ ν.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  have hdeg := congrArg (fun z : SymmetricFunction R ↦
    (stableSymmetricProj R (μ.card + ν.card) N (z (μ.card + ν.card)) :
      MvPolynomial (Fin N) R)) h0
  rw [DirectSum.zero_apply, map_zero, Submodule.coe_zero, hxy_top,
    ← homogeneousComponent_specialization, map_mul, specialization_of, specialization_of,
    coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
    schurPoly_fin_shapePartition, schurPoly_fin_shapePartition,
    MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly),
    ite_eq_left rfl] at hdeg
  have h1 := congrArg (MvPolynomial.lcoeff R (rowLenWeight N μ + rowLenWeight N ν)) hdeg
  rw [MvPolynomial.lcoeff_apply, coeff_diagramSchurPoly_mul_rowLenWeight hμN hνN,
    map_zero] at h1
  exact one_ne_zero h1

/-- **Concrete non-degenerate witness on $n = 2$, $\lambda = (3, 2, 1)$ (`main.tex:1711–1741`)**:
over every nontrivial commutative ring `R`, $\lambda = (3, 2, 1)$ satisfies $\ell(\lambda) = 3 =
n + 1$ and $\lambda_2 = 1 \ge 1$, both summands on the left-hand sides of `(Eq_CK3)` and
`(Eq_CK4)` are genuine nonzero Young-diagram rational characters, and all four factorizations
`(Eq_CK1)`–`(Eq_CK4)` hold with nonzero right-hand side products. -/
theorem rationalFactorization_threeTwoOne_witness [Nontrivial R] :
    let lam := YoungDiagram.ofRowLensFin ![3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    lam.colLen 0 = 3 ∧
      1 ≤ lam.rowLen 2 ∧
      univRational R (takeRowsDiagram 2 lam) (dropFirstRowDiagram 2 lam) ≠ 0 ∧
      univRationalTuple R (predRowsTuple 3 lam)
        (fun i : Fin 1 ↦ (lam.rowLen ((i : ℕ) + 1) : ℤ) + 1) ≠ 0 ∧
      univSymplectic R (takeRowsDiagram 2 lam) *
        univOrthogonal R (dropFirstRowDiagram 2 lam) ≠ 0 ∧
      univRational R (shiftOnesDiagram 2 (takeRowsDiagram 2 lam))
        (dropFirstRowDiagram 2 lam) ≠ 0 ∧
      univRational R lam (shiftOnesDiagram 1 (dropFirstRowDiagram 1 lam)) ≠ 0 ∧
      univOddOrthogonal R (shiftOnesDiagram 2 (takeRowsDiagram 2 lam)) *
        univOddOrthogonalMinus R (dropFirstRowDiagram 2 lam) ≠ 0 := by
  intro lam
  have hcol : lam.colLen 0 = 3 := by
    rw [YoungDiagram.colLen_ofRowLensFin]
    decide
  have hrow2 : 1 ≤ lam.rowLen 2 := by
    have hr := YoungDiagram.rowLen_ofRowLensFin ![3, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨2, by omega⟩
    change lam.rowLen 2 = 1 at hr
    omega
  refine ⟨hcol, hrow2, univRational_ne_zero _ _, ?_, ?_,
    univRational_ne_zero _ _, univRational_ne_zero _ _, ?_⟩
  · rw [univRationalTuple_predRowsTuple_eq_univRational lam hrow2]
    exact univRational_ne_zero _ _
  · exact mul_ne_zero_of_top_stableSchur
      (fun _ hd ↦ univSymplectic_apply_eq_zero_of_gt _ hd)
      (univSymplectic_apply_card _)
      (fun _ hd ↦ univOrthogonal_apply_eq_zero_of_gt _ hd)
      (univOrthogonal_apply_card _)
  · exact mul_ne_zero_of_top_stableSchur
      (fun _ hd ↦ univOddOrthogonal_apply_eq_zero_of_gt _ hd)
      (univOddOrthogonal_apply_card _)
      (fun _ hd ↦ univOddOrthogonalMinus_apply_eq_zero_of_gt _ hd)
      (univOddOrthogonalMinus_apply_card _)

end BCLaurentAndWitness

end Papers.arxiv_2212_07343
