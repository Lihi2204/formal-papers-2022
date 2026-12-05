module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Zawalski, "A concise formula for
   the Hessian determinant of a function parameterising a quadratic hypersurface",
   arXiv:2203.04082 (v1), https://arxiv.org/abs/2203.04082. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2203_04082.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Matrix Algebra Lemmas and Block Determinant Identities

Formalizes the matrix algebra lemmas cited in Bartłomiej Zawalski's paper (Harville 2011,
Theorem 18.1.1 and Corollary 18.2.10), the Schur-complement determinant factorizations for
`Λ = d A - b bᵀ` and `Q + Qᵀ`, and the block-congruence determinant identity relating
`det (Q + Qᵀ)` to the quadratic Hessian expression.

## Main declarations

* `Papers.arxiv_2203_04082.harville_det_add_mul_mul`: Harville (2011), Theorem 18.1.1:
  `det (R + S * T * U) = det R * det T * det (T⁻¹ + U * R⁻¹ * S)` for invertible `R, T`.
* `Papers.arxiv_2203_04082.harville_isUnit_add_vecMulVec_iff`,
  `harville_inv_add_vecMulVec`: Harville (2011), Corollary 18.2.10 (Sherman–Morrison formula):
  invertibility criterion `u ⬝ᵥ (R⁻¹ *ᵥ s) ≠ -1` and explicit inverse for `R + s uᵀ`.
* `Papers.arxiv_2203_04082.det_neg_eight_smul_discLambda`,
  `harville_inv_discLambda`, `det_add_transpose_eq_schur`: determinant and inverse of
  `Λ = d A - b bᵀ` and Schur-complement determinant of `Q + Qᵀ`.
* `Papers.arxiv_2203_04082.hessianAlgebraicTerm`, `det_hessianAlgebraicTerm_eq`:
  block-congruence determinant identity
  `w ^ (2 * n) * (Q + Qᵀ).det = -w ^ 2 * (hessianAlgebraicTerm Q x y).det`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2203.04082v1`):
* Lines 108–111 (`\thlabel{lem:01}`, Harville Theorem 18.1.1): `harville_det_add_mul_mul`.
* Lines 125–133: `det_neg_eight_smul_discLambda`.
* Lines 140–143 (`\thlabel{lem:02}`, Harville Corollary 18.2.10):
  `harville_isUnit_add_vecMulVec_iff`, `harville_inv_add_vecMulVec`.
* Lines 145–154: `harville_inv_discLambda`.
* Lines 186–193: `det_add_transpose_eq_schur`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_04082

open Matrix

/-! ### 1. Harville's Matrix Determinant and Sherman–Morrison Lemmas -/

section HarvilleLemmas

/-- **Harville (2011), Theorem 18.1.1**: if `R` (`n × n`) and `T` (`m × m`) are invertible matrices
over a field `K`, then `det (R + S * T * U) = det R * det T * det (T⁻¹ + U * R⁻¹ * S)`. -/
theorem harville_det_add_mul_mul {n m K : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Field K]
    (R : Matrix n n K) (S : Matrix n m K) (T : Matrix m m K) (U : Matrix m n K)
    (hR : IsUnit R) (hT : IsUnit T) :
    (R + S * T * U).det = R.det * T.det * (T⁻¹ + U * R⁻¹ * S).det := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hST : R + S * T * U = R + (S * T) * U := by rw [Matrix.mul_assoc]
  rw [hST, Matrix.det_add_mul (S * T) U hRdet]
  have hfac : 1 + U * R⁻¹ * (S * T) = (T⁻¹ + U * R⁻¹ * S) * T := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul T hTdet, ← Matrix.mul_assoc]
  rw [hfac, Matrix.det_mul]
  ring

/-- **Harville (2011), Corollary 18.2.10 (part 1)**: for an invertible matrix `R : Matrix n n K`
and vectors `s u : n → K`, `R + vecMulVec s u` is invertible iff `u ⬝ᵥ (R⁻¹ *ᵥ s) ≠ -1`. -/
theorem harville_isUnit_add_vecMulVec_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (R : Matrix n n K) (hR : IsUnit R) (s u : n → K) :
    IsUnit (R + vecMulVec s u) ↔ dotProduct u (mulVec R⁻¹ s) ≠ -1 := by
  rw [Matrix.isUnit_add_vecMulVec_iff R hR s u, isUnit_iff_ne_zero, ne_eq,
    add_eq_zero_iff_eq_neg']

/-- **Harville (2011), Corollary 18.2.10 (part 2)**: when `R` is invertible and
`u ⬝ᵥ (R⁻¹ *ᵥ s) ≠ -1`,
`(R + vecMulVec s u)⁻¹ = R⁻¹ - (1 + u ⬝ᵥ (R⁻¹ *ᵥ s))⁻¹ • (R⁻¹ * vecMulVec s u * R⁻¹)`. -/
theorem harville_inv_add_vecMulVec {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (R : Matrix n n K) (hR : IsUnit R) (s u : n → K)
    (h : dotProduct u (mulVec R⁻¹ s) ≠ -1) :
    (R + vecMulVec s u)⁻¹ =
      R⁻¹ - (1 + dotProduct u (mulVec R⁻¹ s))⁻¹ • (R⁻¹ * vecMulVec s u * R⁻¹) := by
  have hden : 1 + dotProduct u (mulVec R⁻¹ s) ≠ 0 := by
    intro h0
    apply h
    linear_combination h0
  rw [Matrix.inv_add_vecMulVec R hR s u ((isUnit_iff_ne_zero).mpr hden), Ring.inverse_eq_inv']
  congr 2
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, vecMul, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end HarvilleLemmas

/-! ### 2. Determinant and Inverse of `Λ` and Schur Determinant of `Q + Qᵀ` -/

section DiscriminantMatrixAlgebra

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- Determinant formula for `-8 Λ`: for `d ≠ 0` and invertible `A`,
`det (-8 Λ) = (-8)^n * d^n * det A * (1 - d⁻¹ * (bᵀ A⁻¹ b))`. -/
theorem det_neg_eight_smul_discLambda (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (hd : symPartD Q ≠ 0) (hA : IsUnit (symPartA Q)) :
    ((-8 : K) • discLambda Q).det =
      (-8 : K) ^ n * symPartD Q ^ n * (symPartA Q).det *
        (1 - (symPartD Q)⁻¹ * dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) := by
  let R : Matrix (Fin n) (Fin n) K := symPartD Q • symPartA Q
  let S : Matrix (Fin n) (Fin 1) K := replicateCol (Fin 1) (-symPartB Q)
  let T : Matrix (Fin 1) (Fin 1) K := 1
  let U : Matrix (Fin 1) (Fin n) K := replicateRow (Fin 1) (symPartB Q)
  have hR : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (IsUnit.pow _ (IsUnit.mk0 (symPartD Q) hd)).mul ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hT : IsUnit T := isUnit_one
  have hsplit : discLambda Q = R + S * T * U := by
    ext i j
    simp [R, S, T, U, discLambda_apply, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
      sub_eq_add_neg]
  have hRdet : R.det = symPartD Q ^ n * (symPartA Q).det := by
    simp [R]
  have hRinv : R⁻¹ = (symPartD Q)⁻¹ • (symPartA Q)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
  rw [Matrix.det_smul, Fintype.card_fin, hsplit, harville_det_add_mul_mul R S T U hR hT, hRdet,
    Matrix.det_one, inv_one, mul_one, Matrix.det_unique (1 + U * R⁻¹ * S)]
  simp only [Fin.default_eq_zero, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    hRinv, Matrix.smul_apply, S, U, replicateRow_apply, replicateCol_apply, Pi.neg_apply,
    smul_eq_mul, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n,
          symPartB Q j * ((symPartD Q)⁻¹ * (symPartA Q)⁻¹ j i) * -symPartB Q i =
        -(∑ i : Fin n, ∑ j : Fin n,
          (symPartD Q)⁻¹ * symPartB Q i * (symPartA Q)⁻¹ i j * symPartB Q j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- Inverse formula for `Λ = d A - b bᵀ` via Sherman–Morrison. -/
theorem harville_inv_discLambda (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (hd : symPartD Q ≠ 0) (hA : IsUnit (symPartA Q))
    (hschur : symPartD Q - dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q)) ≠ 0) :
    (discLambda Q)⁻¹ =
      (symPartD Q)⁻¹ • (symPartA Q)⁻¹ +
        ((symPartD Q)⁻¹ *
            (symPartD Q - dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q)))⁻¹) •
          ((symPartA Q)⁻¹ * vecMulVec (symPartB Q) (symPartB Q) * (symPartA Q)⁻¹) := by
  let R : Matrix (Fin n) (Fin n) K := symPartD Q • symPartA Q
  have hR : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (IsUnit.pow _ (IsUnit.mk0 (symPartD Q) hd)).mul ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hRinv : R⁻¹ = (symPartD Q)⁻¹ • (symPartA Q)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
  have hsplit : discLambda Q = R + vecMulVec (-symPartB Q) (symPartB Q) := by
    ext i j
    simp [R, discLambda_apply, vecMulVec_apply, sub_eq_add_neg]
  have hdot :
      dotProduct (symPartB Q) (mulVec R⁻¹ (-symPartB Q)) =
        -((symPartD Q)⁻¹ * dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) := by
    simp only [hRinv, dotProduct, mulVec, Matrix.smul_apply, Pi.neg_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hne : dotProduct (symPartB Q) (mulVec R⁻¹ (-symPartB Q)) ≠ -1 := by
    rw [hdot]
    intro heq
    apply hschur
    have h1 :
        (symPartD Q)⁻¹ * dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q)) = 1 := by
      linear_combination -heq
    have h2 : dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q)) = symPartD Q := by
      calc dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))
          = symPartD Q * ((symPartD Q)⁻¹ *
              dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
        _ = symPartD Q * 1 := by rw [h1]
        _ = symPartD Q := mul_one _
    linear_combination -h2
  rw [hsplit, harville_inv_add_vecMulVec R hR (-symPartB Q) (symPartB Q) hne, hdot, hRinv]
  have hden :
      1 + -((symPartD Q)⁻¹ * dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) =
        (symPartD Q)⁻¹ *
          (symPartD Q - dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) := by
    rw [mul_sub, inv_mul_cancel₀ hd]
    ring
  rw [hden, mul_inv, inv_inv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    vecMulVec_apply, Pi.neg_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by
    field_simp [hd]

/-- Schur-complement determinant formula for `Q + Qᵀ` when `symPartA Q` is
invertible: `det (Q + Qᵀ) = 2 ^ (n + 2) * det A * ξ`. -/
theorem det_add_transpose_eq_schur (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (hA : IsUnit (symPartA Q)) :
    (Q + Qᵀ).det =
      (2 : K) ^ (n + 2) * (symPartA Q).det *
        ((symPartD Q - dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) *
            (symPartF Q - dotProduct (symPartC Q) (mulVec (symPartA Q)⁻¹ (symPartC Q))) -
          (symPartE Q - dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartC Q))) *
            (symPartE Q - dotProduct (symPartC Q) (mulVec (symPartA Q)⁻¹ (symPartB Q)))) := by
  have hAdet : IsUnit (symPartA Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have h2Adet : IsUnit ((2 : K) • symPartA Q) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (IsUnit.pow _ (IsUnit.mk0 (2 : K) two_ne_zero)).mul hAdet
  obtain ⟨i2A⟩ := h2Adet.nonempty_invertible
  let M : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) K :=
    (Q + Qᵀ).submatrix finSumFinEquiv finSumFinEquiv
  have hMdet : (Q + Qᵀ).det = M.det :=
    (Matrix.det_submatrix_equiv_self finSumFinEquiv (Q + Qᵀ)).symm
  let A₂ : Matrix (Fin n) (Fin n) K := (2 : K) • symPartA Q
  let B₂ : Matrix (Fin n) (Fin 2) K := Matrix.of fun i j ↦
    if j = 0 then (2 : K) * symPartB Q i else (2 : K) * symPartC Q i
  let C₂ : Matrix (Fin 2) (Fin n) K := Matrix.of fun i j ↦
    if i = 0 then (2 : K) * symPartB Q j else (2 : K) * symPartC Q j
  let D₂ : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (2 : K) * symPartD Q else (2 : K) * symPartE Q
    else
      if j = 0 then (2 : K) * symPartE Q else (2 : K) * symPartF Q
  have hca : ∀ k : Fin n, Fin.castAdd 2 k = k.castSucc.castSucc := fun _ ↦ Fin.ext rfl
  have hna0 : Fin.natAdd n ⟨0, Nat.zero_lt_succ 1⟩ = (Fin.last n).castSucc :=
    Fin.ext (Nat.add_zero n)
  have hna1 : Fin.natAdd n ⟨1, Nat.lt_succ_self 1⟩ = Fin.last (n + 1) := Fin.ext rfl
  have hMblk : M = fromBlocks A₂ B₂ C₂ D₂ := by
    ext (i | i) (j | j)
    · simp only [M, submatrix_apply, finSumFinEquiv_apply_left, fromBlocks_apply₁₁,
        Matrix.add_apply, transpose_apply, A₂, Matrix.smul_apply, symPartA_apply, smul_eq_mul,
        hca]
      have htwo : (2 : K) ≠ 0 := two_ne_zero
      field_simp [htwo]
    · fin_cases j <;>
      · simp only [M, submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          fromBlocks_apply₁₂, Matrix.add_apply, transpose_apply, B₂, Matrix.of_apply,
          symPartB_apply, symPartC_apply, ↓reduceIte, Fin.mk_eq_zero, one_ne_zero,
          hca, hna0, hna1]
        have htwo : (2 : K) ≠ 0 := two_ne_zero
        field_simp [htwo]
    · fin_cases i <;>
      · simp only [M, submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          fromBlocks_apply₂₁, Matrix.add_apply, transpose_apply, C₂, Matrix.of_apply,
          symPartB_apply, symPartC_apply, ↓reduceIte, Fin.mk_eq_zero, one_ne_zero,
          hca, hna0, hna1]
        have htwo : (2 : K) ≠ 0 := two_ne_zero
        field_simp [htwo]
        ring
    · fin_cases i <;> fin_cases j <;>
      simp only [M, submatrix_apply, finSumFinEquiv_apply_right, fromBlocks_apply₂₂,
        Matrix.add_apply, transpose_apply, D₂, Matrix.of_apply, symPartD_def, symPartE_def,
        symPartF_def, ↓reduceIte, Fin.mk_eq_zero, one_ne_zero, hna0, hna1, add_comm, two_mul,
        mul_inv_cancel_left₀ (two_ne_zero (α := K))]
  rw [hMdet, hMblk, Matrix.det_fromBlocks₁₁ A₂ B₂ C₂ D₂, invOf_eq_nonsing_inv]
  have hA₂det : A₂.det = (2 : K) ^ n * (symPartA Q).det := by
    simp [A₂]
  have hA₂inv : A₂⁻¹ = (2 : K)⁻¹ • (symPartA Q)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
      Matrix.nonsing_inv_mul _ hAdet]
  rw [hA₂det, Matrix.det_fin_two]
  have h00 : (D₂ - C₂ * A₂⁻¹ * B₂) 0 0 =
      (2 : K) * (symPartD Q - dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, hA₂inv, Matrix.smul_apply, D₂, C₂, B₂,
      Matrix.of_apply, ↓reduceIte, smul_eq_mul, dotProduct, mulVec, mul_sub, Finset.mul_sum,
      Finset.sum_mul]
    have hsum :
        ∑ x : Fin n, ∑ x_1 : Fin n,
            (2 * symPartB Q x_1 * ((2 : K)⁻¹ * (symPartA Q)⁻¹ x_1 x)) * (2 * symPartB Q x) =
          ∑ x : Fin n,
            2 * (symPartB Q x * ∑ x_1 : Fin n, (symPartA Q)⁻¹ x x_1 * symPartB Q x_1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
      have htwo : (2 : K) ≠ 0 := two_ne_zero
      field_simp [htwo]
    rw [hsum]
    simp only [Finset.mul_sum]
  have h01 : (D₂ - C₂ * A₂⁻¹ * B₂) 0 1 =
      (2 : K) * (symPartE Q - dotProduct (symPartB Q) (mulVec (symPartA Q)⁻¹ (symPartC Q))) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, hA₂inv, Matrix.smul_apply, D₂, C₂, B₂,
      Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, smul_eq_mul,
      dotProduct, mulVec, mul_sub, Finset.mul_sum, Finset.sum_mul]
    have hsum :
        ∑ x : Fin n, ∑ x_1 : Fin n,
            (2 * symPartB Q x_1 * ((2 : K)⁻¹ * (symPartA Q)⁻¹ x_1 x)) * (2 * symPartC Q x) =
          ∑ x : Fin n,
            2 * (symPartB Q x * ∑ x_1 : Fin n, (symPartA Q)⁻¹ x x_1 * symPartC Q x_1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
      have htwo : (2 : K) ≠ 0 := two_ne_zero
      field_simp [htwo]
    rw [hsum]
    simp only [Finset.mul_sum]
  have h10 : (D₂ - C₂ * A₂⁻¹ * B₂) 1 0 =
      (2 : K) * (symPartE Q - dotProduct (symPartC Q) (mulVec (symPartA Q)⁻¹ (symPartB Q))) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, hA₂inv, Matrix.smul_apply, D₂, C₂, B₂,
      Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, smul_eq_mul,
      dotProduct, mulVec, mul_sub, Finset.mul_sum, Finset.sum_mul]
    have hsum :
        ∑ x : Fin n, ∑ x_1 : Fin n,
            (2 * symPartC Q x_1 * ((2 : K)⁻¹ * (symPartA Q)⁻¹ x_1 x)) * (2 * symPartB Q x) =
          ∑ x : Fin n,
            2 * (symPartC Q x * ∑ x_1 : Fin n, (symPartA Q)⁻¹ x x_1 * symPartB Q x_1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
      have htwo : (2 : K) ≠ 0 := two_ne_zero
      field_simp [htwo]
    rw [hsum]
    simp only [Finset.mul_sum]
  have h11 : (D₂ - C₂ * A₂⁻¹ * B₂) 1 1 =
      (2 : K) * (symPartF Q - dotProduct (symPartC Q) (mulVec (symPartA Q)⁻¹ (symPartC Q))) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, hA₂inv, Matrix.smul_apply, D₂, C₂, B₂,
      Matrix.of_apply, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, smul_eq_mul,
      dotProduct, mulVec, mul_sub, Finset.mul_sum, Finset.sum_mul]
    have hsum :
        ∑ x : Fin n, ∑ x_1 : Fin n,
            (2 * symPartC Q x_1 * ((2 : K)⁻¹ * (symPartA Q)⁻¹ x_1 x)) * (2 * symPartC Q x) =
          ∑ x : Fin n,
            2 * (symPartC Q x * ∑ x_1 : Fin n, (symPartA Q)⁻¹ x x_1 * symPartC Q x_1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
      have htwo : (2 : K) ≠ 0 := two_ne_zero
      field_simp [htwo]
    rw [hsum]
    simp only [Finset.mul_sum]
  rw [h00, h01, h10, h11, pow_add]
  ring

end DiscriminantMatrixAlgebra

/-! ### 3. Block Congruence Determinant Identity -/

section BlockCongruence

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The `n × n` algebraic Hessian matrix
`2 w² A - 2 w (b gᵀ + g bᵀ) + 2 d g gᵀ`, where `w = quadBranchDeriv Q y x` and
`g = 2 (A x + y b + c)`. On a `C²` hypersurface slice `v(x)ᵀ Q v(x) = 0`, implicit
differentiation shows this equals `-w³ H_y(x)`. -/
def hessianAlgebraicTerm (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) (y : K) :
    Matrix (Fin n) (Fin n) K :=
  let w := quadBranchDeriv Q y x
  let g := (2 : K) • (mulVec (symPartA Q) x + y • symPartB Q + symPartC Q)
  Matrix.of fun i j ↦
    2 * w ^ 2 * symPartA Q i j -
      2 * w * (symPartB Q i * g j + g i * symPartB Q j) +
      2 * symPartD Q * g i * g j

omit [CharZero K] in
/-- Entrywise formula for `hessianAlgebraicTerm`. -/
@[simp]
theorem hessianAlgebraicTerm_apply (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (x : Fin n → K) (y : K) (i j : Fin n) :
    hessianAlgebraicTerm Q x y i j =
      let w := quadBranchDeriv Q y x
      let g := (2 : K) • (mulVec (symPartA Q) x + y • symPartB Q + symPartC Q)
      2 * w ^ 2 * symPartA Q i j -
        2 * w * (symPartB Q i * g j + g i * symPartB Q j) +
        2 * symPartD Q * g i * g j := by
  simp [hessianAlgebraicTerm]

/-- **Block congruence determinant identity**: whenever `v(x)ᵀ Q v(x) = 0` and
`w = quadBranchDeriv Q y x ≠ 0`,
`w ^ (2 * n) * det (Q + Qᵀ) = -w ^ 2 * det (hessianAlgebraicTerm Q x y)`. -/
theorem det_hessianAlgebraicTerm_eq (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    {x : Fin n → K} {y : K}
    (hQ : dotProduct (augmentedVec x y) (mulVec Q (augmentedVec x y)) = 0)
    (hw : quadBranchDeriv Q y x ≠ 0) :
    quadBranchDeriv Q y x ^ (2 * n) * (Q + Qᵀ).det =
      -(quadBranchDeriv Q y x ^ 2 * (hessianAlgebraicTerm Q x y).det) := by
  let w : K := quadBranchDeriv Q y x
  let g : Fin n → K := (2 : K) • (mulVec (symPartA Q) x + y • symPartB Q + symPartC Q)
  let Qblk : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) K :=
    (Q + Qᵀ).submatrix finSumFinEquiv finSumFinEquiv
  let M : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) K :=
    fromBlocks
      (w • (1 : Matrix (Fin n) (Fin n) K))
      (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then x i else 0)
      (Matrix.of fun (i : Fin 2) j ↦ if i = 0 then -g j else 0)
      (Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then (if j = 0 then y else 1) else (if j = 0 then 1 else 0))
  have hQdet : (Q + Qᵀ).det = Qblk.det :=
    (Matrix.det_submatrix_equiv_self finSumFinEquiv (Q + Qᵀ)).symm
  have hDinv : Invertible (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (if j = 0 then y else (1 : K)) else (if j = 0 then 1 else 0)) := by
    refine invertibleOfLeftInverse _ (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (if j = 0 then (0 : K) else 1) else (if j = 0 then 1 else -y)) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hMdet : M.det = -w ^ n := by
    rw [Matrix.det_fromBlocks₂₂, Matrix.det_fin_two]
    have hzero :
        (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then x i else 0) *
          ⅟(Matrix.of fun (i j : Fin 2) ↦
            if i = 0 then (if j = 0 then y else (1 : K)) else (if j = 0 then 1 else 0)) *
          (Matrix.of fun (i : Fin 2) j ↦ if i = 0 then -g j else 0) = 0 := by
      have hinv_eq :
          ⅟(Matrix.of fun (i j : Fin 2) ↦
            if i = 0 then (if j = 0 then y else (1 : K)) else (if j = 0 then 1 else 0)) =
          Matrix.of fun (i j : Fin 2) ↦
            if i = 0 then (if j = 0 then (0 : K) else 1) else (if j = 0 then 1 else -y) := by
        apply invOf_eq_left_inv
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hinv_eq]
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hzero, sub_zero, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    simp [Matrix.of_apply]
  have hcongr_det : (Mᵀ * Qblk * M).det = w ^ (2 * n) * (Q + Qᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hMdet, hQdet]
    have hpow : (-w ^ n) * Qblk.det * (-w ^ n) = w ^ (2 * n) * Qblk.det := by
      calc (-w ^ n) * Qblk.det * (-w ^ n) = (w ^ n * w ^ n) * Qblk.det := by ring
        _ = w ^ (2 * n) * Qblk.det := by rw [← pow_add, two_mul]
    exact hpow
  -- Compute the 2 × 2 bottom-right block and Schur complement of `P = Mᵀ * Qblk * M`
  let P : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) K := Mᵀ * Qblk * M
  have hwg : ∀ i : Fin n,
      (2 : K) * (mulVec (symPartA Q) x i + symPartB Q i * y + symPartC Q i) = g i := by
    intro i
    simp [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hca : ∀ k : Fin n, Fin.castAdd 2 k = k.castSucc.castSucc := fun _ ↦ Fin.ext rfl
  have hna0 : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc := Fin.ext (Nat.add_zero n)
  have hna1 : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := Fin.ext rfl
  have hP11 : P.toBlocks₁₁ = hessianAlgebraicTerm Q x y := by
    ext i j
    simp only [P, toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.transpose_apply, M, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Qblk,
      submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.add_apply, smul_eq_mul, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      hca, hna0, hna1, symPartA_apply, symPartB_apply, hessianAlgebraicTerm_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite,
      mul_zero]
    rw [symPartD_def]
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    field_simp [htwo]
    ring
  have hP12_zero : ∀ i : Fin n, P.toBlocks₁₂ i 0 = 0 := by
    intro i
    simp only [P, toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.transpose_apply, M, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Qblk,
      submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.add_apply, smul_eq_mul, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      hca, hna0, hna1]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_one, add_zero]
    have hrow :
        w * (∑ k : Fin n,
              (Q i.castSucc.castSucc k.castSucc.castSucc +
                Q k.castSucc.castSucc i.castSucc.castSucc) * x k +
            ((Q i.castSucc.castSucc (Fin.last n).castSucc +
                Q (Fin.last n).castSucc i.castSucc.castSucc) * y +
              (Q i.castSucc.castSucc (Fin.last (n + 1)) +
                Q (Fin.last (n + 1)) i.castSucc.castSucc) * 1)) +
          (-g i * (∑ k : Fin n,
              (Q (Fin.last n).castSucc k.castSucc.castSucc +
                Q k.castSucc.castSucc (Fin.last n).castSucc) * x k +
            ((Q (Fin.last n).castSucc (Fin.last n).castSucc +
                Q (Fin.last n).castSucc (Fin.last n).castSucc) * y +
              (Q (Fin.last n).castSucc (Fin.last (n + 1)) +
                Q (Fin.last (n + 1)) (Fin.last n).castSucc) * 1)) + 0) =
        w * g i - g i * w := by
      have h1 :
          ∑ k : Fin n,
              (Q i.castSucc.castSucc k.castSucc.castSucc +
                Q k.castSucc.castSucc i.castSucc.castSucc) * x k +
            ((Q i.castSucc.castSucc (Fin.last n).castSucc +
                Q (Fin.last n).castSucc i.castSucc.castSucc) * y +
              (Q i.castSucc.castSucc (Fin.last (n + 1)) +
                Q (Fin.last (n + 1)) i.castSucc.castSucc) * 1) = g i := by
        rw [← hwg i]
        simp only [mulVec, dotProduct, symPartA_apply, symPartB_apply, symPartC_apply]
        have htwo : (2 : K) ≠ 0 := two_ne_zero
        have hsum2 :
            ∑ k : Fin n, (Q i.castSucc.castSucc k.castSucc.castSucc +
              Q k.castSucc.castSucc i.castSucc.castSucc) * x k =
            ∑ k : Fin n, 2 * ((2 : K)⁻¹ * (Q i.castSucc.castSucc k.castSucc.castSucc +
              Q k.castSucc.castSucc i.castSucc.castSucc) * x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [htwo]
        rw [hsum2, mul_add, mul_add, Finset.mul_sum]
        field_simp [htwo]
        ring
      have h2 :
          ∑ k : Fin n,
              (Q (Fin.last n).castSucc k.castSucc.castSucc +
                Q k.castSucc.castSucc (Fin.last n).castSucc) * x k +
            ((Q (Fin.last n).castSucc (Fin.last n).castSucc +
                Q (Fin.last n).castSucc (Fin.last n).castSucc) * y +
              (Q (Fin.last n).castSucc (Fin.last (n + 1)) +
                Q (Fin.last (n + 1)) (Fin.last n).castSucc) * 1) = w := by
        dsimp only [w]
        rw [quadBranchDeriv_def, quadCoeffB_def, symPartD_def, symPartE_def]
        simp only [dotProduct, symPartB_apply]
        have htwo : (2 : K) ≠ 0 := two_ne_zero
        have hsum2 :
            ∑ k : Fin n, (Q (Fin.last n).castSucc k.castSucc.castSucc +
              Q k.castSucc.castSucc (Fin.last n).castSucc) * x k =
            ∑ k : Fin n, 2 * ((2 : K)⁻¹ * (Q k.castSucc.castSucc (Fin.last n).castSucc +
              Q (Fin.last n).castSucc k.castSucc.castSucc) * x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [htwo]
          ring
        rw [hsum2, mul_add, Finset.mul_sum]
        field_simp [htwo]
        ring
      rw [h1, h2]
      ring
    rw [mul_add, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum] at hrow
    simp only [sub_eq_add_neg, add_zero] at hrow
    rw [← add_assoc, add_right_comm (∑ k, _) _ (∑ k, _), ← Finset.sum_add_distrib] at hrow
    simp only [add_assoc] at hrow ⊢
    convert hrow using 2
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
    · ring
  have hP21_zero : ∀ j : Fin n, P.toBlocks₂₁ 0 j = 0 := by
    intro j
    simp only [P, toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.transpose_apply, M, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Qblk,
      submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.add_apply, smul_eq_mul, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      hca, hna0, hna1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, mul_one,
      add_zero]
    have hcol :
        (∑ k : Fin n, x k * (Q k.castSucc.castSucc j.castSucc.castSucc +
            Q j.castSucc.castSucc k.castSucc.castSucc) +
          (y * (Q (Fin.last n).castSucc j.castSucc.castSucc +
              Q j.castSucc.castSucc (Fin.last n).castSucc) +
            1 * (Q (Fin.last (n + 1)) j.castSucc.castSucc +
              Q j.castSucc.castSucc (Fin.last (n + 1))))) * w +
        (∑ k : Fin n, x k * (Q k.castSucc.castSucc (Fin.last n).castSucc +
            Q (Fin.last n).castSucc k.castSucc.castSucc) +
          (y * (Q (Fin.last n).castSucc (Fin.last n).castSucc +
              Q (Fin.last n).castSucc (Fin.last n).castSucc) +
            1 * (Q (Fin.last (n + 1)) (Fin.last n).castSucc +
              Q (Fin.last n).castSucc (Fin.last (n + 1))))) * -g j = 0 := by
      have h1 :
          ∑ k : Fin n, x k * (Q k.castSucc.castSucc j.castSucc.castSucc +
              Q j.castSucc.castSucc k.castSucc.castSucc) +
            (y * (Q (Fin.last n).castSucc j.castSucc.castSucc +
                Q j.castSucc.castSucc (Fin.last n).castSucc) +
              1 * (Q (Fin.last (n + 1)) j.castSucc.castSucc +
                Q j.castSucc.castSucc (Fin.last (n + 1)))) = g j := by
        rw [← hwg j]
        simp only [mulVec, dotProduct, symPartA_apply, symPartB_apply, symPartC_apply,
          mul_add, Finset.mul_sum]
        have htwo : (2 : K) ≠ 0 := two_ne_zero
        have hsum2 :
            ∑ k : Fin n, (x k * Q k.castSucc.castSucc j.castSucc.castSucc +
              x k * Q j.castSucc.castSucc k.castSucc.castSucc) =
            ∑ k : Fin n, 2 * ((2 : K)⁻¹ * (Q j.castSucc.castSucc k.castSucc.castSucc +
              Q k.castSucc.castSucc j.castSucc.castSucc) * x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [htwo]
          ring
        rw [hsum2]
        field_simp [htwo]
        ring
      have h2 :
          ∑ k : Fin n, x k * (Q k.castSucc.castSucc (Fin.last n).castSucc +
              Q (Fin.last n).castSucc k.castSucc.castSucc) +
            (y * (Q (Fin.last n).castSucc (Fin.last n).castSucc +
                Q (Fin.last n).castSucc (Fin.last n).castSucc) +
              1 * (Q (Fin.last (n + 1)) (Fin.last n).castSucc +
                Q (Fin.last n).castSucc (Fin.last (n + 1)))) = w := by
        dsimp only [w]
        rw [quadBranchDeriv_def, quadCoeffB_def, symPartD_def, symPartE_def]
        simp only [dotProduct, symPartB_apply, mul_add, Finset.mul_sum]
        have htwo : (2 : K) ≠ 0 := two_ne_zero
        have hsum :
            ∑ k : Fin n, (x k * Q k.castSucc.castSucc (Fin.last n).castSucc +
              x k * Q (Fin.last n).castSucc k.castSucc.castSucc) =
            ∑ k : Fin n, 2 * ((2 : K)⁻¹ * (Q k.castSucc.castSucc (Fin.last n).castSucc +
              Q (Fin.last n).castSucc k.castSucc.castSucc) * x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [htwo]
        rw [hsum]
        field_simp [htwo]
        ring
      rw [h1, h2]
      ring
    exact hcol
  have hP22_00 : P.toBlocks₂₂ 0 0 = 0 := by
    have hQv : dotProduct (augmentedVec x y) (mulVec (Q + Qᵀ) (augmentedVec x y)) = 0 := by
      rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, hQ, add_zero]
    have hv : ∀ s : Fin n ⊕ Fin 2, M s (Sum.inr 0) = augmentedVec x y (finSumFinEquiv s) := by
      rintro (k | j)
      · simp [M, fromBlocks_apply₁₂, augmentedVec_castSucc_castSucc, hca]
      · fin_cases j <;>
          simp [M, fromBlocks_apply₂₂, augmentedVec_last_castSucc, augmentedVec_last, hna0, hna1]
    have hblk : P.toBlocks₂₂ 0 0 =
        dotProduct (augmentedVec x y) (mulVec (Q + Qᵀ) (augmentedVec x y)) := by
      simp only [P, toBlocks₂₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hv, Qblk,
        submatrix_apply, dotProduct, mulVec, Finset.sum_mul]
      rw [Finset.sum_comm, ← finSumFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, ← finSumFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hblk, hQv]
  have hP22_01 : P.toBlocks₂₂ 0 1 = w := by
    simp only [P, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.transpose_apply, M, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.of_apply, Qblk,
      submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.add_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, hca, hna0, hna1]
    dsimp only [w]
    rw [quadBranchDeriv_def, quadCoeffB_def, symPartD_def, symPartE_def]
    simp only [dotProduct, symPartB_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_add,
      mul_one, mul_add, Finset.mul_sum]
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    have hsum :
        ∑ k : Fin n, (x k * Q k.castSucc.castSucc (Fin.last n).castSucc +
          x k * Q (Fin.last n).castSucc k.castSucc.castSucc) =
        ∑ k : Fin n, 2 * ((2 : K)⁻¹ * (Q k.castSucc.castSucc (Fin.last n).castSucc +
          Q (Fin.last n).castSucc k.castSucc.castSucc) * x k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [htwo]
    rw [hsum]
    field_simp [htwo]
    ring
  have hP22_10 : P.toBlocks₂₂ 1 0 = w := by
    simp only [P, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.transpose_apply, M, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.of_apply, Qblk,
      submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.add_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, hca, hna0, hna1]
    dsimp only [w]
    rw [quadBranchDeriv_def, quadCoeffB_def, symPartD_def, symPartE_def]
    simp only [dotProduct, symPartB_apply, zero_mul, add_zero, Finset.sum_const_zero, zero_add,
      one_mul, mul_add, Finset.mul_sum]
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    have hsum :
        ∑ k : Fin n, (Q (Fin.last n).castSucc k.castSucc.castSucc +
          Q k.castSucc.castSucc (Fin.last n).castSucc) * x k =
        ∑ k : Fin n, 2 * ((2 : K)⁻¹ * (Q k.castSucc.castSucc (Fin.last n).castSucc +
          Q (Fin.last n).castSucc k.castSucc.castSucc) * x k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [htwo]
      ring
    rw [hsum]
    field_simp [htwo]
    ring
  have hP22_det : P.toBlocks₂₂.det = -w ^ 2 := by
    rw [Matrix.det_fin_two, hP22_00, hP22_01, hP22_10]
    ring
  have hw' : w ≠ 0 := hw
  have hP22_inv : Invertible P.toBlocks₂₂ :=
    Matrix.invertibleOfIsUnitDet P.toBlocks₂₂
      (isUnit_iff_ne_zero.mpr (by rw [hP22_det]; exact neg_ne_zero.mpr (pow_ne_zero 2 hw')))
  have hP22_inv_eq :
      ⅟P.toBlocks₂₂ =
        Matrix.of fun (i j : Fin 2) ↦
          if i = 0 then (if j = 0 then -(P.toBlocks₂₂ 1 1 / w ^ 2) else w⁻¹)
          else (if j = 0 then w⁻¹ else 0) := by
    apply invOf_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hP22_00, hP22_01, hP22_10] <;>
      field_simp [hw'];
      ring
  have hschur_zero : P.toBlocks₁₂ * ⅟P.toBlocks₂₂ * P.toBlocks₂₁ = 0 := by
    rw [hP22_inv_eq]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, hP12_zero i, hP21_zero j]
  have hPdet : P.det = -w ^ 2 * (hessianAlgebraicTerm Q x y).det := by
    rw [← Matrix.fromBlocks_toBlocks P, Matrix.det_fromBlocks₂₂, hP22_det, hschur_zero,
      sub_zero, hP11]
  rw [← hcongr_det, hPdet]
  dsimp only [w]
  ring

end BlockCongruence

end Papers.arxiv_2203_04082
