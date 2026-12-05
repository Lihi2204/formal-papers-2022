module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, "Quadratic decomposition of bivariate
orthogonal polynomials", arXiv:2202.09575 (2022-02-19), https://arxiv.org/abs/2202.09575.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09575.BacklundRelations

/-!
# Bäcklund-Type Relations, Small-MOPS Recurrences, and Graded Block LU/UL Factorizations

Formalization of the second half of Section 5 of Branquinho, Foulquié Moreno,
and Pérez (`arXiv:2202.09575`):
1. Repaired three-term recurrence relations (`\eqref{Small-P0-TTR}`–`\eqref{Small-R1-TTR}`) and
   Bäcklund-type coefficient formulas (`Theorem `) for the four small MOPS.
2. Repaired Christoffel short relations for the small MOPS (`Corollary`, lines 934–953) and the
   four graded bidiagonal block LU/UL factorizations (lines 955–1010).

## Main declarations

* **Small-polynomial three-term recurrences & Bäcklund theorem**:
  `backlundD`, `backlundC`, `ttr_smallPoly_00_zero`, `ttr_smallPoly_00_succ`,
  `ttr_smallPoly_11_zero`, `ttr_smallPoly_11_succ`, `ttr_smallPoly_10_zero`,
  `ttr_smallPoly_10_succ`, `ttr_smallPoly_01_zero`, `ttr_smallPoly_01_succ`, `backlund_relations`.
* **Small-polynomial Christoffel short relations & block LU/UL factorizations**:
  `smallChristoffelGamma00`, `smallChristoffelGamma11`, `smallChristoffelGamma01`,
  `smallChristoffelGamma10`, `small_christoffel_short_relations`, `blockLowerL0`, `blockLowerL1`,
  `blockUpperU0`, `blockUpperU1`, `block_lu_ul_factorizations_vec`,
  `block_lu_ul_factorizations_mat`.

## Source correspondence

`Quad_22_02_04.tex` (`arXiv:2202.09575`),
Section :
* Theorem  (lines 634–647): Bäcklund-type expressions for the recurrence
  coefficient matrices `\widehat{D}_{n,k}^{(i,j)}` and `\widehat{C}_{n,k}^{(i,j)}`.
* Lemma (`\eqref{Small-P0-TTR}`–`\eqref{Small-R1-TTR}`, lines 909–928): repaired three-term
  recurrence relations for the four small MOPS.
* Corollary (lines 934–953) & lines 955–1010: repaired Christoffel short relations and graded
  bidiagonal block LU/UL factorizations of the four small block Jacobi operators.

## Formalization Notes

* Lemma (`\eqref{Small-P0-TTR}`–`\eqref{Small-R1-TTR}`, lines 914, 918, 925): the paper prints
  hardcoded index `1` instead of `k` on `\Gamma_{2n,k} \Gamma_{2n-1,k}` /
  `\Gamma_{2n+1,k} \Gamma_{2n,k}` and `(J_n^{(0,0)})^\top` instead of `(J_{n-1}^{(0,0)})^\top`
  in `\eqref{Small-P0-TTR}` (corrected in Theorem , line 638).
* Corollary (lines 940, 948–951): line 940 prints `\widehat{\Gamma}_{n,2}^{(0,1)}` instead of
  `\widehat{\Gamma}_{n,k}^{(0,1)}`, and lines 948–951 hardcode `k = 1` superscripts `(1, 0)` and
  `(0, 1)` instead of `(2 - k, k - 1)` and `(k - 1, 2 - k)` (`(1 - k, k)` and `(k, 1 - k)` in
  0-based `Fin 2`).
* Block upper-bidiagonal matrix `\mathsf{U}_k^1` (line 986): the `(0, 0)` block prints
  `\widehat{\Gamma}_{1,k}^{(1,0)}` instead of `\widehat{\Gamma}_{0,k}^{(1,0)}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2202_09575

open BivariateOrthogonal

open Finset MeasureTheory MvPolynomial
open scoped Matrix

/-! ### 1. Small-MOPS Three-Term Recurrences and Theorem  -/

section SmallTTRAndBacklund

/-- Bäcklund diagonal recurrence matrix `\widehat{D}_{n,k}^{(i,j)}` of size `(n + 1) × (n + 1)`
for the `(i, j)` small MOPS, with `Γ_{-1,k} = 0` at `(i, j) = (0, 0)` and `n = 0`. -/
def backlundD (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin 2) (n : ℕ) (k : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  if i = 0 then
    if j = 0 then
      match n with
      | 0 =>
        extractParityMat ℝ 0 0 0 * (bivariateShiftMat ℝ k 0 * bivariateRecC G k 1) *
          (extractParityMat ℝ 0 0 0)ᵀ
      | m + 1 =>
        extractParityMat ℝ 0 0 (m + 1) *
          (bivariateShiftMat ℝ k (2 * (m + 1)) * bivariateRecC G k (2 * (m + 1) + 1) +
            bivariateRecC G k (2 * (m + 1)) * bivariateShiftMat ℝ k (2 * m + 1)) *
          (extractParityMat ℝ 0 0 (m + 1))ᵀ
    else
      extractParityMat ℝ 0 1 n *
        (bivariateShiftMat ℝ k (2 * n + 1) * bivariateRecC G k (2 * n + 2) +
          bivariateRecC G k (2 * n + 1) * bivariateShiftMat ℝ k (2 * n)) *
        (extractParityMat ℝ 0 1 n)ᵀ
  else
    if j = 0 then
      extractParityMat ℝ 1 0 n *
        (bivariateShiftMat ℝ k (2 * n + 1) * bivariateRecC G k (2 * n + 2) +
          bivariateRecC G k (2 * n + 1) * bivariateShiftMat ℝ k (2 * n)) *
        (extractParityMat ℝ 1 0 n)ᵀ
    else
      extractParityMat ℝ 1 1 n *
        (bivariateShiftMat ℝ k (2 * n + 2) * bivariateRecC G k (2 * n + 3) +
          bivariateRecC G k (2 * n + 2) * bivariateShiftMat ℝ k (2 * n + 1)) *
        (extractParityMat ℝ 1 1 n)ᵀ

/-- Bäcklund sub-diagonal recurrence matrix `\widehat{C}_{n+1,k}^{(i,j)}` of size
`(n + 2) × (n + 1)` for the `(i, j)` small MOPS. -/
def backlundC (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin 2) (n : ℕ) (k : Fin 2) : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  if i = 0 then
    if j = 0 then
      extractParityMat ℝ 0 0 (n + 1) * bivariateRecC G k (2 * (n + 1)) *
        bivariateRecC G k (2 * n + 1) * (extractParityMat ℝ 0 0 n)ᵀ
    else
      extractParityMat ℝ 0 1 (n + 1) * bivariateRecC G k (2 * n + 3) *
        bivariateRecC G k (2 * (n + 1)) * (extractParityMat ℝ 0 1 n)ᵀ
  else
    if j = 0 then
      extractParityMat ℝ 1 0 (n + 1) * bivariateRecC G k (2 * n + 3) *
        bivariateRecC G k (2 * (n + 1)) * (extractParityMat ℝ 1 0 n)ᵀ
    else
      extractParityMat ℝ 1 1 (n + 1) * bivariateRecC G k (2 * (n + 2)) *
        bivariateRecC G k (2 * n + 3) * (extractParityMat ℝ 1 1 n)ᵀ

@[simp] theorem backlundD_zero_zero_zero (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) : backlundD G 0 0 0 k = extractParityMat ℝ 0 0 0 *
      (bivariateShiftMat ℝ k 0 * bivariateRecC G k 1) * (extractParityMat ℝ 0 0 0)ᵀ := by
  unfold backlundD; rfl

@[simp] theorem backlundD_zero_zero_succ (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (m : ℕ) (k : Fin 2) : backlundD G 0 0 (m + 1) k = extractParityMat ℝ 0 0 (m + 1) *
      (bivariateShiftMat ℝ k (2 * (m + 1)) * bivariateRecC G k (2 * (m + 1) + 1) +
        bivariateRecC G k (2 * (m + 1)) * bivariateShiftMat ℝ k (2 * m + 1)) *
      (extractParityMat ℝ 0 0 (m + 1))ᵀ := by
  unfold backlundD; rfl

@[simp] theorem backlundD_one_one (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : backlundD G 1 1 n k = extractParityMat ℝ 1 1 n *
      (bivariateShiftMat ℝ k (2 * n + 2) * bivariateRecC G k (2 * n + 3) +
        bivariateRecC G k (2 * n + 2) * bivariateShiftMat ℝ k (2 * n + 1)) *
      (extractParityMat ℝ 1 1 n)ᵀ := by
  unfold backlundD; rfl

@[simp] theorem backlundD_one_zero (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : backlundD G 1 0 n k = extractParityMat ℝ 1 0 n *
      (bivariateShiftMat ℝ k (2 * n + 1) * bivariateRecC G k (2 * n + 2) +
        bivariateRecC G k (2 * n + 1) * bivariateShiftMat ℝ k (2 * n)) *
      (extractParityMat ℝ 1 0 n)ᵀ := by
  unfold backlundD; rfl

@[simp] theorem backlundD_zero_one (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : backlundD G 0 1 n k = extractParityMat ℝ 0 1 n *
      (bivariateShiftMat ℝ k (2 * n + 1) * bivariateRecC G k (2 * n + 2) +
        bivariateRecC G k (2 * n + 1) * bivariateShiftMat ℝ k (2 * n)) *
      (extractParityMat ℝ 0 1 n)ᵀ := by
  unfold backlundD; rfl

@[simp] theorem backlundC_zero_zero (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : backlundC G 0 0 n k = extractParityMat ℝ 0 0 (n + 1) *
      bivariateRecC G k (2 * (n + 1)) * bivariateRecC G k (2 * n + 1) *
      (extractParityMat ℝ 0 0 n)ᵀ := by
  unfold backlundC; rfl

@[simp] theorem backlundC_one_one (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : backlundC G 1 1 n k = extractParityMat ℝ 1 1 (n + 1) *
      bivariateRecC G k (2 * (n + 2)) * bivariateRecC G k (2 * n + 3) *
      (extractParityMat ℝ 1 1 n)ᵀ := by
  unfold backlundC; rfl

@[simp] theorem backlundC_one_zero (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : backlundC G 1 0 n k = extractParityMat ℝ 1 0 (n + 1) *
      bivariateRecC G k (2 * n + 3) * bivariateRecC G k (2 * (n + 1)) *
      (extractParityMat ℝ 1 0 n)ᵀ := by
  unfold backlundC; rfl

@[simp] theorem backlundC_zero_one (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : backlundC G 0 1 n k = extractParityMat ℝ 0 1 (n + 1) *
      bivariateRecC G k (2 * n + 3) * bivariateRecC G k (2 * (n + 1)) *
      (extractParityMat ℝ 0 1 n)ᵀ := by
  unfold backlundC; rfl

private lemma mul_matrix_map_C_mulVec {r s : ℕ} (p : MvPolynomial (Fin 2) ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) (v : Fin s → MvPolynomial (Fin 2) ℝ) :
    (fun i ↦ p * ((M.map C) *ᵥ v) i) = (M.map C) *ᵥ (fun j ↦ p * v j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma matrix_map_C_mul_mulVec {r s t : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) (v : Fin t → MvPolynomial (Fin 2) ℝ) :
    ((A * B).map C) *ᵥ v = (A.map C) *ᵥ ((B.map C) *ᵥ v) := by
  have hmul : (A * B).map (C (σ := Fin 2)) = A.map C * B.map C := by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmul, Matrix.mulVec_mulVec]

private lemma matrix_map_C_transpose {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) :
    ((M.map (C (σ := Fin 2) (R := ℝ)))ᵀ) = Mᵀ.map (C (σ := Fin 2) (R := ℝ)) := by
  ext i j; rfl

private lemma bivariateRecC_eq_cast (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) {a b : ℕ} (h : a = b) :
    bivariateRecC G k a =
      (bivariateRecC G k b).submatrix (Fin.cast (by omega)) (Fin.cast (by omega)) := by
  subst h; rfl

/-- Degree-`0` three-term recurrence `\eqref{Small-P0-TTR}` for `\widehat{\mathbb{P}}_0^{(0,0)}`. -/
theorem ttr_smallPoly_00_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * smallPolySys S 0 0 0 r) =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ smallPolySys S 0 0 1 +
        ((backlundD G 0 0 0 k).map C) *ᵥ smallPolySys S 0 0 0 := by
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 0 0 0, mul_matrix_map_C_mulVec,
      ttr_bigPoly_00_zero hS hΩ_meas hW k, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_zero_zero_mul_bivariateShiftMat_sq ℝ k 0,
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 0 0 0]
  congr 1
  rw [backlundD_zero_zero_zero, matrix_map_C_transpose]
  simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Repaired three-term recurrence `\eqref{Small-P0-TTR}` at degree `m + 1` for
`\widehat{\mathbb{P}}_{m+1}^{(0,0)}`. -/
theorem ttr_smallPoly_00_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * smallPolySys S 0 0 (m + 1) r) =
      ((bivariateShiftMat ℝ k (m + 1)).map C) *ᵥ smallPolySys S 0 0 (m + 2) +
        ((backlundD G 0 0 (m + 1) k).map C) *ᵥ smallPolySys S 0 0 (m + 1) +
        ((backlundC G 0 0 m k).map C) *ᵥ smallPolySys S 0 0 m := by
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 0 0 (m + 1), mul_matrix_map_C_mulVec,
      ttr_bigPoly_00_succ hS hΩ_meas hW k m, Matrix.mulVec_add, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_zero_zero_mul_bivariateShiftMat_sq ℝ k (m + 1),
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 0 0 (m + 1), bigPolyVec_def S 0 0 m]
  congr 1
  · congr 1
    rw [backlundD_zero_zero_succ, matrix_map_C_transpose]
    simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]
  · rw [backlundC_zero_zero, matrix_map_C_transpose]
    simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Degree-`0` three-term recurrence `\eqref{Small-R0-TTR}` for `\widehat{\mathbb{P}}_0^{(1,1)}`. -/
theorem ttr_smallPoly_11_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * smallPolySys S 1 1 0 r) =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ smallPolySys S 1 1 1 +
        ((backlundD G 1 1 0 k).map C) *ᵥ smallPolySys S 1 1 0 := by
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 1 1 0, mul_matrix_map_C_mulVec,
      ttr_bigPoly_11_zero hS hΩ_meas hW k, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_one_one_mul_bivariateShiftMat_sq ℝ k 0,
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 1 1 0]
  congr 1
  rw [backlundD_one_one, matrix_map_C_transpose]
  simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Repaired three-term recurrence `\eqref{Small-R0-TTR}` at degree `m + 1` for
`\widehat{\mathbb{P}}_{m+1}^{(1,1)}`. -/
theorem ttr_smallPoly_11_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * smallPolySys S 1 1 (m + 1) r) =
      ((bivariateShiftMat ℝ k (m + 1)).map C) *ᵥ smallPolySys S 1 1 (m + 2) +
        ((backlundD G 1 1 (m + 1) k).map C) *ᵥ smallPolySys S 1 1 (m + 1) +
        ((backlundC G 1 1 m k).map C) *ᵥ smallPolySys S 1 1 m := by
  have h1 : 2 * (m + 1) + 2 = 2 * (m + 2) := by omega
  have h2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 1 1 (m + 1), mul_matrix_map_C_mulVec,
      ttr_bigPoly_11_succ hS hΩ_meas hW k m, Matrix.mulVec_add, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_one_one_mul_bivariateShiftMat_sq ℝ k (m + 1),
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 1 1 (m + 1), bigPolyVec_def S 1 1 m]
  congr 1
  · congr 1
    rw [backlundD_one_one, matrix_map_C_transpose]
    simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]
  · rw [backlundC_one_one, matrix_map_C_transpose]
    simp only [bivariateRecC_eq_cast G k h1, bivariateRecC_eq_cast G k h2,
      Fin.cast_refl, Matrix.submatrix_id_id, matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Degree-`0` three-term recurrence `\eqref{Small-P1-TTR}` for `\widehat{\mathbb{P}}_0^{(1,0)}`. -/
theorem ttr_smallPoly_10_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * smallPolySys S 1 0 0 r) =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ smallPolySys S 1 0 1 +
        ((backlundD G 1 0 0 k).map C) *ᵥ smallPolySys S 1 0 0 := by
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 1 0 0, mul_matrix_map_C_mulVec,
      ttr_bigPoly_10_zero hS hΩ_meas hW k, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_one_zero_mul_bivariateShiftMat_sq ℝ k 0,
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 1 0 0]
  congr 1
  rw [backlundD_one_zero, matrix_map_C_transpose]
  simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Three-term recurrence `\eqref{Small-P1-TTR}` at degree `m + 1` for
`\widehat{\mathbb{P}}_{m+1}^{(1,0)}`. -/
theorem ttr_smallPoly_10_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * smallPolySys S 1 0 (m + 1) r) =
      ((bivariateShiftMat ℝ k (m + 1)).map C) *ᵥ smallPolySys S 1 0 (m + 2) +
        ((backlundD G 1 0 (m + 1) k).map C) *ᵥ smallPolySys S 1 0 (m + 1) +
        ((backlundC G 1 0 m k).map C) *ᵥ smallPolySys S 1 0 m := by
  have h1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 1 0 (m + 1), mul_matrix_map_C_mulVec,
      ttr_bigPoly_10_succ hS hΩ_meas hW k m, Matrix.mulVec_add, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_one_zero_mul_bivariateShiftMat_sq ℝ k (m + 1),
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 1 0 (m + 1), bigPolyVec_def S 1 0 m]
  congr 1
  · congr 1
    rw [backlundD_one_zero, matrix_map_C_transpose]
    simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]
  · rw [backlundC_one_zero, matrix_map_C_transpose]
    simp only [bivariateRecC_eq_cast G k h1, Fin.cast_refl, Matrix.submatrix_id_id,
      matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Degree-`0` three-term recurrence `\eqref{Small-R1-TTR}` for `\widehat{\mathbb{P}}_0^{(0,1)}`. -/
theorem ttr_smallPoly_01_zero {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    (fun r ↦ X k * smallPolySys S 0 1 0 r) =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ smallPolySys S 0 1 1 +
        ((backlundD G 0 1 0 k).map C) *ᵥ smallPolySys S 0 1 0 := by
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 0 1 0, mul_matrix_map_C_mulVec,
      ttr_bigPoly_01_zero hS hΩ_meas hW k, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_zero_one_mul_bivariateShiftMat_sq ℝ k 0,
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 0 1 0]
  congr 1
  rw [backlundD_zero_one, matrix_map_C_transpose]
  simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Repaired three-term recurrence `\eqref{Small-R1-TTR}` at degree `m + 1` for
`\widehat{\mathbb{P}}_{m+1}^{(0,1)}`. -/
theorem ttr_smallPoly_01_succ {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) (m : ℕ) :
    (fun r ↦ X k * smallPolySys S 0 1 (m + 1) r) =
      ((bivariateShiftMat ℝ k (m + 1)).map C) *ᵥ smallPolySys S 0 1 (m + 2) +
        ((backlundD G 0 1 (m + 1) k).map C) *ᵥ smallPolySys S 0 1 (m + 1) +
        ((backlundC G 0 1 m k).map C) *ᵥ smallPolySys S 0 1 m := by
  have h1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  conv_lhs =>
    rw [smallPolySys_eq_extractParityMat_mulVec S 0 1 (m + 1), mul_matrix_map_C_mulVec,
      ttr_bigPoly_01_succ hS hΩ_meas hW k m, Matrix.mulVec_add, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, ← Matrix.mul_assoc,
      extractParityMat_zero_one_mul_bivariateShiftMat_sq ℝ k (m + 1),
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 0 1 (m + 1), bigPolyVec_def S 0 1 m]
  congr 1
  · congr 1
    rw [backlundD_zero_one, matrix_map_C_transpose]
    simp only [matrix_map_C_mul_mulVec, Matrix.mul_assoc]
  · rw [backlundC_zero_one, matrix_map_C_transpose]
    simp only [bivariateRecC_eq_cast G k h1, Fin.cast_refl, Matrix.submatrix_id_id,
      matrix_map_C_mul_mulVec, Matrix.mul_assoc]

/-- Theorem  (Bäcklund-type relations): whenever the four small polynomial
systems `smallPolySys S i j` are bivariate MOPS on `(Ωstar, Wquad i j)` with Gram sequences
`Ghat i j`, their three-term recurrence coefficient matrices `bivariateRecD` and `bivariateRecC`
coincide with `backlundD G i j n k` and `backlundC G i j n k` for all `i, j : Fin 2`, `n : ℕ`,
and `k : Fin 2`. -/
theorem backlund_relations {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W)
    {Ωstar : Set (ℝ × ℝ)} {Wquad : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    {Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hPhat : ∀ i j : Fin 2,
      IsBivariateMonicOPS Ωstar (Wquad i j) (smallPolySys S i j) (Ghat i j))
    (i j : Fin 2) (n : ℕ) (k : Fin 2) :
    bivariateRecD Ωstar (Wquad i j) (smallPolySys S i j) (Ghat i j) k n =
      backlundD G i j n k ∧
    bivariateRecC (Ghat i j) k (n + 1) = backlundC G i j n k := by
  fin_cases i <;> fin_cases j
  · refine ⟨?_, ((hPhat 0 0).three_term_recurrence_unique_succ k n
      (ttr_smallPoly_00_succ hS hΩ_meas hW k n)).2.symm⟩
    cases n with
    | zero => exact ((hPhat 0 0).three_term_recurrence_unique_zero k
        (ttr_smallPoly_00_zero hS hΩ_meas hW k)).symm
    | succ m => exact ((hPhat 0 0).three_term_recurrence_unique_succ k m
        (ttr_smallPoly_00_succ hS hΩ_meas hW k m)).1.symm
  · refine ⟨?_, ((hPhat 0 1).three_term_recurrence_unique_succ k n
      (ttr_smallPoly_01_succ hS hΩ_meas hW k n)).2.symm⟩
    cases n with
    | zero => exact ((hPhat 0 1).three_term_recurrence_unique_zero k
        (ttr_smallPoly_01_zero hS hΩ_meas hW k)).symm
    | succ m => exact ((hPhat 0 1).three_term_recurrence_unique_succ k m
        (ttr_smallPoly_01_succ hS hΩ_meas hW k m)).1.symm
  · refine ⟨?_, ((hPhat 1 0).three_term_recurrence_unique_succ k n
      (ttr_smallPoly_10_succ hS hΩ_meas hW k n)).2.symm⟩
    cases n with
    | zero => exact ((hPhat 1 0).three_term_recurrence_unique_zero k
        (ttr_smallPoly_10_zero hS hΩ_meas hW k)).symm
    | succ m => exact ((hPhat 1 0).three_term_recurrence_unique_succ k m
        (ttr_smallPoly_10_succ hS hΩ_meas hW k m)).1.symm
  · refine ⟨?_, ((hPhat 1 1).three_term_recurrence_unique_succ k n
      (ttr_smallPoly_11_succ hS hΩ_meas hW k n)).2.symm⟩
    cases n with
    | zero => exact ((hPhat 1 1).three_term_recurrence_unique_zero k
        (ttr_smallPoly_11_zero hS hΩ_meas hW k)).symm
    | succ m => exact ((hPhat 1 1).three_term_recurrence_unique_succ k m
        (ttr_smallPoly_11_succ hS hΩ_meas hW k m)).1.symm

end SmallTTRAndBacklund

/-! ### 2. Repaired Small-MOPS Christoffel Short Relations and Block LU/UL Factorizations -/

section SmallShortRelAndBlockLU

/-- Repaired sub-diagonal Christoffel connection matrix `\widehat{\Gamma}_{n+1, k}^{(0,0)}` of
size `(n + 2) × (n + 1)`: `J_{n+1}^{(0,0)} Γ_{2(n+1),k} (J_n^{(1-k, k)})ᵀ`. -/
def smallChristoffelGamma00 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  extractParityMat ℝ 0 0 (n + 1) * bivariateRecC G k (2 * (n + 1)) *
    ((extractParityMat ℝ (1 - k) k n).submatrix id
      (Fin.cast (by fin_cases k <;> omega)))ᵀ

/-- Repaired sub-diagonal Christoffel connection matrix `\widehat{\Gamma}_{n+1, k}^{(1,1)}` of
size `(n + 2) × (n + 1)`: `J_{n+1}^{(k, 1-k)} Γ_{2(n+1)+1,k} (J_n^{(1,1)})ᵀ`. -/
def smallChristoffelGamma11 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  (extractParityMat ℝ k (1 - k) (n + 1)).submatrix id
      (Fin.cast (by fin_cases k <;> omega)) *
    bivariateRecC G k (2 * (n + 1) + 1) * (extractParityMat ℝ 1 1 n)ᵀ

/-- Repaired diagonal Christoffel connection matrix `\widehat{\Gamma}_{n+1, k}^{(0,1)}` of
size `(n + 1) × (n + 1)`: `J_n^{(1,1)} Γ_{2(n+1),k} (J_n^{(k, 1-k)})ᵀ`. -/
def smallChristoffelGamma01 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  extractParityMat ℝ 1 1 n * bivariateRecC G k (2 * (n + 1)) *
    ((extractParityMat ℝ k (1 - k) n).submatrix id
      (Fin.cast (by fin_cases k <;> omega)))ᵀ

/-- Repaired diagonal Christoffel connection matrix `\widehat{\Gamma}_{n, k}^{(1,0)}` of
size `(n + 1) × (n + 1)`: `J_n^{(1-k, k)} Γ_{2n+1,k} (J_n^{(0,0)})ᵀ`. -/
def smallChristoffelGamma10 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (extractParityMat ℝ (1 - k) k n).submatrix id
      (Fin.cast (by fin_cases k <;> omega)) *
    bivariateRecC G k (2 * n + 1) * (extractParityMat ℝ 0 0 n)ᵀ

theorem smallChristoffelGamma00_def (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : smallChristoffelGamma00 G n k =
      extractParityMat ℝ 0 0 (n + 1) * bivariateRecC G k (2 * (n + 1)) *
        ((extractParityMat ℝ (1 - k) k n).submatrix id
          (Fin.cast (by fin_cases k <;> omega)))ᵀ := by
  unfold smallChristoffelGamma00; rfl

theorem smallChristoffelGamma11_def (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : smallChristoffelGamma11 G n k =
      (extractParityMat ℝ k (1 - k) (n + 1)).submatrix id
          (Fin.cast (by fin_cases k <;> omega)) *
        bivariateRecC G k (2 * (n + 1) + 1) * (extractParityMat ℝ 1 1 n)ᵀ := by
  unfold smallChristoffelGamma11; rfl

theorem smallChristoffelGamma01_def (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : smallChristoffelGamma01 G n k =
      extractParityMat ℝ 1 1 n * bivariateRecC G k (2 * (n + 1)) *
        ((extractParityMat ℝ k (1 - k) n).submatrix id
          (Fin.cast (by fin_cases k <;> omega)))ᵀ := by
  unfold smallChristoffelGamma01; rfl

theorem smallChristoffelGamma10_def (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (n : ℕ) (k : Fin 2) : smallChristoffelGamma10 G n k =
      (extractParityMat ℝ (1 - k) k n).submatrix id
          (Fin.cast (by fin_cases k <;> omega)) *
        bivariateRecC G k (2 * n + 1) * (extractParityMat ℝ 0 0 n)ᵀ := by
  unfold smallChristoffelGamma10; rfl

private lemma matrix_map_C_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map (C (σ := Fin 2) (R := ℝ)) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma extractParityMat_submatrix_mulVec_bigPolyVec
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (a b : Fin 2) (n : ℕ)
    (hdim : 2 * n + 2 = 2 * n + 1 + a.1 + b.1) :
    (((extractParityMat ℝ a b n).submatrix id (Fin.cast hdim)).map C) *ᵥ
        (fun r : Fin (2 * n + 2) ↦ bigPolyVec S a b n (r.cast hdim)) =
      smallPolySys S a b n := by
  rw [smallPolySys_eq_extractParityMat_mulVec]
  funext h
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
  exact Finset.sum_equiv (Fin.castOrderIso hdim).toEquiv (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma bigPolyVec_cast_eq_transpose_submatrix_mulVec
    (S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (a b : Fin 2) (n : ℕ)
    (hdim : 2 * n + 2 = 2 * n + 1 + a.1 + b.1) :
    (fun r : Fin (2 * n + 2) ↦ bigPolyVec S a b n (r.cast hdim)) =
      ((((extractParityMat ℝ a b n).submatrix id (Fin.cast hdim))ᵀ).map C) *ᵥ
        smallPolySys S a b n := by
  funext r
  have hr := congrFun (bigPolyVec_def S a b n) (r.cast hdim)
  simpa [Matrix.mulVec, dotProduct] using hr

private lemma extractParityMat_one_one_mul_bivariateShiftMat_two_mul_succ
    (k : Fin 2) (m : ℕ) :
    extractParityMat ℝ 1 1 m * bivariateShiftMat ℝ k (2 * (m + 1)) =
      bivariateShiftMat ℝ k m *
        ((extractParityMat ℝ k (1 - k) (m + 1)).submatrix id
          (Fin.cast (by fin_cases k <;> omega))) := by
  have h := extractParityMat_one_one_mul_bivariateShiftMat ℝ k m
  ext i j
  have hij := congrFun (congrFun h i) (j.cast (by omega))
  rw [Matrix.mul_apply, Matrix.mul_apply] at hij ⊢
  calc ∑ x : Fin (2 * (m + 1) + 1),
        extractParityMat ℝ 1 1 m i (x.cast (by omega)) *
          bivariateShiftMat ℝ k (2 * (m + 1)) x j
      = ∑ r : Fin (2 * m + 3),
          extractParityMat ℝ 1 1 m i r *
            bivariateShiftMat ℝ k (2 * m + 2) r (j.cast (by omega)) := by
        refine Finset.sum_equiv (Fin.castOrderIso (by omega)).toEquiv
          (fun _ ↦ by simp) (fun r _ ↦ ?_)
        fin_cases k <;> rfl
    _ = (bivariateShiftMat ℝ k m *
          (extractParityMat ℝ k (1 - k) (m + 1)).submatrix id
            (Fin.cast (by fin_cases k <;> rfl))) i (j.cast (by omega)) := hij
    _ = (bivariateShiftMat ℝ k m *
          ((extractParityMat ℝ k (1 - k) (m + 1)).submatrix id
            (Fin.cast (by fin_cases k <;> omega)))) i j := by
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        rfl

/-- Repaired Corollary (lines 934–953): linear Christoffel short relations connecting the four
small MOPS `\widehat{\mathbb{P}}_n^{(i,j)}` with explicit coefficients
`\widehat{\Gamma}_{n,k}^{(i,j)}`. -/
theorem small_christoffel_short_relations {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    smallPolySys S 0 0 0 = smallPolySys S (1 - k) k 0 ∧
    (∀ m : ℕ, smallPolySys S 0 0 (m + 1) =
      smallPolySys S (1 - k) k (m + 1) +
        ((smallChristoffelGamma00 G m k).map C) *ᵥ smallPolySys S (1 - k) k m) ∧
    (∀ m : ℕ, (fun r ↦ X k * smallPolySys S 1 1 m r) =
      ((bivariateShiftMat ℝ k m).map C) *ᵥ smallPolySys S k (1 - k) (m + 1) +
        ((smallChristoffelGamma01 G m k).map C) *ᵥ smallPolySys S k (1 - k) m) ∧
    smallPolySys S k (1 - k) 0 = smallPolySys S 1 1 0 ∧
    (∀ m : ℕ, smallPolySys S k (1 - k) (m + 1) =
      smallPolySys S 1 1 (m + 1) +
        ((smallChristoffelGamma11 G m k).map C) *ᵥ smallPolySys S 1 1 m) ∧
    (∀ n : ℕ, (fun r ↦ X k * smallPolySys S (1 - k) k n r) =
      ((bivariateShiftMat ℝ k n).map C) *ᵥ smallPolySys S 0 0 (n + 1) +
        ((smallChristoffelGamma10 G n k).map C) *ᵥ smallPolySys S 0 0 n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smallPolySys_eq_extractParityMat_mulVec S 0 0 0,
      shortRel_bigPoly_eq2_zero hS hΩ_meas hW k, ← matrix_map_C_mul_mulVec,
      extractParityMat_zero_zero_mul_bivariateShiftMat ℝ k 0,
      extractParityMat_submatrix_mulVec_bigPolyVec]
  · intro m
    have hdim1 : 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + (1 - k).1 + k.1 := by fin_cases k <;> omega
    have hdim0 : 2 * m + 2 = 2 * m + 1 + (1 - k).1 + k.1 := by fin_cases k <;> omega
    rw [smallPolySys_eq_extractParityMat_mulVec S 0 0 (m + 1),
      shortRel_bigPoly_eq2_succ hS hΩ_meas hW k m, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, extractParityMat_zero_zero_mul_bivariateShiftMat ℝ k (m + 1),
      extractParityMat_submatrix_mulVec_bigPolyVec S (1 - k) k (m + 1) hdim1,
      bigPolyVec_cast_eq_transpose_submatrix_mulVec S (1 - k) k m hdim0,
      ← matrix_map_C_mul_mulVec, ← matrix_map_C_mul_mulVec, ← smallChristoffelGamma00_def]
  · intro m
    have hdim1 : 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + k.1 + (1 - k).1 := by fin_cases k <;> omega
    have hdim0 : 2 * m + 2 = 2 * m + 1 + k.1 + (1 - k).1 := by fin_cases k <;> omega
    rw [smallPolySys_eq_extractParityMat_mulVec S 1 1 m, mul_matrix_map_C_mulVec,
      shortRel_bigPoly_eq1 hS hΩ_meas hW k m, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec,
      extractParityMat_one_one_mul_bivariateShiftMat_two_mul_succ k m,
      matrix_map_C_mul_mulVec,
      extractParityMat_submatrix_mulVec_bigPolyVec S k (1 - k) (m + 1) hdim1,
      bigPolyVec_cast_eq_transpose_submatrix_mulVec S k (1 - k) m hdim0,
      ← matrix_map_C_mul_mulVec, ← matrix_map_C_mul_mulVec, ← smallChristoffelGamma01_def]
  · rw [← extractParityMat_submatrix_mulVec_bigPolyVec S k (1 - k) 0 (by fin_cases k <;> omega),
      shortRel_bigPoly_eq4_zero hS hΩ_meas hW k, ← matrix_map_C_mul_mulVec,
      extractParityMat_self_one_sub_mul_bivariateShiftMat ℝ k 0,
      ← smallPolySys_eq_extractParityMat_mulVec]
  · intro m
    have hdim : 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + k.1 + (1 - k).1 := by fin_cases k <;> omega
    rw [← extractParityMat_submatrix_mulVec_bigPolyVec S k (1 - k) (m + 1) hdim,
      shortRel_bigPoly_eq4_succ hS hΩ_meas hW k m, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec,
      extractParityMat_self_one_sub_mul_bivariateShiftMat ℝ k (m + 1),
      ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 1 1 m, matrix_map_C_transpose]
    simp only [smallChristoffelGamma11_def, matrix_map_C_mul_mulVec, Matrix.mul_assoc]
  · intro n
    have hdim : 2 * n + 2 = 2 * n + 1 + (1 - k).1 + k.1 := by fin_cases k <;> omega
    rw [← extractParityMat_submatrix_mulVec_bigPolyVec S (1 - k) k n hdim,
      mul_matrix_map_C_mulVec, shortRel_bigPoly_eq3 hS hΩ_meas hW k n, Matrix.mulVec_add,
      ← matrix_map_C_mul_mulVec, extractParityMat_one_sub_self_mul_bivariateShiftMat ℝ k n,
      matrix_map_C_mul_mulVec, ← smallPolySys_eq_extractParityMat_mulVec,
      bigPolyVec_def S 0 0 n, matrix_map_C_transpose]
    simp only [smallChristoffelGamma10_def, matrix_map_C_mul_mulVec, Matrix.mul_assoc]

private def gradedUnitLowerMat (B : ∀ n : ℕ, Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ) :
    GradedBlockMat ℝ := fun m n ↦
  if h₁ : m = n then (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix (Fin.cast (by rw [h₁])) id
  else if h₂ : m = n + 1 then (B n).submatrix (Fin.cast (by rw [h₂])) id
  else 0

private def gradedUpperBidiagMat (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) : GradedBlockMat ℝ := fun m n ↦
  if h₁ : m = n then (D m).submatrix id (Fin.cast (by rw [h₁]))
  else if h₂ : n = m + 1 then (U m).submatrix id (Fin.cast (by rw [h₂]))
  else 0

private lemma gradedUnitLowerMat_diag (B : ∀ n : ℕ, Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ) (m : ℕ) :
    gradedUnitLowerMat B m m = 1 := by
  simp only [gradedUnitLowerMat, ↓reduceDIte]; ext i j; rfl

private lemma gradedUnitLowerMat_sub (B : ∀ n : ℕ, Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ) (n : ℕ) :
    gradedUnitLowerMat B (n + 1) n = B n := by
  have hne : n + 1 ≠ n := by omega
  simp only [gradedUnitLowerMat, hne, ↓reduceDIte]; ext i j; rfl

private lemma gradedUnitLowerMat_eq_zero_of_not_mem_Icc
    (B : ∀ n : ℕ, Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ) {m n : ℕ}
    (hn : n ∉ Finset.Icc (m - 1) m) : gradedUnitLowerMat B m n = 0 := by
  rw [Finset.mem_Icc] at hn
  have h1 : m ≠ n := by omega
  have h2 : m ≠ n + 1 := by omega
  simp only [gradedUnitLowerMat, h1, h2, ↓reduceDIte]

private lemma gradedUpperBidiagMat_diag (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) (m : ℕ) :
    gradedUpperBidiagMat D U m m = D m := by
  simp only [gradedUpperBidiagMat, ↓reduceDIte]; ext i j; rfl

private lemma gradedUpperBidiagMat_super (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) (m : ℕ) :
    gradedUpperBidiagMat D U m (m + 1) = U m := by
  have hne : m ≠ m + 1 := by omega
  simp only [gradedUpperBidiagMat, hne, ↓reduceDIte]; ext i j; rfl

private lemma gradedUpperBidiagMat_eq_zero_of_not_mem_Icc
    (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) {m n : ℕ}
    (hn : n ∉ Finset.Icc m (m + 1)) : gradedUpperBidiagMat D U m n = 0 := by
  rw [Finset.mem_Icc] at hn
  have h1 : m ≠ n := by omega
  have h2 : n ≠ m + 1 := by omega
  simp only [gradedUpperBidiagMat, h1, h2, ↓reduceDIte]

/-- Lower-bidiagonal graded block matrix `\mathsf{L}_k^0` with identity diagonal blocks and
subdiagonal blocks `\widehat{\Gamma}_{n+1, k}^{(0,0)}`. -/
def blockLowerL0 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) : GradedBlockMat ℝ :=
  gradedUnitLowerMat fun n ↦ smallChristoffelGamma00 G n k

/-- Lower-bidiagonal graded block matrix `\mathsf{L}_k^1` with identity diagonal blocks and
subdiagonal blocks `\widehat{\Gamma}_{n+1, k}^{(1,1)}`. -/
def blockLowerL1 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) : GradedBlockMat ℝ :=
  gradedUnitLowerMat fun n ↦ smallChristoffelGamma11 G n k

/-- Upper-bidiagonal graded block matrix `\mathsf{U}_k^0` with diagonal blocks
`\widehat{\Gamma}_{m+1, k}^{(0,1)}` and superdiagonal blocks `L_{m,k}`. -/
def blockUpperU0 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) : GradedBlockMat ℝ :=
  gradedUpperBidiagMat (fun m ↦ smallChristoffelGamma01 G m k) (fun m ↦ bivariateShiftMat ℝ k m)

/-- Upper-bidiagonal graded block matrix `\mathsf{U}_k^1` with diagonal blocks
`\widehat{\Gamma}_{m, k}^{(1,0)}` and superdiagonal blocks `L_{m,k}`. -/
def blockUpperU1 (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) : GradedBlockMat ℝ :=
  gradedUpperBidiagMat (fun m ↦ smallChristoffelGamma10 G m k) (fun m ↦ bivariateShiftMat ℝ k m)

/-- Diagonal `(m, m)` block of `blockUpperU1 G k`. -/
theorem blockUpperU1_diag (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin 2) (m : ℕ) :
    blockUpperU1 G k m m = smallChristoffelGamma10 G m k := by
  unfold blockUpperU1
  exact gradedUpperBidiagMat_diag _ _ m

private lemma bandedBlockMulVec_gradedUnitLowerMat_eq
    (B : ∀ n : ℕ, Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ)
    (v w : GradedBlockVec (MvPolynomial (Fin 2) ℝ))
    (h0 : w 0 = v 0)
    (hsucc : ∀ s : ℕ, w (s + 1) = v (s + 1) + ((B s).map C) *ᵥ v s) :
    bandedBlockMulVec (gradedUnitLowerMat B) (fun m ↦ m - 1) (fun m ↦ m) v = w := by
  funext m
  cases m with
  | zero =>
    simp only [bandedBlockMulVec_apply, Nat.zero_sub, Finset.Icc_self, Finset.sum_singleton,
      gradedUnitLowerMat_diag, matrix_map_C_one, Matrix.one_mulVec, h0]
  | succ s =>
    simp only [bandedBlockMulVec_apply, Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    simp only [gradedUnitLowerMat_sub, gradedUnitLowerMat_diag, matrix_map_C_one, Matrix.one_mulVec]
    exact (add_comm _ _).trans (hsucc s).symm

private lemma bandedBlockMulVec_gradedUpperBidiagMat_eq
    (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
    (v w : GradedBlockVec (MvPolynomial (Fin 2) ℝ))
    (hm : ∀ m : ℕ, w m = ((U m).map C) *ᵥ v (m + 1) + ((D m).map C) *ᵥ v m) :
    bandedBlockMulVec (gradedUpperBidiagMat D U) (fun m ↦ m) (fun m ↦ m + 1) v = w := by
  funext m
  simp only [bandedBlockMulVec_apply]
  rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  simp only [gradedUpperBidiagMat_diag, gradedUpperBidiagMat_super]
  exact (add_comm _ _).trans (hm m).symm

/-- Graded block LU/UL factorizations on the four small polynomial vectors (lines 993–1000):
for every `k : Fin 2`, `(L_k^0 * U_k^1) *ᵥ P^{(0,0)} = X k * P^{(0,0)}`,
`(U_k^0 * L_k^1) *ᵥ P^{(1,1)} = X k * P^{(1,1)}`,
`(U_k^1 * L_k^0) *ᵥ P^{(1-k, k)} = X k * P^{(1-k, k)}`, and
`(L_k^1 * U_k^0) *ᵥ P^{(k, 1-k)} = X k * P^{(k, 1-k)}`. -/
theorem block_lu_ul_factorizations_vec {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W) (k : Fin 2) :
    bandedBlockMulVec
        (bandedBlockMul (blockLowerL0 G k) (blockUpperU1 G k) (fun m ↦ m - 1) (fun m ↦ m))
        (fun m ↦ m - 1) (fun m ↦ m + 1) (smallPolySys S 0 0) =
      (fun m r ↦ X k * smallPolySys S 0 0 m r) ∧
    bandedBlockMulVec
        (bandedBlockMul (blockUpperU0 G k) (blockLowerL1 G k) (fun m ↦ m) (fun m ↦ m + 1))
        (fun m ↦ m - 1) (fun m ↦ m + 1) (smallPolySys S 1 1) =
      (fun m r ↦ X k * smallPolySys S 1 1 m r) ∧
    bandedBlockMulVec
        (bandedBlockMul (blockUpperU1 G k) (blockLowerL0 G k) (fun m ↦ m) (fun m ↦ m + 1))
        (fun m ↦ m - 1) (fun m ↦ m + 1) (smallPolySys S (1 - k) k) =
      (fun m r ↦ X k * smallPolySys S (1 - k) k m r) ∧
    bandedBlockMulVec
        (bandedBlockMul (blockLowerL1 G k) (blockUpperU0 G k) (fun m ↦ m - 1) (fun m ↦ m))
        (fun m ↦ m - 1) (fun m ↦ m + 1) (smallPolySys S k (1 - k)) =
      (fun m r ↦ X k * smallPolySys S k (1 - k) m r) := by
  have hrel := small_christoffel_short_relations hS hΩ_meas hW k
  have hL0 := bandedBlockMulVec_gradedUnitLowerMat_eq _ _ _ hrel.1 hrel.2.1
  have hL1 := bandedBlockMulVec_gradedUnitLowerMat_eq _ _ _ hrel.2.2.2.1 hrel.2.2.2.2.1
  have hU0 := bandedBlockMulVec_gradedUpperBidiagMat_eq _ _ _ _ hrel.2.2.1
  have hU1 := bandedBlockMulVec_gradedUpperBidiagMat_eq _ _ _ _ hrel.2.2.2.2.2
  unfold blockLowerL0 blockLowerL1 blockUpperU0 blockUpperU1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bandedBlockMul_mulVec_of_subset _ _ (fun m ↦ m - 1) (fun m ↦ m)
        (fun m ↦ m) (fun m ↦ m + 1) (fun m ↦ m - 1) (fun m ↦ m + 1)
        (fun _ _ hn ↦ gradedUpperBidiagMat_eq_zero_of_not_mem_Icc _ _ hn)
        (fun m r hr ↦ by rw [Finset.mem_Icc] at hr; intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega),
      hU1]
    funext m; rw [bandedBlockMulVec_mul_left, congrFun hL0 m]
  · rw [bandedBlockMul_mulVec_of_subset _ _ (fun m ↦ m) (fun m ↦ m + 1)
        (fun m ↦ m - 1) (fun m ↦ m) (fun m ↦ m - 1) (fun m ↦ m + 1)
        (fun _ _ hn ↦ gradedUnitLowerMat_eq_zero_of_not_mem_Icc _ hn)
        (fun m r hr ↦ by rw [Finset.mem_Icc] at hr; intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega),
      hL1, hU0]
  · rw [bandedBlockMul_mulVec_of_subset _ _ (fun m ↦ m) (fun m ↦ m + 1)
        (fun m ↦ m - 1) (fun m ↦ m) (fun m ↦ m - 1) (fun m ↦ m + 1)
        (fun _ _ hn ↦ gradedUnitLowerMat_eq_zero_of_not_mem_Icc _ hn)
        (fun m r hr ↦ by rw [Finset.mem_Icc] at hr; intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega),
      hL0, hU1]
  · rw [bandedBlockMul_mulVec_of_subset _ _ (fun m ↦ m - 1) (fun m ↦ m)
        (fun m ↦ m) (fun m ↦ m + 1) (fun m ↦ m - 1) (fun m ↦ m + 1)
        (fun _ _ hn ↦ gradedUpperBidiagMat_eq_zero_of_not_mem_Icc _ _ hn)
        (fun m r hr ↦ by rw [Finset.mem_Icc] at hr; intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega),
      hU0]
    funext m; rw [bandedBlockMulVec_mul_left, congrFun hL1 m]

private lemma bandedBlockMul_eq_zero_of_right_band (A B : GradedBlockMat ℝ)
    (loA hiA loB hiB : ℕ → ℕ)
    (hB : ∀ r n : ℕ, n ∉ Finset.Icc (loB r) (hiB r) → B r n = 0)
    {m n : ℕ} (h : ∀ r ∈ Finset.Icc (loA m) (hiA m), n ∉ Finset.Icc (loB r) (hiB r)) :
    bandedBlockMul A B loA hiA m n = 0 := by
  rw [bandedBlockMul_apply]
  exact Finset.sum_eq_zero fun r hr ↦ by rw [hB r n (h r hr), Matrix.mul_zero]

private lemma tridiagonal_blockMat_eq_blockJacobiMat
    {Ωstar : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : IsBivariateMonicOPS Ωstar W P G)
    (D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C' : ∀ n : ℕ, Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ)
    (k : Fin 2)
    (hD : ∀ n : ℕ, bivariateRecD Ωstar W P G k n = D n)
    (hC : ∀ n : ℕ, bivariateRecC G k (n + 1) = C' n)
    (A : GradedBlockMat ℝ)
    (hA_band : ∀ m n : ℕ, n ∉ Finset.Icc (m - 1) (m + 1) → A m n = 0)
    (hA_vec : bandedBlockMulVec A (fun m ↦ m - 1) (fun m ↦ m + 1) P =
      fun m r ↦ X k * P m r) :
    A = blockJacobiMat D (fun m ↦ match m with | 0 => 0 | n + 1 => C' n) k := by
  funext m n
  by_cases hn : n ∈ Finset.Icc (m - 1) (m + 1)
  · rw [Finset.mem_Icc] at hn
    cases m with
    | zero =>
      have h0 : bandedBlockMulVec A (fun m ↦ m - 1) (fun m ↦ m + 1) P 0 =
          fun r ↦ X k * P 0 r := congrFun hA_vec 0
      simp only [bandedBlockMulVec_apply, Nat.zero_sub, zero_add] at h0
      rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton] at h0
      have h0' : ((A 0 1).map C) *ᵥ P 1 + ((A 0 0).map C) *ᵥ P 0 = fun r ↦ X k * P 0 r :=
        (add_comm _ _).trans h0
      have huniq := hP.three_term_recurrence_unique_full_zero k h0'.symm
      have hn01 : n = 0 ∨ n = 1 := by omega
      rcases hn01 with rfl | rfl
      · simp only [blockJacobiMat_diag, huniq.2, hD 0]
      · simp only [blockJacobiMat_super, huniq.1]
    | succ s =>
      have hs : bandedBlockMulVec A (fun m ↦ m - 1) (fun m ↦ m + 1) P (s + 1) =
          fun r ↦ X k * P (s + 1) r := congrFun hA_vec (s + 1)
      simp only [bandedBlockMulVec_apply, Nat.add_sub_cancel] at hs
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.Icc_self, Finset.sum_singleton] at hs
      have hreord : ((A (s + 1) (s + 2)).map C) *ᵥ P (s + 2) +
          ((A (s + 1) (s + 1)).map C) *ᵥ P (s + 1) +
          ((A (s + 1) s).map C) *ᵥ P s = fun r ↦ X k * P (s + 1) r := by
        calc _ = (((A (s + 1) s).map C) *ᵥ P s + ((A (s + 1) (s + 1)).map C) *ᵥ P (s + 1)) +
              ((A (s + 1) (s + 2)).map C) *ᵥ P (s + 2) := by abel
          _ = _ := hs
      have huniq := hP.three_term_recurrence_unique_full_succ k s hreord.symm
      have hns : n = s ∨ n = s + 1 ∨ n = s + 2 := by omega
      rcases hns with rfl | rfl | rfl
      · simp only [blockJacobiMat_sub, huniq.2.2, hC n]
      · simp only [blockJacobiMat_diag, huniq.2.1, hD (s + 1)]
      · simp only [blockJacobiMat_super, huniq.1]
  · rw [hA_band m n hn, blockJacobiMat_eq_zero_of_not_mem_Icc _ _ k hn]

/-- Graded block-matrix LU/UL factorizations (lines 955–1000): the four bidiagonal products
`\mathsf{L}_k^0 \mathsf{U}_k^1`, `\mathsf{U}_k^0 \mathsf{L}_k^1`,
`\mathsf{U}_k^1 \mathsf{L}_k^0`, and `\mathsf{L}_k^1 \mathsf{U}_k^0` equal the four small
block Jacobi matrices `blockJacobiMat` with Bäcklund coefficients `backlundD` and `backlundC`. -/
theorem block_lu_ul_factorizations_mat {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS Ω W S G) (hΩ_meas : MeasurableSet Ω)
    (hW : IsXYSymmetricWeight Ω W)
    {Ωstar : Set (ℝ × ℝ)} {Wquad : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    {Ghat : Fin 2 → Fin 2 → ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hPhat : ∀ i j : Fin 2,
      IsBivariateMonicOPS Ωstar (Wquad i j) (smallPolySys S i j) (Ghat i j))
    (k : Fin 2) :
    bandedBlockMul (blockLowerL0 G k) (blockUpperU1 G k) (fun m ↦ m - 1) (fun m ↦ m) =
      blockJacobiMat (fun n ↦ backlundD G 0 0 n k)
        (fun m ↦ match m with | 0 => 0 | n + 1 => backlundC G 0 0 n k) k ∧
    bandedBlockMul (blockUpperU0 G k) (blockLowerL1 G k) (fun m ↦ m) (fun m ↦ m + 1) =
      blockJacobiMat (fun n ↦ backlundD G 1 1 n k)
        (fun m ↦ match m with | 0 => 0 | n + 1 => backlundC G 1 1 n k) k ∧
    bandedBlockMul (blockUpperU1 G k) (blockLowerL0 G k) (fun m ↦ m) (fun m ↦ m + 1) =
      blockJacobiMat (fun n ↦ backlundD G (1 - k) k n k)
        (fun m ↦ match m with | 0 => 0 | n + 1 => backlundC G (1 - k) k n k) k ∧
    bandedBlockMul (blockLowerL1 G k) (blockUpperU0 G k) (fun m ↦ m - 1) (fun m ↦ m) =
      blockJacobiMat (fun n ↦ backlundD G k (1 - k) n k)
        (fun m ↦ match m with | 0 => 0 | n + 1 => backlundC G k (1 - k) n k) k := by
  have hvec := block_lu_ul_factorizations_vec hS hΩ_meas hW k
  have hback := backlund_relations hS hΩ_meas hW hPhat
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tridiagonal_blockMat_eq_blockJacobiMat (hPhat 0 0) _ _ k
      (fun n ↦ (hback 0 0 n k).1) (fun n ↦ (hback 0 0 n k).2) _
      (fun m n hn ↦ bandedBlockMul_eq_zero_of_right_band _ _ _ _ (fun r ↦ r) (fun r ↦ r + 1)
        (fun _ _ hr ↦ gradedUpperBidiagMat_eq_zero_of_not_mem_Icc _ _ hr)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hn hr ⊢; omega)) hvec.1
  · exact tridiagonal_blockMat_eq_blockJacobiMat (hPhat 1 1) _ _ k
      (fun n ↦ (hback 1 1 n k).1) (fun n ↦ (hback 1 1 n k).2) _
      (fun m n hn ↦ bandedBlockMul_eq_zero_of_right_band _ _ _ _ (fun r ↦ r - 1) (fun r ↦ r)
        (fun _ _ hr ↦ gradedUnitLowerMat_eq_zero_of_not_mem_Icc _ hr)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hn hr ⊢; omega)) hvec.2.1
  · exact tridiagonal_blockMat_eq_blockJacobiMat (hPhat (1 - k) k) _ _ k
      (fun n ↦ (hback (1 - k) k n k).1) (fun n ↦ (hback (1 - k) k n k).2) _
      (fun m n hn ↦ bandedBlockMul_eq_zero_of_right_band _ _ _ _ (fun r ↦ r - 1) (fun r ↦ r)
        (fun _ _ hr ↦ gradedUnitLowerMat_eq_zero_of_not_mem_Icc _ hr)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hn hr ⊢; omega)) hvec.2.2.1
  · exact tridiagonal_blockMat_eq_blockJacobiMat (hPhat k (1 - k)) _ _ k
      (fun n ↦ (hback k (1 - k) n k).1) (fun n ↦ (hback k (1 - k) n k).2) _
      (fun m n hn ↦ bandedBlockMul_eq_zero_of_right_band _ _ _ _ (fun r ↦ r) (fun r ↦ r + 1)
        (fun _ _ hr ↦ gradedUpperBidiagMat_eq_zero_of_not_mem_Icc _ _ hr)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hn hr ⊢; omega)) hvec.2.2.2

end SmallShortRelAndBlockLU

end Papers.arxiv_2202_09575
