module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Koval, Patryk Pagacz, "Matrix pencils
   with the numerical range equal to the whole complex plane", arXiv:2205.05051 (v3),
   https://arxiv.org/abs/2205.05051, DOI: https://doi.org/10.1016/j.laa.2022.10.021. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05051.Defs

/-!
# Quadratic Matrix Polynomials with Hermitian and Semidefinite Coefficients

This module formalizes Section 4 of Koval and Pagacz, *Matrix pencils with the numerical range
equal to the whole complex plane* (arXiv:2205.05051v3):

1. **Three $3 \times 3$ diagonal Hermitian matrices without a common isotropic vector whose
   quadratic polynomial has numerical range $\mathbb{C}$**:
   `vadymMatrixA = diag(1, -1, 0)`, `vadymMatrixB = diag(4, -3, -4)`, and
   `vadymMatrixC = diag(-1, 2, -9)` satisfy `W(A \lambda^2 + B \lambda + C) = \mathbb{C}` while
   admitting no common isotropic vector.
2. **Semidefinite quadratic rigidity**: if `A`, `B`, `C` are semidefinite $n \times n$ complex
   matrices, then `W(A \lambda^2 + B \lambda + C) = \mathbb{C}` if and only if `A`, `B`, `C` admit
   a common isotropic vector, together with a non-degenerate `Fin 3` witness of mixed signs.

## Main declarations

- `Papers.arxiv_2205_05051.vadymMatrixA`, `Papers.arxiv_2205_05051.vadymMatrixB`,
  `Papers.arxiv_2205_05051.vadymMatrixC`, `Papers.arxiv_2205_05051.vadymPoly`:
  concrete $3 \times 3$ diagonal Hermitian matrices and quadratic matrix polynomial.
- `Papers.arxiv_2205_05051.isHermitian_vadymMatrixA`,
  `Papers.arxiv_2205_05051.isHermitian_vadymMatrixB`,
  `Papers.arxiv_2205_05051.isHermitian_vadymMatrixC`,
  `Papers.arxiv_2205_05051.not_hasCommonIsotropicVec_vadym`,
  `Papers.arxiv_2205_05051.matrixPolyNumericalRange_vadymPoly_eq_univ`,
  `Papers.arxiv_2205_05051.exists_hermitian_quadratic_numericalRange_eq_univ_without_isotropic`:
  Hermitian quadratic counterexample to existence of a common isotropic vector when
  $W(P) = \mathbb{C}$.
- `Papers.arxiv_2205_05051.hasCommonIsotropicVec_of_quadratic_isSemidefinite`,
  `quadratic_numericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isSemidefinite`,
  `Papers.arxiv_2205_05051.quadratic_semidefinite_nonvacuity_fin_three`: equivalence between
  $W(A \lambda^2 + B \lambda + C) = \mathbb{C}$ and existence of a common isotropic vector for
  semidefinite coefficients, plus intended-domain non-vacuity witness on `Fin 3`.

## Source correspondence

- `numericalRange.tex` (`arXiv:2205.05051v3`):
  - `\label{VadymEx}` (Section 4, lines 353--382 & Section 1, lines 94, 113):
    `Papers.arxiv_2205_05051.vadymMatrixA`, `Papers.arxiv_2205_05051.vadymMatrixB`,
    `Papers.arxiv_2205_05051.vadymMatrixC`, `Papers.arxiv_2205_05051.vadymPoly`,
    `Papers.arxiv_2205_05051.isHermitian_vadymMatrixA`,
    `Papers.arxiv_2205_05051.isHermitian_vadymMatrixB`,
    `Papers.arxiv_2205_05051.isHermitian_vadymMatrixC`,
    `Papers.arxiv_2205_05051.not_hasCommonIsotropicVec_vadym`,
    `Papers.arxiv_2205_05051.matrixPolyNumericalRange_vadymPoly_eq_univ`,
    `Papers.arxiv_2205_05051.exists_hermitian_quadratic_numericalRange_eq_univ_without_isotropic`.
  - Unlabelled semidefinite quadratic proposition (Section 4, lines 386--404 & Section 1, line 112):
    `hasCommonIsotropicVec_of_quadratic_isSemidefinite`,
    `quadratic_numericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isSemidefinite`,
    `quadratic_semidefinite_nonvacuity_fin_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_05051

open scoped InnerProductSpace Polynomial Matrix ComplexOrder

/-! ### Diagonal Quadratic-Form Helpers on `Fin 3` -/

private lemma inner_diagonal_fin_three (d : Fin 3 → ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    ⟪v, (Matrix.diagonal d).toEuclideanLin v⟫_ℂ =
      d 0 * ((‖v 0‖ ^ 2 : ℝ) : ℂ) + d 1 * ((‖v 1‖ ^ 2 : ℝ) : ℂ) +
        d 2 * ((‖v 2‖ ^ 2 : ℝ) : ℂ) := by
  have hterm (c z : ℂ) : (c * z) * (starRingEnd ℂ) z = c * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    RCLike.inner_apply, Fin.sum_univ_three, hterm]

private lemma inner_diagonal_vec3 (c₀ c₁ c₂ : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    ⟪v, (Matrix.diagonal ![c₀, c₁, c₂]).toEuclideanLin v⟫_ℂ =
      c₀ * ((‖v 0‖ ^ 2 : ℝ) : ℂ) + c₁ * ((‖v 1‖ ^ 2 : ℝ) : ℂ) +
        c₂ * ((‖v 2‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_diagonal_fin_three]
  rfl

private lemma isHermitian_diagonal_of_im_eq_zero {n : Type*} [DecidableEq n] {d : n → ℂ}
    (hd : ∀ i, (d i).im = 0) : (Matrix.diagonal d).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.conj_eq_iff_im.mpr (hd i)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma norm_sq_complex_sqrt {r : ℝ} (hr : 0 ≤ r) :
    ‖(Real.sqrt r : ℂ)‖ ^ 2 = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr]

/-! ### Quadratic Hermitian Counterexample Without Common Isotropic Vector -/

/-- Leading $3 \times 3$ diagonal Hermitian coefficient `diag(1, -1, 0)`. -/
def vadymMatrixA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, -1, 0]

/-- Definitional expansion of `Papers.arxiv_2205_05051.vadymMatrixA`. -/
theorem vadymMatrixA_def : vadymMatrixA = Matrix.diagonal ![1, -1, 0] := by rfl

/-- Linear $3 \times 3$ diagonal Hermitian coefficient `diag(4, -3, -4)`. -/
def vadymMatrixB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![4, -3, -4]

/-- Definitional expansion of `Papers.arxiv_2205_05051.vadymMatrixB`. -/
theorem vadymMatrixB_def : vadymMatrixB = Matrix.diagonal ![4, -3, -4] := by rfl

/-- Constant $3 \times 3$ diagonal Hermitian coefficient `diag(-1, 2, -9)`. -/
def vadymMatrixC : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![-1, 2, -9]

/-- Definitional expansion of `Papers.arxiv_2205_05051.vadymMatrixC`. -/
theorem vadymMatrixC_def : vadymMatrixC = Matrix.diagonal ![-1, 2, -9] := by rfl

/-- The $3 \times 3$ quadratic matrix polynomial
`C vadymMatrixA * X ^ 2 + C vadymMatrixB * X + C vadymMatrixC`. -/
def vadymPoly : (Matrix (Fin 3) (Fin 3) ℂ)[X] :=
  Polynomial.C vadymMatrixA * Polynomial.X ^ 2 +
    Polynomial.C vadymMatrixB * Polynomial.X + Polynomial.C vadymMatrixC

/-- Definitional expansion of `Papers.arxiv_2205_05051.vadymPoly`. -/
theorem vadymPoly_def :
    vadymPoly =
      Polynomial.C vadymMatrixA * Polynomial.X ^ 2 +
        Polynomial.C vadymMatrixB * Polynomial.X + Polynomial.C vadymMatrixC := by rfl

/-- `vadymMatrixA` is Hermitian. -/
theorem isHermitian_vadymMatrixA : vadymMatrixA.IsHermitian :=
  isHermitian_diagonal_of_im_eq_zero fun i ↦ by fin_cases i <;> simp

/-- `vadymMatrixB` is Hermitian. -/
theorem isHermitian_vadymMatrixB : vadymMatrixB.IsHermitian :=
  isHermitian_diagonal_of_im_eq_zero fun i ↦ by fin_cases i <;> simp

/-- `vadymMatrixC` is Hermitian. -/
theorem isHermitian_vadymMatrixC : vadymMatrixC.IsHermitian :=
  isHermitian_diagonal_of_im_eq_zero fun i ↦ by fin_cases i <;> simp

/-- The diagonal Hermitian matrices `vadymMatrixA`, `vadymMatrixB`, and `vadymMatrixC` have no
common isotropic vector. -/
theorem not_hasCommonIsotropicVec_vadym :
    ¬ HasCommonIsotropicVec ![vadymMatrixA, vadymMatrixB, vadymMatrixC] := by
  rw [hasCommonIsotropicVec_triple_iff]
  rintro ⟨v, hv_ne, hA, hB, hC⟩
  rw [vadymMatrixA_def, inner_diagonal_vec3] at hA
  rw [vadymMatrixB_def, inner_diagonal_vec3] at hB
  rw [vadymMatrixC_def, inner_diagonal_vec3] at hC
  have hA_re : ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 = 0 := by
    simpa [← Complex.ofReal_pow, sub_eq_add_neg] using congrArg Complex.re hA
  have hB_re : 4 * ‖v 0‖ ^ 2 - 3 * ‖v 1‖ ^ 2 - 4 * ‖v 2‖ ^ 2 = 0 := by
    simpa [← Complex.ofReal_pow, sub_eq_add_neg, add_assoc] using congrArg Complex.re hB
  have hC_re : -(‖v 0‖ ^ 2) + 2 * ‖v 1‖ ^ 2 - 9 * ‖v 2‖ ^ 2 = 0 := by
    simpa [← Complex.ofReal_pow, sub_eq_add_neg, add_assoc] using congrArg Complex.re hC
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm_pos
  linarith

/-- The quadratic matrix polynomial `vadymPoly` has numerical range equal to the entire complex
plane `Set.univ`. -/
theorem matrixPolyNumericalRange_vadymPoly_eq_univ :
    matrixPolyNumericalRange vadymPoly = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun w ↦ mem_matrixPolyNumericalRange_iff.mpr ?_
  let a : ℝ := w.re
  let b : ℝ := w.im
  -- Note: lines 375--376 of the informal proof drop a factor of `2` when rearranging line 374;
  -- solving the exact system `(4x - 3y - 4z)/(x - y) = -2a`, `(-x + 2y - 9z)/(x - y) = a^2 + b^2`
  -- yields denominator `5` with `s < -1` and `t < 0` for all `a, b : ℝ`.
  let s : ℝ := (-4 * b ^ 2 - 4 * a ^ 2 - 18 * a - 40) / 5
  let t : ℝ := (-b ^ 2 - a ^ 2 - 2 * a - 5) / 5
  have hs_lt : s < -1 := by
    dsimp only [s]; nlinarith [sq_nonneg b, sq_nonneg (2 * a + 9 / 2)]
  have hs_neg : s < 0 := by linarith
  have ht_neg : t < 0 := by
    dsimp only [t]; nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  let d : ℝ := 1 / s
  have hsd : s * d = 1 := mul_one_div_cancel hs_neg.ne
  have hd_neg : d < 0 := one_div_neg.mpr hs_neg
  have hd_gt : -1 < d := by nlinarith [hs_lt, hsd, hd_neg]
  let y : ℝ := 1
  let x : ℝ := 1 + d
  let z : ℝ := t * d
  have hx_nonneg : 0 ≤ x := by dsimp only [x]; linarith
  have hy_nonneg : 0 ≤ y := zero_le_one
  have hz_nonneg : 0 ≤ z := (mul_pos_of_neg_of_neg ht_neg hd_neg).le
  let v : EuclideanSpace ℂ (Fin 3) :=
    !₂[(Real.sqrt x : ℂ), (Real.sqrt y : ℂ), (Real.sqrt z : ℂ)]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u 1) hv0
    simp [v, y] at h1
  refine ⟨v, hv_ne, ?_⟩
  have hv0 : ‖v 0‖ ^ 2 = x := norm_sq_complex_sqrt hx_nonneg
  have hv1 : ‖v 1‖ ^ 2 = y := norm_sq_complex_sqrt hy_nonneg
  have hv2 : ‖v 2‖ ^ 2 = z := norm_sq_complex_sqrt hz_nonneg
  have hqA : ⟪v, vadymMatrixA.toEuclideanLin v⟫_ℂ = ((x - y : ℝ) : ℂ) := by
    rw [vadymMatrixA_def, inner_diagonal_vec3, hv0, hv1, hv2]
    push_cast; ring
  have hqB : ⟪v, vadymMatrixB.toEuclideanLin v⟫_ℂ = ((4 * x - 3 * y - 4 * z : ℝ) : ℂ) := by
    rw [vadymMatrixB_def, inner_diagonal_vec3, hv0, hv1, hv2]
    push_cast; ring
  have hqC : ⟪v, vadymMatrixC.toEuclideanLin v⟫_ℂ = ((-x + 2 * y - 9 * z : ℝ) : ℂ) := by
    rw [vadymMatrixC_def, inner_diagonal_vec3, hv0, hv1, hv2]
    push_cast; ring
  have hc2 : x - y = d := by dsimp only [x, y]; ring
  have hc1 : 4 * x - 3 * y - 4 * z = -2 * a * d := by
    dsimp only [x, y, z, s, t]; linear_combination -hsd
  have hc0 : -x + 2 * y - 9 * z = (a ^ 2 + b ^ 2) * d := by
    dsimp only [x, y, z, s, t]; linear_combination -hsd
  have heval : evalMatrixPoly vadymPoly w =
      w ^ 2 • vadymMatrixA + w • vadymMatrixB + vadymMatrixC := by
    rw [vadymPoly_def, evalMatrixPoly_add, evalMatrixPoly_add, evalMatrixPoly_C_mul_X_pow,
      evalMatrixPoly_C_mul_X, evalMatrixPoly_C]
  have hw : w = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im w).symm
  rw [heval, map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, hqA, hqB, hqC, hc2, hc1, hc0, hw]
  push_cast
  apply Complex.ext <;> simp [sq] <;> ring

/-- There exist three $3 \times 3$ Hermitian matrices `A`, `B`, `C` without a common isotropic
vector whose quadratic matrix polynomial `C A * X ^ 2 + C B * X + C C` has numerical range
`Set.univ`. -/
theorem exists_hermitian_quadratic_numericalRange_eq_univ_without_isotropic :
    ∃ A B C : Matrix (Fin 3) (Fin 3) ℂ,
      A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧
        matrixPolyNumericalRange
          (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C) =
          Set.univ ∧
        ¬ HasCommonIsotropicVec ![A, B, C] :=
  ⟨vadymMatrixA, vadymMatrixB, vadymMatrixC, isHermitian_vadymMatrixA, isHermitian_vadymMatrixB,
    isHermitian_vadymMatrixC,
    vadymPoly_def ▸ matrixPolyNumericalRange_vadymPoly_eq_univ,
    not_hasCommonIsotropicVec_vadym⟩

/-! ### Semidefinite Quadratic Polynomials -/

section SemidefiniteQuadratic

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma re_inner_nonneg_of_posSemidef {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℂ n) : 0 ≤ (⟪x, M.toEuclideanLin x⟫_ℂ).re :=
  (posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mp hM).2 x

private lemma re_inner_nonpos_of_neg_posSemidef {M : Matrix n n ℂ} (hM : (-M).PosSemidef)
    (x : EuclideanSpace ℂ n) : (⟪x, M.toEuclideanLin x⟫_ℂ).re ≤ 0 := by
  have h := re_inner_nonneg_of_posSemidef hM x
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re] at h
  linarith

private lemma inner_eq_zero_of_isHermitian_re_eq_zero {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {x : EuclideanSpace ℂ n} (hre : (⟪x, M.toEuclideanLin x⟫_ℂ).re = 0) :
    ⟪x, M.toEuclideanLin x⟫_ℂ = 0 := by
  rw [← coe_re_inner_toEuclideanLin_of_isHermitian hM x, hre, Complex.ofReal_zero]

private lemma inner_eval_quadratic_of_isHermitian {A B C : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (z : ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, (evalMatrixPoly
        (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C)
        z).toEuclideanLin x⟫_ℂ =
      z ^ 2 * ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) +
        z * ((⟪x, B.toEuclideanLin x⟫_ℂ).re : ℂ) +
        ((⟪x, C.toEuclideanLin x⟫_ℂ).re : ℂ) := by
  rw [evalMatrixPoly_add, evalMatrixPoly_add, evalMatrixPoly_C_mul_X_pow, evalMatrixPoly_C_mul_X,
    evalMatrixPoly_C, map_add, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right,
    inner_add_right, inner_smul_right, inner_smul_right,
    coe_re_inner_toEuclideanLin_of_isHermitian hA x,
    coe_re_inner_toEuclideanLin_of_isHermitian hB x,
    coe_re_inner_toEuclideanLin_of_isHermitian hC x]

private lemma hasCommonIsotropicVec_of_posSemidef_left {A B C : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : IsSemidefinite B) (hC : IsSemidefinite C)
    (hW : matrixPolyNumericalRange
      (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C) =
      Set.univ) :
    HasCommonIsotropicVec ![A, B, C] := by
  have hmem (z : ℂ) :
      ∃ x : EuclideanSpace ℂ n, x ≠ 0 ∧
        z ^ 2 * ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) +
          z * ((⟪x, B.toEuclideanLin x⟫_ℂ).re : ℂ) +
          ((⟪x, C.toEuclideanLin x⟫_ℂ).re : ℂ) = 0 := by
    obtain ⟨x, hx, h0⟩ := mem_matrixPolyNumericalRange_iff.mp (hW ▸ Set.mem_univ z)
    rw [inner_eval_quadratic_of_isHermitian hA.isHermitian hB.isHermitian hC.isHermitian] at h0
    exact ⟨x, hx, h0⟩
  rcases isSemidefinite_iff.mp hC with hCp | hCn
  · rcases isSemidefinite_iff.mp hB with hBp | hBn
    · obtain ⟨x, hx, h0⟩ := hmem 1
      have hre := congrArg Complex.re h0
      simp only [one_pow, one_mul, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      have ha := re_inner_nonneg_of_posSemidef hA x
      have hb := re_inner_nonneg_of_posSemidef hBp x
      have hc := re_inner_nonneg_of_posSemidef hCp x
      exact hasCommonIsotropicVec_triple_iff.mpr ⟨x, hx,
        inner_eq_zero_of_isHermitian_re_eq_zero hA.isHermitian (by linarith),
        inner_eq_zero_of_isHermitian_re_eq_zero hB.isHermitian (by linarith),
        inner_eq_zero_of_isHermitian_re_eq_zero hC.isHermitian (by linarith)⟩
    · obtain ⟨x, hx, h0⟩ := hmem (-1)
      have hre := congrArg Complex.re h0
      simp only [even_two.neg_pow, one_pow, one_mul, neg_mul, Complex.add_re, Complex.neg_re,
        Complex.ofReal_re, Complex.zero_re] at hre
      have ha := re_inner_nonneg_of_posSemidef hA x
      have hb := re_inner_nonpos_of_neg_posSemidef hBn x
      have hc := re_inner_nonneg_of_posSemidef hCp x
      exact hasCommonIsotropicVec_triple_iff.mpr ⟨x, hx,
        inner_eq_zero_of_isHermitian_re_eq_zero hA.isHermitian (by linarith),
        inner_eq_zero_of_isHermitian_re_eq_zero hB.isHermitian (by linarith),
        inner_eq_zero_of_isHermitian_re_eq_zero hC.isHermitian (by linarith)⟩
  · obtain ⟨x, hx, h0⟩ := hmem Complex.I
    rw [Complex.I_sq] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [neg_one_mul, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      Complex.zero_re] at hre
    simp only [neg_one_mul, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, neg_zero,
      Complex.zero_im] at him
    have ha := re_inner_nonneg_of_posSemidef hA x
    have hc := re_inner_nonpos_of_neg_posSemidef hCn x
    exact hasCommonIsotropicVec_triple_iff.mpr ⟨x, hx,
      inner_eq_zero_of_isHermitian_re_eq_zero hA.isHermitian (by linarith),
      inner_eq_zero_of_isHermitian_re_eq_zero hB.isHermitian (by linarith),
      inner_eq_zero_of_isHermitian_re_eq_zero hC.isHermitian (by linarith)⟩

/-- If `A`, `B`, `C` are semidefinite complex matrices such that the quadratic matrix polynomial
`C A * X ^ 2 + C B * X + C C` has numerical range `Set.univ`, then `A`, `B`, `C` admit a common
isotropic vector. -/
theorem hasCommonIsotropicVec_of_quadratic_isSemidefinite
    {A B C : Matrix n n ℂ} (hA : IsSemidefinite A) (hB : IsSemidefinite B) (hC : IsSemidefinite C)
    (hW : matrixPolyNumericalRange
      (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C) =
      Set.univ) :
    HasCommonIsotropicVec ![A, B, C] := by
  rcases isSemidefinite_iff.mp hA with hAp | hAn
  · exact hasCommonIsotropicVec_of_posSemidef_left hAp hB hC hW
  · have hnegPoly :
        Polynomial.C (-A) * Polynomial.X ^ 2 + Polynomial.C (-B) * Polynomial.X +
            Polynomial.C (-C) =
          -(Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
            Polynomial.C C) := by
      rw [map_neg, map_neg, map_neg, neg_mul, neg_mul, ← neg_add, ← neg_add]
    have hW' : matrixPolyNumericalRange
        (Polynomial.C (-A) * Polynomial.X ^ 2 + Polynomial.C (-B) * Polynomial.X +
          Polynomial.C (-C)) = Set.univ := by
      rw [hnegPoly, matrixPolyNumericalRange_neg, hW]
    obtain ⟨v, hv_ne, hnA, hnB, hnC⟩ := hasCommonIsotropicVec_triple_iff.mp
      (hasCommonIsotropicVec_of_posSemidef_left hAn (isSemidefinite_neg_iff.mpr hB)
        (isSemidefinite_neg_iff.mpr hC) hW')
    simp only [map_neg, LinearMap.neg_apply, inner_neg_right, neg_eq_zero] at hnA hnB hnC
    exact hasCommonIsotropicVec_triple_iff.mpr ⟨v, hv_ne, hnA, hnB, hnC⟩

/-- For semidefinite complex matrices `A`, `B`, `C`, the quadratic matrix polynomial
`C A * X ^ 2 + C B * X + C C` has numerical range `Set.univ` if and only if `A`, `B`, `C` have a
common isotropic vector. -/
theorem quadratic_numericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isSemidefinite
    {A B C : Matrix n n ℂ} (hA : IsSemidefinite A) (hB : IsSemidefinite B) (hC : IsSemidefinite C) :
    matrixPolyNumericalRange
        (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C) =
        Set.univ ↔
      HasCommonIsotropicVec ![A, B, C] :=
  ⟨hasCommonIsotropicVec_of_quadratic_isSemidefinite hA hB hC,
    quadraticNumericalRange_eq_univ_of_hasCommonIsotropicVec⟩

/-- Non-degenerate non-vacuity witness on `Fin 3`: three nonzero semidefinite matrices
`diag(1, 0, 2)`, `diag(0, 0, -3)`, and `diag(-4, 0, 0)` of mixed signs jointly satisfy the
hypotheses of `hasCommonIsotropicVec_of_quadratic_isSemidefinite` with `e₁` as common isotropic
vector and universal quadratic numerical range. -/
theorem quadratic_semidefinite_nonvacuity_fin_three :
    ∃ A B C : Matrix (Fin 3) (Fin 3) ℂ,
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
        IsSemidefinite A ∧ IsSemidefinite B ∧ IsSemidefinite C ∧
        matrixPolyNumericalRange
          (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C) =
          Set.univ ∧
        HasCommonIsotropicVec ![A, B, C] := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, 2]
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 0, -3]
  let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![-4, 0, 0]
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [A] at h00
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h22 := congrFun (congrFun h 2) 2; simp [B] at h22
  have hC_ne : C ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [C] at h00
  have hA_semi : IsSemidefinite A := isSemidefinite_iff.mpr <| Or.inl <|
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hB_semi : IsSemidefinite B := isSemidefinite_iff.mpr <| Or.inr <| by
    have hnegB : -B = Matrix.diagonal ![0, 0, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    rw [hnegB]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hC_semi : IsSemidefinite C := isSemidefinite_iff.mpr <| Or.inr <| by
    have hnegC : -C = Matrix.diagonal ![4, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C]
    rw [hnegC]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have hnorm : ‖e₁‖ = 1 := by simp [e₁]
    simp [h] at hnorm
  have hiso : HasCommonIsotropicVec ![A, B, C] := by
    refine hasCommonIsotropicVec_triple_iff.mpr ⟨e₁, he₁_ne, ?_, ?_, ?_⟩
    · simp [A, e₁, inner_diagonal_fin_three, EuclideanSpace.single]
    · simp [B, e₁, inner_diagonal_fin_three, EuclideanSpace.single]
    · simp [C, e₁, inner_diagonal_fin_three, EuclideanSpace.single]
  exact ⟨A, B, C, hA_ne, hB_ne, hC_ne, hA_semi, hB_semi, hC_semi,
    quadraticNumericalRange_eq_univ_of_hasCommonIsotropicVec hiso, hiso⟩

end SemidefiniteQuadratic

end Papers.arxiv_2205_05051
