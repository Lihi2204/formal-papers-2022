module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Lucas A. Santos, "An
   extended version of the Cayley-Hamilton-Ziebur Theorem", arXiv:2210.01976,
   https://arxiv.org/abs/2210.01976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.FractionalEvolution.KatoPower
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Matrix.Normed

/-!
# Matrix Fractional Powers, Balakrishnan Representation, and Second- and Third-Order Examples

This module formalizes under standard Lean axioms the matrix fractional-power theory and explicit
\(2 \times 2\) and \(3 \times 3\) fractional matrix calculations from Section 3 of Flank D. M.
Bezerra and Lucas A. Santos, *An extended version of the Cayley-Hamilton-Ziebur Theorem*
(`arXiv:2210.01976v2`):

1. **Positive-definite principal logarithm, fractional powers, and Balakrishnan integral**:
   defines `posDefLog` via unitary spectral diagonalization of a positive-definite complex matrix
   `A`, proves `exp_posDefLog : NormedSpace.exp (posDefLog hA) = A` and real-axis localization of
   the eigenvalues of `posDefLog hA` (inside `{z ∈ ℂ | -π < z.im ∧ z.im ≤ π}`), defines
   `posDefRpow hA α = NormedSpace.exp (α • posDefLog hA)`, proves `posDefRpow_eq_spectral`, and
   establishes Bochner integrability and `posDefRpow_eq_balakrishnan_integral` on `(0, ∞)` for
   `α ∈ (0, 1)`. (See `Papers.arxiv_2210_01976.PrincipalLog` for the general nonsingular principal
   matrix logarithm `principalMatrixLog` and `matrixRpow`.)
2. **Explicit \(2 \times 2\) fractional power formula and harmonic-oscillator matrix**:
   defines `skewSymmTwoMatrix a b c`, proves its complex characteristic polynomial factorization
   and principal-argument bounds for `b * c < 0`, defines `skewSymmTwoLog a b c`, proves
   `exp_skewSymmTwoLog`, the principal-strip root bound, and `exp_smul_skewSymmTwoLog`, and
   specializes to `harmonicMatrix ω` and `harmonicFracMatrix ω α` for `ω > 0`.
3. **Third-order companion matrix, trigonometric coefficients `k_{α, j}`, and branch matrix**:
   defines `thirdOrderMatrix β`, `kCoeff α j`, and `signedCirculantKCoeff α`; proves
   `sum_kCoeff_eq_one`, `kCoeff_sq_sub_mul`, `mul_signedCirculantKCoeff`, and
   `det_signedCirculantKCoeff_eq_neg_one` (`det_signedCirculantKCoeff_ne_one`); defines the
   repaired scaled branch `thirdOrderFracMatrix β α` satisfying its spectral invariant identities,
   `thirdOrderFracMatrix_one`, and `(thirdOrderFracMatrix β (1 / 3)) ^ 3 = thirdOrderMatrix β` for
   `β > 0`; and proves `printedThirdOrderFracMatrix_cube_ne` at `β = 8`, `α = 1 / 3`.

## Main declarations

* `Papers.arxiv_2210_01976.posDefLog`, `Papers.arxiv_2210_01976.exp_posDefLog`,
  `Papers.arxiv_2210_01976.im_eq_zero_of_isRoot_charpoly_posDefLog`,
  `Papers.arxiv_2210_01976.im_mem_Ioc_pi_of_isRoot_charpoly_posDefLog`.
* `Papers.arxiv_2210_01976.posDefRpow`, `Papers.arxiv_2210_01976.posDefRpow_eq_spectral`,
  `Papers.arxiv_2210_01976.integrableOn_balakrishnan_posDef`,
  `Papers.arxiv_2210_01976.posDefRpow_eq_balakrishnan_integral`.
* `Papers.arxiv_2210_01976.skewSymmTwoMatrix`,
  `Papers.arxiv_2210_01976.skewSymmTwoMatrix_eigenvalue_params`,
  `Papers.arxiv_2210_01976.charpoly_skewSymmTwoMatrix_map_ofReal`,
  `Papers.arxiv_2210_01976.skewSymmTwoLog`, `Papers.arxiv_2210_01976.exp_skewSymmTwoLog`,
  `Papers.arxiv_2210_01976.im_mem_Ioc_pi_of_isRoot_charpoly_skewSymmTwoLog`,
  `Papers.arxiv_2210_01976.exp_smul_skewSymmTwoLog`.
* `Papers.arxiv_2210_01976.harmonicMatrix`, `Papers.arxiv_2210_01976.harmonicFracMatrix`,
  `Papers.arxiv_2210_01976.trace_harmonicFracMatrix`,
  `Papers.arxiv_2210_01976.det_harmonicFracMatrix`,
  `Papers.arxiv_2210_01976.exp_smul_skewSymmTwoLog_harmonic`.
* `Papers.arxiv_2210_01976.thirdOrderMatrix`, `Papers.arxiv_2210_01976.kCoeff`,
  `Papers.arxiv_2210_01976.sum_kCoeff_eq_one`, `Papers.arxiv_2210_01976.kCoeff_sq_sub_mul`,
  `Papers.arxiv_2210_01976.signedCirculantKCoeff`,
  `Papers.arxiv_2210_01976.det_signedCirculantKCoeff_eq_neg_one`,
  `Papers.arxiv_2210_01976.det_signedCirculantKCoeff_ne_one`.
* `Papers.arxiv_2210_01976.thirdOrderFracMatrix`,
  `Papers.arxiv_2210_01976.trace_thirdOrderFracMatrix`,
  `Papers.arxiv_2210_01976.secondInvariant_thirdOrderFracMatrix`,
  `Papers.arxiv_2210_01976.det_thirdOrderFracMatrix`,
  `Papers.arxiv_2210_01976.thirdOrderFracMatrix_one`,
  `Papers.arxiv_2210_01976.thirdOrderFracMatrix_one_third_cubed`,
  `Papers.arxiv_2210_01976.printedThirdOrderFracMatrix`,
  `Papers.arxiv_2210_01976.printedThirdOrderFracMatrix_cube_ne`.

## Source correspondence

`main.tex` (`arXiv:2210.01976v2`, Section 3):

* Lines 377–381 (`A ^ α = e ^ {α log A}`) — `posDefLog`, `exp_posDefLog`,
  `im_eq_zero_of_isRoot_charpoly_posDefLog`, `im_mem_Ioc_pi_of_isRoot_charpoly_posDefLog`,
  `posDefRpow`, `posDefRpow_eq_spectral`.
* Eq. (3.1) (lines 382–384) —
  `integrableOn_balakrishnan_posDef`, `posDefRpow_eq_balakrishnan_integral`.
* Example 3.1, Eq. (3.2) (lines 387–404) — `skewSymmTwoMatrix`,
  `skewSymmTwoMatrix_eigenvalue_params`, `charpoly_skewSymmTwoMatrix_map_ofReal`,
  `skewSymmTwoLog`, `exp_skewSymmTwoLog`,
  `im_mem_Ioc_pi_of_isRoot_charpoly_skewSymmTwoLog`, `exp_smul_skewSymmTwoLog`.
* Eq. (3.4) and lines 418–433 — `harmonicMatrix`, `harmonicFracMatrix`,
  `trace_harmonicFracMatrix`, `det_harmonicFracMatrix`, `exp_smul_skewSymmTwoLog_harmonic`.
* Lines 458–463 — `thirdOrderMatrix`.
* Line 477 — `kCoeff`, `kCoeff_def`, `kCoeff_zero_first`, `kCoeff_one_first`,
  `kCoeff_one_half`.
* Lines 481–486 — `signedCirculantKCoeff`, `det_signedCirculantKCoeff_eq_neg_one`,
  `det_signedCirculantKCoeff_ne_one`.
* Line 488 — `sum_kCoeff_eq_one`.
* Lines 492–496 — `kCoeff_sq_sub_mul`, `kCoeff_zero_sq_sub_mul`,
  `kCoeff_one_sq_sub_mul`, `kCoeff_two_sq_sub_mul`.
* Lines 468–473 — `thirdOrderFracMatrix`, `trace_thirdOrderFracMatrix`,
  `secondInvariant_thirdOrderFracMatrix`, `det_thirdOrderFracMatrix`, `thirdOrderFracMatrix_one`,
  `thirdOrderFracMatrix_one_third_cubed`, `printedThirdOrderFracMatrix`,
  `printedThirdOrderFracMatrix_cube_ne`.

## Formalization Notes

1. **Determinant sign in lines 481–486**: the displayed `3 × 3` signed circulant
   matrix of trigonometric coefficients `k_{α, j}` has determinant `-1` for all `α ∈ ℝ` rather
   than `1` (`det_signedCirculantKCoeff_eq_neg_one`, `det_signedCirculantKCoeff_ne_one`).
2. **Off-diagonal exponents of `β` in lines 468–473**: the displayed off-diagonal exponents
   `(α - 2) / 3`, `(α + 1) / 3`, `(α + 4) / 3`, `(α + 1) / 3` do not cube to `thirdOrderMatrix β`
   at `β = 8`, `α = 1 / 3` (`printedThirdOrderFracMatrix_cube_ne`); the similarity-conjugate
   exponents `(α + (i - j)) / 3` in `thirdOrderFracMatrix` repair this
   (`thirdOrderFracMatrix_one_third_cubed`).
-/

public section
noncomputable section

open MeasureTheory Polynomial Set
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_01976

/-- Elementwise-norm `ESeminormedAddCommMonoid` instance on `Matrix`, enabling Bochner
integrability under `Matrix.Norms.Elementwise` with `Matrix`'s default product topology. -/
@[instance_reducible]
local instance instElementwiseESeminormedAddCommMonoid {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : ESeminormedAddCommMonoid (Matrix m n α) :=
  @SeminormedAddCommGroup.toESeminormedAddCommMonoid (Matrix m n α)
    Matrix.seminormedAddCommGroup

/-! ### 1. Positive-definite principal logarithm, fractional powers, and Balakrishnan integral -/

section PosDefFractionalPower

/-- Principal matrix logarithm of a positive-definite complex matrix `A`, defined via its unitary
spectral decomposition `U * diag (log λ_i) * Uᴴ`. -/
def posDefLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    Matrix (Fin k) (Fin k) ℂ :=
  (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
    Matrix.diagonal (fun i ↦ ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ)) *
    star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)

/-- Unfolding identity for `posDefLog`. -/
theorem posDefLog_def {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    posDefLog hA =
      (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
        Matrix.diagonal (fun i ↦ ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ)) *
        star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) := by
  rw [posDefLog]

/-- The principal logarithm of a positive-definite complex matrix is Hermitian. -/
theorem isHermitian_posDefLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    (posDefLog hA).IsHermitian := by
  rw [Matrix.IsHermitian, posDefLog, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hdiag :
      (Matrix.diagonal fun i ↦ ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ))ᴴ =
        Matrix.diagonal fun i ↦ ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hdiag, Matrix.mul_assoc]

/-- Matrix exponential of `posDefLog hA` recovers `A`. -/
theorem exp_posDefLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    NormedSpace.exp (posDefLog hA) = A := by
  let u : (Matrix (Fin k) (Fin k) ℂ)ˣ := Unitary.toUnits hA.1.eigenvectorUnitary
  have hconj :
      posDefLog hA =
        (u : Matrix (Fin k) (Fin k) ℂ) *
          Matrix.diagonal (fun i ↦ ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ)) *
          (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) := by
    rw [posDefLog]
    rfl
  rw [hconj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  conv_rhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def, Function.comp_apply,
      ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log (hA.eigenvalues_pos i)]
    rfl
  · simp [hij]

/-- Characteristic polynomial of `posDefLog hA` in terms of the logarithms of the eigenvalues of
`A`. -/
theorem charpoly_posDefLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    (posDefLog hA).charpoly =
      ∏ i : Fin k, (X - C ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ)) := by
  have hunit :
      star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
          (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hmul :
      star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
          ((hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
            Matrix.diagonal (fun i ↦ ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ))) =
        Matrix.diagonal (fun i ↦ ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ)) := by
    rw [← Matrix.mul_assoc, hunit, Matrix.one_mul]
  rw [posDefLog, Matrix.charpoly_mul_comm, hmul, Matrix.charpoly_diagonal]

/-- Every complex root of the characteristic polynomial of `posDefLog hA` has zero imaginary
part. -/
theorem im_eq_zero_of_isRoot_charpoly_posDefLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) {z : ℂ} (hz : (posDefLog hA).charpoly.IsRoot z) :
    z.im = 0 := by
  rw [Polynomial.IsRoot.def, charpoly_posDefLog, Polynomial.eval_prod] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  rw [hi, Complex.ofReal_im]

/-- Every eigenvalue of `posDefLog hA` lies in the principal strip
`{z ∈ ℂ | -π < z.im ∧ z.im ≤ π}`. -/
theorem im_mem_Ioc_pi_of_isRoot_charpoly_posDefLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) {z : ℂ} (hz : (posDefLog hA).charpoly.IsRoot z) :
    -Real.pi < z.im ∧ z.im ≤ Real.pi := by
  rw [im_eq_zero_of_isRoot_charpoly_posDefLog hA hz]
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩

/-- Real-exponent fractional power `A ^ α = exp (α • log A)` of a positive-definite complex matrix
`A`. -/
def posDefRpow {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (α : ℝ) :
    Matrix (Fin k) (Fin k) ℂ :=
  NormedSpace.exp ((α : ℂ) • posDefLog hA)

/-- Unfolding identity for `posDefRpow`. -/
theorem posDefRpow_def {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (α : ℝ) :
    posDefRpow hA α = NormedSpace.exp ((α : ℂ) • posDefLog hA) := by
  rw [posDefRpow]

@[simp, grind =]
theorem posDefRpow_zero {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    posDefRpow hA 0 = 1 := by
  simp [posDefRpow]

@[simp, grind =]
theorem posDefRpow_one {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    posDefRpow hA 1 = A := by
  simpa [posDefRpow] using exp_posDefLog hA

/-- Spectral diagonalization of `posDefRpow hA α` in terms of `λ_i ^ α`. -/
theorem posDefRpow_eq_spectral {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (α : ℝ) :
    posDefRpow hA α =
      (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
        Matrix.diagonal (fun i ↦ ((hA.1.eigenvalues i ^ α : ℝ) : ℂ)) *
        star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) := by
  let u : (Matrix (Fin k) (Fin k) ℂ)ˣ := Unitary.toUnits hA.1.eigenvectorUnitary
  have hsmul :
      (α : ℂ) • posDefLog hA =
        (u : Matrix (Fin k) (Fin k) ℂ) *
          Matrix.diagonal
            (fun i ↦ ((α * Real.log (hA.1.eigenvalues i) : ℝ) : ℂ)) *
          (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) := by
    rw [posDefLog, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [posDefRpow, hsmul, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    rw [Real.rpow_def_of_pos (hA.eigenvalues_pos i), mul_comm]
  · simp [hij]

private def spectralRankOne {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (i : Fin k) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b ↦
    (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) a i *
      (star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)) i b

private lemma unitary_conj_diagonal_eq_sum {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) (g : Fin k → ℝ) :
    (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
        Matrix.diagonal (fun i ↦ (g i : ℂ)) *
        star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) =
      ∑ i : Fin k, g i • spectralRankOne hA i := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, spectralRankOne,
    Matrix.of_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma mul_shifted_inv_eq_spectral {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    A * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹ =
      (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
        Matrix.diagonal
          (fun i ↦ ((hA.1.eigenvalues i / (lam + hA.1.eigenvalues i) : ℝ) : ℂ)) *
        star (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) := by
  let U : Matrix (Fin k) (Fin k) ℂ := hA.1.eigenvectorUnitary
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hA_eq : A = U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) * star U := by
    have hspec := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    exact hspec
  have hshift :
      (lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A =
        U * Matrix.diagonal (fun i ↦ ((lam + hA.1.eigenvalues i : ℝ) : ℂ)) * star U := by
    have hone :
        (lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) =
          U * Matrix.diagonal (fun _ ↦ (lam : ℂ)) * star U := by
      calc
        (lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) = (lam : ℂ) • (U * star U) := by
          rw [hU_mul_star]
        _ = (U * ((lam : ℂ) • 1)) * star U := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun _ ↦ (lam : ℂ)) * star U := by
          rw [Matrix.smul_one_eq_diagonal]
    conv_lhs => rw [hone, hA_eq]
    rw [← add_mul, ← mul_add, Matrix.diagonal_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  let B : Matrix (Fin k) (Fin k) ℂ :=
    U * Matrix.diagonal (fun i ↦ (((lam + hA.1.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star U
  have hdiag_mul :
      Matrix.diagonal (fun i ↦ ((lam + hA.1.eigenvalues i : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ (((lam + hA.1.eigenvalues i)⁻¹ : ℝ) : ℂ)) =
        1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin k) (α := ℂ) with i
    have hpos : 0 < lam + hA.1.eigenvalues i := add_pos hlam (hA.eigenvalues_pos i)
    exact_mod_cast mul_inv_cancel₀ hpos.ne'
  have hdiag_mul' :
      Matrix.diagonal (fun i ↦ (((lam + hA.1.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ ((lam + hA.1.eigenvalues i : ℝ) : ℂ)) =
        1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin k) (α := ℂ) with i
    have hpos : 0 < lam + hA.1.eigenvalues i := add_pos hlam (hA.eigenvalues_pos i)
    exact_mod_cast inv_mul_cancel₀ hpos.ne'
  have hconj_mul (D₁ D₂ : Matrix (Fin k) (Fin k) ℂ) :
      (U * D₁ * star U) * (U * D₂ * star U) = U * (D₁ * D₂) * star U := by
    calc
      (U * D₁ * star U) * (U * D₂ * star U)
          = U * D₁ * (star U * (U * (D₂ * star U))) := by simp only [Matrix.mul_assoc]
      _ = U * D₁ * ((star U * U) * (D₂ * star U)) := by rw [Matrix.mul_assoc (star U) U]
      _ = U * (D₁ * D₂) * star U := by
            rw [hstar_mul_U, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hMB : ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A) * B = 1 := by
    rw [hshift, hconj_mul, hdiag_mul, Matrix.mul_one, hU_mul_star]
  have hBM : B * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A) = 1 := by
    rw [hshift, hconj_mul, hdiag_mul', Matrix.mul_one, hU_mul_star]
  have hinv : ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹ = B :=
    (Matrix.coe_units_inv ⟨_, B, hMB, hBM⟩).symm
  rw [hinv]
  conv_lhs => rw [hA_eq]
  rw [hconj_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  ext i
  simp [div_eq_mul_inv]

private lemma integrable_finsetSum_normed {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma balakrishnan_integrand_eq_sum {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef)
    (α : ℝ) {lam : ℝ} (hlam : lam ∈ Ioi (0 : ℝ)) :
    (lam ^ (α - 1)) • (A * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹) =
      ∑ i : Fin k,
        (lam ^ (α - 1) * (hA.1.eigenvalues i / (lam + hA.1.eigenvalues i))) •
          spectralRankOne hA i := by
  have hpos : 0 < lam := hlam
  have hinv := mul_shifted_inv_eq_spectral hA hpos
  have hsum := unitary_conj_diagonal_eq_sum hA
    (fun i ↦ hA.1.eigenvalues i / (lam + hA.1.eigenvalues i))
  calc
    (lam ^ (α - 1)) • (A * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹)
        = (lam ^ (α - 1)) • ∑ i : Fin k,
            (hA.1.eigenvalues i / (lam + hA.1.eigenvalues i)) • spectralRankOne hA i := by
          rw [hinv, hsum]
    _ = ∑ i : Fin k,
          (lam ^ (α - 1) * (hA.1.eigenvalues i / (lam + hA.1.eigenvalues i))) •
            spectralRankOne hA i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _

/-- Bochner integrability on `(0, ∞)` of the Balakrishnan integrand
`λ ↦ λ ^ (α - 1) • (A * (λ • 1 + A)⁻¹)` for a positive-definite complex matrix `A` and
`α ∈ (0, 1)`. -/
theorem integrableOn_balakrishnan_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn
      (fun lam : ℝ ↦ (lam ^ (α - 1)) • (A * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹))
      (Ioi (0 : ℝ)) volume := by
  have hsum :
      IntegrableOn
        (fun lam : ℝ ↦
          ∑ i : Fin k,
            (lam ^ (α - 1) * (hA.1.eigenvalues i / (lam + hA.1.eigenvalues i))) •
              spectralRankOne hA i)
        (Ioi (0 : ℝ)) volume :=
    integrable_finsetSum_normed Finset.univ fun i _ ↦
      (FractionalEvolution.integrableOn_balakrishnanPower_scalar hα.1 hα.2
        (hA.eigenvalues_pos i)).smul_const (spectralRankOne hA i)
  exact hsum.congr_fun (fun lam hlam ↦ (balakrishnan_integrand_eq_sum hA α hlam).symm)
    measurableSet_Ioi

/-- **Balakrishnan integral representation of matrix fractional powers**: for a positive-definite
complex matrix `A` and `α ∈ (0, 1)`, the integrand `λ ↦ λ ^ (α - 1) • (A * (λ • 1 + A)⁻¹)` is
Bochner integrable on `(0, ∞)` and its integral scaled by `sin (α π) / π` equals
`posDefRpow hA α`. -/
theorem posDefRpow_eq_balakrishnan_integral {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn
        (fun lam : ℝ ↦
          (lam ^ (α - 1)) • (A * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹))
        (Ioi (0 : ℝ)) volume ∧
      posDefRpow hA α =
        ((Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) •
          ∫ lam in Ioi (0 : ℝ),
            (lam ^ (α - 1)) • (A * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹) := by
  refine ⟨integrableOn_balakrishnan_posDef hA hα, ?_⟩
  have hcongr :
      (∫ lam in Ioi (0 : ℝ),
          (lam ^ (α - 1)) • (A * ((lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + A)⁻¹)) =
        ∫ lam in Ioi (0 : ℝ),
          ∑ i : Fin k,
            (lam ^ (α - 1) * (hA.1.eigenvalues i / (lam + hA.1.eigenvalues i))) •
              spectralRankOne hA i :=
    setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
      balakrishnan_integrand_eq_sum hA α hlam
  have hint_sum :
      (∫ lam in Ioi (0 : ℝ),
          ∑ i : Fin k,
            (lam ^ (α - 1) * (hA.1.eigenvalues i / (lam + hA.1.eigenvalues i))) •
              spectralRankOne hA i) =
        ∑ i : Fin k,
          (∫ lam in Ioi (0 : ℝ),
              lam ^ (α - 1) * (hA.1.eigenvalues i / (lam + hA.1.eigenvalues i))) •
            spectralRankOne hA i := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (FractionalEvolution.integrableOn_balakrishnanPower_scalar hα.1 hα.2
        (hA.eigenvalues_pos i)).smul_const (spectralRankOne hA i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ (spectralRankOne hA i)
  have hcoe_smul (r : ℝ) (M : Matrix (Fin k) (Fin k) ℂ) : (r : ℂ) • M = r • M := by
    ext a b
    simp [Complex.real_smul]
  have hconst : Real.sin (α * Real.pi) / Real.pi = FractionalEvolution.balakrishnanConst α := by
    rw [FractionalEvolution.balakrishnanConst_def, mul_comm]
  have hspec := posDefRpow_eq_spectral hA α
  have hsum_rpow := unitary_conj_diagonal_eq_sum hA (fun i ↦ hA.1.eigenvalues i ^ α)
  rw [hcongr, hint_sum, hcoe_smul, hconst, Finset.smul_sum, hspec, hsum_rpow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_smul,
    FractionalEvolution.integral_balakrishnanPower_scalar hα.1 hα.2 (hA.eigenvalues_pos i)]

end PosDefFractionalPower

/-! ### 2. Explicit 2 × 2 fractional power formula and harmonic-oscillator matrix -/

section SkewSymmTwoFractionalPower

/-- Real `2 × 2` matrix `![![a, b], ![c, a]]` with equal diagonal entries `a` and off-diagonal
entries `b, c`. -/
def skewSymmTwoMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, b], ![c, a]]

/-- Unfolding identity for `skewSymmTwoMatrix`. -/
theorem skewSymmTwoMatrix_def (a b c : ℝ) :
    skewSymmTwoMatrix a b c = Matrix.of ![![a, b], ![c, a]] := by
  rw [skewSymmTwoMatrix]

@[simp, grind =]
theorem skewSymmTwoMatrix_apply_zero_zero (a b c : ℝ) : skewSymmTwoMatrix a b c 0 0 = a := by
  simp [skewSymmTwoMatrix]

@[simp, grind =]
theorem skewSymmTwoMatrix_apply_zero_one (a b c : ℝ) : skewSymmTwoMatrix a b c 0 1 = b := by
  simp [skewSymmTwoMatrix]

@[simp, grind =]
theorem skewSymmTwoMatrix_apply_one_zero (a b c : ℝ) : skewSymmTwoMatrix a b c 1 0 = c := by
  simp [skewSymmTwoMatrix]

@[simp, grind =]
theorem skewSymmTwoMatrix_apply_one_one (a b c : ℝ) : skewSymmTwoMatrix a b c 1 1 = a := by
  simp [skewSymmTwoMatrix]

@[simp, grind =]
theorem trace_skewSymmTwoMatrix (a b c : ℝ) :
    (skewSymmTwoMatrix a b c).trace = 2 * a := by
  simp [Matrix.trace, Fin.sum_univ_two, two_mul]

@[simp, grind =]
theorem det_skewSymmTwoMatrix (a b c : ℝ) :
    (skewSymmTwoMatrix a b c).det = a ^ 2 - b * c := by
  rw [Matrix.det_fin_two]
  simp [sq]

/-- For `b * c < 0`, the complex eigenvalue `λ_+ = a + i √(-bc)` of `skewSymmTwoMatrix a b c` has
strictly positive imaginary part `d = √(-bc) > 0`, strictly positive modulus `r = ‖λ_+‖ > 0`, and
principal argument `θ = arg λ_+ ∈ (0, π)`. -/
theorem skewSymmTwoMatrix_eigenvalue_params (a : ℝ) {b c : ℝ} (hbc : b * c < 0) :
    0 < Real.sqrt (-(b * c)) ∧
      0 < ‖(a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)‖ ∧
      Complex.arg ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)) ∈ Ioo 0 Real.pi := by
  set d : ℝ := Real.sqrt (-(b * c))
  set lam : ℂ := (a : ℂ) + Complex.I * (d : ℂ)
  have hd : 0 < d := Real.sqrt_pos.mpr (neg_pos.mpr hbc)
  have hlam_im : lam.im = d := by simp [lam]
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    have : lam.im = 0 := by simp [h0]
    linarith
  have hr : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have harg_nonneg : 0 ≤ Complex.arg lam := Complex.arg_nonneg_iff.mpr (hlam_im ▸ hd.le)
  have harg_ne_zero : Complex.arg lam ≠ 0 := by
    rw [ne_eq, Complex.arg_eq_zero_iff, hlam_im]
    exact fun h ↦ by linarith [h.2]
  have harg_ne_pi : Complex.arg lam ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff, hlam_im]
    exact fun h ↦ by linarith [h.2]
  exact ⟨hd, hr, lt_of_le_of_ne harg_nonneg harg_ne_zero.symm,
    lt_of_le_of_ne (Complex.arg_le_pi lam) harg_ne_pi⟩

/-- For `b * c < 0`, the complexification of `skewSymmTwoMatrix a b c` has characteristic
polynomial `(X - C (a + i d)) * (X - C (a - i d))` with `d = √(-bc)`. -/
theorem charpoly_skewSymmTwoMatrix_map_ofReal (a : ℝ) {b c : ℝ} (hbc : b * c < 0) :
    ((skewSymmTwoMatrix a b c).map Complex.ofReal).charpoly =
      (X - C ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ))) *
        (X - C ((a : ℂ) - Complex.I * (Real.sqrt (-(b * c)) : ℂ))) := by
  have hd_sq : (Real.sqrt (-(b * c))) ^ 2 = -(b * c) :=
    Real.sq_sqrt (neg_nonneg.mpr hbc.le)
  have hd_sq_C : ((Real.sqrt (-(b * c)) : ℂ)) ^ 2 = -((b : ℂ) * (c : ℂ)) := by
    exact_mod_cast hd_sq
  rw [Matrix.charpoly_fin_two]
  have htr : ((skewSymmTwoMatrix a b c).map Complex.ofReal).trace = 2 * (a : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two, two_mul]
  have hdet :
      ((skewSymmTwoMatrix a b c).map Complex.ofReal).det =
        (a : ℂ) ^ 2 + ((Real.sqrt (-(b * c)) : ℂ)) ^ 2 := by
    rw [Matrix.det_fin_two, hd_sq_C]
    simp only [Matrix.map_apply, skewSymmTwoMatrix_apply_zero_zero,
      skewSymmTwoMatrix_apply_zero_one, skewSymmTwoMatrix_apply_one_zero,
      skewSymmTwoMatrix_apply_one_one]
    ring
  set r₁ : ℂ := (a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)
  set r₂ : ℂ := (a : ℂ) - Complex.I * (Real.sqrt (-(b * c)) : ℂ)
  have hconst : r₁ * r₂ = (a : ℂ) ^ 2 + ((Real.sqrt (-(b * c)) : ℂ)) ^ 2 := by
    dsimp only [r₁, r₂]
    calc
      ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)) *
          ((a : ℂ) - Complex.I * (Real.sqrt (-(b * c)) : ℂ))
          = (a : ℂ) ^ 2 - Complex.I ^ 2 * ((Real.sqrt (-(b * c)) : ℂ)) ^ 2 := by ring
      _ = (a : ℂ) ^ 2 + ((Real.sqrt (-(b * c)) : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
  have hsum_root : r₁ + r₂ = 2 * (a : ℂ) := by dsimp only [r₁, r₂]; ring
  rw [htr, hdet, ← hconst, ← hsum_root, map_mul, map_add]
  ring

/-- Principal matrix logarithm of `skewSymmTwoMatrix a b c` for `b * c < 0`. -/
def skewSymmTwoLog (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.log (‖(a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)‖) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (Complex.arg ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)) /
        Real.sqrt (-(b * c))) •
      Matrix.of ![![0, b], ![c, 0]]

/-- Unfolding identity for `skewSymmTwoLog`. -/
theorem skewSymmTwoLog_def (a b c : ℝ) :
    skewSymmTwoLog a b c =
      Real.log (‖(a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)‖) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Complex.arg ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)) /
            Real.sqrt (-(b * c))) •
          Matrix.of ![![0, b], ![c, 0]] := by
  rw [skewSymmTwoLog]

section OperatorExpHelper

open scoped Matrix.Norms.Operator

private theorem exp_smul_of_mul_self_eq_neg_one {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : J * J = -1) (φ : ℝ) :
    NormedSpace.exp (φ • J) = Real.cos φ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin φ • J := by
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    NormedSpace.exp (t • (-J)) * (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • J)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-J)))
        (NormedSpace.exp (t • (-J)) * (-J)) t :=
      hasDerivAt_exp_smul_const (-J) t
    have htrig :
        HasDerivAt
          (fun u : ℝ ↦ Real.cos u • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin u • J)
          ((-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • J) t :=
      ((Real.hasDerivAt_cos t).smul_const 1).add ((Real.hasDerivAt_sin t).smul_const J)
    have hmul := hexp.mul htrig
    have hinner :
        (-J) * (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • J) +
            ((-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • J) = 0 := by
      rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_one, neg_mul, hJ, neg_neg,
        smul_neg, neg_smul]
      abel
    have hzero :
        NormedSpace.exp (t • (-J)) * (-J) * (Real.cos t • 1 + Real.sin t • J) +
          NormedSpace.exp (t • (-J)) * ((-Real.sin t) • 1 + Real.cos t • J) = 0 := by
      rw [Matrix.mul_assoc, ← mul_add, hinner, mul_zero]
    rwa [hzero] at hmul
  have hg_eq : g φ = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) φ 0
  have hg0 : g 0 = 1 := by simp [g]
  have hcomm : Commute (φ • J) (φ • (-J)) := by
    rw [smul_neg]
    exact (((Commute.refl J).smul_left φ).smul_right φ).neg_right
  have hexp_cancel : NormedSpace.exp (φ • J) * NormedSpace.exp (φ • (-J)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  calc
    NormedSpace.exp (φ • J) = NormedSpace.exp (φ • J) * g φ := by rw [hg_eq, hg0, mul_one]
    _ = (NormedSpace.exp (φ • J) * NormedSpace.exp (φ • (-J))) *
          (Real.cos φ • 1 + Real.sin φ • J) := by simp only [g, Matrix.mul_assoc]
    _ = Real.cos φ • 1 + Real.sin φ • J := by rw [hexp_cancel, one_mul]

end OperatorExpHelper

private lemma exp_smul_one_fin_two (s : ℝ) :
    NormedSpace.exp (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.smul_one_eq_diagonal s, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  · simp [hij]

private lemma skewSymmTwoJ_sq {b c : ℝ} (hbc : b * c < 0) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      (Real.sqrt (-(b * c)))⁻¹ • Matrix.of ![![0, b], ![c, 0]]
    J * J = -1 := by
  intro J
  have hd_pos : 0 < Real.sqrt (-(b * c)) := Real.sqrt_pos.mpr (neg_pos.mpr hbc)
  have hd_sq : (Real.sqrt (-(b * c))) ^ 2 = -(b * c) := Real.sq_sqrt (neg_nonneg.mpr hbc.le)
  have hM_sq :
      (Matrix.of ![![(0 : ℝ), b], ![c, 0]]) * (Matrix.of ![![(0 : ℝ), b], ![c, 0]]) =
        (b * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hcoeff : (Real.sqrt (-(b * c)))⁻¹ * (Real.sqrt (-(b * c)))⁻¹ * (b * c) = -1 := by
    have hd_ne : Real.sqrt (-(b * c)) ≠ 0 := hd_pos.ne'
    field_simp
    linarith [hd_sq]
  dsimp only [J]
  rw [Matrix.smul_mul, Matrix.mul_smul, hM_sq, smul_smul, smul_smul, hcoeff, neg_one_smul]

/-- **Fractional power formula for `skewSymmTwoMatrix a b c`**: for `b * c < 0` and any `α : ℝ`,
`NormedSpace.exp (α • skewSymmTwoLog a b c)` admits the explicit `2 × 2` trigonometric form in
terms of `d = √(-bc)`, `r = ‖a + i d‖`, and `θ = arg (a + i d)`. -/
theorem exp_smul_skewSymmTwoLog (a : ℝ) {b c : ℝ} (hbc : b * c < 0) (α : ℝ) :
    NormedSpace.exp (α • skewSymmTwoLog a b c) =
      (‖(a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)‖ ^ α / Real.sqrt (-(b * c))) •
        Matrix.of ![![Real.sqrt (-(b * c)) *
            Real.cos (α * Complex.arg ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ))),
          b * Real.sin (α * Complex.arg ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)))],
        ![c * Real.sin (α * Complex.arg ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ))),
          Real.sqrt (-(b * c)) *
            Real.cos (α * Complex.arg ((a : ℂ) + Complex.I * (Real.sqrt (-(b * c)) : ℂ)))]] := by
  obtain ⟨hd, hr, _⟩ := skewSymmTwoMatrix_eigenvalue_params a hbc
  set d : ℝ := Real.sqrt (-(b * c))
  set lam : ℂ := (a : ℂ) + Complex.I * (d : ℂ)
  set r : ℝ := ‖lam‖
  set θ : ℝ := Complex.arg lam
  let J : Matrix (Fin 2) (Fin 2) ℝ := d⁻¹ • Matrix.of ![![0, b], ![c, 0]]
  have hJ : J * J = -1 := skewSymmTwoJ_sq hbc
  have hsplit :
      α • skewSymmTwoLog a b c =
        (α * Real.log r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (α * θ) • J := by
    rw [skewSymmTwoLog_def, smul_add, smul_smul, smul_smul]
    congr 1
    dsimp only [J]
    rw [smul_smul, div_eq_mul_inv, mul_assoc]
  have hcomm :
      Commute ((α * Real.log r) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ((α * θ) • J) :=
    ((Commute.one_left J).smul_left (α * Real.log r)).smul_right (α * θ)
  have hrpow : Real.exp (α * Real.log r) = r ^ α := by
    rw [Real.rpow_def_of_pos hr, mul_comm]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_fin_two, hrpow,
    exp_smul_of_mul_self_eq_neg_one hJ (α * θ)]
  have hd_ne : d ≠ 0 := hd.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- Matrix exponential of `skewSymmTwoLog a b c` recovers `skewSymmTwoMatrix a b c` for
`b * c < 0`. -/
theorem exp_skewSymmTwoLog (a : ℝ) {b c : ℝ} (hbc : b * c < 0) :
    NormedSpace.exp (skewSymmTwoLog a b c) = skewSymmTwoMatrix a b c := by
  have h1 := exp_smul_skewSymmTwoLog a hbc 1
  rw [one_smul] at h1
  rw [h1]
  obtain ⟨hd, hr, _⟩ := skewSymmTwoMatrix_eigenvalue_params a hbc
  set d : ℝ := Real.sqrt (-(b * c))
  set lam : ℂ := (a : ℂ) + Complex.I * (d : ℂ)
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hr
  have hcos : ‖lam‖ * Real.cos (Complex.arg lam) = a := by
    rw [Complex.cos_arg hlam_ne, show lam.re = a by simp [lam], mul_div_cancel₀ _ hr.ne']
  have hsin : ‖lam‖ * Real.sin (Complex.arg lam) = d := by
    rw [Complex.sin_arg, show lam.im = d by simp [lam], mul_div_cancel₀ _ hr.ne']
  have hd_ne : d ≠ 0 := hd.ne'
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      smul_eq_mul, Real.rpow_one, one_mul, skewSymmTwoMatrix_apply_zero_zero]
    rw [← mul_assoc, div_mul_cancel₀ _ hd_ne, hcos]
  · simp only [Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Real.rpow_one, one_mul, skewSymmTwoMatrix_apply_zero_one]
    calc
      ‖lam‖ / d * (b * Real.sin (Complex.arg lam)) =
          b * (‖lam‖ * Real.sin (Complex.arg lam)) / d := by ring
      _ = b := by rw [hsin, mul_div_cancel_right₀ b hd_ne]
  · simp only [Matrix.smul_apply, Matrix.of_apply, Fin.mk_one, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul,
      Real.rpow_one, one_mul, skewSymmTwoMatrix_apply_one_zero]
    calc
      ‖lam‖ / d * (c * Real.sin (Complex.arg lam)) =
          c * (‖lam‖ * Real.sin (Complex.arg lam)) / d := by ring
      _ = c := by rw [hsin, mul_div_cancel_right₀ c hd_ne]
  · simp only [Matrix.smul_apply, Matrix.of_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Real.rpow_one, one_mul,
      skewSymmTwoMatrix_apply_one_one]
    rw [← mul_assoc, div_mul_cancel₀ _ hd_ne, hcos]

/-- Every complex root of the characteristic polynomial of `skewSymmTwoLog a b c` lies in the
principal strip `{z ∈ ℂ | -π < z.im ∧ z.im ≤ π}` for `b * c < 0`. -/
theorem im_mem_Ioc_pi_of_isRoot_charpoly_skewSymmTwoLog (a : ℝ) {b c : ℝ} (hbc : b * c < 0)
    {z : ℂ} (hz : ((skewSymmTwoLog a b c).map Complex.ofReal).charpoly.IsRoot z) :
    -Real.pi < z.im ∧ z.im ≤ Real.pi := by
  obtain ⟨hd, _, hθ⟩ := skewSymmTwoMatrix_eigenvalue_params a hbc
  set d : ℝ := Real.sqrt (-(b * c))
  set lam : ℂ := (a : ℂ) + Complex.I * (d : ℂ)
  set lr : ℝ := Real.log ‖lam‖
  set θ : ℝ := Complex.arg lam
  have hlog_eq : skewSymmTwoLog a b c = skewSymmTwoMatrix lr (θ / d * b) (θ / d * c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewSymmTwoLog, lr, θ, lam, d]
  have hd_sq : d ^ 2 = -(b * c) := Real.sq_sqrt (neg_nonneg.mpr hbc.le)
  have hd_ne : d ≠ 0 := hd.ne'
  have hprod_eq : (θ / d * b) * (θ / d * c) = -(θ ^ 2) := by
    calc
      (θ / d * b) * (θ / d * c) = θ ^ 2 * (b * c) / d ^ 2 := by ring
      _ = θ ^ 2 * (-(d ^ 2)) / d ^ 2 := by rw [hd_sq, neg_neg]
      _ = -(θ ^ 2) := by field_simp
  have hprod_neg : (θ / d * b) * (θ / d * c) < 0 := by
    rw [hprod_eq]
    exact neg_lt_zero.mpr (sq_pos_of_pos hθ.1)
  have hsqrt_θ : Real.sqrt (-((θ / d * b) * (θ / d * c))) = θ := by
    rw [hprod_eq, neg_neg, Real.sqrt_sq hθ.1.le]
  rw [hlog_eq, Polynomial.IsRoot.def, charpoly_skewSymmTwoMatrix_map_ofReal lr hprod_neg,
    hsqrt_θ] at hz
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, zero_mul, one_mul, zero_add]
    exact ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, zero_mul, one_mul, zero_sub]
    exact ⟨by linarith [hθ.2], by linarith [Real.pi_pos, hθ.1]⟩

/-- Harmonic-oscillator first-order companion matrix `Λ_{(ω)} = ![![0, 1], ![-ω ^ 2, 0]]`. -/
def harmonicMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-ω ^ 2, 0]]

/-- Unfolding identity for `harmonicMatrix`. -/
theorem harmonicMatrix_def (ω : ℝ) :
    harmonicMatrix ω = Matrix.of ![![0, 1], ![-ω ^ 2, 0]] := by
  rw [harmonicMatrix]

@[simp, grind =]
theorem harmonicMatrix_apply_zero_zero (ω : ℝ) : harmonicMatrix ω 0 0 = 0 := by
  simp [harmonicMatrix]

@[simp, grind =]
theorem harmonicMatrix_apply_zero_one (ω : ℝ) : harmonicMatrix ω 0 1 = 1 := by
  simp [harmonicMatrix]

@[simp, grind =]
theorem harmonicMatrix_apply_one_zero (ω : ℝ) : harmonicMatrix ω 1 0 = -ω ^ 2 := by
  simp [harmonicMatrix]

@[simp, grind =]
theorem harmonicMatrix_apply_one_one (ω : ℝ) : harmonicMatrix ω 1 1 = 0 := by
  simp [harmonicMatrix]

/-- Fractional harmonic-oscillator matrix `Λ_{(ω)} ^ α`. -/
def harmonicFracMatrix (ω α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ω ^ (α - 1) •
    Matrix.of ![![ω * Real.cos (α * Real.pi / 2), Real.sin (α * Real.pi / 2)],
      ![-ω ^ 2 * Real.sin (α * Real.pi / 2), ω * Real.cos (α * Real.pi / 2)]]

/-- Unfolding identity for `harmonicFracMatrix`. -/
theorem harmonicFracMatrix_def (ω α : ℝ) :
    harmonicFracMatrix ω α =
      ω ^ (α - 1) •
        Matrix.of ![![ω * Real.cos (α * Real.pi / 2), Real.sin (α * Real.pi / 2)],
          ![-ω ^ 2 * Real.sin (α * Real.pi / 2), ω * Real.cos (α * Real.pi / 2)]] := by
  rw [harmonicFracMatrix]

@[simp, grind =]
theorem harmonicFracMatrix_apply_zero_zero (ω α : ℝ) :
    harmonicFracMatrix ω α 0 0 = ω ^ (α - 1) * (ω * Real.cos (α * Real.pi / 2)) := by
  simp [harmonicFracMatrix]

@[simp, grind =]
theorem harmonicFracMatrix_apply_zero_one (ω α : ℝ) :
    harmonicFracMatrix ω α 0 1 = ω ^ (α - 1) * Real.sin (α * Real.pi / 2) := by
  simp [harmonicFracMatrix]

@[simp, grind =]
theorem harmonicFracMatrix_apply_one_zero (ω α : ℝ) :
    harmonicFracMatrix ω α 1 0 = ω ^ (α - 1) * (-ω ^ 2 * Real.sin (α * Real.pi / 2)) := by
  simp [harmonicFracMatrix]

@[simp, grind =]
theorem harmonicFracMatrix_apply_one_one (ω α : ℝ) :
    harmonicFracMatrix ω α 1 1 = ω ^ (α - 1) * (ω * Real.cos (α * Real.pi / 2)) := by
  simp [harmonicFracMatrix]

/-- Trace of `harmonicFracMatrix ω α` for `ω > 0`. -/
@[simp, grind =]
theorem trace_harmonicFracMatrix {ω : ℝ} (hω : 0 < ω) (α : ℝ) :
    (harmonicFracMatrix ω α).trace = 2 * ω ^ α * Real.cos (α * Real.pi / 2) := by
  have hpow : ω ^ (α - 1) * ω = ω ^ α := by
    rw [Real.rpow_sub_one hω.ne', div_mul_cancel₀ _ hω.ne']
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    harmonicFracMatrix_apply_zero_zero, harmonicFracMatrix_apply_one_one]
  calc
    ω ^ (α - 1) * (ω * Real.cos (α * Real.pi / 2)) +
        ω ^ (α - 1) * (ω * Real.cos (α * Real.pi / 2))
        = 2 * (ω ^ (α - 1) * ω) * Real.cos (α * Real.pi / 2) := by ring
    _ = 2 * ω ^ α * Real.cos (α * Real.pi / 2) := by rw [hpow]

/-- Determinant of `harmonicFracMatrix ω α` for `ω > 0`. -/
@[simp, grind =]
theorem det_harmonicFracMatrix {ω : ℝ} (hω : 0 < ω) (α : ℝ) :
    (harmonicFracMatrix ω α).det = ω ^ (2 * α) := by
  have hpow : ω ^ (α - 1) * ω = ω ^ α := by
    rw [Real.rpow_sub_one hω.ne', div_mul_cancel₀ _ hω.ne']
  have hsq : (ω ^ α) ^ 2 = ω ^ (2 * α) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hω.le, mul_comm]
  rw [Matrix.det_fin_two]
  simp only [harmonicFracMatrix_apply_zero_zero, harmonicFracMatrix_apply_zero_one,
    harmonicFracMatrix_apply_one_zero, harmonicFracMatrix_apply_one_one]
  calc
    ω ^ (α - 1) * (ω * Real.cos (α * Real.pi / 2)) *
          (ω ^ (α - 1) * (ω * Real.cos (α * Real.pi / 2))) -
        ω ^ (α - 1) * Real.sin (α * Real.pi / 2) *
          (ω ^ (α - 1) * (-ω ^ 2 * Real.sin (α * Real.pi / 2)))
        = (ω ^ (α - 1) * ω) ^ 2 *
            (Real.cos (α * Real.pi / 2) ^ 2 + Real.sin (α * Real.pi / 2) ^ 2) := by ring
    _ = (ω ^ α) ^ 2 * 1 := by rw [hpow, Real.cos_sq_add_sin_sq]
    _ = ω ^ (2 * α) := by rw [mul_one, hsq]

/-- For `ω > 0`, the fractional power `exp (α • skewSymmTwoLog 0 1 (-ω ^ 2))` equals
`harmonicFracMatrix ω α`. -/
theorem exp_smul_skewSymmTwoLog_harmonic {ω : ℝ} (hω : 0 < ω) (α : ℝ) :
    NormedSpace.exp (α • skewSymmTwoLog 0 1 (-ω ^ 2)) = harmonicFracMatrix ω α := by
  have hbc : (1 : ℝ) * (-ω ^ 2) < 0 := by
    rw [one_mul]
    exact neg_lt_zero.mpr (sq_pos_of_pos hω)
  rw [exp_smul_skewSymmTwoLog 0 hbc α]
  have hd : Real.sqrt (-(1 * (-ω ^ 2))) = ω := by rw [one_mul, neg_neg, Real.sqrt_sq hω.le]
  have hlam : ((0 : ℝ) : ℂ) + Complex.I * (ω : ℂ) = (ω : ℂ) * Complex.I := by simp [mul_comm]
  have hr : ‖(ω : ℂ) * Complex.I‖ = ω := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hω.le]
  have harg : Complex.arg ((ω : ℂ) * Complex.I) = Real.pi / 2 := by
    rw [Complex.arg_real_mul Complex.I hω, Complex.arg_I]
  rw [hd, hlam, hr, harg, ← Real.rpow_sub_one hω.ne', ← mul_div_assoc, harmonicFracMatrix_def]
  simp [one_mul]

end SkewSymmTwoFractionalPower

/-! ### 3. Third-order companion matrix, trigonometric coefficients `k_{α, j}`, and branch matrix -/

section ThirdOrderFractionalPower

/-- Third-order companion matrix `Λ_{(β)} = ![![0, 1, 0], ![0, 0, 1], ![-β, 0, 0]]`. -/
def thirdOrderMatrix (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-β, 0, 0]]

/-- Unfolding identity for `thirdOrderMatrix`. -/
theorem thirdOrderMatrix_def (β : ℝ) :
    thirdOrderMatrix β = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-β, 0, 0]] := by
  rw [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_zero_zero (β : ℝ) : thirdOrderMatrix β 0 0 = 0 := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_zero_one (β : ℝ) : thirdOrderMatrix β 0 1 = 1 := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_zero_two (β : ℝ) : thirdOrderMatrix β 0 2 = 0 := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_one_zero (β : ℝ) : thirdOrderMatrix β 1 0 = 0 := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_one_one (β : ℝ) : thirdOrderMatrix β 1 1 = 0 := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_one_two (β : ℝ) : thirdOrderMatrix β 1 2 = 1 := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_two_zero (β : ℝ) : thirdOrderMatrix β 2 0 = -β := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_two_one (β : ℝ) : thirdOrderMatrix β 2 1 = 0 := by
  simp [thirdOrderMatrix]

@[simp, grind =]
theorem thirdOrderMatrix_two_two (β : ℝ) : thirdOrderMatrix β 2 2 = 0 := by
  simp [thirdOrderMatrix]

/-- Trigonometric weight `k_{α, j} = (1 / 3) * (2 cos (2π (α + j) / 3) + 1)` for `j ∈ Fin 3`. -/
def kCoeff (α : ℝ) (j : Fin 3) : ℝ :=
  (1 / 3 : ℝ) * (2 * Real.cos (2 * Real.pi * (α + (j.1 : ℝ)) / 3) + 1)

/-- Unfolding identity for `kCoeff`. -/
theorem kCoeff_def (α : ℝ) (j : Fin 3) :
    kCoeff α j = (1 / 3 : ℝ) * (2 * Real.cos (2 * Real.pi * (α + (j.1 : ℝ)) / 3) + 1) := by
  rw [kCoeff]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma kCoeff_zero_eq_trig (α : ℝ) :
    kCoeff α 0 = (2 * Real.cos (2 * Real.pi * α / 3) + 1) / 3 := by
  simp only [kCoeff, Fin.val_zero, Nat.cast_zero, add_zero]; ring

private lemma kCoeff_one_eq_trig (α : ℝ) :
    kCoeff α 1 =
      (-Real.cos (2 * Real.pi * α / 3) -
          Real.sqrt 3 * Real.sin (2 * Real.pi * α / 3) + 1) / 3 := by
  simp only [kCoeff, Fin.val_one, Nat.cast_one]
  rw [show 2 * Real.pi * (α + 1) / 3 = 2 * Real.pi * α / 3 + 2 * Real.pi / 3 by ring,
    Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

private lemma kCoeff_two_eq_trig (α : ℝ) :
    kCoeff α 2 =
      (-Real.cos (2 * Real.pi * α / 3) +
          Real.sqrt 3 * Real.sin (2 * Real.pi * α / 3) + 1) / 3 := by
  simp only [kCoeff, Fin.val_two, Nat.cast_ofNat]
  rw [show 2 * Real.pi * (α + 2) / 3 = 2 * Real.pi * α / 3 + 4 * Real.pi / 3 by ring,
    Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three]
  ring

/-- Boundary evaluations of `kCoeff` at `α = 0`: `(k_{0,0}, k_{0,1}, k_{0,2}) = (1, 0, 0)`. -/
theorem kCoeff_zero_first :
    kCoeff 0 0 = 1 ∧ kCoeff 0 1 = 0 ∧ kCoeff 0 2 = 0 := by
  rw [kCoeff_zero_eq_trig, kCoeff_one_eq_trig, kCoeff_two_eq_trig]
  simp [Real.cos_zero, Real.sin_zero]
  norm_num

/-- Boundary evaluations of `kCoeff` at `α = 1`: `(k_{1,0}, k_{1,1}, k_{1,2}) = (0, 0, 1)`. -/
theorem kCoeff_one_first :
    kCoeff 1 0 = 0 ∧ kCoeff 1 1 = 0 ∧ kCoeff 1 2 = 1 := by
  rw [kCoeff_zero_eq_trig, kCoeff_one_eq_trig, kCoeff_two_eq_trig]
  simp only [mul_one, cos_two_pi_div_three, sin_two_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

/-- Midpoint evaluations of `kCoeff` at `α = 1 / 2`:
`(k_{1/2,0}, k_{1/2,1}, k_{1/2,2}) = (2 / 3, -1 / 3, 2 / 3)`. -/
theorem kCoeff_one_half :
    kCoeff (1 / 2) 0 = 2 / 3 ∧ kCoeff (1 / 2) 1 = -1 / 3 ∧ kCoeff (1 / 2) 2 = 2 / 3 := by
  rw [kCoeff_zero_eq_trig, kCoeff_one_eq_trig, kCoeff_two_eq_trig,
    show 2 * Real.pi * (1 / 2 : ℝ) / 3 = Real.pi / 3 by ring,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

/-- **Partition-of-unity identity for `kCoeff`**: `k_{α,0} + k_{α,1} + k_{α,2} = 1` for every
`α : ℝ`. -/
theorem sum_kCoeff_eq_one (α : ℝ) :
    kCoeff α 0 + kCoeff α 1 + kCoeff α 2 = 1 := by
  rw [kCoeff_zero_eq_trig, kCoeff_one_eq_trig, kCoeff_two_eq_trig]; ring

/-- First quadratic identity `k_{α,0} ^ 2 - k_{α,1} * k_{α,2} = k_{α,0}`. -/
theorem kCoeff_zero_sq_sub_mul (α : ℝ) :
    kCoeff α 0 ^ 2 - kCoeff α 1 * kCoeff α 2 = kCoeff α 0 := by
  rw [kCoeff_zero_eq_trig, kCoeff_one_eq_trig, kCoeff_two_eq_trig]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * α / 3),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Second quadratic identity `k_{α,1} ^ 2 - k_{α,0} * k_{α,2} = k_{α,1}`. -/
theorem kCoeff_one_sq_sub_mul (α : ℝ) :
    kCoeff α 1 ^ 2 - kCoeff α 0 * kCoeff α 2 = kCoeff α 1 := by
  rw [kCoeff_zero_eq_trig, kCoeff_one_eq_trig, kCoeff_two_eq_trig]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * α / 3),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Third quadratic identity `k_{α,2} ^ 2 - k_{α,0} * k_{α,1} = k_{α,2}`. -/
theorem kCoeff_two_sq_sub_mul (α : ℝ) :
    kCoeff α 2 ^ 2 - kCoeff α 0 * kCoeff α 1 = kCoeff α 2 := by
  rw [kCoeff_zero_eq_trig, kCoeff_one_eq_trig, kCoeff_two_eq_trig]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * α / 3),
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- **Quadratic system for `kCoeff`**: for all `α : ℝ`, each `k_{α, j} ^ 2` minus the product of
the other two coefficients equals `k_{α, j}`. -/
theorem kCoeff_sq_sub_mul (α : ℝ) :
    kCoeff α 0 ^ 2 - kCoeff α 1 * kCoeff α 2 = kCoeff α 0 ∧
      kCoeff α 1 ^ 2 - kCoeff α 0 * kCoeff α 2 = kCoeff α 1 ∧
      kCoeff α 2 ^ 2 - kCoeff α 0 * kCoeff α 1 = kCoeff α 2 :=
  ⟨kCoeff_zero_sq_sub_mul α, kCoeff_one_sq_sub_mul α, kCoeff_two_sq_sub_mul α⟩

/-- Signed circulant `3 × 3` matrix built from `kCoeff α j`. -/
def signedCirculantKCoeff (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-kCoeff α 0, kCoeff α 2, -kCoeff α 1],
    ![kCoeff α 1, -kCoeff α 0, kCoeff α 2],
    ![-kCoeff α 2, kCoeff α 1, -kCoeff α 0]]

/-- Unfolding identity for `signedCirculantKCoeff`. -/
theorem signedCirculantKCoeff_def (α : ℝ) :
    signedCirculantKCoeff α =
      Matrix.of ![![-kCoeff α 0, kCoeff α 2, -kCoeff α 1],
        ![kCoeff α 1, -kCoeff α 0, kCoeff α 2],
        ![-kCoeff α 2, kCoeff α 1, -kCoeff α 0]] := by
  rw [signedCirculantKCoeff]

/-- **Repaired determinant identity for `signedCirculantKCoeff`**: for every `α : ℝ`,
`(signedCirculantKCoeff α).det = -1`. -/
@[simp, grind =]
theorem det_signedCirculantKCoeff_eq_neg_one (α : ℝ) :
    (signedCirculantKCoeff α).det = -1 := by
  rw [Matrix.det_fin_three]
  simp only [signedCirculantKCoeff, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sum_kCoeff_eq_one α, kCoeff_zero_sq_sub_mul α, kCoeff_one_sq_sub_mul α,
    kCoeff_two_sq_sub_mul α, sq_nonneg (kCoeff α 0 + kCoeff α 1 + kCoeff α 2)]

/-- For every `α : ℝ`, `(signedCirculantKCoeff α).det ≠ 1`, refuting the printed sign `= 1`. -/
theorem det_signedCirculantKCoeff_ne_one (α : ℝ) :
    (signedCirculantKCoeff α).det ≠ 1 := by
  rw [det_signedCirculantKCoeff_eq_neg_one]
  norm_num

/-- Signed group law for `signedCirculantKCoeff`: multiplying at exponents `α` and `γ` yields
`-signedCirculantKCoeff (α + γ)`. -/
theorem mul_signedCirculantKCoeff (α γ : ℝ) :
    signedCirculantKCoeff α * signedCirculantKCoeff γ = -signedCirculantKCoeff (α + γ) := by
  have hang : 2 * Real.pi * (α + γ) / 3 = 2 * Real.pi * α / 3 + 2 * Real.pi * γ / 3 := by ring
  have hcos := Real.cos_add (2 * Real.pi * α / 3) (2 * Real.pi * γ / 3)
  have hsin := Real.sin_add (2 * Real.pi * α / 3) (2 * Real.pi * γ / 3)
  have hr : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set ca : ℝ := Real.cos (2 * Real.pi * α / 3)
  set sa : ℝ := Real.sin (2 * Real.pi * α / 3)
  set cg : ℝ := Real.cos (2 * Real.pi * γ / 3)
  set sg : ℝ := Real.sin (2 * Real.pi * γ / 3)
  have hdiag :
      kCoeff α 0 * kCoeff γ 0 + kCoeff α 2 * kCoeff γ 1 + kCoeff α 1 * kCoeff γ 2 =
        kCoeff (α + γ) 0 := by
    rw [kCoeff_zero_eq_trig α, kCoeff_one_eq_trig α, kCoeff_two_eq_trig α,
      kCoeff_zero_eq_trig γ, kCoeff_one_eq_trig γ, kCoeff_two_eq_trig γ,
      kCoeff_zero_eq_trig (α + γ), hang, hcos]
    linear_combination (-2 * sa * sg / 9) * hr
  have hsup :
      -kCoeff α 0 * kCoeff γ 2 - kCoeff α 2 * kCoeff γ 0 - kCoeff α 1 * kCoeff γ 1 =
        -kCoeff (α + γ) 2 := by
    rw [kCoeff_zero_eq_trig α, kCoeff_one_eq_trig α, kCoeff_two_eq_trig α,
      kCoeff_zero_eq_trig γ, kCoeff_one_eq_trig γ, kCoeff_two_eq_trig γ,
      kCoeff_two_eq_trig (α + γ), hang, hcos, hsin]
    linear_combination (-sa * sg / 9) * hr
  have hsub :
      -kCoeff α 0 * kCoeff γ 1 - kCoeff α 2 * kCoeff γ 2 - kCoeff α 1 * kCoeff γ 0 =
        -kCoeff (α + γ) 1 := by
    rw [kCoeff_zero_eq_trig α, kCoeff_one_eq_trig α, kCoeff_two_eq_trig α,
      kCoeff_zero_eq_trig γ, kCoeff_one_eq_trig γ, kCoeff_two_eq_trig γ,
      kCoeff_one_eq_trig (α + γ), hang, hcos, hsin]
    linear_combination (-sa * sg / 9) * hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [signedCirculantKCoeff, Matrix.mul_apply, Fin.sum_univ_three, Matrix.neg_apply,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    linarith

/-- Repaired third-order fractional branch matrix with similarity-consistent off-diagonal scaling
`β ^ ((α + (i - j)) / 3)`. -/
def thirdOrderFracMatrix (β α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-kCoeff α 0 * β ^ (α / 3), kCoeff α 2 * β ^ ((α - 1) / 3),
      -kCoeff α 1 * β ^ ((α - 2) / 3)],
    ![kCoeff α 1 * β ^ ((α + 1) / 3), -kCoeff α 0 * β ^ (α / 3),
      kCoeff α 2 * β ^ ((α - 1) / 3)],
    ![-kCoeff α 2 * β ^ ((α + 2) / 3), kCoeff α 1 * β ^ ((α + 1) / 3),
      -kCoeff α 0 * β ^ (α / 3)]]

/-- Unfolding identity for `thirdOrderFracMatrix`. -/
theorem thirdOrderFracMatrix_def (β α : ℝ) :
    thirdOrderFracMatrix β α =
      Matrix.of ![![-kCoeff α 0 * β ^ (α / 3), kCoeff α 2 * β ^ ((α - 1) / 3),
          -kCoeff α 1 * β ^ ((α - 2) / 3)],
        ![kCoeff α 1 * β ^ ((α + 1) / 3), -kCoeff α 0 * β ^ (α / 3),
          kCoeff α 2 * β ^ ((α - 1) / 3)],
        ![-kCoeff α 2 * β ^ ((α + 2) / 3), kCoeff α 1 * β ^ ((α + 1) / 3),
          -kCoeff α 0 * β ^ (α / 3)]] := by
  rw [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_zero_zero (β α : ℝ) :
    thirdOrderFracMatrix β α 0 0 = -kCoeff α 0 * β ^ (α / 3) := by simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_zero_one (β α : ℝ) :
    thirdOrderFracMatrix β α 0 1 = kCoeff α 2 * β ^ ((α - 1) / 3) := by simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_zero_two (β α : ℝ) :
    thirdOrderFracMatrix β α 0 2 = -kCoeff α 1 * β ^ ((α - 2) / 3) := by
  simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_one_zero (β α : ℝ) :
    thirdOrderFracMatrix β α 1 0 = kCoeff α 1 * β ^ ((α + 1) / 3) := by simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_one_one (β α : ℝ) :
    thirdOrderFracMatrix β α 1 1 = -kCoeff α 0 * β ^ (α / 3) := by simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_one_two (β α : ℝ) :
    thirdOrderFracMatrix β α 1 2 = kCoeff α 2 * β ^ ((α - 1) / 3) := by simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_two_zero (β α : ℝ) :
    thirdOrderFracMatrix β α 2 0 = -kCoeff α 2 * β ^ ((α + 2) / 3) := by
  simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_two_one (β α : ℝ) :
    thirdOrderFracMatrix β α 2 1 = kCoeff α 1 * β ^ ((α + 1) / 3) := by simp [thirdOrderFracMatrix]

@[simp, grind =]
theorem thirdOrderFracMatrix_two_two (β α : ℝ) :
    thirdOrderFracMatrix β α 2 2 = -kCoeff α 0 * β ^ (α / 3) := by simp [thirdOrderFracMatrix]

private lemma thirdOrderFracMatrix_eq_conj {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    thirdOrderFracMatrix β α =
      β ^ (α / 3) •
        (Matrix.diagonal ![1, β ^ (1 / 3 : ℝ), β ^ (2 / 3 : ℝ)] *
          signedCirculantKCoeff α *
          Matrix.diagonal ![1, β ^ (-1 / 3 : ℝ), β ^ (-2 / 3 : ℝ)]) := by
  have rpow_add3 (x y z : ℝ) : β ^ x * (β ^ y * β ^ z) = β ^ (x + y + z) := by
    rw [← Real.rpow_add hβ, ← Real.rpow_add hβ, add_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [thirdOrderFracMatrix, signedCirculantKCoeff, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, add_zero,
      zero_add, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  · ring
  · calc
      kCoeff α 2 * β ^ ((α - 1) / 3) =
          kCoeff α 2 * (β ^ (α / 3) * (β ^ (0 : ℝ) * β ^ (-1 / 3 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (1 * kCoeff α 2 * β ^ (-1 / 3 : ℝ)) := by rw [Real.rpow_zero]; ring
  · calc
      -kCoeff α 1 * β ^ ((α - 2) / 3) =
          -kCoeff α 1 * (β ^ (α / 3) * (β ^ (0 : ℝ) * β ^ (-2 / 3 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (1 * -kCoeff α 1 * β ^ (-2 / 3 : ℝ)) := by rw [Real.rpow_zero]; ring
  · calc
      kCoeff α 1 * β ^ ((α + 1) / 3) =
          kCoeff α 1 * (β ^ (α / 3) * (β ^ (1 / 3 : ℝ) * β ^ (0 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (β ^ (1 / 3 : ℝ) * kCoeff α 1 * 1) := by rw [Real.rpow_zero]; ring
  · calc
      -kCoeff α 0 * β ^ (α / 3) =
          -kCoeff α 0 * (β ^ (α / 3) * (β ^ (1 / 3 : ℝ) * β ^ (-1 / 3 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (β ^ (1 / 3 : ℝ) * -kCoeff α 0 * β ^ (-1 / 3 : ℝ)) := by ring
  · calc
      kCoeff α 2 * β ^ ((α - 1) / 3) =
          kCoeff α 2 * (β ^ (α / 3) * (β ^ (1 / 3 : ℝ) * β ^ (-2 / 3 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (β ^ (1 / 3 : ℝ) * kCoeff α 2 * β ^ (-2 / 3 : ℝ)) := by ring
  · calc
      -kCoeff α 2 * β ^ ((α + 2) / 3) =
          -kCoeff α 2 * (β ^ (α / 3) * (β ^ (2 / 3 : ℝ) * β ^ (0 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (β ^ (2 / 3 : ℝ) * -kCoeff α 2 * 1) := by rw [Real.rpow_zero]; ring
  · calc
      kCoeff α 1 * β ^ ((α + 1) / 3) =
          kCoeff α 1 * (β ^ (α / 3) * (β ^ (2 / 3 : ℝ) * β ^ (-1 / 3 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (β ^ (2 / 3 : ℝ) * kCoeff α 1 * β ^ (-1 / 3 : ℝ)) := by ring
  · calc
      -kCoeff α 0 * β ^ (α / 3) =
          -kCoeff α 0 * (β ^ (α / 3) * (β ^ (2 / 3 : ℝ) * β ^ (-2 / 3 : ℝ))) := by
        rw [rpow_add3]; ring_nf
      _ = β ^ (α / 3) * (β ^ (2 / 3 : ℝ) * -kCoeff α 0 * β ^ (-2 / 3 : ℝ)) := by ring

private lemma thirdOrderScale_inv_mul {β : ℝ} (hβ : 0 < β) :
    Matrix.diagonal ![1, β ^ (-1 / 3 : ℝ), β ^ (-2 / 3 : ℝ)] *
        Matrix.diagonal ![1, β ^ (1 / 3 : ℝ), β ^ (2 / 3 : ℝ)] =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin 3) (α := ℝ) with i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← Real.rpow_add hβ]
    norm_num
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← Real.rpow_add hβ]
    norm_num

/-- Multiplicative branch law for `thirdOrderFracMatrix` when `β > 0`:
`thirdOrderFracMatrix β α * thirdOrderFracMatrix β γ = -thirdOrderFracMatrix β (α + γ)`. -/
theorem mul_thirdOrderFracMatrix {β : ℝ} (hβ : 0 < β) (α γ : ℝ) :
    thirdOrderFracMatrix β α * thirdOrderFracMatrix β γ = -thirdOrderFracMatrix β (α + γ) := by
  rw [thirdOrderFracMatrix_eq_conj hβ α, thirdOrderFracMatrix_eq_conj hβ γ,
    thirdOrderFracMatrix_eq_conj hβ (α + γ)]
  set S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, β ^ (1 / 3 : ℝ), β ^ (2 / 3 : ℝ)]
  set Sinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![1, β ^ (-1 / 3 : ℝ), β ^ (-2 / 3 : ℝ)]
  have hS : Sinv * S = 1 := thirdOrderScale_inv_mul hβ
  have hpow : β ^ (α / 3) * β ^ (γ / 3) = β ^ ((α + γ) / 3) := by
    rw [← Real.rpow_add hβ, add_div]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpow]
  have hprod :
      (S * signedCirculantKCoeff α * Sinv) * (S * signedCirculantKCoeff γ * Sinv) =
        -(S * signedCirculantKCoeff (α + γ) * Sinv) := by
    calc
      (S * signedCirculantKCoeff α * Sinv) * (S * signedCirculantKCoeff γ * Sinv)
          = S * signedCirculantKCoeff α * (Sinv * (S * (signedCirculantKCoeff γ * Sinv))) := by
            simp only [Matrix.mul_assoc]
      _ = S * signedCirculantKCoeff α * ((Sinv * S) * (signedCirculantKCoeff γ * Sinv)) := by
            rw [Matrix.mul_assoc Sinv S]
      _ = S * (signedCirculantKCoeff α * signedCirculantKCoeff γ) * Sinv := by
            rw [hS, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = -(S * signedCirculantKCoeff (α + γ) * Sinv) := by
            rw [mul_signedCirculantKCoeff, mul_neg, neg_mul]
  rw [hprod, smul_neg]

/-- Trace of `thirdOrderFracMatrix β α`. -/
@[simp, grind =]
theorem trace_thirdOrderFracMatrix (β α : ℝ) :
    (thirdOrderFracMatrix β α).trace =
      -(2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (α / 3) := by
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
    thirdOrderFracMatrix_zero_zero, thirdOrderFracMatrix_one_one, thirdOrderFracMatrix_two_two,
    kCoeff_zero_eq_trig]
  ring

/-- Second characteristic-polynomial invariant `(1 / 2) * (tr(M)^2 - tr(M^2))` of
`thirdOrderFracMatrix β α` for `β > 0`. -/
@[grind =]
theorem secondInvariant_thirdOrderFracMatrix {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    (1 / 2 : ℝ) *
        ((thirdOrderFracMatrix β α).trace ^ 2 - (thirdOrderFracMatrix β α ^ 2).trace) =
      (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (2 * α / 3) := by
  have hsq : thirdOrderFracMatrix β α ^ 2 = -thirdOrderFracMatrix β (α + α) := by
    rw [sq, mul_thirdOrderFracMatrix hβ]
  have hpow : (β ^ (α / 3)) ^ 2 = β ^ (2 * α / 3) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hβ.le]
    ring_nf
  have hpow' : β ^ ((α + α) / 3) = β ^ (2 * α / 3) := by ring_nf
  have hdub :
      Real.cos (2 * Real.pi * (α + α) / 3) = 2 * Real.cos (2 * Real.pi * α / 3) ^ 2 - 1 := by
    rw [show 2 * Real.pi * (α + α) / 3 = 2 * (2 * Real.pi * α / 3) by ring, Real.cos_two_mul]
  rw [hsq, Matrix.trace_neg, trace_thirdOrderFracMatrix, trace_thirdOrderFracMatrix, hpow', hdub]
  calc
    (1 / 2 : ℝ) *
        ((-(2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (α / 3)) ^ 2 -
          -(-(2 * (2 * Real.cos (2 * Real.pi * α / 3) ^ 2 - 1) + 1) * β ^ (2 * α / 3)))
        = (1 / 2 : ℝ) *
            ((2 * Real.cos (2 * Real.pi * α / 3) + 1) ^ 2 * (β ^ (α / 3)) ^ 2 -
              (4 * Real.cos (2 * Real.pi * α / 3) ^ 2 - 1) * β ^ (2 * α / 3)) := by ring
    _ = (2 * Real.cos (2 * Real.pi * α / 3) + 1) * β ^ (2 * α / 3) := by rw [hpow]; ring

/-- Determinant of `thirdOrderFracMatrix β α` for `β > 0`. -/
@[simp, grind =]
theorem det_thirdOrderFracMatrix {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    (thirdOrderFracMatrix β α).det = -β ^ α := by
  rw [thirdOrderFracMatrix_eq_conj hβ α, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_mul, det_signedCirculantKCoeff_eq_neg_one]
  have hSdet :
      (Matrix.diagonal ![1, β ^ (1 / 3 : ℝ), β ^ (2 / 3 : ℝ)]).det *
        (Matrix.diagonal ![1, β ^ (-1 / 3 : ℝ), β ^ (-2 / 3 : ℝ)]).det = 1 := by
    rw [mul_comm, ← Matrix.det_mul, thirdOrderScale_inv_mul hβ, Matrix.det_one]
  have hpow : (β ^ (α / 3)) ^ 3 = β ^ α := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hβ.le]; ring_nf
  calc
    (β ^ (α / 3)) ^ 3 *
        ((Matrix.diagonal ![1, β ^ (1 / 3 : ℝ), β ^ (2 / 3 : ℝ)]).det * -1 *
          (Matrix.diagonal ![1, β ^ (-1 / 3 : ℝ), β ^ (-2 / 3 : ℝ)]).det)
        = -(β ^ (α / 3)) ^ 3 *
            ((Matrix.diagonal ![1, β ^ (1 / 3 : ℝ), β ^ (2 / 3 : ℝ)]).det *
              (Matrix.diagonal ![1, β ^ (-1 / 3 : ℝ), β ^ (-2 / 3 : ℝ)]).det) := by ring
    _ = -β ^ α := by rw [hSdet, hpow, mul_one]

/-- At `α = 1`, `thirdOrderFracMatrix β 1` recovers `thirdOrderMatrix β`. -/
@[simp, grind =]
theorem thirdOrderFracMatrix_one (β : ℝ) :
    thirdOrderFracMatrix β 1 = thirdOrderMatrix β := by
  obtain ⟨hk0, hk1, hk2⟩ := kCoeff_one_first
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [thirdOrderFracMatrix, thirdOrderMatrix, hk0, hk1, hk2,
      show ((1 : ℝ) + 2) / 3 = 1 by norm_num]

/-- For `β > 0`, `thirdOrderFracMatrix β (1 / 3)` is an exact real cube root of
`thirdOrderMatrix β`. -/
theorem thirdOrderFracMatrix_one_third_cubed {β : ℝ} (hβ : 0 < β) :
    thirdOrderFracMatrix β (1 / 3) ^ 3 = thirdOrderMatrix β := by
  rw [pow_three, mul_thirdOrderFracMatrix hβ, mul_neg, mul_thirdOrderFracMatrix hβ, neg_neg,
    show (1 / 3 : ℝ) + (1 / 3 + 1 / 3) = 1 by norm_num, thirdOrderFracMatrix_one]

/-- The third-order fractional matrix display with the off-diagonal `β`-exponents printed in the
source (`(α - 2) / 3`, `(α + 1) / 3`, `(α + 4) / 3`, `(α + 1) / 3`). -/
def printedThirdOrderFracMatrix (β α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-kCoeff α 0 * β ^ (α / 3), kCoeff α 2 * β ^ ((α - 2) / 3),
      -kCoeff α 1 * β ^ ((α + 1) / 3)],
    ![kCoeff α 1 * β ^ ((α + 4) / 3), -kCoeff α 0 * β ^ (α / 3),
      kCoeff α 2 * β ^ ((α - 2) / 3)],
    ![-kCoeff α 2 * β ^ ((α + 1) / 3), kCoeff α 1 * β ^ ((α + 4) / 3),
      -kCoeff α 0 * β ^ (α / 3)]]

/-- Unfolding identity for `printedThirdOrderFracMatrix`. -/
theorem printedThirdOrderFracMatrix_def (β α : ℝ) :
    printedThirdOrderFracMatrix β α =
      Matrix.of ![![-kCoeff α 0 * β ^ (α / 3), kCoeff α 2 * β ^ ((α - 2) / 3),
          -kCoeff α 1 * β ^ ((α + 1) / 3)],
        ![kCoeff α 1 * β ^ ((α + 4) / 3), -kCoeff α 0 * β ^ (α / 3),
          kCoeff α 2 * β ^ ((α - 2) / 3)],
        ![-kCoeff α 2 * β ^ ((α + 1) / 3), kCoeff α 1 * β ^ ((α + 4) / 3),
          -kCoeff α 0 * β ^ (α / 3)]] := by
  rw [printedThirdOrderFracMatrix]

/-- Counterexample showing that at `β = 8 > 0` and `α = 1 / 3`, the printed matrix
`printedThirdOrderFracMatrix 8 (1 / 3)` does not cube to `thirdOrderMatrix 8`. -/
theorem printedThirdOrderFracMatrix_cube_ne :
    printedThirdOrderFracMatrix 8 (1 / 3) ^ 3 ≠ thirdOrderMatrix 8 := by
  intro hEq
  have h00 : (printedThirdOrderFracMatrix 8 (1 / 3) ^ 3) 0 0 = thirdOrderMatrix 8 0 0 :=
    congr_fun (congr_fun hEq 0) 0
  rw [thirdOrderMatrix_zero_zero] at h00
  have h8_eq (x : ℝ) : (8 : ℝ) ^ x = (2 : ℝ) ^ (3 * x) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  set s : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hs_cubed : s ^ 3 = 2 := by
    dsimp only [s]
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hp0 : (8 : ℝ) ^ ((1 / 3 : ℝ) / 3) = s := by rw [h8_eq]; dsimp only [s]; ring_nf
  have hp_sub2 : (8 : ℝ) ^ (((1 / 3 : ℝ) - 2) / 3) = (1 / 4 : ℝ) * s := by
    rw [h8_eq, show (3 : ℝ) * ((1 / 3 - 2) / 3) = -2 + 1 / 3 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num [s]
  have hp_add1 : (8 : ℝ) ^ (((1 / 3 : ℝ) + 1) / 3) = 2 * s := by
    rw [h8_eq, show (3 : ℝ) * ((1 / 3 + 1) / 3) = 1 + 1 / 3 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num [s]
  have hp_add4 : (8 : ℝ) ^ (((1 / 3 : ℝ) + 4) / 3) = 16 * s := by
    rw [h8_eq, show (3 : ℝ) * ((1 / 3 + 4) / 3) = 4 + 1 / 3 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num [s]
  set k0 : ℝ := kCoeff (1 / 3) 0
  set k1 : ℝ := kCoeff (1 / 3) 1
  set k2 : ℝ := kCoeff (1 / 3) 2
  have hentry :
      (printedThirdOrderFracMatrix 8 (1 / 3) ^ 3) 0 0 =
        2 * (-k0 ^ 3 - (1 / 8 : ℝ) * k2 ^ 3 - 512 * k1 ^ 3 - 24 * k0 * k1 * k2) := by
    rw [pow_three]
    simp only [printedThirdOrderFracMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hp0, hp_sub2, hp_add1, hp_add4, k0, k1, k2]
    linear_combination (-k0 ^ 3 - (1 / 8 : ℝ) * k2 ^ 3 - 512 * k1 ^ 3 - 24 * k0 * k1 * k2) *
      hs_cubed
  have hk0_bounds : 0 < k0 ∧ k0 ≤ 1 := by
    dsimp only [k0]; rw [kCoeff_zero_eq_trig]
    have hpos : 0 < Real.cos (2 * Real.pi * (1 / 3 : ℝ) / 3) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact ⟨by linarith, by linarith [Real.cos_le_one (2 * Real.pi * (1 / 3 : ℝ) / 3)]⟩
  have hk2_bounds : 0 < k2 ∧ k2 ≤ 1 := by
    dsimp only [k2, kCoeff]; simp only [Fin.val_two, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (1 / 3 + 2) / 3 = -(4 * Real.pi / 9) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]
    have hpos : 0 < Real.cos (4 * Real.pi / 9) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact ⟨by linarith, by linarith [Real.cos_le_one (4 * Real.pi / 9)]⟩
  have hk1_lt : k1 < -1 / 5 := by
    dsimp only [k1, kCoeff]; simp only [Fin.val_one, Nat.cast_one]
    have hcos_lt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 9) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_six] at hcos_lt
    have hsqrt3 : (8 / 5 : ℝ) < Real.sqrt 3 := by
      have hsq : ((8 / 5 : ℝ)) ^ 2 < (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    rw [show 2 * Real.pi * (1 / 3 + 1) / 3 = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
    linarith
  have hk0_cube : k0 ^ 3 ≤ 1 := by nlinarith [hk0_bounds.1, hk0_bounds.2, sq_nonneg k0]
  have hk2_cube : k2 ^ 3 ≤ 1 := by nlinarith [hk2_bounds.1, hk2_bounds.2, sq_nonneg k2]
  have hk1_cube : (-k1) ^ 3 > 1 / 125 := by
    have hu : 1 / 5 < -k1 := by linarith
    have hu2 : 1 / 25 < (-k1) ^ 2 := by nlinarith
    nlinarith
  have hprod_pos : 0 < -24 * k0 * k1 * k2 := by
    have hk02 : 0 < k0 * k2 := mul_pos hk0_bounds.1 hk2_bounds.1
    nlinarith
  rw [hentry] at h00
  linarith

end ThirdOrderFractionalPower

end Papers.arxiv_2210_01976
