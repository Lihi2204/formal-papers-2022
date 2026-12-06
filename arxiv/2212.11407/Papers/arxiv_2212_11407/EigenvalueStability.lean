module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gustaaf B. Jacobs, Hareshram Natarajan,
Pavel Popov, and David A. Kopriva, "Analysis of an Explicit, High-Order Semi-Lagrangian Nodal
Method", arXiv:2212.11407 (v1), https://arxiv.org/abs/2212.11407. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11407.SpectralStability
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits

/-!
# $P = 2$ Periodic and Zero-Neighbor Amplification Eigenvalue Analysis

This module formalizes in Lean with standard Lean axioms the Section 3.3.3 ($P = 2$) periodic and
zero-neighbor amplification eigenvalue theory, Figure 5 (`Lambda1.pdf`–`Lambda4.pdf`) regime
analysis, and related errata resolutions from Gustaaf B. Jacobs, Hareshram Natarajan, Pavel Popov,
and David A. Kopriva, *Analysis of an Explicit, High-Order Semi-Lagrangian Nodal Method*
(`arXiv:2212.11407v1`).

## Main declarations

- **$P = 2$ periodic amplification spectrum & Erratum #5b**:
  `charpoly_slPeriodicAmpMatrix_two`, `det_slPeriodicAmpMatrix_two`,
  `hasEigenvalue_one_slPeriodicAmpMatrix_two`,
  `slPeriodicAmpMatrix_two_complex_conjugate_yet_stable`,
  `slPeriodicAmpMatrix_two_unstable_omega_three`, `charpoly_slPrintedPeriodicAmpMatrix_two`,
  `slPrintedPeriodicAmpMatrix_two_printedFormula_erratum`.
- **$P = 2$ zero-neighbor spectrum & Figure 5 (`Lambda1`–`Lambda4`) analysis**:
  `slThreeRealUnitDiskSpectrum`, `slConjPairUnitDiskSpectrum`,
  `slThreeRealUnitDiskSpectrum_of_cubic`, `slConjPairUnitDiskSpectrum_of_cubic`,
  `slPrintedZeroNeighborAmpMatrix`, `charpoly_slZeroNeighborAmpMatrix_two_dt_zero`,
  `charpoly_slZeroNeighborAmpMatrix_two_uniform`,
  `charpoly_slZeroNeighborAmpMatrix_two_chebyshev`,
  `slZeroNeighborAmpMatrix_two_complex_conjugate_yet_stable`,
  `slZeroNeighborAmpMatrix_two_chebyshev_regime`,
  `charpoly_slPrintedZeroNeighborAmpMatrix_two_dt_zero`,
  `charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform`,
  `charpoly_slPrintedZeroNeighborAmpMatrix_two_chebyshev`,
  `slLiteralPrintedZeroNeighborAmpMatrix_two_erratum`,
  `slPrintedZeroNeighborAmpMatrix_two_uniform_regime`,
  `slPrintedZeroNeighborAmpMatrix_two_chebyshev_regime`.

## Source correspondence

- `lf_generalspacing_Norder.tex` (`arXiv:2212.11407v1`, Sec. 3.3.3,
  lines 704–736, and Figure 5 `Lambda1.pdf`–`Lambda4.pdf`): $P = 2$ periodic and zero-neighbor
  amplification spectra and uniform vs. Chebyshev branch merging.

## Formalization Notes

- `lf_generalspacing_Norder.tex` lines 709–716 print eigenvalues
  $[-(\alpha^2 - 16\omega)/(\alpha^2 + 16), -1, -1]$ from the negated matrix
  `slPrintedPeriodicAmpMatrix` (whose exact eigenvalues at $a = 1$ are
  $-1, -1, -(4\alpha^2 + \omega\,\Delta t/\Delta x)/(4\alpha^2 + 1)$ by
  `charpoly_slPrintedPeriodicAmpMatrix_two`) and claim that complex-conjugate eigenvalues imply
  instability; the repaired `slPeriodicAmpMatrix` has eigenvalues
  $\{1, \mu_+, \mu_-\}$ with $\mu_+\mu_- = 4\alpha^2 / (4\alpha^2 + 1) \in (0, 1)$, and at
  $\alpha = 1/4$, $\Delta t / \Delta x = 1/2$, $\omega = 1$ has non-real complex conjugates with
  every eigenvalue inside the unit disk (`slPeriodicAmpMatrix_two_complex_conjugate_yet_stable`).
- `lf_generalspacing_Norder.tex` lines 718–736 and Figure 5 (`Lambda1.pdf`–`Lambda4.pdf`) plot
  `slPrintedZeroNeighborAmpMatrix` (carrying the extraneous minus sign and swapped face rows
  relative to Eq. (121) (`lf_generalspacing_Norder.tex` lines 256–258) and
  `slZeroNeighborAmpMatrix`), yielding $dt = 0$ eigenvalues $\{-1, 1/5, -18/35\}$ (uniform) and
  $\{-1, -1/7, -2/3\}$ (Chebyshev), whereas literal Eq. (121) (lines 256–258) at
  $dt = 0, a = 1, \alpha = 1/4$ gives $\{-1, -18/35, -3/5\}$
  (`slLiteralPrintedZeroNeighborAmpMatrix_two_erratum`) and the repaired `slZeroNeighborAmpMatrix`
  has strictly positive $dt = 0$ eigenvalues $\{1, 3/5, 18/35\}$ and $\{1, 5/7, 2/3\}$, while
  still admitting complex-conjugate eigenvalues inside the open unit disk
  (`slZeroNeighborAmpMatrix_two_complex_conjugate_yet_stable`).
-/

public section

open scoped Matrix Polynomial
noncomputable section
namespace Papers.arxiv_2212_11407
open NumericalAnalysis

section PeriodicAndZeroNeighborP2Eigenvalues

private lemma charpoly_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly = Polynomial.X ^ 3 - Polynomial.C (M 0 0 + M 1 1 + M 2 2) * Polynomial.X ^ 2 +
      Polynomial.C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * Polynomial.X -
      Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
    Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub]
  ring

private lemma mat3_ext {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private def slNormalMatrixUnitInvEvenP2 (a2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d02 := 3 / 8 - 2 * a2 + 6 * a2 ^ 2
  let d11 := 1 / 2 + 2 * a2
  !![(1 / 8 + 2 * a2 ^ 2) / d02, 0, -(1 / 2 + 2 * a2) / d02;
     0, 1 / d11, 0;
     -(1 / 2 + 2 * a2) / d02, 0, 5 / d02]

private lemma p2_den02_pos_even (a2 : ℝ) : 0 < 3 / 8 - 2 * a2 + 6 * a2 ^ 2 := by
  have h : 3 / 8 - 2 * a2 + 6 * a2 ^ 2 = 6 * (a2 - 1 / 6) ^ 2 + 5 / 24 := by ring
  rw [h]; positivity

private lemma slNormalMatrix_unit_mul_inv_P2 (alpha : ℝ) :
    slNormalMatrix (slExtendedNodes (-1 / 2) ![-alpha, 0, alpha] (1 / 2)) *
        slNormalMatrixUnitInvEvenP2 (alpha ^ 2) =
      1 := by
  have h02 := (p2_den02_pos_even (alpha ^ 2)).ne'
  have h11 : 1 / 2 + 2 * alpha ^ 2 ≠ 0 := by positivity
  let N := slNormalMatrix (slExtendedNodes (-1 / 2) ![-alpha, 0, alpha] (1 / 2))
  let A := slNormalMatrixUnitInvEvenP2 (alpha ^ 2)
  have hA00 : A 0 0 =
      (1 / 8 + 2 * (alpha ^ 2) ^ 2) / (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) := rfl
  have hA02 : A 0 2 =
      -(1 / 2 + 2 * alpha ^ 2) / (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) := rfl
  have hA11 : A 1 1 = 1 / (1 / 2 + 2 * alpha ^ 2) := rfl
  have hA20 : A 2 0 =
      -(1 / 2 + 2 * alpha ^ 2) / (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) := rfl
  have hA22 : A 2 2 = 5 / (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) := rfl
  have hA01 : A 0 1 = 0 := rfl; have hA10 : A 1 0 = 0 := rfl
  have hA12 : A 1 2 = 0 := rfl; have hA21 : A 2 1 = 0 := rfl
  have hN : ∀ r m : Fin 3, N r m = (-1 / 2 : ℝ) ^ ((r : ℕ) + (m : ℕ)) +
      (-alpha) ^ ((r : ℕ) + (m : ℕ)) + (0 : ℝ) ^ ((r : ℕ) + (m : ℕ)) +
      alpha ^ ((r : ℕ) + (m : ℕ)) + (1 / 2 : ℝ) ^ ((r : ℕ) + (m : ℕ)) := fun r m ↦ by
    simp only [N, slNormalMatrix_apply, sum_fin_slExtended (P := 2), slExtendedNodes_left,
      slExtendedNodes_interior, slExtendedNodes_right]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  change N * A = 1
  refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three]
     first | rw [hN 0 0, hN 0 1, hN 0 2] | rw [hN 1 0, hN 1 1, hN 1 2] | rw [hN 2 0, hN 2 1, hN 2 2]
     first | rw [hA00, hA10, hA20] | rw [hA01, hA11, hA21] | rw [hA02, hA12, hA22]
     norm_num [Matrix.one_apply])
  all_goals first
    | (left; ring)
    | (generalize hD02 : (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) = D02
       generalize hD11 : (1 / 2 + 2 * alpha ^ 2) = D11
       have hD02_ne : D02 ≠ 0 := hD02 ▸ h02; have hD11_ne : D11 ≠ 0 := hD11 ▸ h11
       field_simp [hD02_ne, hD11_ne]; first | (rw [← hD02]; ring) | (rw [← hD11]; ring))

private lemma symm_nodes_three_inj {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0) :
    Function.Injective ![-alpha * dx, 0, alpha * dx] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; simp at hij; first | exact hij.elim halpha hdx |
      exact mul_ne_zero halpha hdx (by linarith))

private def slAmpTemplateP2 (alpha a dt dx w0L w0R w4L w4R sgn : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let xi := ![-alpha * dx, 0, alpha * dx]
  sgn • (slElemProjMatrix dx xi * Matrix.of fun (s : Fin 5) (j : Fin 3) ↦
    if s.1 = 0 then
      w0L * slFaceEvalRow 1 (-dx / 2) (a * dt) xi j +
        w0R * slFaceEvalRow 1 (dx / 2) (a * dt) xi j
    else if h : s.1 < 4 then
      (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
    else
      w4L * slFaceEvalRow 1 (-dx / 2) (a * dt) xi j +
        w4R * slFaceEvalRow 1 (dx / 2) (a * dt) xi j)

private def slAmpUnitMomentEvenP2 (a2 r w0L w0R w4L w4R : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![w0L + w0R + 3 + w4L + w4R,
     w0L * (-1 / 2 - r) + w0R * (1 / 2 - r) - 3 * r + w4L * (-1 / 2 - r) + w4R * (1 / 2 - r),
     w0L * (-1 / 2 - r) ^ 2 + w0R * (1 / 2 - r) ^ 2 + (2 * a2 + 3 * r ^ 2) +
       w4L * (-1 / 2 - r) ^ 2 + w4R * (1 / 2 - r) ^ 2;
     (-1 / 2) * (w0L + w0R) + (1 / 2) * (w4L + w4R),
     (-1 / 2) * (w0L * (-1 / 2 - r) + w0R * (1 / 2 - r)) + 2 * a2 +
       (1 / 2) * (w4L * (-1 / 2 - r) + w4R * (1 / 2 - r)),
     (-1 / 2) * (w0L * (-1 / 2 - r) ^ 2 + w0R * (1 / 2 - r) ^ 2) - 4 * a2 * r +
       (1 / 2) * (w4L * (-1 / 2 - r) ^ 2 + w4R * (1 / 2 - r) ^ 2);
     (1 / 4) * (w0L + w0R) + 2 * a2 + (1 / 4) * (w4L + w4R),
     (1 / 4) * (w0L * (-1 / 2 - r) + w0R * (1 / 2 - r)) - 2 * a2 * r +
       (1 / 4) * (w4L * (-1 / 2 - r) + w4R * (1 / 2 - r)),
     (1 / 4) * (w0L * (-1 / 2 - r) ^ 2 + w0R * (1 / 2 - r) ^ 2) + (2 * a2 ^ 2 + 2 * a2 * r ^ 2) +
       (1 / 4) * (w4L * (-1 / 2 - r) ^ 2 + w4R * (1 / 2 - r) ^ 2)]

private def slAmpUnitKernelEvenP2 (a2 r w0L w0R w4L w4R sgn : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  sgn • (slNormalMatrixUnitInvEvenP2 a2 * slAmpUnitMomentEvenP2 a2 r w0L w0R w4L w4R)

private lemma slAmpUnitKernelEvenP2_entries (a2 r w0L w0R w4L w4R sgn : ℝ) :
    let d02 := 3 / 8 - 2 * a2 + 6 * a2 ^ 2
    let d11 := 1 / 2 + 2 * a2
    let L := -1 / 2 - r
    let R := 1 / 2 - r
    let A00 := (1 / 8 + 2 * a2 ^ 2) / d02
    let A02 := -(1 / 2 + 2 * a2) / d02
    let A11 := 1 / d11
    let A22 := 5 / d02
    let m00 := w0L + w0R + 3 + w4L + w4R
    let m01 := w0L * L + w0R * R - 3 * r + w4L * L + w4R * R
    let m02 := w0L * L ^ 2 + w0R * R ^ 2 + (2 * a2 + 3 * r ^ 2) + w4L * L ^ 2 + w4R * R ^ 2
    let m10 := (-1 / 2) * (w0L + w0R) + (1 / 2) * (w4L + w4R)
    let m11 := (-1 / 2) * (w0L * L + w0R * R) + 2 * a2 + (1 / 2) * (w4L * L + w4R * R)
    let m12 := (-1 / 2) * (w0L * L ^ 2 + w0R * R ^ 2) - 4 * a2 * r +
      (1 / 2) * (w4L * L ^ 2 + w4R * R ^ 2)
    let m20 := (1 / 4) * (w0L + w0R) + 2 * a2 + (1 / 4) * (w4L + w4R)
    let m21 := (1 / 4) * (w0L * L + w0R * R) - 2 * a2 * r + (1 / 4) * (w4L * L + w4R * R)
    let m22 := (1 / 4) * (w0L * L ^ 2 + w0R * R ^ 2) + (2 * a2 ^ 2 + 2 * a2 * r ^ 2) +
      (1 / 4) * (w4L * L ^ 2 + w4R * R ^ 2)
    let K := slAmpUnitKernelEvenP2 a2 r w0L w0R w4L w4R sgn
    K 0 0 = sgn * (A00 * m00 + A02 * m20) ∧ K 0 1 = sgn * (A00 * m01 + A02 * m21) ∧
    K 0 2 = sgn * (A00 * m02 + A02 * m22) ∧ K 1 0 = sgn * (A11 * m10) ∧
    K 1 1 = sgn * (A11 * m11) ∧ K 1 2 = sgn * (A11 * m12) ∧
    K 2 0 = sgn * (A02 * m00 + A22 * m20) ∧ K 2 1 = sgn * (A02 * m01 + A22 * m21) ∧
    K 2 2 = sgn * (A02 * m02 + A22 * m22) := by
  intro d02 d11 L R A00 A02 A11 A22 m00 m01 m02 m10 m11 m12 m20 m21 m22 K
  let AI := slNormalMatrixUnitInvEvenP2 a2
  have hA00 : AI 0 0 = A00 := rfl; have hA01 : AI 0 1 = 0 := rfl; have hA02 : AI 0 2 = A02 := rfl
  have hA10 : AI 1 0 = 0 := rfl; have hA11 : AI 1 1 = A11 := rfl; have hA12 : AI 1 2 = 0 := rfl
  have hA20 : AI 2 0 = A02 := rfl; have hA21 : AI 2 1 = 0 := rfl; have hA22 : AI 2 2 = A22 := rfl
  let M := slAmpUnitMomentEvenP2 a2 r w0L w0R w4L w4R
  have hM00 : M 0 0 = m00 := rfl; have hM01 : M 0 1 = m01 := rfl; have hM02 : M 0 2 = m02 := rfl
  have hM10 : M 1 0 = m10 := rfl; have hM11 : M 1 1 = m11 := rfl; have hM12 : M 1 2 = m12 := rfl
  have hM20 : M 2 0 = m20 := rfl; have hM21 : M 2 1 = m21 := rfl; have hM22 : M 2 2 = m22 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [K]
    rw [slAmpUnitKernelEvenP2, Matrix.smul_apply, smul_eq_mul]
    change sgn * (AI * M) _ _ = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    first
    | rw [hA00, hA01, hA02]
    | rw [hA10, hA11, hA12]
    | rw [hA20, hA21, hA22]
    first
    | rw [hM00, hM10, hM20]
    | rw [hM01, hM11, hM21]
    | rw [hM02, hM12, hM22]
    ring

private lemma slBasisVec_vecMul_inv_advected_mul_vandermonde_unit {P : ℕ}
    {xiUnit : Fin (P + 1) → ℝ} (hxi : Function.Injective xiUnit) {dx : ℝ} (hdx : dx ≠ 0)
    (y r : ℝ) (j : Fin (P + 1)) :
    dotProduct (slBasisVec P (y * dx) ᵥ*
        (slAdvectedVandermonde (fun m ↦ xiUnit m * dx) (r * dx))⁻¹)
        (fun m ↦ xiUnit m ^ (j : ℕ)) =
      (y - r) ^ (j : ℕ) := by
  let xi := fun m ↦ xiUnit m * dx
  have hxi_sc : Function.Injective xi := fun _ _ h ↦ hxi (mul_right_cancel₀ hdx h)
  let p : Polynomial ℝ := (Polynomial.X * Polynomial.C dx⁻¹) ^ (j : ℕ)
  have hp_deg : p.degree < ↑(P + 1) := by
    refine lt_of_le_of_lt (Polynomial.degree_pow_le _ _) ?_
    have hlin : (Polynomial.X * Polynomial.C dx⁻¹).degree ≤ 1 := by
      calc (Polynomial.X * Polynomial.C dx⁻¹).degree
          ≤ Polynomial.X.degree + (Polynomial.C dx⁻¹).degree := Polynomial.degree_mul_le _ _
        _ ≤ 1 + 0 := add_le_add Polynomial.degree_X_le Polynomial.degree_C_le
        _ = 1 := add_zero _
    have hj_lt : ((j : ℕ) : WithBot ℕ) < ↑(P + 1) := WithBot.coe_lt_coe.mpr j.2
    exact lt_of_le_of_lt (by simpa using nsmul_le_nsmul_right hlin (j : ℕ)) hj_lt
  have hq : (fun m ↦ xiUnit m ^ (j : ℕ)) = fun m ↦ p.eval (xi m) := by
    ext m; simp only [p, xi, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [mul_assoc, mul_inv_cancel₀ hdx, mul_one]
  rw [hq, ← Matrix.dotProduct_mulVec, ← slAdvectedCoeffs_def, dotProduct_comm,
    dotProduct_slBasisVec, ← eval_slPolyOfCoeffs, slPolyOfCoeffs_slAdvectedCoeffs hxi_sc,
    slAdvectedInterp_poly_eval hxi_sc hp_deg]
  simp only [p, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C]
  congr 1; field_simp [hdx]

private lemma charpoly_slAmpTemplateP2 {alpha : ℝ} (a dt : ℝ) {dx : ℝ} (halpha : alpha ≠ 0)
    (hdx : dx ≠ 0) (w0L w0R w4L w4R sgn : ℝ) :
    (slAmpTemplateP2 alpha a dt dx w0L w0R w4L w4R sgn).charpoly =
      (slAmpUnitKernelEvenP2 (alpha ^ 2) (a * dt / dx) w0L w0R w4L w4R sgn).charpoly ∧
    (slAmpTemplateP2 alpha a dt dx w0L w0R w4L w4R sgn).det =
      (slAmpUnitKernelEvenP2 (alpha ^ 2) (a * dt / dx) w0L w0R w4L w4R sgn).det := by
  let xiU : Fin 3 → ℝ := ![-alpha, 0, alpha]
  have hxiU : Function.Injective xiU := by simpa [xiU] using symm_nodes_three_inj halpha one_ne_zero
  let xi := fun m : Fin 3 ↦ xiU m * dx
  have hxi_eq : (fun m : Fin 3 ↦ xiU m * dx) = ![-alpha * dx, 0, alpha * dx] := by
    ext m; fin_cases m <;> simp [xiU]
  let Vu := slVandermonde xiU
  have hVu_det : Vu.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_slVandermonde_iff xiU).mpr hxiU))
  let xbU := slExtendedNodes (-1 / 2) xiU (1 / 2)
  let xb := slExtendedNodes (-dx / 2) xi (dx / 2)
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun j : Fin 3 ↦ dx ^ (j : ℕ)
  let Sinv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun j : Fin 3 ↦ (dx ^ (j : ℕ))⁻¹
  have hSSinv : S * Sinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [S, Sinv, mul_inv_cancel₀ (pow_ne_zero _ hdx)]
    · simp [S, Sinv, hij]
  have hSinvS : Sinv * S = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [S, Sinv, inv_mul_cancel₀ (pow_ne_zero _ hdx)]
    · simp [S, Sinv, hij]
  have hV_scale : slVandermonde xi = Vu * S := by ext m j; simp [Vu, S, xi, mul_pow]
  have hD_scale : slDesignMatrix xb = slDesignMatrix xbU * S := by
    ext s j; simp only [Matrix.mul_diagonal, S, xb, xbU, slDesignMatrix_apply, slExtendedNodes_def]
    split_ifs <;> simp only [xi, show -dx / 2 = (-1 / 2) * dx by ring,
      show dx / 2 = (1 / 2) * dx by ring, mul_pow]
  have hA_scale : slNormalMatrix xb = S * slNormalMatrix xbU * S := by
    rw [slNormalMatrix_def, hD_scale, Matrix.transpose_mul, show Sᵀ = S by simp [S],
      slNormalMatrix_def]
    simp only [Matrix.mul_assoc]
  have hAinv_scale :
      (slNormalMatrix xb)⁻¹ = Sinv * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * Sinv := by
    apply Matrix.inv_eq_right_inv
    rw [hA_scale]
    calc (S * slNormalMatrix xbU * S) * (Sinv * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * Sinv)
        = S * (slNormalMatrix xbU * (S * Sinv) * slNormalMatrixUnitInvEvenP2 (alpha ^ 2)) *
            Sinv := by simp only [Matrix.mul_assoc]
      _ = S * (slNormalMatrix xbU * slNormalMatrixUnitInvEvenP2 (alpha ^ 2)) * Sinv := by
          rw [hSSinv, Matrix.mul_one]
      _ = S * 1 * Sinv := by
          rw [show xbU = slExtendedNodes (-1 / 2) ![-alpha, 0, alpha] (1 / 2) from rfl,
            slNormalMatrix_unit_mul_inv_P2 alpha]
      _ = 1 := by rw [Matrix.mul_one, hSSinv]
  have hProj_scale : slElemProjMatrix dx xi =
      Vu * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * (slDesignMatrix xbU)ᵀ := by
    rw [slElemProjMatrix_def, hV_scale, hAinv_scale, hD_scale, Matrix.transpose_mul,
      show Sᵀ = S by simp [S]]
    calc (Vu * S) * (Sinv * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * Sinv) *
            (S * (slDesignMatrix xbU)ᵀ)
        = Vu * (S * Sinv) * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * (Sinv * S) *
            (slDesignMatrix xbU)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Vu * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * (slDesignMatrix xbU)ᵀ := by
          rw [hSSinv, hSinvS, Matrix.mul_one, Matrix.mul_one]
  let r := a * dt / dx
  have hadt : a * dt = r * dx := by dsimp [r]; field_simp [hdx]
  let Mu : Matrix (Fin 5) (Fin 3) ℝ := Matrix.of fun (s : Fin 5) (j : Fin 3) ↦
    if s.1 = 0 then w0L * ((-1 / 2 - r) ^ (j : ℕ)) + w0R * ((1 / 2 - r) ^ (j : ℕ))
    else if h : s.1 < 4 then (xiU ⟨s.1 - 1, by omega⟩ - r) ^ (j : ℕ)
    else w4L * ((-1 / 2 - r) ^ (j : ℕ)) + w4R * ((1 / 2 - r) ^ (j : ℕ))
  let Mleft : Matrix (Fin 5) (Fin 3) ℝ := Matrix.of fun (s : Fin 5) (j : Fin 3) ↦
    if s.1 = 0 then
      w0L * slFaceEvalRow 1 (-dx / 2) (a * dt) xi j + w0R * slFaceEvalRow 1 (dx / 2) (a * dt) xi j
    else if h : s.1 < 4 then
      (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
    else
      w4L * slFaceEvalRow 1 (-dx / 2) (a * dt) xi j +
        w4R * slFaceEvalRow 1 (dx / 2) (a * dt) xi j
  have hM_mul : Mleft * Vu = Mu := by
    ext s j
    rw [Matrix.mul_apply]
    simp only [Mleft, Mu, Matrix.of_apply]
    have hf : ∀ y : ℝ, (∑ k : Fin 3, slFaceEvalRow 1 (y * dx) (a * dt) xi k * Vu k j) =
        (y - r) ^ (j : ℕ) := fun y ↦ by
      simp only [slFaceEvalRow_def, one_smul, hadt]
      simpa only [dotProduct, Vu, slVandermonde_apply] using
        slBasisVec_vecMul_inv_advected_mul_vandermonde_unit hxiU hdx y r j
    by_cases hs0 : s.1 = 0
    · simp only [hs0, ↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [show -dx / 2 = (-1 / 2) * dx by ring, show dx / 2 = (1 / 2) * dx by ring, hf, hf]
    · by_cases hlt : s.1 < 4
      · simp only [hs0, hlt, ↓reduceDIte, ↓reduceIte]
        let m : Fin 3 := ⟨s.1 - 1, by omega⟩
        change (∑ k : Fin 3, (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) m k *
            Vu k j) =
          (xiU m - r) ^ (j : ℕ)
        have hrow : (fun k ↦ (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) m k) =
            slBasisVec 2 (xiU m * dx) ᵥ* (slAdvectedVandermonde xi (r * dx))⁻¹ := by
          ext k; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, slVandermonde_apply, xi, hadt]
        rw [Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hrow k]]
        simpa only [dotProduct, Vu, slVandermonde_apply] using
          slBasisVec_vecMul_inv_advected_mul_vandermonde_unit hxiU hdx (xiU m) r j
      · simp only [hs0, hlt, ↓reduceDIte, ↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc,
          ← Finset.mul_sum]
        rw [show -dx / 2 = (-1 / 2) * dx by ring, show dx / 2 = (1 / 2) * dx by ring, hf, hf]
  have hx0 : xbU 0 = -1 / 2 := by simp [xbU, slExtendedNodes_def]
  have hx1 : xbU 1 = -alpha := by simp [xbU, slExtendedNodes_def, xiU]
  have hx2 : xbU 2 = 0 := by simp [xbU, slExtendedNodes_def, xiU]
  have hx3 : xbU 3 = alpha := by simp [xbU, slExtendedNodes_def, xiU]
  have hx4 : xbU 4 = 1 / 2 := by simp [xbU, slExtendedNodes_def]
  have hMom : (slDesignMatrix xbU)ᵀ * Mu = slAmpUnitMomentEvenP2 (alpha ^ 2) r w0L w0R w4L w4R := by
    refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_five]
       simp only [Matrix.transpose_apply, slDesignMatrix_apply]
       rw [hx0, hx1, hx2, hx3, hx4]
       dsimp only [Mu, Matrix.of_apply, slAmpUnitMomentEvenP2, xiU, Fin.isValue]
       norm_num [Matrix.of_apply])
    all_goals ring
  have hconj : slAmpTemplateP2 alpha a dt dx w0L w0R w4L w4R sgn * Vu =
      Vu * slAmpUnitKernelEvenP2 (alpha ^ 2) r w0L w0R w4L w4R sgn := by
    rw [slAmpTemplateP2, slAmpUnitKernelEvenP2, ← hxi_eq, hProj_scale, Matrix.smul_mul,
      Matrix.mul_smul]
    congr 1
    change ((Vu * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * (slDesignMatrix xbU)ᵀ) * Mleft) * Vu =
      Vu * (slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * slAmpUnitMomentEvenP2 (alpha ^ 2) r
        w0L w0R w4L w4R)
    calc ((Vu * slNormalMatrixUnitInvEvenP2 (alpha ^ 2) * (slDesignMatrix xbU)ᵀ) * Mleft) * Vu
        = Vu * (slNormalMatrixUnitInvEvenP2 (alpha ^ 2) *
            ((slDesignMatrix xbU)ᵀ * (Mleft * Vu))) := by
          simp only [Matrix.mul_assoc]
      _ = Vu * (slNormalMatrixUnitInvEvenP2 (alpha ^ 2) *
            slAmpUnitMomentEvenP2 (alpha ^ 2) r w0L w0R w4L w4R) := by
          rw [hM_mul, hMom]
  refine ⟨Matrix.charpoly_eq_of_mul_eq_mul hVu_det hconj, ?_⟩
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  exact mul_right_cancel₀ hVu_det (hdet.trans (mul_comm _ _))

private lemma slPeriodicAmpMatrix_eq_template {alpha a dt dx omega : ℝ} :
    slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha a dt dx (1 / 2 - omega * dt * a / (2 * dx))
        (1 / 2 + omega * dt * a / (2 * dx)) (1 / 2 - omega * dt * a / (2 * dx))
        (1 / 2 + omega * dt * a / (2 * dx)) 1 := by
  rw [slPeriodicAmpMatrix_def, slAmpTemplateP2, one_smul]
  congr 1; ext s j
  simp only [Matrix.add_apply, slCouplingPrev_def, slCouplingCurr_def, slCouplingNext_def,
    Matrix.of_apply, slFaceEvalRow_def, one_smul]
  by_cases hs0 : s.1 = 0
  · simp [hs0]; ring
  · by_cases hlt : s.1 < 4
    · have hs4 : s.1 ≠ 4 := by omega
      simp [hs0, hlt, hs4]
    · have hs4 : s.1 = 4 := by omega
      simp [hs4]; ring

private lemma slAmpUnitKernelEvenP2_periodic_entries (alpha r omega : ℝ) :
    let a2 := alpha ^ 2
    let K := slAmpUnitKernelEvenP2 a2 r (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2)
      (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) 1
    K 0 0 = 1 ∧ K 1 0 = 0 ∧ K 2 0 = 0 ∧
      K 1 1 + K 2 2 = (8 * a2 + 1) / (4 * a2 + 1) -
        4 * omega * r ^ 2 * (3 - 8 * a2) / (3 - 16 * a2 + 48 * a2 ^ 2) ∧
      K 1 1 * K 2 2 - K 1 2 * K 2 1 = 4 * a2 / (4 * a2 + 1) := by
  have h02 := (p2_den02_pos_even (alpha ^ 2)).ne'
  have h11 : 1 / 2 + 2 * alpha ^ 2 ≠ 0 := by positivity
  have hden1 : 4 * alpha ^ 2 + 1 = 2 * (1 / 2 + 2 * alpha ^ 2) := by ring
  have hden2 : 3 - 16 * alpha ^ 2 + 48 * (alpha ^ 2) ^ 2 =
      8 * (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) := by ring
  obtain ⟨k00, _, _, k10, k11, k12, k20, k21, k22⟩ := slAmpUnitKernelEvenP2_entries (alpha ^ 2) r
    (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) (1 / 2 - omega * r / 2)
    (1 / 2 + omega * r / 2) 1
  dsimp only
  rw [k00, k10, k20, k11, k22, k12, k21, hden1, hden2]
  generalize hD02 : (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) = D02
  generalize hD11 : (1 / 2 + 2 * alpha ^ 2) = D11
  have hD02_ne : D02 ≠ 0 := hD02 ▸ h02
  have hD11_ne : D11 ≠ 0 := hD11 ▸ h11
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hD02_ne, hD11_ne]; try rw [← hD02]
    rw [← hD11]
    ring

/-- **Exact $P = 2$ Periodic Amplification Characteristic Polynomial** (all `alpha ≠ 0`, `dx ≠ 0`,
`omega`, `a`, `dt`):
$\chi(N_{\mathrm{per}}) = (X - 1)\,(X^2 - \mathrm{tr}_2\,X + \frac{4\alpha^2}{4\alpha^2 + 1})$. -/
theorem charpoly_slPeriodicAmpMatrix_two (omega a dt : ℝ) {alpha dx : ℝ} (halpha : alpha ≠ 0)
    (hdx : dx ≠ 0) :
    let r := a * dt / dx
    let tr2 := (8 * alpha ^ 2 + 1) / (4 * alpha ^ 2 + 1) -
      4 * omega * r ^ 2 * (3 - 8 * alpha ^ 2) / (3 - 16 * alpha ^ 2 + 48 * alpha ^ 4)
    (slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx]).charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C tr2 * Polynomial.X +
        Polynomial.C (4 * alpha ^ 2 / (4 * alpha ^ 2 + 1))) := by
  intro r tr2
  have heq : slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha a dt dx (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2)
        (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) 1 := by
    rw [slPeriodicAmpMatrix_eq_template]
    rw [show omega * dt * a / (2 * dx) = omega * r / 2 by dsimp [r]; ring]
  rw [heq, (charpoly_slAmpTemplateP2 a dt halpha hdx _ _ _ _ _).1]
  let K := slAmpUnitKernelEvenP2 (alpha ^ 2) r (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2)
    (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) 1
  change K.charpoly = _
  obtain ⟨hk00, hk10, hk20, htr, hdet⟩ := slAmpUnitKernelEvenP2_periodic_entries alpha r omega
  dsimp only [K] at *
  have htr' : K 1 1 + K 2 2 = tr2 := by
    dsimp [tr2]; dsimp only [K]; rw [htr, show (alpha ^ 2) ^ 2 = alpha ^ 4 by ring]
  have htr_id : K 0 0 + K 1 1 + K 2 2 = 1 + tr2 := by
    dsimp only [K]; rw [hk00, add_assoc, htr']
  have hm2_id : (K 0 0 * K 1 1 - K 0 1 * K 1 0) + (K 0 0 * K 2 2 - K 0 2 * K 2 0) +
      (K 1 1 * K 2 2 - K 1 2 * K 2 1) = tr2 + 4 * alpha ^ 2 / (4 * alpha ^ 2 + 1) := by
    dsimp only [K]; rw [hk00, hk10, hk20]
    calc (1 * K 1 1 - K 0 1 * 0) + (1 * K 2 2 - K 0 2 * 0) + (K 1 1 * K 2 2 - K 1 2 * K 2 1)
        = (K 1 1 + K 2 2) + (K 1 1 * K 2 2 - K 1 2 * K 2 1) := by ring
      _ = tr2 + 4 * alpha ^ 2 / (4 * alpha ^ 2 + 1) := by rw [htr', hdet]
  have hdet_id : K.det = 4 * alpha ^ 2 / (4 * alpha ^ 2 + 1) := by
    dsimp only [K]; rw [Matrix.det_fin_three, hk00, hk10, hk20]
    linarith [hdet]
  rw [charpoly_fin3, htr_id, hm2_id, hdet_id]
  simp only [Polynomial.C_add, Polynomial.C_1]
  ring

/-- **Periodic Determinant Invariant** (`P = 2`, `alpha ≠ 0`, `dx ≠ 0`):
$\det(N_{\mathrm{per}}) = \frac{4\alpha^2}{4\alpha^2 + 1} \in (0, 1)$, independent of
$(\omega, a, \Delta t, \Delta x)$. -/
theorem det_slPeriodicAmpMatrix_two (omega a dt : ℝ) {alpha dx : ℝ} (halpha : alpha ≠ 0)
    (hdx : dx ≠ 0) :
    (slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx]).det =
      4 * alpha ^ 2 / (4 * alpha ^ 2 + 1) ∧
      (slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx]).det ∈
        Set.Ioo (0 : ℝ) 1 := by
  let M := slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx]
  have hdet := Matrix.det_eq_sign_charpoly_coeff M
  rw [Fintype.card_fin, charpoly_slPeriodicAmpMatrix_two omega a dt halpha hdx,
    Polynomial.coeff_zero_eq_eval_zero] at hdet
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, zero_sub, zero_pow two_ne_zero,
    mul_zero, sub_zero, zero_add] at hdet
  have hval : M.det = 4 * alpha ^ 2 / (4 * alpha ^ 2 + 1) := by linarith
  have ha2 : 0 < alpha ^ 2 := sq_pos_of_ne_zero halpha
  rw [hval]
  exact ⟨rfl, div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Exact unit eigenvalue `1` for `slPeriodicAmpMatrix` at $P = 2$ (`alpha ≠ 0`, `dx ≠ 0`). -/
theorem hasEigenvalue_one_slPeriodicAmpMatrix_two (omega a dt : ℝ) {alpha dx : ℝ}
    (halpha : alpha ≠ 0) (hdx : dx ≠ 0) :
    (1 : ℝ) ∈ spectrum ℝ (slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx]) ∧
      Module.End.HasEigenvalue
        (slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx]).toLin' (1 : ℝ) := by
  let M := slPeriodicAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx]
  have hroot : M.charpoly.IsRoot 1 := by
    rw [Polynomial.IsRoot, charpoly_slPeriodicAmpMatrix_two omega a dt halpha hdx]
    simp
  have hspec : (1 : ℝ) ∈ spectrum ℝ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
  have heig : Module.End.HasEigenvalue M.toLin' (1 : ℝ) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    simpa using hspec
  exact ⟨hspec, heig⟩

private lemma mem_spectrum_complex_iff (M : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]

private lemma isRoot_conj_map_ofReal {p : Polynomial ℝ} {μ : ℂ}
    (hμ : (p.map (algebraMap ℝ ℂ)).IsRoot μ) :
    (p.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ μ) := by
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hμ ⊢
  have h := congrArg (starRingEnd ℂ) hμ
  rw [map_zero, map_sum] at h
  simpa only [map_mul, map_pow, Complex.coe_algebraMap, Complex.conj_ofReal] using h

private lemma quad_complex_root_norm_sq {u v : ℝ} (hdisc : u ^ 2 - 4 * v < 0) {μ : ℂ}
    (hμ : ((Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v).map
      (algebraMap ℝ ℂ)).IsRoot μ) :
    μ.im ≠ 0 ∧ ‖μ‖ ^ 2 = v := by
  rw [Polynomial.IsRoot] at hμ
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Complex.coe_algebraMap] at hμ
  have heq : μ ^ 2 - (u : ℂ) * μ + (v : ℂ) = 0 := hμ
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    sq, zero_mul, sub_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    sq, zero_mul, add_zero, Complex.zero_im] at him
  have him0 : μ.im ≠ 0 := by
    intro hm; rw [hm] at hre
    nlinarith [sq_nonneg (2 * μ.re - u)]
  have hre_u : 2 * μ.re = u := by
    have hfac : μ.im * (2 * μ.re - u) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left him0)
  rw [← hre_u] at hre
  have hnsq : Complex.normSq μ = v := by
    rw [Complex.normSq_apply]; linarith
  rw [Complex.sq_norm, hnsq]
  exact ⟨him0, rfl⟩

private lemma exists_complex_root_of_quad {u v : ℝ} (hdisc : u ^ 2 - 4 * v < 0) :
    ∃ μ : ℂ, ((Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v).map
      (algebraMap ℝ ℂ)).IsRoot μ ∧ μ.im ≠ 0 := by
  let w : ℝ := Real.sqrt (v - u ^ 2 / 4)
  have hw_pos : 0 < v - u ^ 2 / 4 := by linarith
  refine ⟨⟨u / 2, w⟩, ?_, (Real.sqrt_pos.mpr hw_pos).ne'⟩
  rw [Polynomial.IsRoot]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Complex.coe_algebraMap]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, sub_zero, Complex.zero_re]
    have hsq : w * w = v - u ^ 2 / 4 := by dsimp [w]; simpa only [sq] using Real.sq_sqrt hw_pos.le
    linarith
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, add_zero, Complex.zero_im]
    ring

/-- **Refutation of Complex-Conjugate Instability Claim (Sec. 3.3.3 line 716)**: at $\alpha = 1/4$,
$\omega = 1$, $a = 1$, $\Delta t / \Delta x = 1 / 2$ (`dx ≠ 0`), the repaired periodic matrix
`slPeriodicAmpMatrix` has a non-real complex conjugate eigenvalue pair with `‖μ‖ ^ 2 = 1 / 5 < 1`,
and every complex eigenvalue satisfies `‖μ‖ ≤ 1`. -/
theorem slPeriodicAmpMatrix_two_complex_conjugate_yet_stable {dx : ℝ} (hdx : dx ≠ 0) :
    let M := slPeriodicAmpMatrix 1 1 (dx / 2) dx ![-1 / 4 * dx, 0, 1 / 4 * dx]
    (∃ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)),
        μ.im ≠ 0 ∧ starRingEnd ℂ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
        μ ≠ starRingEnd ℂ μ ∧ ‖μ‖ ^ 2 = 1 / 5) ∧
      (∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) := by
  intro M
  have hxi : (![-1 / 4 * dx, 0, 1 / 4 * dx] : Fin 3 → ℝ) = ![-(1 / 4) * dx, 0, (1 / 4) * dx] := by
    ext i; fin_cases i <;> simp [neg_div]
  have hcp : M.charpoly = (Polynomial.X - 1) *
      (Polynomial.X ^ 2 - Polynomial.C (2 / 35) * Polynomial.X + Polynomial.C (1 / 5)) := by
    have h := charpoly_slPeriodicAmpMatrix_two 1 1 (dx / 2) (alpha := 1 / 4) (by norm_num) hdx
    have hr : 1 * (dx / 2) / dx = 1 / 2 := by field_simp [hdx]
    rw [hr] at h
    dsimp [M]; rw [hxi, h]
    rw [show (8 * (1 / 4 : ℝ) ^ 2 + 1) / (4 * (1 / 4 : ℝ) ^ 2 + 1) -
          4 * 1 * (1 / 2) ^ 2 * (3 - 8 * (1 / 4 : ℝ) ^ 2) /
            (3 - 16 * (1 / 4 : ℝ) ^ 2 + 48 * (1 / 4 : ℝ) ^ 4) = 2 / 35 by norm_num,
      show 4 * (1 / 4 : ℝ) ^ 2 / (4 * (1 / 4 : ℝ) ^ 2 + 1) = 1 / 5 by norm_num]
  have hdisc : (2 / 35 : ℝ) ^ 2 - 4 * (1 / 5) < 0 := by norm_num
  obtain ⟨μ₀, hμ₀_root, hμ₀_im⟩ := exists_complex_root_of_quad hdisc
  have hμ₀_spec : μ₀ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_complex_iff, hcp, Polynomial.map_mul, Polynomial.IsRoot.def,
      Polynomial.eval_mul]
    rw [Polynomial.IsRoot.def] at hμ₀_root
    rw [hμ₀_root, mul_zero]
  have hconj_spec : starRingEnd ℂ μ₀ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_complex_iff]
    exact isRoot_conj_map_ofReal ((mem_spectrum_complex_iff M μ₀).mp hμ₀_spec)
  have hconj_ne : μ₀ ≠ starRingEnd ℂ μ₀ := by
    intro heq
    have := congrArg Complex.im heq
    simp only [Complex.conj_im] at this
    exact hμ₀_im (by linarith)
  have hμ₀_norm := (quad_complex_root_norm_sq hdisc hμ₀_root).2
  refine ⟨⟨μ₀, hμ₀_spec, hμ₀_im, hconj_spec, hconj_ne, hμ₀_norm⟩, fun μ hμ ↦ ?_⟩
  rw [mem_spectrum_complex_iff, hcp, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
    mul_eq_zero] at hμ
  rcases hμ with hlin | hq
  · have h1 : μ = 1 := by
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero] at hlin
      exact hlin
    rw [h1, norm_one]
  · have hsq : ‖μ‖ ^ 2 = 1 / 5 := (quad_complex_root_norm_sq hdisc hq).2
    have hlt : ‖μ‖ ^ 2 < 1 ^ 2 := by rw [hsq]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg μ) zero_le_one).mp hlt |>.le

/-- **Real Instability Regime for Repaired Periodic `P = 2`**: at $\alpha = 1 / 4$, $\omega = 3$,
$a = 1$, $\Delta t / \Delta x = 1 / 2$ (`dx ≠ 0`), `slPeriodicAmpMatrix` has a real eigenvalue
`μ < -1` (`1 < |μ|`), refuting the idea that periodic instability only arises via complex
conjugates. -/
theorem slPeriodicAmpMatrix_two_unstable_omega_three {dx : ℝ} (hdx : dx ≠ 0) :
    let M := slPeriodicAmpMatrix 3 1 (dx / 2) dx ![-1 / 4 * dx, 0, 1 / 4 * dx]
    ∃ μ : ℝ, μ ∈ spectrum ℝ M ∧ μ < -1 ∧ 1 < |μ| := by
  intro M
  have hxi : (![-1 / 4 * dx, 0, 1 / 4 * dx] : Fin 3 → ℝ) = ![-(1 / 4) * dx, 0, (1 / 4) * dx] := by
    ext i; fin_cases i <;> simp [neg_div]
  have hcp : M.charpoly = (Polynomial.X - 1) *
      (Polynomial.X ^ 2 - Polynomial.C (-78 / 35) * Polynomial.X + Polynomial.C (1 / 5)) := by
    have h := charpoly_slPeriodicAmpMatrix_two 3 1 (dx / 2) (alpha := 1 / 4) (by norm_num) hdx
    have hr : 1 * (dx / 2) / dx = 1 / 2 := by field_simp [hdx]
    rw [hr] at h
    dsimp [M]; rw [hxi, h]
    rw [show (8 * (1 / 4 : ℝ) ^ 2 + 1) / (4 * (1 / 4 : ℝ) ^ 2 + 1) -
          4 * 3 * (1 / 2) ^ 2 * (3 - 8 * (1 / 4 : ℝ) ^ 2) /
            (3 - 16 * (1 / 4 : ℝ) ^ 2 + 48 * (1 / 4 : ℝ) ^ 4) = -78 / 35 by norm_num,
      show 4 * (1 / 4 : ℝ) ^ 2 / (4 * (1 / 4 : ℝ) ^ 2 + 1) = 1 / 5 by norm_num]
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + (78 / 35) * x + 1 / 5
  have hf_cont : ContinuousOn f (Set.Icc (-3) (-1)) := by dsimp [f]; fun_prop
  have hf_lo : 0 < f (-3) := by dsimp [f]; norm_num
  have hf_hi : f (-1) < 0 := by dsimp [f]; norm_num
  obtain ⟨μ, hμ_mem, hμ_zero⟩ := intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ -1) hf_cont
    ⟨hf_hi.le, hf_lo.le⟩
  have hμ_lt : μ < -1 := lt_of_le_of_ne hμ_mem.2 fun h ↦ by rw [h] at hμ_zero; linarith
  have hspec : μ ∈ spectrum ℝ M := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def, Polynomial.eval_mul]
    have hq : (Polynomial.X ^ 2 - Polynomial.C (-78 / 35 : ℝ) * Polynomial.X +
        Polynomial.C (1 / 5 : ℝ)).eval μ = 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      dsimp [f] at hμ_zero; linarith
    rw [hq, mul_zero]
  exact ⟨μ, hspec, hμ_lt, by rw [abs_of_neg (by linarith)]; linarith⟩

private lemma slPrintedPeriodicAmpMatrix_eq_template {alpha dt dx omega : ℝ} :
    slPrintedPeriodicAmpMatrix omega 1 dt dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha 1 dt dx (1 / 2 + omega * dt / (2 * dx))
        (1 / 2 - omega * dt / (2 * dx)) (1 / 2 - omega * dt / (2 * dx))
        (1 / 2 + omega * dt / (2 * dx)) (-1) := by
  rw [slPrintedPeriodicAmpMatrix_def, slAmpTemplateP2, neg_one_smul, neg_inj]
  congr 1; ext s j
  simp only [slFaceEvalRow_def, one_smul, one_mul]
  by_cases hs0 : s.1 = 0
  · simp [hs0]
  · by_cases hlt : s.1 < 4
    · simp [hlt]
    · simp [hlt]

private lemma slAmpUnitKernelEvenP2_printedPeriodic_entries (alpha r omega : ℝ) :
    let a2 := alpha ^ 2
    let K := slAmpUnitKernelEvenP2 a2 r (1 / 2 + omega * r / 2) (1 / 2 - omega * r / 2)
      (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) (-1)
    K 0 0 = -1 ∧ K 1 0 = 0 ∧ K 2 0 = 0 ∧ K 2 1 = 0 ∧
      K 1 1 = -(4 * a2 + omega * r) / (4 * a2 + 1) ∧ K 2 2 = -1 := by
  have h02 := (p2_den02_pos_even (alpha ^ 2)).ne'
  have h11 : 1 / 2 + 2 * alpha ^ 2 ≠ 0 := by positivity
  have hden1 : 4 * alpha ^ 2 + 1 = 2 * (1 / 2 + 2 * alpha ^ 2) := by ring
  obtain ⟨k00, _, _, k10, k11, _, k20, k21, k22⟩ := slAmpUnitKernelEvenP2_entries (alpha ^ 2) r
    (1 / 2 + omega * r / 2) (1 / 2 - omega * r / 2) (1 / 2 - omega * r / 2)
    (1 / 2 + omega * r / 2) (-1)
  dsimp only
  rw [k00, k10, k20, k21, k11, k22, hden1]
  generalize hD02 : (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) = D02
  generalize hD11 : (1 / 2 + 2 * alpha ^ 2) = D11
  have hD02_ne : D02 ≠ 0 := hD02 ▸ h02
  have hD11_ne : D11 ≠ 0 := hD11 ▸ h11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hD02_ne, hD11_ne]; try rw [← hD02]
    try rw [← hD11]
    ring

/-- **Exact Characteristic Polynomial of `slPrintedPeriodicAmpMatrix`** at `a = 1`, `P = 2`
(`alpha ≠ 0`, `dx ≠ 0`):
$\chi(N_{\mathrm{per,printed}}) = (X + 1)^2\,(X + (4\alpha^2 + \omega\,\Delta t/\Delta x)/
(4\alpha^2 + 1))$. -/
theorem charpoly_slPrintedPeriodicAmpMatrix_two (omega dt : ℝ) {alpha dx : ℝ} (halpha : alpha ≠ 0)
    (hdx : dx ≠ 0) :
    (slPrintedPeriodicAmpMatrix omega 1 dt dx ![-alpha * dx, 0, alpha * dx]).charpoly =
      (Polynomial.X + 1) ^ 2 *
        (Polynomial.X +
          Polynomial.C ((4 * alpha ^ 2 + omega * dt / dx) / (4 * alpha ^ 2 + 1))) := by
  have heq : slPrintedPeriodicAmpMatrix omega 1 dt dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha 1 dt dx (1 / 2 + omega * dt / (2 * dx))
        (1 / 2 - omega * dt / (2 * dx)) (1 / 2 - omega * dt / (2 * dx))
        (1 / 2 + omega * dt / (2 * dx)) (-1) :=
    slPrintedPeriodicAmpMatrix_eq_template
  have hsim := (charpoly_slAmpTemplateP2 1 dt halpha hdx
    (1 / 2 + omega * (1 * dt / dx) / 2) (1 / 2 - omega * (1 * dt / dx) / 2)
    (1 / 2 - omega * (1 * dt / dx) / 2) (1 / 2 + omega * (1 * dt / dx) / 2) (-1)).1
  rw [show 1 * dt / dx = dt / dx by ring,
    show omega * (dt / dx) / 2 = omega * dt / (2 * dx) by ring] at hsim
  rw [heq, hsim]
  let r := dt / dx
  let lam := (4 * alpha ^ 2 + omega * r) / (4 * alpha ^ 2 + 1)
  let K := slAmpUnitKernelEvenP2 (alpha ^ 2) r (1 / 2 + omega * r / 2) (1 / 2 - omega * r / 2)
    (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) (-1)
  rw [show omega * dt / dx = omega * r by dsimp [r]; ring,
    show omega * dt / (2 * dx) = omega * r / 2 by dsimp [r]; ring]
  change K.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X + Polynomial.C lam)
  obtain ⟨hk00, hk10, hk20, hk21, hk11, hk22⟩ :=
    slAmpUnitKernelEvenP2_printedPeriodic_entries alpha r omega
  dsimp only [K] at *
  have htr_id : K 0 0 + K 1 1 + K 2 2 = -(2 + lam) := by
    dsimp only [K]; rw [hk00, hk11, hk22]; ring
  have hm2_id : (K 0 0 * K 1 1 - K 0 1 * K 1 0) + (K 0 0 * K 2 2 - K 0 2 * K 2 0) +
      (K 1 1 * K 2 2 - K 1 2 * K 2 1) = 1 + 2 * lam := by
    dsimp only [K]; rw [hk00, hk10, hk20, hk21, hk11, hk22]; ring
  have hdet_id : K.det = -lam := by
    dsimp only [K]; rw [Matrix.det_fin_three, hk00, hk10, hk20, hk21, hk11, hk22]; ring
  rw [charpoly_fin3, htr_id, hm2_id, hdet_id]
  simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat,
    Polynomial.C_1]
  ring

/-- **Erratum #5b Counterexample (`lf_generalspacing_Norder.tex` lines 710–715)**: at `a = 1`,
`alpha = 1 / 4`, `omega = 1`, `dt / dx = 1 / 2` (`dx ≠ 0`), the exact non-unit eigenvalue of
`slPrintedPeriodicAmpMatrix` is `-3 / 5`, whereas the printed eigenvalue formula
`-(alpha^2 - 16 * omega) / (alpha^2 + 16) = 255 / 257` is NOT in its spectrum. -/
theorem slPrintedPeriodicAmpMatrix_two_printedFormula_erratum {dx : ℝ} (hdx : dx ≠ 0) :
    let alpha : ℝ := 1 / 4
    let omega : ℝ := 1
    let M := slPrintedPeriodicAmpMatrix omega 1 (dx / 2) dx ![-alpha * dx, 0, alpha * dx]
    (-(alpha ^ 2 - 16 * omega) / (alpha ^ 2 + 16) : ℝ) = 255 / 257 ∧
      (-3 / 5 : ℝ) ∈ spectrum ℝ M ∧
      (-(alpha ^ 2 - 16 * omega) / (alpha ^ 2 + 16) : ℝ) ∉ spectrum ℝ M := by
  intro alpha omega M
  have hxi : (![-alpha * dx, 0, alpha * dx] : Fin 3 → ℝ) = ![-(1 / 4) * dx, 0, (1 / 4) * dx] := by
    ext i; fin_cases i <;> simp [alpha]
  have hcp : M.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X + Polynomial.C (3 / 5)) := by
    have h := charpoly_slPrintedPeriodicAmpMatrix_two 1 (dx / 2) (alpha := 1 / 4) (by norm_num) hdx
    dsimp [M]; rw [hxi, h]
    rw [show (4 * (1 / 4 : ℝ) ^ 2 + 1 * (dx / 2) / dx) / (4 * (1 / 4 : ℝ) ^ 2 + 1) = 3 / 5 by
      field_simp [hdx]; norm_num]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    norm_num
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    dsimp [alpha, omega]; norm_num

/-- Figure 5 (`Lambda1.pdf`–`Lambda4.pdf`) zero-neighbor amplification matrix with extraneous minus
sign and swapped face coordinates/weights relative to `slCouplingCurr` and Eq. (121)
(`lf_generalspacing_Norder.tex` lines 256–258). -/
def slPrintedZeroNeighborAmpMatrix {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  -(slElemProjMatrix dx xi * Matrix.of fun s j ↦
    if s.1 = 0 then slFaceEvalRow (a / 2 - omega * dt / (2 * dx)) (dx / 2) (a * dt) xi j
    else if h : s.1 < P + 2 then
      (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
    else slFaceEvalRow (a / 2 + omega * dt / (2 * dx)) (-dx / 2) (a * dt) xi j)

lemma slPrintedZeroNeighborAmpMatrix_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slPrintedZeroNeighborAmpMatrix omega a dt dx xi =
      -(slElemProjMatrix dx xi * Matrix.of fun s j ↦
        if s.1 = 0 then slFaceEvalRow (a / 2 - omega * dt / (2 * dx)) (dx / 2) (a * dt) xi j
        else if h : s.1 < P + 2 then
          (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
        else slFaceEvalRow (a / 2 + omega * dt / (2 * dx)) (-dx / 2) (a * dt) xi j) := by rfl

private lemma slZeroNeighborAmpMatrix_eq_template {alpha a dt dx omega : ℝ} :
    slZeroNeighborAmpMatrix omega a dt dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha a dt dx (1 / 2 - omega * dt * a / (2 * dx)) 0 0
        (1 / 2 + omega * dt * a / (2 * dx)) 1 := by
  rw [slZeroNeighborAmpMatrix_def, slAmpTemplateP2, one_smul]
  congr 1; ext s j
  simp only [slCouplingCurr_def, Matrix.of_apply, slFaceEvalRow_def, one_smul, zero_mul, add_zero,
    zero_add]
  by_cases hs0 : s.1 = 0
  · simp [hs0]
  · by_cases hlt : s.1 < 4
    · simp [hs0, hlt]
    · simp [hs0, hlt]

private lemma slPrintedZeroNeighborAmpMatrix_eq_template {alpha dt dx omega : ℝ} :
    slPrintedZeroNeighborAmpMatrix omega 1 dt dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha 1 dt dx 0 (1 / 2 - omega * dt / (2 * dx))
        (1 / 2 + omega * dt / (2 * dx)) 0 (-1) := by
  rw [slPrintedZeroNeighborAmpMatrix_def, slAmpTemplateP2, neg_one_smul, neg_inj]
  congr 1; ext s j
  simp only [slFaceEvalRow_def, one_smul]
  by_cases hs0 : s.1 = 0
  · simp [hs0]
  · by_cases hlt : s.1 < 4
    · simp [hlt]
    · simp [hlt]

private lemma slAmpUnitKernelEvenP2_dt_zero_both (alpha : ℝ) :
    let a2 := alpha ^ 2
    let d := (3 - 16 * a2 + 64 * a2 ^ 2) / (2 * (3 - 16 * a2 + 48 * a2 ^ 2))
    let K1 := slAmpUnitKernelEvenP2 a2 0 (1 / 2) 0 0 (1 / 2) 1
    let K2 := slAmpUnitKernelEvenP2 a2 0 0 (1 / 2) (1 / 2) 0 (-1)
    (K1 0 1 = 0 ∧ K1 1 0 = 0 ∧ K1 1 2 = 0 ∧ K1 2 1 = 0 ∧
      K1 1 1 = (8 * a2 + 1) / (8 * a2 + 2) ∧ K1 0 0 + K1 2 2 = 1 + d ∧
      K1 0 0 * K1 2 2 - K1 0 2 * K1 2 0 = d) ∧
    (K2 0 1 = 0 ∧ K2 1 0 = 0 ∧ K2 1 2 = 0 ∧ K2 2 1 = 0 ∧
      K2 1 1 = (1 - 8 * a2) / (8 * a2 + 2) ∧ K2 0 0 + K2 2 2 = -(1 + d) ∧
      K2 0 0 * K2 2 2 - K2 0 2 * K2 2 0 = d) := by
  have h02 := (p2_den02_pos_even (alpha ^ 2)).ne'
  have h11 : 1 / 2 + 2 * alpha ^ 2 ≠ 0 := by positivity
  have hd1 : 8 * alpha ^ 2 + 2 = 4 * (1 / 2 + 2 * alpha ^ 2) := by ring
  have hd2 : 3 - 16 * alpha ^ 2 + 48 * (alpha ^ 2) ^ 2 =
      8 * (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) := by ring
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ :=
    slAmpUnitKernelEvenP2_entries (alpha ^ 2) 0 (1 / 2) 0 0 (1 / 2) 1
  obtain ⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ :=
    slAmpUnitKernelEvenP2_entries (alpha ^ 2) 0 0 (1 / 2) (1 / 2) 0 (-1)
  dsimp only
  rw [k00, k01, k02, k10, k11, k12, k20, k21, k22,
    m00, m01, m02, m10, m11, m12, m20, m21, m22, hd1, hd2]
  generalize hD02 : (3 / 8 - 2 * alpha ^ 2 + 6 * (alpha ^ 2) ^ 2) = D02
  generalize hD11 : (1 / 2 + 2 * alpha ^ 2) = D11
  have hD02_ne : D02 ≠ 0 := hD02 ▸ h02
  have hD11_ne : D11 ≠ 0 := hD11 ▸ h11
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  · field_simp [hD02_ne, hD11_ne]; try rw [← hD02]
    try rw [← hD11]
    ring

/-- **Exact $P = 2$ Zero-Neighbor Characteristic Polynomial at $\Delta t = 0$** (`alpha ≠ 0`,
`dx ≠ 0`): eigenvalues are `1`, `(8 * alpha^2 + 1) / (8 * alpha^2 + 2)`, and
`(3 - 16 * alpha^2 + 64 * alpha^4) / (2 * (3 - 16 * alpha^2 + 48 * alpha^4))`.
At uniform nodes (`alpha = 1/4`) these equal `{1, 3/5, 18/35}`; at Chebyshev nodes
(`chebyshevGaussCenteredNode 2 dx`, `alpha = sqrt 3 / 4`) they equal `{1, 5/7, 2/3}`. -/
theorem charpoly_slZeroNeighborAmpMatrix_two_dt_zero (omega a : ℝ) {alpha dx : ℝ}
    (halpha : alpha ≠ 0) (hdx : dx ≠ 0) :
    let l1 : ℝ := (8 * alpha ^ 2 + 1) / (8 * alpha ^ 2 + 2)
    let l2 : ℝ :=
      (3 - 16 * alpha ^ 2 + 64 * alpha ^ 4) / (2 * (3 - 16 * alpha ^ 2 + 48 * alpha ^ 4))
    (slZeroNeighborAmpMatrix omega a 0 dx ![-alpha * dx, 0, alpha * dx]).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) := by
  intro l1 l2
  have heq : slZeroNeighborAmpMatrix omega a 0 dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha a 0 dx (1 / 2) 0 0 (1 / 2) 1 := by
    rw [slZeroNeighborAmpMatrix_eq_template]
    simp only [mul_zero, zero_mul, zero_div, sub_zero, add_zero]
  have hsim := (charpoly_slAmpTemplateP2 a 0 halpha hdx (1 / 2) 0 0 (1 / 2) 1).1
  rw [mul_zero, zero_div] at hsim
  let K := slAmpUnitKernelEvenP2 (alpha ^ 2) 0 (1 / 2) 0 0 (1 / 2) 1
  obtain ⟨hk01, hk10, hk12, hk21, hk11, htr, hdet⟩ := (slAmpUnitKernelEvenP2_dt_zero_both alpha).1
  have hl2 : (3 - 16 * alpha ^ 2 + 64 * (alpha ^ 2) ^ 2) /
      (2 * (3 - 16 * alpha ^ 2 + 48 * (alpha ^ 2) ^ 2)) = l2 := by dsimp [l2]; ring
  rw [hl2] at htr hdet
  rw [heq, hsim, charpoly_fin3,
    show K 0 0 + K 1 1 + K 2 2 = 1 + l1 + l2 by dsimp only [K]; rw [hk11]; linarith [htr],
    show (K 0 0 * K 1 1 - K 0 1 * K 1 0) + (K 0 0 * K 2 2 - K 0 2 * K 2 0) +
      (K 1 1 * K 2 2 - K 1 2 * K 2 1) = l1 + l2 + l1 * l2 by
      dsimp only [K]; rw [hk01, hk10, hk12, hk21, hk11]; linear_combination l1 * htr + hdet,
    show K.det = l1 * l2 by
      dsimp only [K]; rw [Matrix.det_fin_three, hk01, hk10, hk12, hk21, hk11]
      linear_combination l1 * hdet]
  simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1]; ring

/-- **Exact $P = 2$ Printed Zero-Neighbor Characteristic Polynomial at $\Delta t = 0$, $a = 1$**
(`alpha ≠ 0`, `dx ≠ 0`): eigenvalues are `-1`, `(1 - 8 * alpha^2) / (8 * alpha^2 + 2)`, and
`-(3 - 16 * alpha^2 + 64 * alpha^4) / (2 * (3 - 16 * alpha^2 + 48 * alpha^4))`.
At uniform nodes (`alpha = 1/4`) these equal `{-1, 1/5, -18/35}`; at Chebyshev nodes
(`chebyshevGaussCenteredNode 2 dx`, `alpha = sqrt 3 / 4`) they equal `{-1, -1/7, -2/3}`, matching
the $\mathrm{cfl} = 0$ intercepts of Figure 5 (`Lambda1.pdf`–`Lambda4.pdf`). -/
theorem charpoly_slPrintedZeroNeighborAmpMatrix_two_dt_zero (omega : ℝ) {alpha dx : ℝ}
    (halpha : alpha ≠ 0) (hdx : dx ≠ 0) :
    let l1 : ℝ := (1 - 8 * alpha ^ 2) / (8 * alpha ^ 2 + 2)
    let l2 : ℝ :=
      (3 - 16 * alpha ^ 2 + 64 * alpha ^ 4) / (2 * (3 - 16 * alpha ^ 2 + 48 * alpha ^ 4))
    (slPrintedZeroNeighborAmpMatrix omega 1 0 dx ![-alpha * dx, 0, alpha * dx]).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - Polynomial.C l1) * (Polynomial.X + Polynomial.C l2) := by
  intro l1 l2
  have heq : slPrintedZeroNeighborAmpMatrix omega 1 0 dx ![-alpha * dx, 0, alpha * dx] =
      slAmpTemplateP2 alpha 1 0 dx 0 (1 / 2) (1 / 2) 0 (-1) := by
    rw [slPrintedZeroNeighborAmpMatrix_eq_template]
    simp only [mul_zero, zero_div, sub_zero, add_zero]
  have hsim := (charpoly_slAmpTemplateP2 1 0 halpha hdx 0 (1 / 2) (1 / 2) 0 (-1)).1
  rw [mul_zero, zero_div] at hsim
  let K := slAmpUnitKernelEvenP2 (alpha ^ 2) 0 0 (1 / 2) (1 / 2) 0 (-1)
  obtain ⟨hk01, hk10, hk12, hk21, hk11, htr, hdet⟩ := (slAmpUnitKernelEvenP2_dt_zero_both alpha).2
  have hl2 : (3 - 16 * alpha ^ 2 + 64 * (alpha ^ 2) ^ 2) /
      (2 * (3 - 16 * alpha ^ 2 + 48 * (alpha ^ 2) ^ 2)) = l2 := by dsimp [l2]; ring
  rw [hl2] at htr hdet
  rw [heq, hsim, charpoly_fin3,
    show K 0 0 + K 1 1 + K 2 2 = l1 - 1 - l2 by dsimp only [K]; rw [hk11]; linarith [htr],
    show (K 0 0 * K 1 1 - K 0 1 * K 1 0) + (K 0 0 * K 2 2 - K 0 2 * K 2 0) +
      (K 1 1 * K 2 2 - K 1 2 * K 2 1) = l2 - l1 - l1 * l2 by
      dsimp only [K]; rw [hk01, hk10, hk12, hk21, hk11]; linear_combination l1 * htr + hdet,
    show K.det = l1 * l2 by
      dsimp only [K]; rw [Matrix.det_fin_three, hk01, hk10, hk12, hk21, hk11]
      linear_combination l1 * hdet]
  simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]; ring

/-- **Erratum Note on Literal Eq. (`lf_generalspacing_Norder.tex` lines 243,
256–258)**: the literal printed zero-neighbor matrix at `P = 2`, `alpha = 1 / 4`, `a = 1`, `dt = 0`
has eigenvalues `{-1, -18 / 35, -3 / 5}`, distinct from Figure 5 (`{-1, 1 / 5, -18 / 35}`). -/
theorem slLiteralPrintedZeroNeighborAmpMatrix_two_erratum (omega : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    let xi : Fin 3 → ℝ := ![-1 / 4 * dx, 0, 1 / 4 * dx]
    let Mlit : Matrix (Fin 3) (Fin 3) ℝ := -(slElemProjMatrix dx xi * Matrix.of fun s j ↦
      if s.1 = 0 then slFaceEvalRow (1 / 2 + omega * 0 / (2 * dx)) (-dx / 2) 0 xi j
      else if h : s.1 < 4 then
        (slVandermonde xi * (slAdvectedVandermonde xi 0)⁻¹) ⟨s.1 - 1, by omega⟩ j
      else slFaceEvalRow (1 / 2 - omega * 0 / (2 * dx)) (dx / 2) 0 xi j)
    Mlit.charpoly =
      (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (18 / 35)) *
        (Polynomial.X + Polynomial.C (3 / 5)) := by
  intro xi Mlit
  have hxi : xi = ![-(1 / 4) * dx, 0, (1 / 4) * dx] := by
    ext i; fin_cases i <;> simp [xi, neg_div]
  have heq : Mlit = slAmpTemplateP2 (1 / 4) 1 0 dx (1 / 2) 0 0 (1 / 2) (-1) := by
    dsimp [Mlit]; rw [hxi, slAmpTemplateP2, neg_one_smul, neg_inj]
    congr 1; ext s j
    simp only [slFaceEvalRow_def, one_smul]
    by_cases hs0 : s.1 = 0
    · simp [hs0]
    · by_cases hlt : s.1 < 4
      · simp [hlt]
      · simp [hlt]
  have hsim := (charpoly_slAmpTemplateP2 1 0 (alpha := 1 / 4) (by norm_num) hdx
    (1 / 2) 0 0 (1 / 2) (-1)).1
  rw [mul_zero, zero_div] at hsim
  rw [heq, hsim]
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ :=
    slAmpUnitKernelEvenP2_entries ((1 / 4 : ℝ) ^ 2) 0 (1 / 2) 0 0 (1 / 2) (-1)
  rw [charpoly_fin3, Matrix.det_fin_three, k00, k01, k02, k10, k11, k12, k20, k21, k22]
  norm_num
  symm
  calc (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (18 / 35 : ℝ)) *
        (Polynomial.X + Polynomial.C (3 / 5 : ℝ))
      = Polynomial.X ^ 3 + (1 + Polynomial.C (18 / 35 : ℝ) + Polynomial.C (3 / 5 : ℝ)) *
          Polynomial.X ^ 2 + (Polynomial.C (18 / 35 : ℝ) + Polynomial.C (3 / 5 : ℝ) +
            Polynomial.C (18 / 35 : ℝ) * Polynomial.C (3 / 5 : ℝ)) * Polynomial.X +
          Polynomial.C (18 / 35 : ℝ) * Polynomial.C (3 / 5 : ℝ) := by ring
    _ = Polynomial.X ^ 3 + Polynomial.C (1 + 18 / 35 + 3 / 5 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (18 / 35 + 3 / 5 + 18 / 35 * (3 / 5) : ℝ) * Polynomial.X +
          Polynomial.C (18 / 35 * (3 / 5) : ℝ) := by
        simp only [← Polynomial.C_1, ← Polynomial.C_add, ← Polynomial.C_mul]
    _ = _ := by norm_num

/-- Spectral regime of a `3 × 3` real matrix having three distinct real eigenvalues and all
complex eigenvalues strictly inside the open unit disk `‖μ‖ < 1`. -/
def slThreeRealUnitDiskSpectrum (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ μ₁ μ₂ μ₃ : ℝ, μ₁ < μ₂ ∧ μ₂ < μ₃ ∧
    (μ₁ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
    (μ₂ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
    (μ₃ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
    ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.im = 0 ∧ ‖μ‖ < 1

@[simp, grind =] lemma slThreeRealUnitDiskSpectrum_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    slThreeRealUnitDiskSpectrum M ↔ ∃ μ₁ μ₂ μ₃ : ℝ, μ₁ < μ₂ ∧ μ₂ < μ₃ ∧
      (μ₁ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
      (μ₂ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
      (μ₃ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.im = 0 ∧ ‖μ‖ < 1 := by rfl

/-- Spectral regime of a `3 × 3` real matrix having a non-real complex-conjugate eigenvalue pair
and all complex eigenvalues strictly inside the open unit disk `‖μ‖ < 1`. -/
def slConjPairUnitDiskSpectrum (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∃ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.im ≠ 0 ∧
      starRingEnd ℂ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧ μ ≠ starRingEnd ℂ μ) ∧
    ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖μ‖ < 1

@[simp, grind =] lemma slConjPairUnitDiskSpectrum_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    slConjPairUnitDiskSpectrum M ↔
      (∃ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.im ≠ 0 ∧
        starRingEnd ℂ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧ μ ≠ starRingEnd ℂ μ) ∧
      ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖μ‖ < 1 := by rfl

/-- Sufficient sign-change criterion on `-1 ≤ t0 < t1 < t2 < t3 ≤ 1` for a `3 × 3` real matrix to
have three distinct real eigenvalues strictly inside `(-1, 1)` (`slThreeRealUnitDiskSpectrum`). -/
theorem slThreeRealUnitDiskSpectrum_of_cubic {M : Matrix (Fin 3) (Fin 3) ℝ} {c2 c1 c0 : ℝ}
    (hcp : M.charpoly = Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X - Polynomial.C c0)
    {t0 t1 t2 t3 : ℝ} (hlt0 : -1 ≤ t0) (h01 : t0 < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (hlt3 : t3 ≤ 1)
    (hf0 : t0 ^ 3 - c2 * t0 ^ 2 + c1 * t0 - c0 < 0)
    (hf1 : 0 < t1 ^ 3 - c2 * t1 ^ 2 + c1 * t1 - c0)
    (hf2 : t2 ^ 3 - c2 * t2 ^ 2 + c1 * t2 - c0 < 0)
    (hf3 : 0 < t3 ^ 3 - c2 * t3 ^ 2 + c1 * t3 - c0) :
    slThreeRealUnitDiskSpectrum M := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - c2 * x ^ 2 + c1 * x - c0
  have hfc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨r1, hr1m, hr1z⟩ := intermediate_value_Icc h01.le hfc.continuousOn ⟨hf0.le, hf1.le⟩
  obtain ⟨r2, hr2m, hr2z⟩ := intermediate_value_Icc' h12.le hfc.continuousOn ⟨hf2.le, hf1.le⟩
  obtain ⟨r3, hr3m, hr3z⟩ := intermediate_value_Icc h23.le hfc.continuousOn ⟨hf2.le, hf3.le⟩
  have hr1_lo : t0 < r1 := lt_of_le_of_ne hr1m.1 fun h ↦ by rw [← h] at hr1z; linarith
  have hr1_hi : r1 < t1 := lt_of_le_of_ne hr1m.2 fun h ↦ by rw [h] at hr1z; linarith
  have hr2_lo : t1 < r2 := lt_of_le_of_ne hr2m.1 fun h ↦ by rw [← h] at hr2z; linarith
  have hr2_hi : r2 < t2 := lt_of_le_of_ne hr2m.2 fun h ↦ by rw [h] at hr2z; linarith
  have hr3_lo : t2 < r3 := lt_of_le_of_ne hr3m.1 fun h ↦ by rw [← h] at hr3z; linarith
  have hr3_hi : r3 < t3 := lt_of_le_of_ne hr3m.2 fun h ↦ by rw [h] at hr3z; linarith
  have h12_lt : r1 < r2 := lt_trans hr1_hi hr2_lo
  have h23_lt : r2 < r3 := lt_trans hr2_hi hr3_lo
  have hroot : ∀ r : ℝ, f r = 0 →
      (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot (r : ℂ) := fun r hr ↦ by
    rw [Polynomial.IsRoot.def, hcp]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Complex.coe_algebraMap]
    exact_mod_cast hr
  have hPC_ne : M.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hdeg : (M.charpoly.map (algebraMap ℝ ℂ)).natDegree = 3 := by
    rw [Polynomial.Monic.natDegree_map M.charpoly_monic, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hr1_mem : (r1 : ℂ) ∈ (M.charpoly.map (algebraMap ℝ ℂ)).roots :=
    (Polynomial.mem_roots hPC_ne).mpr (hroot r1 hr1z)
  have hr2_mem : (r2 : ℂ) ∈ (M.charpoly.map (algebraMap ℝ ℂ)).roots :=
    (Polynomial.mem_roots hPC_ne).mpr (hroot r2 hr2z)
  have hr3_mem : (r3 : ℂ) ∈ (M.charpoly.map (algebraMap ℝ ℂ)).roots :=
    (Polynomial.mem_roots hPC_ne).mpr (hroot r3 hr3z)
  rw [slThreeRealUnitDiskSpectrum_iff]
  refine ⟨r1, r2, r3, h12_lt, h23_lt,
    (mem_spectrum_complex_iff M r1).mpr (hroot r1 hr1z),
    (mem_spectrum_complex_iff M r2).mpr (hroot r2 hr2z),
    (mem_spectrum_complex_iff M r3).mpr (hroot r3 hr3z), fun μ hμ ↦ ?_⟩
  rw [mem_spectrum_complex_iff] at hμ
  have hμ_mem : μ ∈ (M.charpoly.map (algebraMap ℝ ℂ)).roots :=
    (Polynomial.mem_roots hPC_ne).mpr hμ
  have hcases : μ = (r1 : ℂ) ∨ μ = (r2 : ℂ) ∨ μ = (r3 : ℂ) := by
    by_contra hnone; push Not at hnone
    let S : Finset ℂ := {μ, (r1 : ℂ), (r2 : ℂ), (r3 : ℂ)}
    have hcard4 : S.card = 4 := by
      have h12c : (r1 : ℂ) ≠ (r2 : ℂ) := by exact_mod_cast h12_lt.ne
      have h13c : (r1 : ℂ) ≠ (r3 : ℂ) := by exact_mod_cast (lt_trans h12_lt h23_lt).ne
      have h23c : (r2 : ℂ) ≠ (r3 : ℂ) := by exact_mod_cast h23_lt.ne
      rw [Finset.card_insert_of_notMem (by simp [hnone.1, hnone.2.1, hnone.2.2]),
        Finset.card_insert_of_notMem (by simp [h12c, h13c]),
        Finset.card_insert_of_notMem (by simp [h23c]), Finset.card_singleton]
    have hle : S.val ≤ (M.charpoly.map (algebraMap ℝ ℂ)).roots :=
      (Multiset.le_iff_subset S.nodup).mpr fun z hz ↦ by
        simp only [S, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hle_card := Multiset.card_le_card hle
    have hroots_le := Polynomial.card_roots' (M.charpoly.map (algebraMap ℝ ℂ))
    change S.card ≤ (M.charpoly.map (algebraMap ℝ ℂ)).roots.card at hle_card
    omega
  have hnorm_ofReal : ∀ r : ℝ, t0 < r → r < t3 → ‖(r : ℂ)‖ < 1 := fun r hlo hhi ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  rcases hcases with rfl | rfl | rfl
  · exact ⟨Complex.ofReal_im r1, hnorm_ofReal r1 hr1_lo (by linarith [h12_lt, h23_lt, hr3_hi])⟩
  · exact ⟨Complex.ofReal_im r2, hnorm_ofReal r2 (by linarith [hr1_lo, h12_lt])
      (by linarith [h23_lt, hr3_hi])⟩
  · exact ⟨Complex.ofReal_im r3, hnorm_ofReal r3 (by linarith [hr1_lo, h12_lt, h23_lt]) hr3_hi⟩

/-- Sufficient negative-discriminant and Vieta criterion for a `3 × 3` real matrix to have a
non-real complex-conjugate eigenvalue pair and all eigenvalues strictly inside the open unit disk
(`slConjPairUnitDiskSpectrum`). -/
theorem slConjPairUnitDiskSpectrum_of_cubic {M : Matrix (Fin 3) (Fin 3) ℝ} {c2 c1 c0 : ℝ}
    (hcp : M.charpoly = Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X - Polynomial.C c0)
    (hdisc : 18 * (-c2) * c1 * (-c0) - 4 * (-c2) ^ 3 * (-c0) + (-c2) ^ 2 * c1 ^ 2 -
      4 * c1 ^ 3 - 27 * (-c0) ^ 2 < 0)
    {a0 a1 : ℝ} (ha0_lo : -1 < a0) (ha01 : a0 < a1) (ha1_hi : a1 < 1)
    (hf0 : a0 ^ 3 - c2 * a0 ^ 2 + c1 * a0 - c0 < 0)
    (hf1 : 0 < a1 ^ 3 - c2 * a1 ^ 2 + c1 * a1 - c0)
    (hq : ∀ r : ℝ, r ∈ Set.Ioo a0 a1 → r ≠ 0 ∧ c0 / r < 1) :
    slConjPairUnitDiskSpectrum M := by
  let PC : Polynomial ℂ := M.charpoly.map (algebraMap ℝ ℂ)
  have hPC_monic : PC.Monic := M.charpoly_monic.map (algebraMap ℝ ℂ)
  have hPC_splits : PC.Splits := IsAlgClosed.splits PC
  have hPC_deg : PC.natDegree = 3 := by
    dsimp only [PC]
    rw [Polynomial.Monic.natDegree_map M.charpoly_monic, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hPC_card : PC.roots.card = 3 := by rw [← hPC_splits.natDegree_eq_card_roots, hPC_deg]
  have hPC_ne : PC ≠ 0 := hPC_monic.ne_zero
  have hex_nonreal : ∃ μ₀ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ₀.im ≠ 0 := by
    by_contra hall; push Not at hall
    have hsplitR : M.charpoly.Splits := by
      refine Polynomial.Splits.of_splits_map_of_injective Complex.ofReal_injective hPC_splits ?_
      intro z hz
      have hz_spec : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) :=
        (mem_spectrum_complex_iff M z).mpr ((Polynomial.mem_roots hPC_ne).mp hz)
      have hz0 := hall z hz_spec
      exact ⟨z.re, Complex.ext rfl hz0.symm⟩
    have hR_deg : M.charpoly.natDegree = 3 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hR_card : M.charpoly.roots.card = 3 := by rw [← hsplitR.natDegree_eq_card_roots, hR_deg]
    have hne0 : M.charpoly.roots ≠ 0 := by intro h; simp [h] at hR_card
    obtain ⟨x1, hx1⟩ := Multiset.exists_mem_of_ne_zero hne0
    let rem1 := M.charpoly.roots.erase x1
    have hrem1_card : rem1.card = 2 := by
      have h := Multiset.card_erase_add_one hx1
      change rem1.card + 1 = M.charpoly.roots.card at h
      omega
    have hne1 : rem1 ≠ 0 := by intro h; simp [h] at hrem1_card
    obtain ⟨x2, hx2⟩ := Multiset.exists_mem_of_ne_zero hne1
    let rem2 := rem1.erase x2
    have hrem2_card : rem2.card = 1 := by
      have h := Multiset.card_erase_add_one hx2
      change rem2.card + 1 = rem1.card at h
      omega
    obtain ⟨x3, hx3_eq⟩ := Multiset.card_eq_one.mp hrem2_card
    have hrootsR : M.charpoly.roots = x1 ::ₘ x2 ::ₘ {x3} := by
      rw [← hx3_eq, Multiset.cons_erase hx2, Multiset.cons_erase hx1]
    have hprod := hsplitR.eq_prod_roots_of_monic M.charpoly_monic
    rw [hrootsR] at hprod
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton] at hprod
    have hprod' : M.charpoly =
        Polynomial.X ^ 3 - Polynomial.C (x1 + x2 + x3) * Polynomial.X ^ 2 +
        Polynomial.C (x1 * x2 + x2 * x3 + x3 * x1) * Polynomial.X -
        Polynomial.C (x1 * x2 * x3) := by
      rw [hprod]; simp only [Polynomial.C_add, Polynomial.C_mul]; ring
    have hcf : ∀ k : ℕ, (Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X - Polynomial.C c0).coeff k = (Polynomial.X ^ 3 -
        Polynomial.C (x1 + x2 + x3) * Polynomial.X ^ 2 +
        Polynomial.C (x1 * x2 + x2 * x3 + x3 * x1) * Polynomial.X -
        Polynomial.C (x1 * x2 * x3)).coeff k := fun k ↦ congrArg (·.coeff k) (hcp.symm.trans hprod')
    have h2 := hcf 2; have h1 := hcf 1; have h0 := hcf 0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
    norm_num at h2 h1 h0
    have hid : 18 * (-c2) * c1 * (-c0) - 4 * (-c2) ^ 3 * (-c0) + (-c2) ^ 2 * c1 ^ 2 -
        4 * c1 ^ 3 - 27 * (-c0) ^ 2 = ((x1 - x2) * (x2 - x3) * (x3 - x1)) ^ 2 := by
      rw [show c2 = x1 + x2 + x3 by linarith, show c1 = x1 * x2 + x2 * x3 + x3 * x1 by linarith,
        show c0 = x1 * x2 * x3 by linarith]; ring
    linarith [sq_nonneg ((x1 - x2) * (x2 - x3) * (x3 - x1))]
  obtain ⟨μ₀, hμ₀_spec, hμ₀_im⟩ := hex_nonreal
  have hconj_spec : starRingEnd ℂ μ₀ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) :=
    (mem_spectrum_complex_iff M _).mpr
      (isRoot_conj_map_ofReal ((mem_spectrum_complex_iff M μ₀).mp hμ₀_spec))
  have hconj_ne : μ₀ ≠ starRingEnd ℂ μ₀ := fun heq ↦ by
    have := congrArg Complex.im heq; simp only [Complex.conj_im] at this; exact hμ₀_im (by linarith)
  have hμ₀_mem : μ₀ ∈ PC.roots :=
    (Polynomial.mem_roots hPC_ne).mpr ((mem_spectrum_complex_iff M μ₀).mp hμ₀_spec)
  have hconj_mem : starRingEnd ℂ μ₀ ∈ PC.roots :=
    (Polynomial.mem_roots hPC_ne).mpr ((mem_spectrum_complex_iff M _).mp hconj_spec)
  let rem := (PC.roots.erase μ₀).erase (starRingEnd ℂ μ₀)
  have hrem_mem : starRingEnd ℂ μ₀ ∈ PC.roots.erase μ₀ :=
    (Multiset.mem_erase_of_ne hconj_ne.symm).mpr hconj_mem
  have hroots_eq : PC.roots = μ₀ ::ₘ starRingEnd ℂ μ₀ ::ₘ rem := by
    rw [Multiset.cons_erase hrem_mem, Multiset.cons_erase hμ₀_mem]
  have hrem_card : rem.card = 1 := by
    have := congrArg Multiset.card hroots_eq; simp [hPC_card] at this; omega
  obtain ⟨r1, hr1_eq⟩ := Multiset.card_eq_one.mp hrem_card
  rw [hr1_eq] at hroots_eq
  have hprodC := hPC_splits.eq_prod_roots_of_monic hPC_monic
  rw [hroots_eq] at hprodC
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at hprodC
  have hprodC' : PC = Polynomial.X ^ 3 -
      Polynomial.C (μ₀ + starRingEnd ℂ μ₀ + r1) * Polynomial.X ^ 2 +
      Polynomial.C (μ₀ * starRingEnd ℂ μ₀ + μ₀ * r1 + starRingEnd ℂ μ₀ * r1) * Polynomial.X -
      Polynomial.C (μ₀ * starRingEnd ℂ μ₀ * r1) := by
    rw [hprodC]; simp only [Polynomial.C_add, Polynomial.C_mul]; ring
  have hPC_eq : PC = (Polynomial.X ^ 3 - Polynomial.C (c2 : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (c1 : ℂ) * Polynomial.X - Polynomial.C (c0 : ℂ)) := by
    simp only [PC, hcp, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
  have hcoeff2 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) (hPC_eq.symm.trans hprodC')
  have hcoeff0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) (hPC_eq.symm.trans hprodC')
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff2 hcoeff0
  norm_num at hcoeff2 hcoeff0
  have hsum_eq : μ₀ + starRingEnd ℂ μ₀ + r1 = (c2 : ℂ) := by linear_combination hcoeff2
  have hprod_eq : μ₀ * starRingEnd ℂ μ₀ * r1 = (c0 : ℂ) := hcoeff0.symm
  have hr1_im : r1.im = 0 := by
    have := congrArg Complex.im hsum_eq
    simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im] at this
    linarith
  let x1 : ℝ := r1.re
  have hr1_real : r1 = (x1 : ℂ) := Complex.ext rfl (hr1_im.trans (Complex.ofReal_im x1).symm)
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - c2 * x ^ 2 + c1 * x - c0
  obtain ⟨y1, hy1_mem, hy1_zero⟩ := intermediate_value_Icc ha01.le
    (by dsimp [f]; fun_prop : ContinuousOn f (Set.Icc a0 a1)) ⟨hf0.le, hf1.le⟩
  have hy1_lo : a0 < y1 := lt_of_le_of_ne hy1_mem.1 fun h ↦ by rw [← h] at hy1_zero; linarith
  have hy1_hi : y1 < a1 := lt_of_le_of_ne hy1_mem.2 fun h ↦ by rw [h] at hy1_zero; linarith
  have hy1_root : PC.IsRoot (y1 : ℂ) := by
    rw [hPC_eq, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    exact_mod_cast hy1_zero
  have hy1_mem_roots : (y1 : ℂ) ∈ PC.roots := (Polynomial.mem_roots hPC_ne).mpr hy1_root
  rw [hroots_eq] at hy1_mem_roots
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hy1_mem_roots
  have hy1_eq : (y1 : ℂ) = (x1 : ℂ) := by
    rcases hy1_mem_roots with h | h | h
    · exact False.elim (hμ₀_im (by simpa using congrArg Complex.im h.symm))
    · exact False.elim (hμ₀_im (by
        have := congrArg Complex.im h.symm
        simp only [Complex.ofReal_im, Complex.conj_im] at this
        linarith))
    · rwa [hr1_real] at h
  have hx1_mem : x1 ∈ Set.Ioo a0 a1 := by
    have : x1 = y1 := Complex.ofReal_injective hy1_eq.symm
    rw [this]; exact ⟨hy1_lo, hy1_hi⟩
  obtain ⟨hx1_ne, hx1_q⟩ := hq x1 hx1_mem
  have hnsq_eq : Complex.normSq μ₀ = c0 / x1 := by
    rw [hr1_real] at hprod_eq
    have hre := congrArg Complex.re hprod_eq
    have hm : μ₀ * starRingEnd ℂ μ₀ = ((Complex.normSq μ₀ : ℝ) : ℂ) := Complex.mul_conj μ₀
    rw [hm, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact (eq_div_iff hx1_ne).mpr hre
  have hμ₀_lt : ‖μ₀‖ < 1 := by
    have hsq : ‖μ₀‖ ^ 2 < 1 ^ 2 := by rw [Complex.sq_norm, hnsq_eq]; linarith
    exact (sq_lt_sq₀ (norm_nonneg μ₀) zero_le_one).mp hsq
  rw [slConjPairUnitDiskSpectrum_iff]
  refine ⟨⟨μ₀, hμ₀_spec, hμ₀_im, hconj_spec, hconj_ne⟩, fun μ hμ ↦ ?_⟩
  rw [mem_spectrum_complex_iff] at hμ
  have hμ_mem : μ ∈ PC.roots := (Polynomial.mem_roots hPC_ne).mpr hμ
  rw [hroots_eq] at hμ_mem
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hμ_mem
  rcases hμ_mem with rfl | rfl | rfl
  · exact hμ₀_lt
  · simpa using hμ₀_lt
  · rw [hr1_real, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx1_mem.1], by linarith [hx1_mem.2]⟩

private lemma charpoly_fin3_entries {M K : Matrix (Fin 3) (Fin 3) ℝ}
    (hcp : M.charpoly = K.charpoly) {k00 k01 k02 k10 k11 k12 k20 k21 k22 c2 c1 c0 : ℝ}
    (e00 : K 0 0 = k00) (e01 : K 0 1 = k01) (e02 : K 0 2 = k02)
    (e10 : K 1 0 = k10) (e11 : K 1 1 = k11) (e12 : K 1 2 = k12)
    (e20 : K 2 0 = k20) (e21 : K 2 1 = k21) (e22 : K 2 2 = k22)
    (htr : k00 + k11 + k22 = c2)
    (hm2 : (k00 * k11 - k01 * k10) + (k00 * k22 - k02 * k20) + (k11 * k22 - k12 * k21) = c1)
    (hdet : k00 * (k11 * k22 - k12 * k21) - k01 * (k10 * k22 - k12 * k20) +
      k02 * (k10 * k21 - k11 * k20) = c0) :
    M.charpoly = Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X - Polynomial.C c0 := by
  have hdet' : k00 * k11 * k22 - k00 * k12 * k21 - k01 * k10 * k22 + k01 * k12 * k20 +
      k02 * k10 * k21 - k02 * k11 * k20 = c0 := by linear_combination hdet
  rw [hcp, charpoly_fin3, Matrix.det_fin_three,
    e00, e01, e02, e10, e11, e12, e20, e21, e22, htr, hm2, hdet']

private lemma unif_symm (dx : ℝ) :
    (![-1 / 4 * dx, 0, 1 / 4 * dx] : Fin 3 → ℝ) = ![-(1 / 4) * dx, 0, (1 / 4) * dx] := by
  ext i; fin_cases i <;> simp [neg_div]

private lemma cheb2_symm (dx : ℝ) : chebyshevGaussCenteredNode 2 dx =
    ![-(Real.sqrt 3 / 4) * dx, 0, (Real.sqrt 3 / 4) * dx] := by
  rw [chebyshevGaussCenteredNode_two dx]; ext m; fin_cases m <;> simp [neg_div]

private lemma sqrt3_div_4_sq : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **Symbolic $P = 2$ Repaired Zero-Neighbor Uniform Characteristic Polynomial**
(`alpha = 1 / 4`, all `omega, a, dt`, `dx ≠ 0`, `r := a * dt / dx`). -/
theorem charpoly_slZeroNeighborAmpMatrix_two_uniform (omega a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    let r : ℝ := a * dt / dx
    let c2 : ℝ := 74 / 35 - 16 / 7 * r ^ 2 - 108 / 35 * omega * r ^ 2
    let c1 : ℝ := 249 / 175 + 48 / 35 * r ^ 2 - 108 / 35 * omega * r ^ 2 -
      34 / 175 * omega ^ 2 * r ^ 2 + 32 / 35 * omega ^ 2 * r ^ 4
    let c0 : ℝ := 54 / 175 - 34 / 175 * omega ^ 2 * r ^ 2
    (slZeroNeighborAmpMatrix omega a dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]).charpoly =
      Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X - Polynomial.C c0 := by
  intro r c2 c1 c0
  have heq : slZeroNeighborAmpMatrix omega a dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx] =
      slAmpTemplateP2 (1 / 4) a dt dx (1 / 2 - omega * r / 2) 0 0 (1 / 2 + omega * r / 2) 1 := by
    rw [unif_symm, slZeroNeighborAmpMatrix_eq_template,
      show omega * dt * a / (2 * dx) = omega * r / 2 by dsimp [r]; ring]
  have hsim := (charpoly_slAmpTemplateP2 a dt (alpha := 1 / 4) (by norm_num) hdx
    (1 / 2 - omega * r / 2) 0 0 (1 / 2 + omega * r / 2) 1).1
  rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at hsim
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ :=
    slAmpUnitKernelEvenP2_entries (1 / 16) r (1 / 2 - omega * r / 2) 0 0 (1 / 2 + omega * r / 2) 1
  exact charpoly_fin3_entries (heq ▸ hsim) k00 k01 k02 k10 k11 k12 k20 k21 k22
    (by dsimp [c2]; norm_num; ring) (by dsimp [c1]; norm_num; ring) (by dsimp [c0]; norm_num; ring)

/-- **Symbolic $P = 2$ Repaired Zero-Neighbor Chebyshev Characteristic Polynomial**
(`chebyshevGaussCenteredNode 2 dx`, all `omega, a, dt`, `dx ≠ 0`, `r := a * dt / dx`). -/
theorem charpoly_slZeroNeighborAmpMatrix_two_chebyshev (omega a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    let r : ℝ := a * dt / dx
    let c2 : ℝ := 50 / 21 - 16 / 9 * r ^ 2 - 148 / 63 * omega * r ^ 2
    let c1 : ℝ := 13 / 7 + 80 / 63 * r ^ 2 - 148 / 63 * omega * r ^ 2 -
      2 / 21 * omega ^ 2 * r ^ 2 + 32 / 63 * omega ^ 2 * r ^ 4
    let c0 : ℝ := 10 / 21 - 2 / 21 * omega ^ 2 * r ^ 2
    (slZeroNeighborAmpMatrix omega a dt dx (chebyshevGaussCenteredNode 2 dx)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X - Polynomial.C c0 := by
  intro r c2 c1 c0
  have heq : slZeroNeighborAmpMatrix omega a dt dx (chebyshevGaussCenteredNode 2 dx) =
      slAmpTemplateP2 (Real.sqrt 3 / 4) a dt dx
        (1 / 2 - omega * r / 2) 0 0 (1 / 2 + omega * r / 2) 1 := by
    rw [cheb2_symm, slZeroNeighborAmpMatrix_eq_template,
      show omega * dt * a / (2 * dx) = omega * r / 2 by dsimp [r]; ring]
  have hsim := (charpoly_slAmpTemplateP2 a dt (by positivity : Real.sqrt 3 / 4 ≠ 0) hdx
    (1 / 2 - omega * r / 2) 0 0 (1 / 2 + omega * r / 2) 1).1
  rw [sqrt3_div_4_sq] at hsim
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ :=
    slAmpUnitKernelEvenP2_entries (3 / 16) r (1 / 2 - omega * r / 2) 0 0 (1 / 2 + omega * r / 2) 1
  exact charpoly_fin3_entries (heq ▸ hsim) k00 k01 k02 k10 k11 k12 k20 k21 k22
    (by dsimp [c2]; norm_num; ring) (by dsimp [c1]; norm_num; ring) (by dsimp [c0]; norm_num; ring)

/-- **Symbolic $P = 2$ Printed Figure 5 Uniform Characteristic Polynomial**
(`alpha = 1 / 4`, `a = 1`, all `omega, dt`, `dx ≠ 0`, `r := dt / dx`). -/
theorem charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform (omega dt : ℝ) {dx : ℝ}
    (hdx : dx ≠ 0) :
    let r : ℝ := dt / dx
    let c2 : ℝ := -46 / 35 + 16 / 7 * r ^ 2 - 52 / 35 * omega * r ^ 2
    let c1 : ℝ := 37 / 175 - 16 / 35 * r ^ 2 + 52 / 35 * omega * r ^ 2 +
      34 / 175 * omega ^ 2 * r ^ 2 - 32 / 35 * omega ^ 2 * r ^ 4
    let c0 : ℝ := 18 / 175 - 34 / 175 * omega ^ 2 * r ^ 2
    (slPrintedZeroNeighborAmpMatrix omega 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx]).charpoly =
      Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X - Polynomial.C c0 := by
  intro r c2 c1 c0
  have heq : slPrintedZeroNeighborAmpMatrix omega 1 dt dx ![-1 / 4 * dx, 0, 1 / 4 * dx] =
      slAmpTemplateP2 (1 / 4) 1 dt dx 0 (1 / 2 - omega * r / 2)
        (1 / 2 + omega * r / 2) 0 (-1) := by
    rw [unif_symm, slPrintedZeroNeighborAmpMatrix_eq_template,
      show omega * dt / (2 * dx) = omega * r / 2 by dsimp [r]; ring]
  have hsim := (charpoly_slAmpTemplateP2 1 dt (alpha := 1 / 4) (by norm_num) hdx
    0 (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) 0 (-1)).1
  rw [show 1 * dt / dx = r by dsimp [r]; ring, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at hsim
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ :=
    slAmpUnitKernelEvenP2_entries (1 / 16) r
      0 (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) 0 (-1)
  exact charpoly_fin3_entries (heq ▸ hsim) k00 k01 k02 k10 k11 k12 k20 k21 k22
    (by dsimp [c2]; norm_num; ring) (by dsimp [c1]; norm_num; ring) (by dsimp [c0]; norm_num; ring)

/-- **Symbolic $P = 2$ Printed Figure 5 Chebyshev Characteristic Polynomial**
(`chebyshevGaussCenteredNode 2 dx`, `a = 1`, all `omega, dt`, `dx ≠ 0`, `r := dt / dx`). -/
theorem charpoly_slPrintedZeroNeighborAmpMatrix_two_chebyshev (omega dt : ℝ) {dx : ℝ}
    (hdx : dx ≠ 0) :
    let r : ℝ := dt / dx
    let c2 : ℝ := -38 / 21 + 16 / 9 * r ^ 2 - 76 / 63 * omega * r ^ 2
    let c1 : ℝ := 19 / 21 + 16 / 63 * r ^ 2 + 76 / 63 * omega * r ^ 2 +
      2 / 21 * omega ^ 2 * r ^ 2 - 32 / 63 * omega ^ 2 * r ^ 4
    let c0 : ℝ := -2 / 21 - 2 / 21 * omega ^ 2 * r ^ 2
    (slPrintedZeroNeighborAmpMatrix omega 1 dt dx (chebyshevGaussCenteredNode 2 dx)).charpoly =
      Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X - Polynomial.C c0 := by
  intro r c2 c1 c0
  have heq : slPrintedZeroNeighborAmpMatrix omega 1 dt dx (chebyshevGaussCenteredNode 2 dx) =
      slAmpTemplateP2 (Real.sqrt 3 / 4) 1 dt dx 0 (1 / 2 - omega * r / 2)
        (1 / 2 + omega * r / 2) 0 (-1) := by
    rw [cheb2_symm, slPrintedZeroNeighborAmpMatrix_eq_template,
      show omega * dt / (2 * dx) = omega * r / 2 by dsimp [r]; ring]
  have hsim := (charpoly_slAmpTemplateP2 1 dt (by positivity : Real.sqrt 3 / 4 ≠ 0) hdx
    0 (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) 0 (-1)).1
  rw [show 1 * dt / dx = r by dsimp [r]; ring, sqrt3_div_4_sq] at hsim
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ :=
    slAmpUnitKernelEvenP2_entries (3 / 16) r
      0 (1 / 2 - omega * r / 2) (1 / 2 + omega * r / 2) 0 (-1)
  exact charpoly_fin3_entries (heq ▸ hsim) k00 k01 k02 k10 k11 k12 k20 k21 k22
    (by dsimp [c2]; norm_num; ring) (by dsimp [c1]; norm_num; ring) (by dsimp [c0]; norm_num; ring)

/-- **Repaired Zero-Neighbor `P = 2` Complex-Conjugate Stability**: at `alpha = 1 / 4`, `a = 1`,
`omega = 1`, `dt / dx = 1 / 8` (`dx ≠ 0`), `slZeroNeighborAmpMatrix` has a non-real complex
conjugate eigenvalue pair, yet every complex eigenvalue lies in the open unit disk (`‖μ‖ < 1`). -/
theorem slZeroNeighborAmpMatrix_two_complex_conjugate_yet_stable {dx : ℝ} (hdx : dx ≠ 0) :
    let M := slZeroNeighborAmpMatrix 1 1 (dx / 8) dx ![-1 / 4 * dx, 0, 1 / 4 * dx]
    slConjPairUnitDiskSpectrum M := by
  intro M
  have hcp0 := charpoly_slZeroNeighborAmpMatrix_two_uniform 1 1 (dx / 8) hdx
  dsimp only at hcp0
  have hcp : M.charpoly = Polynomial.X ^ 3 - Polynomial.C (1137 / 560) * Polynomial.X ^ 2 +
      Polynomial.C (31209 / 22400) * Polynomial.X - Polynomial.C (1711 / 5600) := by
    dsimp [M]; rw [hcp0, show 1 * (dx / 8) / dx = 1 / 8 by field_simp [hdx]]; norm_num
  refine slConjPairUnitDiskSpectrum_of_cubic hcp (a0 := 2 / 5) (a1 := 4 / 5)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun r ⟨hlo, hhi⟩ ↦
      ⟨by linarith, (div_lt_one (by linarith)).mpr (by linarith)⟩)
  all_goals norm_num

/-- **Repaired Zero-Neighbor `P = 2` Chebyshev Regime Transition** (`chebyshevGaussCenteredNode 2`,
`a = 1`, `omega = 1`, `dx ≠ 0`): at `dt / dx = 1 / 25` all 3 eigenvalues are real, distinct, and in
`(-1, 1)`; at `dt / dx = 1 / 10` branches have merged into a non-real complex-conjugate pair yet all
eigenvalues still satisfy `‖μ‖ < 1`. -/
theorem slZeroNeighborAmpMatrix_two_chebyshev_regime {dx : ℝ} (hdx : dx ≠ 0) :
    let xi := chebyshevGaussCenteredNode 2 dx
    let M1 := slZeroNeighborAmpMatrix 1 1 (dx / 25) dx xi
    let M2 := slZeroNeighborAmpMatrix 1 1 (dx / 10) dx xi
    slThreeRealUnitDiskSpectrum M1 ∧ slConjPairUnitDiskSpectrum M2 := by
  intro xi M1 M2
  have hcp1_0 := charpoly_slZeroNeighborAmpMatrix_two_chebyshev 1 1 (dx / 25) hdx
  have hcp2_0 := charpoly_slZeroNeighborAmpMatrix_two_chebyshev 1 1 (dx / 10) hdx
  dsimp only at hcp1_0 hcp2_0
  have hcp1 : M1.charpoly = Polynomial.X ^ 3 - Polynomial.C (18698 / 7875) * Polynomial.X ^ 2 +
      Polynomial.C (15218969 / 8203125) * Polynomial.X - Polynomial.C (6248 / 13125) := by
    dsimp [M1]; rw [hcp1_0, show 1 * (dx / 25) / dx = 1 / 25 by field_simp [hdx]]; norm_num
  have hcp2 : M2.charpoly = Polynomial.X ^ 3 - Polynomial.C (737 / 315) * Polynomial.X ^ 2 +
      Polynomial.C (48443 / 26250) * Polynomial.X - Polynomial.C (499 / 1050) := by
    dsimp [M2]; rw [hcp2_0, show 1 * (dx / 10) / dx = 1 / 10 by field_simp [hdx]]; norm_num
  constructor
  · refine slThreeRealUnitDiskSpectrum_of_cubic hcp1 (t0 := 0) (t1 := 4 / 5)
      (t2 := 9 / 10) (t3 := 49 / 50) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine slConjPairUnitDiskSpectrum_of_cubic hcp2 (a0 := 1 / 2) (a1 := 9 / 10)
      ?_ ?_ ?_ ?_ ?_ ?_ (fun r ⟨hlo, hhi⟩ ↦
        ⟨by linarith, (div_lt_one (by linarith)).mpr (by linarith)⟩) <;> norm_num

/-- **Figure 5 (`Lambda1`–`Lambda4`) Uniform Regime Transition**: at equidistant `alpha = 1 / 4`,
`a = 1`, `omega = 1`, `dx ≠ 0`, `slPrintedZeroNeighborAmpMatrix` has 3 distinct real eigenvalues in
`(-1, 1)` at `dt / dx = 1 / 5` (`cfl = 4 / 5`), and merged complex-conjugate eigenvalues inside
the open unit disk (`‖μ‖ < 1`) at `dt / dx = 1 / 4` (`cfl = 1`). -/
theorem slPrintedZeroNeighborAmpMatrix_two_uniform_regime {dx : ℝ} (hdx : dx ≠ 0) :
    let xi : Fin 3 → ℝ := ![-1 / 4 * dx, 0, 1 / 4 * dx]
    let M1 := slPrintedZeroNeighborAmpMatrix 1 1 (dx / 5) dx xi
    let M2 := slPrintedZeroNeighborAmpMatrix 1 1 (dx / 4) dx xi
    slThreeRealUnitDiskSpectrum M1 ∧ slConjPairUnitDiskSpectrum M2 := by
  intro xi M1 M2
  have hcp1_0 := charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform 1 (dx / 5) hdx
  have hcp2_0 := charpoly_slPrintedZeroNeighborAmpMatrix_two_uniform 1 (dx / 4) hdx
  dsimp only at hcp1_0 hcp2_0
  have hcp1 : M1.charpoly = Polynomial.X ^ 3 - Polynomial.C (-1122 / 875) * Polynomial.X ^ 2 +
      Polynomial.C (809 / 3125) * Polynomial.X - Polynomial.C (416 / 4375) := by
    dsimp [M1]; rw [hcp1_0, show (dx / 5) / dx = 1 / 5 by field_simp [hdx]]; norm_num
  have hcp2 : M2.charpoly = Polynomial.X ^ 3 - Polynomial.C (-177 / 140) * Polynomial.X ^ 2 +
      Polynomial.C (199 / 700) * Polynomial.X - Polynomial.C (127 / 1400) := by
    dsimp [M2]; rw [hcp2_0, show (dx / 4) / dx = 1 / 4 by field_simp [hdx]]; norm_num
  constructor
  · refine slThreeRealUnitDiskSpectrum_of_cubic hcp1 (t0 := -9 / 10) (t1 := -3 / 4)
      (t2 := 0) (t3 := 1 / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine slConjPairUnitDiskSpectrum_of_cubic hcp2 (a0 := 1 / 8) (a1 := 1 / 2)
      ?_ ?_ ?_ ?_ ?_ ?_ (fun r ⟨hlo, hhi⟩ ↦
        ⟨by linarith, (div_lt_one (by linarith)).mpr (by linarith)⟩) <;> norm_num

/-- **Figure 5 (`Lambda1`–`Lambda4`) Chebyshev Regime Transition**: at
`chebyshevGaussCenteredNode 2`, `a = 1`, `omega = 1`, `dx ≠ 0`, `slPrintedZeroNeighborAmpMatrix` has
3 distinct real eigenvalues in `(-1, 1)` at `dt / dx = 1 / 10`, and merged complex-conjugate
eigenvalues inside `‖μ‖ < 1` at `dt / dx = 1 / 8`. -/
theorem slPrintedZeroNeighborAmpMatrix_two_chebyshev_regime {dx : ℝ} (hdx : dx ≠ 0) :
    let xi := chebyshevGaussCenteredNode 2 dx
    let M1 := slPrintedZeroNeighborAmpMatrix 1 1 (dx / 10) dx xi
    let M2 := slPrintedZeroNeighborAmpMatrix 1 1 (dx / 8) dx xi
    slThreeRealUnitDiskSpectrum M1 ∧ slConjPairUnitDiskSpectrum M2 := by
  intro xi M1 M2
  have hcp1_0 := charpoly_slPrintedZeroNeighborAmpMatrix_two_chebyshev 1 (dx / 10) hdx
  have hcp2_0 := charpoly_slPrintedZeroNeighborAmpMatrix_two_chebyshev 1 (dx / 8) hdx
  dsimp only at hcp1_0 hcp2_0
  have hcp1 : M1.charpoly = Polynomial.X ^ 3 - Polynomial.C (-947 / 525) * Polynomial.X ^ 2 +
      Polynomial.C (3451 / 3750) * Polynomial.X - Polynomial.C (-101 / 1050) := by
    dsimp [M1]; rw [hcp1_0, show (dx / 10) / dx = 1 / 10 by field_simp [hdx]]; norm_num
  have hcp2 : M2.charpoly = Polynomial.X ^ 3 - Polynomial.C (-605 / 336) * Polynomial.X ^ 2 +
      Polynomial.C (2497 / 2688) * Polynomial.X - Polynomial.C (-65 / 672) := by
    dsimp [M2]; rw [hcp2_0, show (dx / 8) / dx = 1 / 8 by field_simp [hdx]]; norm_num
  constructor
  · refine slThreeRealUnitDiskSpectrum_of_cubic hcp1 (t0 := -19 / 20) (t1 := -4 / 5)
      (t2 := -1 / 2) (t3 := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine slConjPairUnitDiskSpectrum_of_cubic hcp2 (a0 := -1 / 4) (a1 := -1 / 8)
      ?_ ?_ ?_ ?_ ?_ ?_ (fun r ⟨hlo, hhi⟩ ↦ ⟨by linarith, by
        rw [div_lt_one_of_neg (by linarith)]; linarith⟩) <;> norm_num

end PeriodicAndZeroNeighborP2Eigenvalues

end Papers.arxiv_2212_11407
end
