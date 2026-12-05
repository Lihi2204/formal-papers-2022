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

public import Papers.arxiv_2212_11407.ZerothOrder

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Explicit High-Order Semi-Lagrangian Nodal Method: General-Order Analysis & Effective Wavenumber

This module formalizes in Lean with standard Lean axioms Section 3.3 of Gustaaf B. Jacobs,
Hareshram Natarajan, Pavel Popov, and David A. Kopriva, *Analysis of an Explicit, High-Order
Semi-Lagrangian Nodal Method* (`arXiv:2212.11407v1`): the square and advected Vandermonde matrix
formulation, three-element and periodic/zero-neighbor amplification operators, equidistant nodal
convergence theory, exact $P = 2$ and $P = 4$ Modified Equations, and Section 3.3.2 Fourier
effective-wavenumber dispersion/diffusion relations.

## Main declarations

- **Vandermonde operators**: `slBasisVec`, `slVandermonde`, `isUnit_slVandermonde_iff`,
  `slInitialCoeffs`, `slPolyOfCoeffs_slInitialCoeffs`, `slAdvectedVandermonde`,
  `det_slAdvectedVandermonde`, `slAdvectedCoeffs`, `eq_slAdvectedCoeffs_of_mulVec`,
  `slVandermonde_mul_inv_slAdvectedVandermonde_mulVec`.
- **Matrix recurrences & Erratum #5**: `slElemExtendedValues`, `slCouplingPrev`, `slCouplingCurr`,
  `slCouplingNext`, `slElemExtendedValues_eq_add_mulVec`, `slElemProjMatrix`, `slGeneralElemStep`,
  `slGeneralElemStep_eq_eval_slLeastSquaresPoly`, `slPeriodicAmpMatrix`, `slZeroNeighborAmpMatrix`,
  `slPeriodicAmpMatrix_mulVec_const`, `slPrintedPeriodicAmpMatrix`,
  `slPrintedPeriodicAmpMatrix_erratum_unit_speed`,
  `slPrintedPeriodicAmpMatrix_erratum_double_speed`.
- **Equidistant nodes, consistency & $P = 2, 4$ MEs**: `slEquidistantLocalNode`,
  `slEquidistantCenteredNode`, `slGeneralCenterStep`, `slGeneralCenterStep_zero_eq_slZeroStep`,
  `slGeneralCenterStep_poly_travelingWave`, `slGeneralCenterStep_truncationError_poly_eq_zero`,
  `abs_slGeneralCenterStep_truncationError_le`, `slSecondOrderDispCoeff`,
  `slSecondOrderDispCoeff_eq_zero_iff`, `slGeneralCenterStep_P2_cubic_travelingWave`,
  `abs_slGeneralCenterStep_P2_sub_modifiedEq_le`, `slFourthOrderDispCoeff`,
  `slFourthOrderDispCoeff_eq_zero_iff`, `slFourthOrderPrintedDispCoeff`,
  `slGeneralCenterStep_P4_quintic_travelingWave`, `slGeneralCenterStep_P4_quintic_erratum`.
- **Section 3.3.2 Effective wavenumber**: `slFourierAnsatz`, `slFourierAnsatz_advection_residual`,
  `slFourierAnsatz_advection_residual_eq_zero_iff`, `slFourierAnsatz_printedDispersion_erratum`,
  `slEffectiveWavenumber`, `slFourierAnsatz_modifiedEq_residual`,
  `slEffectiveWavenumber_re_im_of_dispersion`, `slEffectiveWavenumber_even_im_and_odd_re`.

## Source correspondence

- `lf_generalspacing_Norder.tex` (`arXiv:2212.11407v1`, Sec. 3.3):
  - `\label{eq:SLN_initial}`, `\label{eq:qstar_vec}`
    (lines 1–89): Vandermonde operators and Lagrange projection bridge.
  - `\label{eq:Ckn+1}`, and line 718 (lines 90–322, 688–720): three-element matrix
    recurrence, periodic/zero-neighbor amplification matrices, and Erratum #5 counterexamples.
  - Equidistant nodes, $P = 0$ bridge, order-$P$ consistency, and
    $P = 2, 4$ Modified Equations (lines 324–428): `slEquidistantCenteredNode`,
    `slGeneralCenterStep`, `abs_slGeneralCenterStep_truncationError_le`,
    `slGeneralCenterStep_P2_cubic_travelingWave`, `abs_slGeneralCenterStep_P2_sub_modifiedEq_le`,
    `slGeneralCenterStep_P4_quintic_travelingWave`.
  - Section 3.3.2 `\label{eq:phi_Fourier}`, advection dispersion relation, and effective
    wavenumber $\kappa^\star$ (lines 429–469): `slFourierAnsatz`, `slEffectiveWavenumber`,
    `slFourierAnsatz_modifiedEq_residual`, `slEffectiveWavenumber_even_im_and_odd_re`.

## Formalization Notes

- In `arXiv:2212.11407v1`, Sec. 3.3 (`lf_generalspacing_Norder.tex`, lines 129–316, 688–716),
  `\label{eq:MxV}` and `\label{eq:MxVperiodic}` carry an extraneous minus sign, an average weight
  $a / 2$ instead of $1 / 2$ (omitting $a$ in the jump term), and reversed face signs. On constant
  data $\mathbf{1}$, `slPrintedPeriodicAmpMatrix` maps $\mathbf{1}$ to $-\mathbf{1}$ at
  $a = 1, \Delta t = 0$ (`slPrintedPeriodicAmpMatrix_erratum_unit_speed`, explaining the printed
  $-1$ eigenvalues on line 711) and to $-\frac{5}{3}$ at $P = 0, a = 2, \Delta t = 0$
  (`slPrintedPeriodicAmpMatrix_erratum_double_speed`), whereas `slPeriodicAmpMatrix` fixes every
  constant vector (`slPeriodicAmpMatrix_mulVec_const`).
- Line 48 prints $\xi_i^{P+1}$ instead of $\xi_i^P$; line 418 omits $-a$ and reverses the sign in
  the $P = 4$ Modified Equation (`slGeneralCenterStep_P4_quintic_erratum`); lines 439 and 445
  print `(r - i s t)` instead of `(r - i s)` and omit `a`
  (`slFourierAnsatz_printedDispersion_erratum`).
-/

public section

open scoped Matrix Polynomial
noncomputable section
namespace Papers.arxiv_2212_11407
open NumericalAnalysis

section VandermondeOperators

/-- Monomial basis vector $\mathbf{v}(x) = [1, x, \dots, x^P] \in \mathbb{R}^{P+1}$. -/
def slBasisVec (P : ℕ) (x : ℝ) (m : Fin (P + 1)) : ℝ := x ^ (m : ℕ)
lemma slBasisVec_def (P : ℕ) (x : ℝ) : slBasisVec P x = fun m : Fin (P + 1) ↦ x ^ (m : ℕ) := by rfl
@[simp, grind =] lemma slBasisVec_apply (P : ℕ) (x : ℝ) (m : Fin (P + 1)) :
    slBasisVec P x m = x ^ (m : ℕ) := by rfl

/-- Pairing `c` with `slBasisVec P x` equals `slMonomialEval c x`. -/
theorem dotProduct_slBasisVec {P : ℕ} (c : Fin (P + 1) → ℝ) (x : ℝ) :
    dotProduct c (slBasisVec P x) = slMonomialEval c x := by
  simp [dotProduct, slBasisVec_apply, slMonomialEval_def]

/-- Square `(P + 1) × (P + 1)` Vandermonde matrix $\bar{\bar{V}}_{m, j} = \xi_m^j$. -/
def slVandermonde {P : ℕ} (xi : Fin (P + 1) → ℝ) : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  Matrix.vandermonde xi
lemma slVandermonde_def {P : ℕ} (xi : Fin (P + 1) → ℝ) :
    slVandermonde xi = Matrix.vandermonde xi := by rfl
@[simp, grind =] lemma slVandermonde_apply {P : ℕ} (xi : Fin (P + 1) → ℝ) (m j : Fin (P + 1)) :
    slVandermonde xi m j = xi m ^ (j : ℕ) := by rw [slVandermonde_def, Matrix.vandermonde_apply]

/-- Applying `slVandermonde xi` to `c` evaluates `slMonomialEval c` at `xi m`. -/
theorem slVandermonde_mulVec_apply {P : ℕ} (xi c : Fin (P + 1) → ℝ) (m : Fin (P + 1)) :
    (slVandermonde xi *ᵥ c) m = slMonomialEval c (xi m) := by
  simp only [Matrix.mulVec, dotProduct, slVandermonde_apply, slMonomialEval_def, mul_comm]

/-- `slVandermonde xi` is invertible (`IsUnit`) iff `xi` is injective. -/
theorem isUnit_slVandermonde_iff {P : ℕ} (xi : Fin (P + 1) → ℝ) :
    IsUnit (slVandermonde xi) ↔ Function.Injective xi := by
  rw [slVandermonde_def, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff]

/-- Initial monomial coefficient vector $\mathbf{C}^{k,n} = \bar{\bar{V}}^{-1} \mathbf{Q}^n$. -/
def slInitialCoeffs {P : ℕ} (xi Q : Fin (P + 1) → ℝ) : Fin (P + 1) → ℝ := (slVandermonde xi)⁻¹ *ᵥ Q
lemma slInitialCoeffs_def {P : ℕ} (xi Q : Fin (P + 1) → ℝ) :
    slInitialCoeffs xi Q = (slVandermonde xi)⁻¹ *ᵥ Q := by rfl

/-- For injective `xi`, `slVandermonde xi *ᵥ slInitialCoeffs xi Q = Q`. -/
theorem slVandermonde_mulVec_slInitialCoeffs {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (Q : Fin (P + 1) → ℝ) :
    slVandermonde xi *ᵥ slInitialCoeffs xi Q = Q := by
  rw [slInitialCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_slVandermonde_iff xi).mpr hxi)),
    Matrix.one_mulVec]

/-- For injective `xi`, `slPolyOfCoeffs (slInitialCoeffs xi Q) = slLagrangeInterp xi Q`. -/
theorem slPolyOfCoeffs_slInitialCoeffs {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (Q : Fin (P + 1) → ℝ) :
    slPolyOfCoeffs (slInitialCoeffs xi Q) = slLagrangeInterp xi Q := by
  have hdeg : (slPolyOfCoeffs (slInitialCoeffs xi Q)).degree <
      ↑(Finset.univ : Finset (Fin (P + 1))).card := by simpa using degree_slPolyOfCoeffs_lt _
  rw [Lagrange.eq_interpolate hxi.injOn hdeg, slLagrangeInterp_def]; congr 1; ext m
  rw [eval_slPolyOfCoeffs, ← slVandermonde_mulVec_apply, slVandermonde_mulVec_slInitialCoeffs hxi]

/-- Advected Vandermonde matrix $\bar{\bar{V}}^\star_{m, j} = (\xi_m + \mathrm{shift})^j$. -/
def slAdvectedVandermonde {P : ℕ} (xi : Fin (P + 1) → ℝ) (shift : ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ := Matrix.vandermonde (slAdvectedNodes xi shift)
lemma slAdvectedVandermonde_def {P : ℕ} (xi : Fin (P + 1) → ℝ) (shift : ℝ) :
    slAdvectedVandermonde xi shift = Matrix.vandermonde (slAdvectedNodes xi shift) := by rfl
@[simp, grind =] lemma slAdvectedVandermonde_apply {P : ℕ} (xi : Fin (P + 1) → ℝ)
    (shift : ℝ) (m j : Fin (P + 1)) :
    slAdvectedVandermonde xi shift m j = (xi m + shift) ^ (j : ℕ) := by
  rw [slAdvectedVandermonde_def, Matrix.vandermonde_apply, slAdvectedNodes_apply]

/-- Applying `slAdvectedVandermonde xi shift` to `c` evaluates `slMonomialEval c` at
`xi m + shift`. -/
theorem slAdvectedVandermonde_mulVec_apply {P : ℕ} (xi c : Fin (P + 1) → ℝ) (shift : ℝ)
    (m : Fin (P + 1)) :
    (slAdvectedVandermonde xi shift *ᵥ c) m = slMonomialEval c (xi m + shift) := by
  simp only [Matrix.mulVec, dotProduct, slAdvectedVandermonde_apply, slMonomialEval_def, mul_comm]

/-- Translation invariance of the Vandermonde determinant. -/
theorem det_slAdvectedVandermonde {P : ℕ} (xi : Fin (P + 1) → ℝ) (shift : ℝ) :
    (slAdvectedVandermonde xi shift).det = (slVandermonde xi).det := by
  rw [slAdvectedVandermonde_def, slAdvectedNodes_def, slVandermonde_def]
  exact Matrix.det_vandermonde_add xi shift

/-- `slAdvectedVandermonde xi shift` is invertible (`IsUnit`) iff `xi` is injective. -/
theorem isUnit_slAdvectedVandermonde_iff {P : ℕ} (xi : Fin (P + 1) → ℝ) (shift : ℝ) :
    IsUnit (slAdvectedVandermonde xi shift) ↔ Function.Injective xi := by
  rw [Matrix.isUnit_iff_isUnit_det, det_slAdvectedVandermonde, ← Matrix.isUnit_iff_isUnit_det,
    isUnit_slVandermonde_iff]

/-- Advected monomial coefficient vector $\mathbf{C}^{k,\star} = (\bar{\bar{V}}^\star)^{-1} Q$. -/
def slAdvectedCoeffs {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ) : Fin (P + 1) → ℝ :=
  (slAdvectedVandermonde xi shift)⁻¹ *ᵥ Q
lemma slAdvectedCoeffs_def {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    slAdvectedCoeffs xi Q shift = (slAdvectedVandermonde xi shift)⁻¹ *ᵥ Q := by rfl

/-- For injective `xi`, `slAdvectedVandermonde xi shift *ᵥ slAdvectedCoeffs xi Q shift = Q`. -/
theorem slAdvectedVandermonde_mulVec_slAdvectedCoeffs {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    slAdvectedVandermonde xi shift *ᵥ slAdvectedCoeffs xi Q shift = Q := by
  rw [slAdvectedCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_slAdvectedVandermonde_iff xi shift).mpr hxi)),
    Matrix.one_mulVec]

/-- Uniqueness certificate: any `v` solving `slAdvectedVandermonde xi shift *ᵥ v = Q` equals
`slAdvectedCoeffs xi Q shift`. -/
theorem eq_slAdvectedCoeffs_of_mulVec {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) {Q v : Fin (P + 1) → ℝ} {shift : ℝ}
    (hv : slAdvectedVandermonde xi shift *ᵥ v = Q) : v = slAdvectedCoeffs xi Q shift := by
  rw [slAdvectedCoeffs_def, ← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_slAdvectedVandermonde_iff xi shift).mpr hxi)),
    Matrix.one_mulVec]

/-- For injective `xi`, `slPolyOfCoeffs (slAdvectedCoeffs xi Q shift) = slAdvectedInterp`. -/
theorem slPolyOfCoeffs_slAdvectedCoeffs {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    slPolyOfCoeffs (slAdvectedCoeffs xi Q shift) = slAdvectedInterp xi Q shift := by
  have hdeg : (slPolyOfCoeffs (slAdvectedCoeffs xi Q shift)).degree <
      ↑(Finset.univ : Finset (Fin (P + 1))).card := by simpa using degree_slPolyOfCoeffs_lt _
  rw [Lagrange.eq_interpolate (injective_slAdvectedNodes hxi shift).injOn hdeg,
    slAdvectedInterp_def]; congr 1; ext m
  rw [eval_slPolyOfCoeffs, slAdvectedNodes_apply, ← slAdvectedVandermonde_mulVec_apply,
    slAdvectedVandermonde_mulVec_slAdvectedCoeffs hxi]

/-- Exact Vandermonde-to-Lagrange projection bridge:
$(\bar{\bar{V}}\,(\bar{\bar{V}}^\star)^{-1})\,\mathbf{Q} = \mathbf{Q}^\star$. -/
theorem slVandermonde_mul_inv_slAdvectedVandermonde_mulVec {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    (slVandermonde xi * (slAdvectedVandermonde xi shift)⁻¹) *ᵥ Q =
      slProjectedNodalValues xi Q shift := by
  ext m
  rw [← Matrix.mulVec_mulVec, ← slAdvectedCoeffs_def, slVandermonde_mulVec_apply,
    ← eval_slPolyOfCoeffs, slPolyOfCoeffs_slAdvectedCoeffs hxi, slProjectedNodalValues_apply]

end VandermondeOperators

section MatrixRecurrenceAndErratum

/-- Extended `(P + 3)`-entry target vector $\mathbf{Q}^b$ on `[-dx / 2, xi 0, ..., xi P, dx / 2]`
from neighbor nodal values `qPrev`, `qCurr`, `qNext`. -/
def slElemExtendedValues {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (qPrev qCurr qNext : Fin (P + 1) → ℝ) : Fin (P + 3) → ℝ :=
  slExtendedValues
    (weightedLFInterfaceValue (constAdvectionFlux a) omega dt dx
      (dotProduct (slAdvectedCoeffs xi qPrev (a * dt)) (slBasisVec P (dx / 2)))
      (dotProduct (slAdvectedCoeffs xi qCurr (a * dt)) (slBasisVec P (-dx / 2))))
    ((slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) *ᵥ qCurr)
    (weightedLFInterfaceValue (constAdvectionFlux a) omega dt dx
      (dotProduct (slAdvectedCoeffs xi qCurr (a * dt)) (slBasisVec P (dx / 2)))
      (dotProduct (slAdvectedCoeffs xi qNext (a * dt)) (slBasisVec P (-dx / 2))))
lemma slElemExtendedValues_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (qPrev qCurr qNext : Fin (P + 1) → ℝ) :
    slElemExtendedValues omega a dt dx xi qPrev qCurr qNext =
      slExtendedValues
        (weightedLFInterfaceValue (constAdvectionFlux a) omega dt dx
          (dotProduct (slAdvectedCoeffs xi qPrev (a * dt)) (slBasisVec P (dx / 2)))
          (dotProduct (slAdvectedCoeffs xi qCurr (a * dt)) (slBasisVec P (-dx / 2))))
        ((slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) *ᵥ qCurr)
        (weightedLFInterfaceValue (constAdvectionFlux a) omega dt dx
          (dotProduct (slAdvectedCoeffs xi qCurr (a * dt)) (slBasisVec P (dx / 2)))
          (dotProduct (slAdvectedCoeffs xi qNext (a * dt)) (slBasisVec P (-dx / 2)))) := by rfl

/-- Weighted face-evaluation row $w\,\mathbf{v}(x_{\mathrm{face}})(\bar{\bar{V}}^\star)^{-1}$. -/
def slFaceEvalRow {P : ℕ} (w xFace shift : ℝ) (xi : Fin (P + 1) → ℝ) : Fin (P + 1) → ℝ :=
  w • (slBasisVec P xFace ᵥ* (slAdvectedVandermonde xi shift)⁻¹)
lemma slFaceEvalRow_def {P : ℕ} (w xFace shift : ℝ) (xi : Fin (P + 1) → ℝ) :
    slFaceEvalRow w xFace shift xi =
      w • (slBasisVec P xFace ᵥ* (slAdvectedVandermonde xi shift)⁻¹) := by rfl

private lemma dotProduct_slFaceEvalRow {P : ℕ} (w xFace shift : ℝ) (xi Q : Fin (P + 1) → ℝ) :
    dotProduct (slFaceEvalRow w xFace shift xi) Q =
      w * dotProduct (slAdvectedCoeffs xi Q shift) (slBasisVec P xFace) := by
  rw [slFaceEvalRow_def, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec,
    dotProduct_comm (slBasisVec P xFace), slAdvectedCoeffs_def]

/-- Left-neighbor `(P + 3) × (P + 1)` coupling matrix $M_{k-1}^{\mathsf{T}}$. -/
def slCouplingPrev {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 3)) (Fin (P + 1)) ℝ := Matrix.of fun s j ↦
  if s.1 = 0 then slFaceEvalRow (1 / 2 + omega * dt * a / (2 * dx)) (dx / 2) (a * dt) xi j else 0
lemma slCouplingPrev_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slCouplingPrev omega a dt dx xi = Matrix.of fun s j ↦
      if s.1 = 0 then slFaceEvalRow (1 / 2 + omega * dt * a / (2 * dx)) (dx / 2) (a * dt) xi j
      else 0 := by rfl

/-- Self-element `(P + 3) × (P + 1)` coupling matrix $M_k^{\mathsf{T}}$. -/
def slCouplingCurr {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 3)) (Fin (P + 1)) ℝ := Matrix.of fun s j ↦
  if s.1 = 0 then slFaceEvalRow (1 / 2 - omega * dt * a / (2 * dx)) (-dx / 2) (a * dt) xi j
  else if h : s.1 < P + 2 then
    (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
  else slFaceEvalRow (1 / 2 + omega * dt * a / (2 * dx)) (dx / 2) (a * dt) xi j
lemma slCouplingCurr_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slCouplingCurr omega a dt dx xi = Matrix.of fun s j ↦
      if s.1 = 0 then slFaceEvalRow (1 / 2 - omega * dt * a / (2 * dx)) (-dx / 2) (a * dt) xi j
      else if h : s.1 < P + 2 then
        (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
      else slFaceEvalRow (1 / 2 + omega * dt * a / (2 * dx)) (dx / 2) (a * dt) xi j := by rfl

/-- Right-neighbor `(P + 3) × (P + 1)` coupling matrix $M_{k+1}^{\mathsf{T}}$. -/
def slCouplingNext {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 3)) (Fin (P + 1)) ℝ := Matrix.of fun s j ↦
  if s.1 = P + 2 then slFaceEvalRow (1 / 2 - omega * dt * a / (2 * dx)) (-dx / 2) (a * dt) xi j
  else 0
lemma slCouplingNext_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slCouplingNext omega a dt dx xi = Matrix.of fun s j ↦
      if s.1 = P + 2 then slFaceEvalRow (1 / 2 - omega * dt * a / (2 * dx)) (-dx / 2) (a * dt) xi j
      else 0 := by rfl

/-- Matrix-vector factorization of the three-element extended target vector $\mathbf{Q}^b$. -/
theorem slElemExtendedValues_eq_add_mulVec {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (qPrev qCurr qNext : Fin (P + 1) → ℝ) :
    slElemExtendedValues omega a dt dx xi qPrev qCurr qNext =
      slCouplingPrev omega a dt dx xi *ᵥ qPrev + slCouplingCurr omega a dt dx xi *ᵥ qCurr +
        slCouplingNext omega a dt dx xi *ᵥ qNext := by
  ext s; rw [slElemExtendedValues_def, slExtendedValues_def]
  simp only [Pi.add_apply, Matrix.mulVec, slCouplingPrev_def, slCouplingCurr_def,
    slCouplingNext_def, Matrix.of_apply]
  by_cases hs0 : s.1 = 0
  · simp only [hs0, show ¬(0 : ℕ) = P + 2 by omega, ↓reduceIte, weightedLFInterfaceValue_def,
      constAdvectionFlux_apply]
    change _ = dotProduct _ qPrev + dotProduct _ qCurr + dotProduct 0 qNext
    rw [zero_dotProduct, add_zero, dotProduct_slFaceEvalRow, dotProduct_slFaceEvalRow]; ring
  · by_cases hlt : s.1 < P + 2
    · simp only [hs0, hlt, show ¬s.1 = P + 2 by omega, ↓reduceDIte, ↓reduceIte]
      change _ = dotProduct 0 qPrev + _ + dotProduct 0 qNext
      rw [zero_dotProduct, zero_dotProduct, zero_add, add_zero]
    · have hrowN : (fun j ↦ if s.1 = P + 2 then slFaceEvalRow (1 / 2 - omega * dt * a / (2 * dx))
          (-dx / 2) (a * dt) xi j else 0) =
        slFaceEvalRow (1 / 2 - omega * dt * a / (2 * dx)) (-dx / 2) (a * dt) xi := by
        ext j; simp [show s.1 = P + 2 by omega]
      simp only [hs0, hlt, ↓reduceDIte, ↓reduceIte, weightedLFInterfaceValue_def,
        constAdvectionFlux_apply, hrowN]
      change _ = dotProduct 0 qPrev + dotProduct _ qCurr + dotProduct _ qNext
      rw [zero_dotProduct, zero_add, dotProduct_slFaceEvalRow, dotProduct_slFaceEvalRow]; ring

/-- `(P + 1) × (P + 3)` least-squares projection matrix
$\bar{\bar{V}}\,\bar{\bar{A}}^{-1}\,M_{\xi_b}$. -/
def slElemProjMatrix {P : ℕ} (dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 3)) ℝ :=
  slVandermonde xi * (slNormalMatrix (slExtendedNodes (-dx / 2) xi (dx / 2)))⁻¹ *
    (slDesignMatrix (slExtendedNodes (-dx / 2) xi (dx / 2)))ᵀ
lemma slElemProjMatrix_def {P : ℕ} (dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slElemProjMatrix dx xi =
      slVandermonde xi * (slNormalMatrix (slExtendedNodes (-dx / 2) xi (dx / 2)))⁻¹ *
        (slDesignMatrix (slExtendedNodes (-dx / 2) xi (dx / 2)))ᵀ := by rfl

/-- Repaired three-element nodal update
$\mathbf{Q}^{k,n+1} = \bar{\bar{V}}\,\bar{\bar{A}}^{-1}\,M_{\xi_b}
(M_{k-1}^{\mathsf{T}} \mathbf{Q}^{k-1,n} + M_k^{\mathsf{T}} \mathbf{Q}^{k,n} +
M_{k+1}^{\mathsf{T}} \mathbf{Q}^{k+1,n})$. -/
def slGeneralElemStep {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (qPrev qCurr qNext : Fin (P + 1) → ℝ) : Fin (P + 1) → ℝ :=
  slElemProjMatrix dx xi *ᵥ (slCouplingPrev omega a dt dx xi *ᵥ qPrev +
    slCouplingCurr omega a dt dx xi *ᵥ qCurr + slCouplingNext omega a dt dx xi *ᵥ qNext)
lemma slGeneralElemStep_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (qPrev qCurr qNext : Fin (P + 1) → ℝ) :
    slGeneralElemStep omega a dt dx xi qPrev qCurr qNext =
      slElemProjMatrix dx xi *ᵥ (slCouplingPrev omega a dt dx xi *ᵥ qPrev +
        slCouplingCurr omega a dt dx xi *ᵥ qCurr + slCouplingNext omega a dt dx xi *ᵥ qNext) := by
  rfl

/-- Applying `slElemProjMatrix dx xi` to `qb` evaluates `slLeastSquaresPoly` at `xi m`. -/
theorem slElemProjMatrix_mulVec_apply {P : ℕ} (dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (qb : Fin (P + 3) → ℝ) (m : Fin (P + 1)) :
    (slElemProjMatrix dx xi *ᵥ qb) m =
      (slLeastSquaresPoly (slExtendedNodes (-dx / 2) xi (dx / 2)) qb).eval (xi m) := by
  rw [slElemProjMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← slMomentVec_def, ← slLeastSquaresCoeffs_def, slVandermonde_mulVec_apply,
    eval_slLeastSquaresPoly]

/-- Exact bridge: `slGeneralElemStep` evaluates `slLeastSquaresPoly` of `slElemExtendedValues`
at `xi`. -/
theorem slGeneralElemStep_eq_eval_slLeastSquaresPoly {P : ℕ} (omega a dt dx : ℝ)
    (xi : Fin (P + 1) → ℝ) (qPrev qCurr qNext : Fin (P + 1) → ℝ) (m : Fin (P + 1)) :
    slGeneralElemStep omega a dt dx xi qPrev qCurr qNext m =
      (slLeastSquaresPoly (slExtendedNodes (-dx / 2) xi (dx / 2))
        (slElemExtendedValues omega a dt dx xi qPrev qCurr qNext)).eval (xi m) := by
  rw [slGeneralElemStep_def, ← slElemExtendedValues_eq_add_mulVec, slElemProjMatrix_mulVec_apply]

/-- Single-element periodic amplification matrix (`qPrev = qCurr = qNext`) with repaired sign. -/
def slPeriodicAmpMatrix {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  slElemProjMatrix dx xi * (slCouplingPrev omega a dt dx xi + slCouplingCurr omega a dt dx xi +
    slCouplingNext omega a dt dx xi)
lemma slPeriodicAmpMatrix_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slPeriodicAmpMatrix omega a dt dx xi = slElemProjMatrix dx xi *
      (slCouplingPrev omega a dt dx xi + slCouplingCurr omega a dt dx xi +
        slCouplingNext omega a dt dx xi) := by rfl

/-- Zero-neighbor single-element amplification matrix (`qPrev = 0`, `qNext = 0`). -/
def slZeroNeighborAmpMatrix {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  slElemProjMatrix dx xi * slCouplingCurr omega a dt dx xi
lemma slZeroNeighborAmpMatrix_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slZeroNeighborAmpMatrix omega a dt dx xi =
      slElemProjMatrix dx xi * slCouplingCurr omega a dt dx xi := by rfl

/-- `slPeriodicAmpMatrix` matches `slGeneralElemStep` on periodic data `Q, Q, Q`. -/
theorem slPeriodicAmpMatrix_mulVec {P : ℕ} (omega a dt dx : ℝ) (xi Q : Fin (P + 1) → ℝ) :
    slPeriodicAmpMatrix omega a dt dx xi *ᵥ Q = slGeneralElemStep omega a dt dx xi Q Q Q := by
  rw [slPeriodicAmpMatrix_def, slGeneralElemStep_def, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec]

/-- `slZeroNeighborAmpMatrix` matches `slGeneralElemStep` with `qPrev = 0, qNext = 0`. -/
theorem slZeroNeighborAmpMatrix_mulVec {P : ℕ} (omega a dt dx : ℝ) (xi Q : Fin (P + 1) → ℝ) :
    slZeroNeighborAmpMatrix omega a dt dx xi *ᵥ Q = slGeneralElemStep omega a dt dx xi 0 Q 0 := by
  rw [slZeroNeighborAmpMatrix_def, slGeneralElemStep_def, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, add_zero]

private lemma dotProduct_slAdvectedCoeffs_const {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (c shift x : ℝ) :
    dotProduct (slAdvectedCoeffs xi (fun _ ↦ c) shift) (slBasisVec P x) = c := by
  rw [dotProduct_slBasisVec, ← eval_slPolyOfCoeffs, slPolyOfCoeffs_slAdvectedCoeffs hxi]
  have hdeg : (Polynomial.C c).degree < ↑(P + 1) :=
    lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos P))
  rw [show (fun _ : Fin (P + 1) ↦ c) = fun m ↦ (Polynomial.C c).eval (xi m) by ext; simp,
    slAdvectedInterp_poly_eval hxi hdeg, Polynomial.C_comp, Polynomial.eval_C]

/-- Exact constant preservation: for injective `xi`, `slPeriodicAmpMatrix` fixes `fun _ ↦ c`. -/
theorem slPeriodicAmpMatrix_mulVec_const {P : ℕ} (omega a dt dx c : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) :
    slPeriodicAmpMatrix omega a dt dx xi *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext m; rw [slPeriodicAmpMatrix_mulVec, slGeneralElemStep_eq_eval_slLeastSquaresPoly]
  have hqb : slElemExtendedValues omega a dt dx xi (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ c) =
      fun s ↦ (Polynomial.C c).eval (slExtendedNodes (-dx / 2) xi (dx / 2) s) := by
    ext s
    rw [slElemExtendedValues_def, slVandermonde_mul_inv_slAdvectedVandermonde_mulVec hxi,
      dotProduct_slAdvectedCoeffs_const hxi, dotProduct_slAdvectedCoeffs_const hxi,
      weightedLFInterfaceValue_self, Polynomial.eval_C, slExtendedValues_def]
    have hproj : slProjectedNodalValues xi (fun _ ↦ c) (a * dt) = fun _ ↦ c := by
      ext j; rw [slProjectedNodalValues_apply, ← slPolyOfCoeffs_slAdvectedCoeffs hxi,
        eval_slPolyOfCoeffs, ← dotProduct_slBasisVec, dotProduct_slAdvectedCoeffs_const hxi]
    rw [hproj]; split_ifs <;> rfl
  have hdeg : (Polynomial.C c).degree < ↑(P + 1) :=
    lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos P))
  rw [hqb, slLeastSquaresPoly_poly_eval (-dx / 2) hxi (dx / 2) hdeg, Polynomial.eval_C]

/-- Literal printed single-element periodic amplification matrix
$-\bar{\bar{V}}\,\bar{\bar{A}}^{-1}\,M_{\xi_b}\,M_{k,\mathrm{printed}}^{\mathsf{T}}$ with the
extraneous minus sign, $a / 2$ average weight, and reversed face differences. -/
def slPrintedPeriodicAmpMatrix {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  -(slElemProjMatrix dx xi * Matrix.of fun s j ↦
    if s.1 = 0 then slFaceEvalRow (a / 2 + omega * dt / (2 * dx)) (-dx / 2) (a * dt) xi j +
      slFaceEvalRow (a / 2 - omega * dt / (2 * dx)) (dx / 2) (a * dt) xi j
    else if h : s.1 < P + 2 then
      (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
    else slFaceEvalRow (a / 2 - omega * dt / (2 * dx)) (-dx / 2) (a * dt) xi j +
      slFaceEvalRow (a / 2 + omega * dt / (2 * dx)) (dx / 2) (a * dt) xi j)
lemma slPrintedPeriodicAmpMatrix_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ) :
    slPrintedPeriodicAmpMatrix omega a dt dx xi =
      -(slElemProjMatrix dx xi * Matrix.of fun s j ↦
        if s.1 = 0 then slFaceEvalRow (a / 2 + omega * dt / (2 * dx)) (-dx / 2) (a * dt) xi j +
          slFaceEvalRow (a / 2 - omega * dt / (2 * dx)) (dx / 2) (a * dt) xi j
        else if h : s.1 < P + 2 then
          (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) ⟨s.1 - 1, by omega⟩ j
        else slFaceEvalRow (a / 2 - omega * dt / (2 * dx)) (-dx / 2) (a * dt) xi j +
          slFaceEvalRow (a / 2 + omega * dt / (2 * dx)) (dx / 2) (a * dt) xi j) := by rfl

private lemma slPrintedPeriodicAmpMatrix_mulVec_ones_dt_zero {P : ℕ} (omega a dx : ℝ)
    {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi) (m : Fin (P + 1)) :
    (slPrintedPeriodicAmpMatrix omega a 0 dx xi *ᵥ (fun _ ↦ 1)) m =
      -(slLeastSquaresPoly (slExtendedNodes (-dx / 2) xi (dx / 2))
        (slExtendedValues a (fun _ ↦ 1) a)).eval (xi m) := by
  rw [slPrintedPeriodicAmpMatrix_def, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec]
  suffices hvec : _ *ᵥ (fun _ ↦ 1) = slExtendedValues a (fun _ ↦ 1) a by
    rw [hvec, slElemProjMatrix_mulVec_apply]
  ext s; rw [slExtendedValues_def]; simp only [Matrix.mulVec, Matrix.of_apply]
  by_cases hs0 : s.1 = 0
  · simp only [hs0, ↓reduceIte]; change dotProduct (_ + _) _ = a
    rw [add_dotProduct, dotProduct_slFaceEvalRow, dotProduct_slFaceEvalRow,
      dotProduct_slAdvectedCoeffs_const hxi, dotProduct_slAdvectedCoeffs_const hxi]; ring
  · by_cases hlt : s.1 < P + 2
    · simp only [hs0, hlt, ↓reduceDIte, ↓reduceIte]
      have hrow := congrFun (slVandermonde_mul_inv_slAdvectedVandermonde_mulVec hxi
        (fun _ ↦ 1) (a * 0)) ⟨s.1 - 1, by omega⟩
      rwa [slProjectedNodalValues_apply, ← slPolyOfCoeffs_slAdvectedCoeffs hxi,
        eval_slPolyOfCoeffs, ← dotProduct_slBasisVec, dotProduct_slAdvectedCoeffs_const hxi] at hrow
    · simp only [hs0, hlt, ↓reduceDIte, ↓reduceIte]; change dotProduct (_ + _) _ = a
      rw [add_dotProduct, dotProduct_slFaceEvalRow, dotProduct_slFaceEvalRow,
        dotProduct_slAdvectedCoeffs_const hxi, dotProduct_slAdvectedCoeffs_const hxi]; ring

/-- Erratum counterexample (unit speed): at `a = 1`, `dt = 0`, for any injective `xi`,
`slPrintedPeriodicAmpMatrix` maps `fun _ ↦ 1` to `fun _ ↦ -1 ≠ fun _ ↦ 1`. -/
theorem slPrintedPeriodicAmpMatrix_erratum_unit_speed {P : ℕ} (omega dx : ℝ)
    {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi) :
    slPrintedPeriodicAmpMatrix omega 1 0 dx xi *ᵥ (fun _ ↦ 1) = (fun _ ↦ -1) ∧
      slPrintedPeriodicAmpMatrix omega 1 0 dx xi *ᵥ (fun _ ↦ 1) ≠ (fun _ ↦ 1) := by
  have heq : slPrintedPeriodicAmpMatrix omega 1 0 dx xi *ᵥ (fun _ ↦ 1) = fun _ ↦ -1 := by
    ext m; rw [slPrintedPeriodicAmpMatrix_mulVec_ones_dt_zero omega 1 dx hxi m]
    have hqb : slExtendedValues (1 : ℝ) (fun _ : Fin (P + 1) ↦ 1) 1 =
        fun s ↦ (Polynomial.C 1).eval (slExtendedNodes (-dx / 2) xi (dx / 2) s) := by
      ext s; simp only [slExtendedValues_def, Polynomial.eval_C]; split_ifs <;> rfl
    have hdeg : (Polynomial.C (1 : ℝ)).degree < ↑(P + 1) :=
      lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos P))
    rw [hqb, slLeastSquaresPoly_poly_eval (-dx / 2) hxi (dx / 2) hdeg, Polynomial.eval_C]
  exact ⟨heq, fun h1 ↦ by have h0 := congrFun (heq.symm.trans h1) 0; norm_num at h0⟩

/-- Erratum counterexample (non-unit speed `a = 2`, `dt = 0`, `P = 0`): `slPrintedPeriodicAmpMatrix`
maps `fun _ ↦ 1` to `fun _ ↦ -5 / 3 ≠ fun _ ↦ 1`. -/
theorem slPrintedPeriodicAmpMatrix_erratum_double_speed (omega dx : ℝ) (xi : Fin 1 → ℝ) :
    slPrintedPeriodicAmpMatrix omega 2 0 dx xi *ᵥ (fun _ ↦ 1) = (fun _ ↦ -5 / 3) ∧
      slPrintedPeriodicAmpMatrix omega 2 0 dx xi *ᵥ (fun _ ↦ 1) ≠ (fun _ ↦ 1) := by
  have hfin0 : ∀ j : Fin 1, j = 0 := fun j ↦ Fin.ext (by omega)
  have hxi : Function.Injective xi := fun x y _ ↦ by rw [hfin0 x, hfin0 y]
  have heq : slPrintedPeriodicAmpMatrix omega 2 0 dx xi *ᵥ (fun _ ↦ 1) = fun _ ↦ -5 / 3 := by
    ext m; rw [hfin0 m, slPrintedPeriodicAmpMatrix_mulVec_ones_dt_zero omega 2 dx hxi 0,
      show xi = fun _ : Fin 1 ↦ xi 0 by ext j; rw [hfin0 j],
      slZero_eval_slLeastSquaresPoly_eq_avgUpdate, slZeroAvgUpdate_def]; norm_num
  exact ⟨heq, fun h1 ↦ by have h0 := congrFun (heq.symm.trans h1) 0; norm_num at h0⟩

end MatrixRecurrenceAndErratum

section EquidistantNodesAndConsistency

/-- Equidistant local node coordinates $\xi_m = (m + 1)\,\Delta x / (P + 2)$ on $(0, \Delta x)$. -/
def slEquidistantLocalNode (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) : ℝ :=
  ((m : ℝ) + 1) * dx / ((P : ℝ) + 2)
lemma slEquidistantLocalNode_def (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) :
    slEquidistantLocalNode P dx m = ((m : ℝ) + 1) * dx / ((P : ℝ) + 2) := by rfl

/-- Centered equidistant coordinates $x_m = -\Delta x / 2 + (m + 1)\,\Delta x / (P + 2)$. -/
def slEquidistantCenteredNode (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) : ℝ :=
  -dx / 2 + slEquidistantLocalNode P dx m
lemma slEquidistantCenteredNode_def (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) :
    slEquidistantCenteredNode P dx m = -dx / 2 + slEquidistantLocalNode P dx m := by rfl

/-- For `0 < dx`, `slEquidistantCenteredNode P dx` is strictly increasing. -/
theorem strictMono_slEquidistantCenteredNode (P : ℕ) {dx : ℝ} (hdx : 0 < dx) :
    StrictMono (slEquidistantCenteredNode P dx) := fun m₁ m₂ hm ↦ by
  have hm_r : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  have hlt : ((m₁ : ℝ) + 1) * dx / ((P : ℝ) + 2) < ((m₂ : ℝ) + 1) * dx / ((P : ℝ) + 2) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hdx) (by positivity)
  simp only [slEquidistantCenteredNode_def, slEquidistantLocalNode_def]; linarith

/-- For `dx ≠ 0`, `slEquidistantCenteredNode P dx` is injective. -/
theorem injective_slEquidistantCenteredNode (P : ℕ) {dx : ℝ} (hdx : dx ≠ 0) :
    Function.Injective (slEquidistantCenteredNode P dx) := fun m₁ m₂ h ↦ by
  simp only [slEquidistantCenteredNode_def, slEquidistantLocalNode_def] at h
  have h1 : ((m₁ : ℝ) + 1) * dx = ((m₂ : ℝ) + 1) * dx :=
    (div_left_inj₀ (by positivity : (P : ℝ) + 2 ≠ 0)).mp (by linarith)
  exact Fin.ext (Nat.cast_injective (by linarith [mul_right_cancel₀ hdx h1] : (m₁ : ℝ) = (m₂ : ℝ)))

/-- Reflection antisymmetry of `slEquidistantCenteredNode P dx` under `Fin.rev`. -/
theorem slEquidistantCenteredNode_rev (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) :
    slEquidistantCenteredNode P dx m.rev = -slEquidistantCenteredNode P dx m := by
  have hrev : ((m.rev : ℕ) : ℝ) = (P : ℝ) - (m : ℝ) := by
    rw [show (m.rev : ℕ) = P - (m : ℕ) by rw [Fin.val_rev]; omega,
      Nat.cast_sub (Nat.lt_succ_iff.mp m.2)]
  simp only [slEquidistantCenteredNode_def, slEquidistantLocalNode_def, hrev]
  field_simp [show (P : ℝ) + 2 ≠ 0 by positivity]; ring

/-- For even degree `P = 2 * k`, the middle equidistant centered node lies at `0`. -/
theorem slEquidistantCenteredNode_even_mid (k : ℕ) (dx : ℝ) :
    slEquidistantCenteredNode (2 * k) dx ⟨k, by omega⟩ = 0 := by
  simp only [slEquidistantCenteredNode_def, slEquidistantLocalNode_def, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp [show (2 : ℝ) * (k : ℝ) + 2 ≠ 0 by positivity]; ring

/-- Center-point ($x = 0$) general-order semi-Lagrangian update $C_1^{k,n+1}$ sampling `w` on the
three elements centered at `xCenter - dx`, `xCenter`, and `xCenter + dx`. -/
def slGeneralCenterStep {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (w : ℝ → ℝ) (xCenter : ℝ) : ℝ :=
  slLeastSquaresCoeffs (slExtendedNodes (-dx / 2) xi (dx / 2))
    (slElemExtendedValues omega a dt dx xi (fun m ↦ w (xCenter - dx + xi m))
      (fun m ↦ w (xCenter + xi m)) (fun m ↦ w (xCenter + dx + xi m))) 0
lemma slGeneralCenterStep_def {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (w : ℝ → ℝ) (xCenter : ℝ) :
    slGeneralCenterStep omega a dt dx xi w xCenter =
      slLeastSquaresCoeffs (slExtendedNodes (-dx / 2) xi (dx / 2))
        (slElemExtendedValues omega a dt dx xi (fun m ↦ w (xCenter - dx + xi m))
          (fun m ↦ w (xCenter + xi m)) (fun m ↦ w (xCenter + dx + xi m))) 0 := by rfl

/-- Exact $P = 0$ bridge: at `P = 0`, `omega = 3`, `slGeneralCenterStep` equals
`slZeroStep (constAdvectionFlux a) dt dx Q i`. -/
theorem slGeneralCenterStep_zero_eq_slZeroStep (a dt dx : ℝ) (Q : ℤ → ℝ) (w : ℝ → ℝ) (i : ℤ)
    (hw : ∀ j : ℤ, w (uniformGridNode dx j) = Q j) :
    slGeneralCenterStep (P := 0) 3 a dt dx (slEquidistantCenteredNode 0 dx) w
        (uniformGridNode dx i) =
      slZeroStep (constAdvectionFlux a) dt dx Q i := by
  have hmid : slEquidistantCenteredNode 0 dx 0 = 0 := by
    simpa using slEquidistantCenteredNode_even_mid 0 dx
  have hfin0 : ∀ m : Fin 1, m = 0 := fun m ↦ Fin.ext (by omega)
  have hxi : Function.Injective (slEquidistantCenteredNode 0 dx) := fun x y _ ↦ by
    rw [hfin0 x, hfin0 y]
  have hq : ∀ s : ℤ, (fun m : Fin 1 ↦
      w (uniformGridNode dx i + (s : ℝ) * dx + slEquidistantCenteredNode 0 dx m)) =
      fun _ ↦ Q (i + s) := fun s ↦ by
    ext m; rw [hfin0 m, hmid, add_zero, show uniformGridNode dx i + (s : ℝ) * dx =
      uniformGridNode dx (i + s) by simp [uniformGridNode_apply]; ring, hw]
  rw [slGeneralCenterStep_def, show (fun m : Fin 1 ↦ w (uniformGridNode dx i - dx +
        slEquidistantCenteredNode 0 dx m)) = fun _ ↦ Q (i - 1) by
      simpa [sub_eq_add_neg] using hq (-1),
    show (fun m : Fin 1 ↦ w (uniformGridNode dx i + slEquidistantCenteredNode 0 dx m)) =
        fun _ ↦ Q i by simpa using hq 0,
    show (fun m : Fin 1 ↦ w (uniformGridNode dx i + dx + slEquidistantCenteredNode 0 dx m)) =
        fun _ ↦ Q (i + 1) by simpa using hq 1,
    slElemExtendedValues_def, dotProduct_slAdvectedCoeffs_const hxi,
    dotProduct_slAdvectedCoeffs_const hxi, dotProduct_slAdvectedCoeffs_const hxi,
    dotProduct_slAdvectedCoeffs_const hxi, slVandermonde_mul_inv_slAdvectedVandermonde_mulVec hxi,
    show slProjectedNodalValues (slEquidistantCenteredNode 0 dx) (fun _ ↦ Q i) (a * dt) =
        fun _ : Fin 1 ↦ slZeroProjectedValue (Q i) by
      ext m; rw [hfin0 m, slZero_projectedNodalValues_eq],
    show slEquidistantCenteredNode 0 dx = fun _ : Fin 1 ↦ 0 by ext m; rw [hfin0 m, hmid],
    slZero_slLeastSquaresCoeffs_eq_avgUpdate, ← slZeroFaceLF_eq_weightedLFInterfaceValue,
    ← slZeroFaceLF_eq_weightedLFInterfaceValue, slZeroAvgUpdate_faceLF_eq_slZeroStep]

private lemma slGeneralCenterStep_add {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (w₁ w₂ : ℝ → ℝ) (xCenter : ℝ) :
    slGeneralCenterStep omega a dt dx xi (fun x ↦ w₁ x + w₂ x) xCenter =
      slGeneralCenterStep omega a dt dx xi w₁ xCenter +
        slGeneralCenterStep omega a dt dx xi w₂ xCenter := by
  have hsum : slElemExtendedValues omega a dt dx xi
        (fun m ↦ w₁ (xCenter - dx + xi m) + w₂ (xCenter - dx + xi m))
        (fun m ↦ w₁ (xCenter + xi m) + w₂ (xCenter + xi m))
        (fun m ↦ w₁ (xCenter + dx + xi m) + w₂ (xCenter + dx + xi m)) =
      slElemExtendedValues omega a dt dx xi (fun m ↦ w₁ (xCenter - dx + xi m))
        (fun m ↦ w₁ (xCenter + xi m)) (fun m ↦ w₁ (xCenter + dx + xi m)) +
      slElemExtendedValues omega a dt dx xi (fun m ↦ w₂ (xCenter - dx + xi m))
        (fun m ↦ w₂ (xCenter + xi m)) (fun m ↦ w₂ (xCenter + dx + xi m)) := by
    simp only [slElemExtendedValues_eq_add_mulVec, ← Pi.add_def, Matrix.mulVec_add]; abel
  simp only [slGeneralCenterStep_def, hsum, slLeastSquaresCoeffs_def, slMomentVec_def,
    Matrix.mulVec_add, Pi.add_apply]

private lemma slGeneralCenterStep_smul {P : ℕ} (omega a dt dx : ℝ) (xi : Fin (P + 1) → ℝ)
    (s : ℝ) (w : ℝ → ℝ) (xCenter : ℝ) :
    slGeneralCenterStep omega a dt dx xi (fun x ↦ s * w x) xCenter =
      s * slGeneralCenterStep omega a dt dx xi w xCenter := by
  have hvec : slElemExtendedValues omega a dt dx xi (fun m ↦ s * w (xCenter - dx + xi m))
        (fun m ↦ s * w (xCenter + xi m)) (fun m ↦ s * w (xCenter + dx + xi m)) =
      s • slElemExtendedValues omega a dt dx xi (fun m ↦ w (xCenter - dx + xi m))
        (fun m ↦ w (xCenter + xi m)) (fun m ↦ w (xCenter + dx + xi m)) := by
    rw [slElemExtendedValues_eq_add_mulVec, slElemExtendedValues_eq_add_mulVec, smul_add, smul_add,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul]; rfl
  simp only [slGeneralCenterStep_def, hvec, slLeastSquaresCoeffs_def, slMomentVec_def,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

private lemma degree_comp_X_add_C_lt {n : ℕ} {p : Polynomial ℝ} (hp : p.degree < ↑n) (c : ℝ) :
    (p.comp (Polynomial.X + Polynomial.C c)).degree < ↑n := by
  by_cases hp0 : p.comp (Polynomial.X + Polynomial.C c) = 0
  · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.natDegree_comp,
      Polynomial.natDegree_X_add_C, mul_one]
    rwa [← Polynomial.degree_eq_natDegree (fun h ↦ hp0 (by simp [h]))]

/-- **Exact Degree-$\le P$ Polynomial Traveling-Wave Reproduction** for all `P : ℕ`, all injective
nodal distributions `xi`, and all `omega`. -/
theorem slGeneralCenterStep_poly_travelingWave {P : ℕ} (omega a dt dx : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) {p : Polynomial ℝ} (hp : p.degree < ↑(P + 1)) (t xCenter : ℝ) :
    slGeneralCenterStep omega a dt dx xi (fun x ↦ p.eval (x - a * t)) xCenter =
      p.eval (xCenter - a * (t + dt)) := by
  let pS : ℝ → Polynomial ℝ := fun c ↦ p.comp (Polynomial.X + Polynomial.C c)
  have hpS : ∀ c, (pS c).degree < ↑(P + 1) := fun c ↦ degree_comp_X_add_C_lt hp c
  have hdot : ∀ c y, dotProduct (slAdvectedCoeffs xi (fun m ↦ (pS c).eval (xi m)) (a * dt))
      (slBasisVec P y) = (pS c).eval (y - a * dt) := fun c y ↦ by
    rw [dotProduct_slBasisVec, ← eval_slPolyOfCoeffs, slPolyOfCoeffs_slAdvectedCoeffs hxi,
      slAdvectedInterp_poly_eval hxi (hpS c), Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hs : ∀ s : ℝ, (fun m ↦ p.eval (xCenter + s + xi m - a * t)) =
      fun m ↦ (pS (xCenter + s - a * t)).eval (xi m) := fun s ↦ by
    ext m; simp only [pS, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]; congr 1; ring
  let pNext := pS (xCenter - a * (t + dt))
  have hproj : (slVandermonde xi * (slAdvectedVandermonde xi (a * dt))⁻¹) *ᵥ
      (fun m ↦ (pS (xCenter - a * t)).eval (xi m)) = fun m ↦ pNext.eval (xi m) := by
    rw [slVandermonde_mul_inv_slAdvectedVandermonde_mulVec hxi]; ext m
    rw [slProjectedNodalValues_apply, slAdvectedInterp_poly_eval hxi (hpS _)]
    simp only [pNext, pS, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]; congr 1; ring
  have hqb : slElemExtendedValues omega a dt dx xi (fun m ↦ p.eval (xCenter - dx + xi m - a * t))
        (fun m ↦ p.eval (xCenter + xi m - a * t)) (fun m ↦ p.eval (xCenter + dx + xi m - a * t)) =
      fun s ↦ pNext.eval (slExtendedNodes (-dx / 2) xi (dx / 2) s) := by
    rw [show (fun m ↦ p.eval (xCenter - dx + xi m - a * t)) =
          fun m ↦ (pS (xCenter - dx - a * t)).eval (xi m) by simpa [sub_eq_add_neg] using hs (-dx),
      show (fun m ↦ p.eval (xCenter + xi m - a * t)) =
          fun m ↦ (pS (xCenter - a * t)).eval (xi m) by simpa using hs 0, hs dx,
      slElemExtendedValues_def, hdot, hdot, hdot, hdot, hproj]
    have hface : ∀ c y z, c + (y - a * dt) = xCenter - a * (t + dt) + z →
        (pS c).eval (y - a * dt) = pNext.eval z := fun c y z heq ↦ by
      simp only [pS, pNext, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]; congr 1; linarith
    rw [hface _ _ (-dx / 2) (by ring), hface _ _ (-dx / 2) (by ring),
      hface _ _ (dx / 2) (by ring), hface _ _ (dx / 2) (by ring),
      weightedLFInterfaceValue_self, weightedLFInterfaceValue_self]
    ext s; simp only [slExtendedValues_def, slExtendedNodes_def]; split_ifs <;> rfl
  rw [slGeneralCenterStep_def, hqb, slLeastSquaresCoeffs_poly_eval (-dx / 2) hxi (dx / 2) (hpS _)]
  simp [pS, Polynomial.coeff_zero_eq_eval_zero]

/-- Vanishing divided truncation error on every degree-`< P + 1` traveling-wave polynomial. -/
theorem slGeneralCenterStep_truncationError_poly_eq_zero {P : ℕ} (omega a dt dx : ℝ)
    {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi) {p : Polynomial ℝ}
    (hp : p.degree < ↑(P + 1)) (t xCenter : ℝ) :
    (slGeneralCenterStep omega a dt dx xi (fun x ↦ p.eval (x - a * t)) xCenter -
      p.eval (xCenter - a * (t + dt))) / dt = 0 := by
  rw [slGeneralCenterStep_poly_travelingWave omega a dt dx hxi hp t xCenter, sub_self, zero_div]

private lemma slGeneralCenterStep_scale_invariance {P : ℕ} (omega cfl a : ℝ) {dx : ℝ}
    (ha : a ≠ 0) (hdx : dx ≠ 0) (xiUnit : Fin (P + 1) → ℝ) (hxi : Function.Injective xiUnit)
    (w : ℝ → ℝ) (xCenter : ℝ) :
    slGeneralCenterStep omega a (slCflTimeStep cfl dx a) dx (fun m ↦ xiUnit m * dx) w xCenter =
      slGeneralCenterStep omega 1 cfl 1 xiUnit (fun y ↦ w (xCenter + y * dx)) 0 := by
  have hxi_sc : Function.Injective (fun m ↦ xiUnit m * dx) := fun _ _ h ↦
    hxi (mul_right_cancel₀ hdx h)
  have hadt : a * slCflTimeStep cfl dx a = cfl * dx := by
    rw [slCflTimeStep_apply]; field_simp [ha]
  have hpow : ∀ (v : Fin (P + 1) → ℝ) (x : ℝ),
      slMonomialEval (fun j : Fin (P + 1) ↦ v j * dx ^ (j : ℕ)) x =
        slMonomialEval v (x * dx) := fun v x ↦ by
    simp only [slMonomialEval_def, mul_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hadv : ∀ Q : Fin (P + 1) → ℝ, slAdvectedCoeffs xiUnit Q cfl =
      fun j ↦ slAdvectedCoeffs (fun m ↦ xiUnit m * dx) Q (cfl * dx) j * dx ^ (j : ℕ) := fun Q ↦ by
    symm; apply eq_slAdvectedCoeffs_of_mulVec hxi; ext m
    rw [slAdvectedVandermonde_mulVec_apply, hpow,
      show (xiUnit m + cfl) * dx = xiUnit m * dx + cfl * dx by ring]
    simpa only [slAdvectedVandermonde_mulVec_apply] using
      congrFun (slAdvectedVandermonde_mulVec_slAdvectedCoeffs hxi_sc Q (cfl * dx)) m
  have hdot : ∀ (Q : Fin (P + 1) → ℝ) (y : ℝ),
      dotProduct (slAdvectedCoeffs (fun m ↦ xiUnit m * dx) Q (cfl * dx)) (slBasisVec P (y * dx)) =
        dotProduct (slAdvectedCoeffs xiUnit Q cfl) (slBasisVec P y) := fun Q y ↦ by
    rw [dotProduct_slBasisVec, dotProduct_slBasisVec, hadv Q, hpow]
  have hproj : ∀ Q : Fin (P + 1) → ℝ,
      (slVandermonde (fun m ↦ xiUnit m * dx) *
          (slAdvectedVandermonde (fun m ↦ xiUnit m * dx) (cfl * dx))⁻¹) *ᵥ Q =
        (slVandermonde xiUnit * (slAdvectedVandermonde xiUnit cfl)⁻¹) *ᵥ Q := fun Q ↦ by
    ext m; simp only [← Matrix.mulVec_mulVec, ← slAdvectedCoeffs_def, slVandermonde_mulVec_apply]
    rw [hadv, hpow]
  have hwLF : ∀ ql qr : ℝ,
      weightedLFInterfaceValue (constAdvectionFlux a) omega (slCflTimeStep cfl dx a) dx ql qr =
        weightedLFInterfaceValue (constAdvectionFlux 1) omega cfl 1 ql qr := fun ql qr ↦ by
    simp only [weightedLFInterfaceValue_def, constAdvectionFlux_apply, slCflTimeStep_apply]
    field_simp [ha, hdx]
  have hqb_eq :
      slElemExtendedValues omega a (slCflTimeStep cfl dx a) dx (fun m ↦ xiUnit m * dx)
        (fun m ↦ w (xCenter - dx + xiUnit m * dx)) (fun m ↦ w (xCenter + xiUnit m * dx))
        (fun m ↦ w (xCenter + dx + xiUnit m * dx)) =
      slElemExtendedValues omega 1 cfl 1 xiUnit (fun m ↦ w (xCenter + (0 - 1 + xiUnit m) * dx))
        (fun m ↦ w (xCenter + (0 + xiUnit m) * dx))
        (fun m ↦ w (xCenter + (0 + 1 + xiUnit m) * dx)) := by
    rw [show (fun m ↦ w (xCenter - dx + xiUnit m * dx)) =
          fun m ↦ w (xCenter + (0 - 1 + xiUnit m) * dx) by ext m; congr 1; ring,
      show (fun m ↦ w (xCenter + xiUnit m * dx)) =
          fun m ↦ w (xCenter + (0 + xiUnit m) * dx) by ext m; congr 1; ring,
      show (fun m ↦ w (xCenter + dx + xiUnit m * dx)) =
          fun m ↦ w (xCenter + (0 + 1 + xiUnit m) * dx) by ext m; congr 1; ring,
      slElemExtendedValues_def, slElemExtendedValues_def, hadt, one_mul, hwLF, hwLF, hproj,
      show dx / 2 = (1 / 2) * dx by ring, show -dx / 2 = (-1 / 2) * dx by ring,
      hdot, hdot, hdot, hdot]
  let xbU := slExtendedNodes (-1 / 2) xiUnit (1 / 2)
  let xbS := slExtendedNodes (-dx / 2) (fun m ↦ xiUnit m * dx) (dx / 2)
  have hxb : ∀ s, xbS s = xbU s * dx := fun s ↦ by
    simp only [xbS, xbU, slExtendedNodes_def]; split_ifs <;> ring
  let qb := slElemExtendedValues omega 1 cfl 1 xiUnit
    (fun m ↦ w (xCenter + (0 - 1 + xiUnit m) * dx)) (fun m ↦ w (xCenter + (0 + xiUnit m) * dx))
    (fun m ↦ w (xCenter + (0 + 1 + xiUnit m) * dx))
  have hcLS : slLeastSquaresCoeffs xbU qb =
      fun j ↦ slLeastSquaresCoeffs xbS qb j * dx ^ (j : ℕ) := by
    symm; refine (posDef_slNormalMatrix (-1 / 2) hxi (1 / 2)).mulVec_injective ?_
    rw [slNormalMatrix_mulVec_slLeastSquaresCoeffs (-1 / 2) hxi (1 / 2) qb]; ext r
    have hr := congrFun (slNormalMatrix_mulVec_slLeastSquaresCoeffs (-dx / 2) hxi_sc (dx / 2) qb) r
    have hlhs : (slNormalMatrix xbS *ᵥ slLeastSquaresCoeffs xbS qb) r =
        (slNormalMatrix xbU *ᵥ (fun j ↦ slLeastSquaresCoeffs xbS qb j * dx ^ (j : ℕ))) r *
          dx ^ (r : ℕ) := by
      simp only [Matrix.mulVec, dotProduct, slNormalMatrix_apply, hxb, mul_pow, pow_add,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hrhs : slMomentVec xbS qb r = slMomentVec xbU qb r * dx ^ (r : ℕ) := by
      simp only [slMomentVec_apply, hxb, mul_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hlhs, hrhs] at hr; exact mul_right_cancel₀ (pow_ne_zero _ hdx) hr
  rw [slGeneralCenterStep_def, slGeneralCenterStep_def, hqb_eq]
  simpa only [Fin.val_zero, pow_zero, mul_one] using (congrFun hcLS 0).symm

private lemma taylorWithinEval_is_poly {u₀ : ℝ → ℝ} (P : ℕ) (z₀ : ℝ) :
    ∃ p : Polynomial ℝ, p.degree < ↑(P + 1) ∧
      ∀ z, p.eval z = taylorWithinEval u₀ P Set.univ z₀ z := by
  let p : Polynomial ℝ := ∑ k ∈ Finset.range (P + 1),
    Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDeriv k u₀ z₀) *
      (Polynomial.X - Polynomial.C z₀) ^ k
  refine ⟨p, ?_, fun z ↦ ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe (P + 1))]
    intro k hk
    calc (Polynomial.C (((k.factorial : ℝ)⁻¹) * iteratedDeriv k u₀ z₀) *
            (Polynomial.X - Polynomial.C z₀) ^ k).degree
        ≤ (Polynomial.C _).degree + ((Polynomial.X - Polynomial.C z₀) ^ k).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ↑k := add_le_add Polynomial.degree_C_le (by
          rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one])
      _ = ↑k := zero_add _
      _ < ↑(P + 1) := WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)
  · rw [taylor_within_apply]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, iteratedDerivWithin_univ,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private def slUnitRow {P : ℕ} (xiUnit : Fin (P + 1) → ℝ) : Fin (P + 3) → ℝ := fun s ↦
  ((slNormalMatrix (slExtendedNodes (-1 / 2) xiUnit (1 / 2)))⁻¹ *
    (slDesignMatrix (slExtendedNodes (-1 / 2) xiUnit (1 / 2)))ᵀ) 0 s

private def slUnitElemBound {P : ℕ} (omega cfl : ℝ) (xiUnit : Fin (P + 1) → ℝ) : ℝ :=
  ∑ j : Fin (P + 1),
    (|dotProduct (slUnitRow xiUnit) (fun s ↦ slCouplingPrev omega 1 cfl 1 xiUnit s j)| +
      |dotProduct (slUnitRow xiUnit) (fun s ↦ slCouplingCurr omega 1 cfl 1 xiUnit s j)| +
      |dotProduct (slUnitRow xiUnit) (fun s ↦ slCouplingNext omega 1 cfl 1 xiUnit s j)|)

private lemma abs_slGeneralCenterStep_unit_le {P : ℕ} (omega cfl : ℝ) (xiUnit : Fin (P + 1) → ℝ)
    (w : ℝ → ℝ) {B : ℝ} (hPrev : ∀ j, |w (-1 + xiUnit j)| ≤ B)
    (hCurr : ∀ j, |w (xiUnit j)| ≤ B) (hNext : ∀ j, |w (1 + xiUnit j)| ≤ B) :
    |slGeneralCenterStep omega 1 cfl 1 xiUnit w 0| ≤ slUnitElemBound omega cfl xiUnit * B := by
  let r := slUnitRow xiUnit
  let uP : Fin (P + 1) → ℝ := fun j ↦ dotProduct r (fun s ↦ slCouplingPrev omega 1 cfl 1 xiUnit s j)
  let uC : Fin (P + 1) → ℝ := fun j ↦ dotProduct r (fun s ↦ slCouplingCurr omega 1 cfl 1 xiUnit s j)
  let uN : Fin (P + 1) → ℝ := fun j ↦ dotProduct r (fun s ↦ slCouplingNext omega 1 cfl 1 xiUnit s j)
  have hswap : ∀ (M : Matrix (Fin (P + 3)) (Fin (P + 1)) ℝ) (q : Fin (P + 1) → ℝ),
      dotProduct r (M *ᵥ q) = dotProduct (fun j ↦ dotProduct r (fun s ↦ M s j)) q := fun M q ↦ by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hdot : ∀ (u v : Fin (P + 1) → ℝ), (∀ j, |v j| ≤ B) →
      |dotProduct u v| ≤ (∑ j, |u j|) * B := fun u v hv ↦ by
    calc |∑ j, u j * v j| ≤ ∑ j, |u j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |u j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j, |u j| * B := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      _ = (∑ j, |u j|) * B := (Finset.sum_mul _ _ _).symm
  have hval : slGeneralCenterStep omega 1 cfl 1 xiUnit w 0 =
      dotProduct uP (fun m ↦ w (-1 + xiUnit m)) + dotProduct uC (fun m ↦ w (xiUnit m)) +
        dotProduct uN (fun m ↦ w (1 + xiUnit m)) := by
    rw [slGeneralCenterStep_def, slLeastSquaresCoeffs_def, slMomentVec_def, Matrix.mulVec_mulVec,
      slElemExtendedValues_eq_add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply,
      Pi.add_apply]; simp only [zero_sub, zero_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hswap _ _) (hswap _ _)) (hswap _ _)
  have h1 := hdot uP _ hPrev; have h2 := hdot uC _ hCurr; have h3 := hdot uN _ hNext
  have hsum : (∑ j, |uP j|) * B + (∑ j, |uC j|) * B + (∑ j, |uN j|) * B =
      slUnitElemBound omega cfl xiUnit * B := by
    simp only [slUnitElemBound, uP, uC, uN, r, ← Finset.sum_add_distrib, ← add_mul]
  have ht1 := abs_add_le (dotProduct uP (fun m ↦ w (-1 + xiUnit m)) +
    dotProduct uC (fun m ↦ w (xiUnit m))) (dotProduct uN (fun m ↦ w (1 + xiUnit m)))
  have ht2 := abs_add_le (dotProduct uP (fun m ↦ w (-1 + xiUnit m)))
    (dotProduct uC (fun m ↦ w (xiUnit m)))
  rw [hval]; linarith

private lemma abs_slGeneralCenterStep_rem_div_dt_le {P : ℕ} (omega cfl a : ℝ) (ha : 0 < a)
    (hcfl : 0 < cfl) {xiUnit : Fin (P + 1) → ℝ} (hxi : Function.Injective xiUnit) {R : ℝ}
    (hRcfl : cfl ≤ R) (hRxi : ∀ j : Fin (P + 1), 1 + |xiUnit j| ≤ R)
    {dx : ℝ} (hdx : 0 < dx) {u₀ : ℝ → ℝ} {N : ℕ} (hu₀ : ContDiff ℝ (N + 1) u₀)
    (t xCenter : ℝ) {M : ℝ}
    (hM : ∀ ξ ∈ Set.Icc ((xCenter - a * t) - R * dx) ((xCenter - a * t) + R * dx),
      |iteratedDeriv (N + 1) u₀ ξ| ≤ M) :
    let dt := slCflTimeStep cfl dx a
    let z₀ := xCenter - a * t
    let rem : ℝ → ℝ := fun z ↦ u₀ z - taylorWithinEval u₀ N Set.univ z₀ z
    |(slGeneralCenterStep omega a dt dx (fun m ↦ xiUnit m * dx) (fun x ↦ rem (x - a * t)) xCenter -
        rem (xCenter - a * (t + dt))) / dt| ≤
      ((slUnitElemBound omega cfl xiUnit + 1) * R ^ (N + 1) / ((N + 1).factorial : ℝ) * (a / cfl)) *
        M * dx ^ N := by
  intro dt z₀ rem
  have hdt_def : dt = slCflTimeStep cfl dx a := rfl
  have hdt_pos : 0 < dt := by rw [hdt_def, slCflTimeStep_apply]; positivity
  have hadt : a * dt = cfl * dx := by rw [hdt_def, slCflTimeStep_apply]; field_simp [ha.ne']
  have hR_pos : 0 < R := lt_of_lt_of_le hcfl hRcfl
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM z₀
    ⟨by linarith [mul_pos hR_pos hdx], by linarith [mul_pos hR_pos hdx]⟩)
  have hrem_le : ∀ h : ℝ, |h| ≤ R * dx →
      |rem (z₀ + h)| ≤ M * (R * dx) ^ (N + 1) / ((N + 1).factorial : ℝ) := fun h hh ↦ by
    have hh_b := abs_le.mp hh
    have hsub : Set.uIcc z₀ (z₀ + h) ⊆ Set.Icc (z₀ - R * dx) (z₀ + R * dx) :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have h1 := TauCeti.abs_sub_taylorWithinEval_le (f := u₀) (n := N) (M := M) (x₀ := z₀)
      (x := z₀ + h) (fun _ _ ↦ hu₀.contDiffAt)
      (fun ξ hξ ↦ hM ξ (hsub (Set.uIoo_subset_uIcc_self hξ)))
    rw [add_sub_cancel_left] at h1; exact h1.trans (by gcongr)
  rw [hdt_def, slGeneralCenterStep_scale_invariance omega cfl a ha.ne' hdx.ne' xiUnit hxi,
    ← hdt_def]
  have hbd : ∀ c : ℝ, |c| ≤ 1 → ∀ j : Fin (P + 1),
      |rem (xCenter + (c + xiUnit j) * dx - a * t)| ≤
        M * (R * dx) ^ (N + 1) / ((N + 1).factorial : ℝ) := fun c hc j ↦ by
    rw [show xCenter + (c + xiUnit j) * dx - a * t = z₀ + (c + xiUnit j) * dx by dsimp [z₀]; ring]
    apply hrem_le; rw [abs_mul, abs_of_pos hdx]
    exact mul_le_mul_of_nonneg_right (le_trans (abs_add_le _ _) (by linarith [hRxi j])) hdx.le
  have hTime : |rem (xCenter - a * (t + dt))| ≤
      M * (R * dx) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    rw [show xCenter - a * (t + dt) = z₀ + (-(cfl * dx)) by dsimp [z₀]; linarith [hadt]]
    apply hrem_le; rw [abs_neg, abs_of_pos (mul_pos hcfl hdx)]
    exact mul_le_mul_of_nonneg_right hRcfl hdx.le
  have hstep := abs_slGeneralCenterStep_unit_le omega cfl xiUnit
    (fun y ↦ rem (xCenter + y * dx - a * t)) (hbd (-1) (by norm_num))
    (fun j ↦ by simpa only [zero_add] using hbd 0 (by norm_num) j) (hbd 1 (by norm_num))
  have hsub := abs_sub (slGeneralCenterStep omega 1 cfl 1 xiUnit
    (fun y ↦ rem (xCenter + y * dx - a * t)) 0) (rem (xCenter - a * (t + dt)))
  rw [abs_div, abs_of_pos hdt_pos]
  calc |slGeneralCenterStep omega 1 cfl 1 xiUnit (fun y ↦ rem (xCenter + y * dx - a * t)) 0 -
          rem (xCenter - a * (t + dt))| / dt
      ≤ (slUnitElemBound omega cfl xiUnit + 1) *
          (M * (R * dx) ^ (N + 1) / ((N + 1).factorial : ℝ)) / dt :=
        div_le_div_of_nonneg_right (by linarith) hdt_pos.le
    _ = ((slUnitElemBound omega cfl xiUnit + 1) * R ^ (N + 1) / ((N + 1).factorial : ℝ) *
          (a / cfl)) * M * dx ^ N := by
        have hfac : ((N + 1).factorial : ℝ) ≠ 0 := by positivity
        rw [hdt_def, slCflTimeStep_apply, mul_pow, pow_succ (a := dx)]
        field_simp [ha.ne', hcfl.ne', hdx.ne', hfac]

/-- **General Order-$P$ Consistency Theorem** (`O(dx^P)` for all `P : ℕ`, all injective unit-scale
node profiles `xiUnit`, and all `omega`): under CFL time stepping `dt = cfl * dx / a` (`0 < a`,
`0 < cfl`, `0 < dx`) on any `C^{P+1}` traveling wave `u₀ (x - a * t)` with
`|iteratedDeriv (P + 1) u₀| ≤ M` on the causal three-element neighborhood, the divided truncation
error is bounded by `C * M * dx ^ P` for a constant `C ≥ 0` depending only on
`(P, xiUnit, omega, cfl, a)`. -/
theorem abs_slGeneralCenterStep_truncationError_le (P : ℕ) {xiUnit : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xiUnit) (omega cfl a : ℝ) (ha : 0 < a) (hcfl : 0 < cfl) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {dx : ℝ} (_hdx : 0 < dx) {u₀ : ℝ → ℝ} (_hu₀ : ContDiff ℝ (P + 1) u₀)
        (t xCenter : ℝ) {M : ℝ}
        (_hM : ∀ ξ ∈ Set.Icc
            ((xCenter - a * t) - (max cfl (1 + ∑ m : Fin (P + 1), |xiUnit m|)) * dx)
            ((xCenter - a * t) + (max cfl (1 + ∑ m : Fin (P + 1), |xiUnit m|)) * dx),
          |iteratedDeriv (P + 1) u₀ ξ| ≤ M),
        |(slGeneralCenterStep omega a (slCflTimeStep cfl dx a) dx (fun m ↦ xiUnit m * dx)
            (fun x ↦ u₀ (x - a * t)) xCenter -
          u₀ (xCenter - a * (t + slCflTimeStep cfl dx a))) / slCflTimeStep cfl dx a| ≤
        C * M * dx ^ P := by
  let Runit : ℝ := max cfl (1 + ∑ m : Fin (P + 1), |xiUnit m|)
  have hB_nn : 0 ≤ slUnitElemBound omega cfl xiUnit := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hR_nn : 0 ≤ Runit := le_trans hcfl.le (le_max_left _ _)
  refine ⟨(slUnitElemBound omega cfl xiUnit + 1) * Runit ^ (P + 1) / ((P + 1).factorial : ℝ) *
      (a / cfl), by positivity, fun {dx} hdx {u₀} hu₀ t xCenter {M} hM ↦ ?_⟩
  let dt := slCflTimeStep cfl dx a; let z₀ : ℝ := xCenter - a * t
  obtain ⟨p, hp_deg, hp_eval⟩ := taylorWithinEval_is_poly (u₀ := u₀) P z₀
  let rem : ℝ → ℝ := fun z ↦ u₀ z - taylorWithinEval u₀ P Set.univ z₀ z
  have hxi_sc : Function.Injective (fun m ↦ xiUnit m * dx) := fun _ _ h ↦
    hxi (mul_right_cancel₀ hdx.ne' h)
  have hsplit : slGeneralCenterStep omega a dt dx (fun m ↦ xiUnit m * dx)
        (fun x ↦ u₀ (x - a * t)) xCenter - u₀ (xCenter - a * (t + dt)) =
      slGeneralCenterStep omega a dt dx (fun m ↦ xiUnit m * dx) (fun x ↦ rem (x - a * t)) xCenter -
        rem (xCenter - a * (t + dt)) := by
    rw [show (fun x ↦ u₀ (x - a * t)) = fun x ↦ p.eval (x - a * t) + rem (x - a * t) by
        ext x; simp [rem, hp_eval], slGeneralCenterStep_add,
      slGeneralCenterStep_poly_travelingWave omega a dt dx hxi_sc hp_deg t xCenter]
    simp only [rem, hp_eval]; ring
  rw [show slCflTimeStep cfl dx a = dt from rfl, hsplit]
  refine abs_slGeneralCenterStep_rem_div_dt_le omega cfl a ha hcfl hxi (le_max_left _ _)
    (fun j ↦ le_trans (add_le_add_right
      (Finset.single_le_sum (f := fun m : Fin (P + 1) ↦ |xiUnit m|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)) 1) (le_max_right _ _)) hdx hu₀ t xCenter hM

end EquidistantNodesAndConsistency

section ExactSecondAndFourthOrderME

private lemma slGeneralCenterStep_pow_succ_travelingWave (P : ℕ) (omega cfl : ℝ) {a dx : ℝ}
    (ha : a ≠ 0) (hcfl : cfl ≠ 0) (hdx : dx ≠ 0) (t xCenter z₀ : ℝ) :
    (slGeneralCenterStep (P := P) omega a (slCflTimeStep cfl dx a) dx
        (slEquidistantCenteredNode P dx) (fun x ↦ (x - a * t - z₀) ^ (P + 1)) xCenter -
      (xCenter - a * (t + slCflTimeStep cfl dx a) - z₀) ^ (P + 1)) / slCflTimeStep cfl dx a =
      a * dx ^ P / cfl * (slGeneralCenterStep (P := P) omega 1 cfl 1
        (slEquidistantCenteredNode P 1) (fun y ↦ y ^ (P + 1)) 0 - (-cfl) ^ (P + 1)) := by
  let dt := slCflTimeStep cfl dx a; let d : ℝ := xCenter - a * t - z₀
  have hdt_def : dt = slCflTimeStep cfl dx a := rfl
  have hadt : a * dt = cfl * dx := by rw [hdt_def, slCflTimeStep_apply]; field_simp [ha]
  let qPoly : Polynomial ℝ := ∑ k ∈ Finset.range (P + 1),
    Polynomial.C (((P + 1).choose k : ℝ) * d ^ (P + 1 - k)) *
      (Polynomial.X - Polynomial.C (xCenter - a * t)) ^ k
  have hqPoly_deg : qPoly.degree < ↑(P + 1) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe (P + 1))]
    intro k hk
    calc (Polynomial.C (((P + 1).choose k : ℝ) * d ^ (P + 1 - k)) *
            (Polynomial.X - Polynomial.C (xCenter - a * t)) ^ k).degree
        ≤ (Polynomial.C _).degree + ((Polynomial.X - Polynomial.C (xCenter - a * t)) ^ k).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ↑k := add_le_add Polynomial.degree_C_le (by
          rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one])
      _ = ↑k := zero_add _
      _ < ↑(P + 1) := WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)
  have hbinom : ∀ z : ℝ, (z - z₀) ^ (P + 1) =
      qPoly.eval z + (z - (xCenter - a * t)) ^ (P + 1) := fun z ↦ by
    have h1 : (z - z₀) ^ (P + 1) = ((z - (xCenter - a * t)) + d) ^ (P + 1) := by
      dsimp [d]; congr 1; ring
    rw [h1, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      mul_one, mul_one]
    congr 1; simp only [qPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hxi_eq : slEquidistantCenteredNode P dx = fun m ↦ slEquidistantCenteredNode P 1 m * dx := by
    ext m; simp only [slEquidistantCenteredNode_def, slEquidistantLocalNode_def]; ring
  rw [show slCflTimeStep cfl dx a = dt from rfl,
    show (fun x ↦ (x - a * t - z₀) ^ (P + 1)) =
      fun x ↦ qPoly.eval (x - a * t) + (x - xCenter) ^ (P + 1) by
        ext x; simpa [sub_sub_sub_cancel_right] using hbinom (x - a * t),
    slGeneralCenterStep_add, slGeneralCenterStep_poly_travelingWave omega a dt dx
      (injective_slEquidistantCenteredNode P hdx) hqPoly_deg t xCenter,
    hbinom (xCenter - a * (t + dt)),
    show xCenter - a * (t + dt) - (xCenter - a * t) = -cfl * dx by linarith [hadt],
    hdt_def, hxi_eq, slGeneralCenterStep_scale_invariance omega cfl a ha hdx _
      (injective_slEquidistantCenteredNode P one_ne_zero),
    show (fun y ↦ (xCenter + y * dx - xCenter) ^ (P + 1)) = fun y ↦ dx ^ (P + 1) * y ^ (P + 1) by
      ext y; rw [add_sub_cancel_left, mul_pow, mul_comm],
    slGeneralCenterStep_smul, slCflTimeStep_apply, mul_pow, pow_succ]
  field_simp [ha, hcfl, hdx]; ring

/-- Leading dispersive Modified Equation coefficient for $P = 2$ on equidistant centered nodes:
$\frac{3\,\Delta x^2\,a}{70}\bigl(\mathrm{cfl}^2\omega + \frac{35}{9}\mathrm{cfl}^2 +
\frac{\omega}{16} - \frac{35}{144}\bigr)$. -/
def slSecondOrderDispCoeff (omega cfl a dx : ℝ) : ℝ :=
  (3 * dx ^ 2 * a / 70) * (cfl ^ 2 * omega + 35 * cfl ^ 2 / 9 + omega / 16 - 35 / 144)
lemma slSecondOrderDispCoeff_def (omega cfl a dx : ℝ) :
    slSecondOrderDispCoeff omega cfl a dx =
      (3 * dx ^ 2 * a / 70) *
        (cfl ^ 2 * omega + 35 * cfl ^ 2 / 9 + omega / 16 - 35 / 144) := by rfl

/-- Unique critical weight $\omega$ annihilating `slSecondOrderDispCoeff` (`a ≠ 0`, `dx ≠ 0`). -/
theorem slSecondOrderDispCoeff_eq_zero_iff (omega cfl : ℝ) {a dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) :
    slSecondOrderDispCoeff omega cfl a dx = 0 ↔
      omega = (35 / 144 - 35 * cfl ^ 2 / 9) / (cfl ^ 2 + 1 / 16) := by
  have hden : cfl ^ 2 + 1 / 16 ≠ 0 := by positivity
  have hpre : 3 * dx ^ 2 * a / 70 ≠ 0 := by
    have : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx; positivity
  rw [slSecondOrderDispCoeff_def, mul_eq_zero, or_iff_right hpre, eq_div_iff hden]
  constructor <;> intro h <;> linarith

private lemma slEquidistantCenteredNode_two_unit (m : Fin 3) :
    slEquidistantCenteredNode 2 1 m = (![-1 / 4, 0, 1 / 4] : Fin 3 → ℝ) m := by
  fin_cases m <;> simp [slEquidistantCenteredNode_def, slEquidistantLocalNode_def] <;> norm_num

private lemma slGeneralCenterStep_P2_unit_cubic (omega cfl : ℝ) :
    slGeneralCenterStep (P := 2) omega 1 cfl 1 (slEquidistantCenteredNode 2 1) (fun y ↦ y ^ 3) 0 =
      9 * cfl ^ 3 * omega / 35 + 9 * cfl * omega / 560 - cfl / 16 := by
  let xi := slEquidistantCenteredNode 2 1
  have hxi : Function.Injective xi := injective_slEquidistantCenteredNode 2 one_ne_zero
  let cPrev : Fin 3 → ℝ := ![-3 * cfl ^ 2 - 49 * cfl / 16 - 1, 6 * cfl + 49 / 16, -3]
  let cCurr : Fin 3 → ℝ := ![-cfl / 16, 1 / 16, 0]
  let cNext : Fin 3 → ℝ := ![3 * cfl ^ 2 - 49 * cfl / 16 + 1, 49 / 16 - 6 * cfl, 3]
  have hPrev : slAdvectedCoeffs xi (fun m ↦ (0 - 1 + xi m) ^ 3) (1 * cfl) = cPrev := by
    symm; apply eq_slAdvectedCoeffs_of_mulVec hxi; ext m; fin_cases m <;>
      simp [slAdvectedVandermonde_mulVec_apply, slMonomialEval_def, Fin.sum_univ_three,
        xi, slEquidistantCenteredNode_two_unit, cPrev] <;> ring
  have hCurr : slAdvectedCoeffs xi (fun m ↦ (0 + xi m) ^ 3) (1 * cfl) = cCurr := by
    symm; apply eq_slAdvectedCoeffs_of_mulVec hxi; ext m; fin_cases m <;>
      simp [slAdvectedVandermonde_mulVec_apply, slMonomialEval_def, Fin.sum_univ_three,
        xi, slEquidistantCenteredNode_two_unit, cCurr] <;> ring
  have hNext : slAdvectedCoeffs xi (fun m ↦ (0 + 1 + xi m) ^ 3) (1 * cfl) = cNext := by
    symm; apply eq_slAdvectedCoeffs_of_mulVec hxi; ext m; fin_cases m <;>
      simp [slAdvectedVandermonde_mulVec_apply, slMonomialEval_def, Fin.sum_univ_three,
        xi, slEquidistantCenteredNode_two_unit, cNext] <;> ring
  let qb := slElemExtendedValues omega 1 cfl 1 xi
    (fun m ↦ (0 - 1 + xi m) ^ 3) (fun m ↦ (0 + xi m) ^ 3) (fun m ↦ (0 + 1 + xi m) ^ 3)
  have hqb_l : qb (slLeftIdx 2) =
      -3 * cfl ^ 3 * omega / 2 - 3 * cfl ^ 2 / 2 - 3 * cfl * omega / 32 - cfl / 16 - 1 / 8 := by
    simp only [qb, slElemExtendedValues_def, slExtendedValues_left, hPrev, hCurr,
      dotProduct_slBasisVec, slMonomialEval_def, weightedLFInterfaceValue_def,
      constAdvectionFlux_apply, cPrev, cCurr]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num; ring
  have hqb_i : ∀ m : Fin 3, qb (slInteriorIdx m) =
      (![-cfl / 16 - 1 / 64, -cfl / 16, 1 / 64 - cfl / 16] : Fin 3 → ℝ) m := fun m ↦ by
    simp only [qb, slElemExtendedValues_def, slExtendedValues_interior, ← Matrix.mulVec_mulVec,
      ← slAdvectedCoeffs_def, hCurr, slVandermonde_mulVec_apply, slMonomialEval_def]
    rw [Fin.sum_univ_three]; fin_cases m <;>
      simp [xi, slEquidistantCenteredNode_two_unit, cCurr] <;> ring
  have hqb_r : qb (slRightIdx 2) =
      -3 * cfl ^ 3 * omega / 2 + 3 * cfl ^ 2 / 2 - 3 * cfl * omega / 32 - cfl / 16 + 1 / 8 := by
    simp only [qb, slElemExtendedValues_def, slExtendedValues_right, hCurr, hNext,
      dotProduct_slBasisVec, slMonomialEval_def, weightedLFInterfaceValue_def,
      constAdvectionFlux_apply, cCurr, cNext]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num; ring
  let cLS : Fin 3 → ℝ :=
    ![9 * cfl ^ 3 * omega / 35 + 9 * cfl * omega / 560 - cfl / 16, 12 * cfl ^ 2 / 5 + 17 / 80,
      -48 * cfl ^ 3 * omega / 7 - 3 * cfl * omega / 7]
  have hLS : slLeastSquaresCoeffs (slExtendedNodes (-1 / 2) xi (1 / 2)) qb = cLS := by
    symm; refine (posDef_slNormalMatrix (-1 / 2) hxi (1 / 2)).mulVec_injective ?_
    rw [slNormalMatrix_mulVec_slLeastSquaresCoeffs (-1 / 2) hxi (1 / 2) qb]
    ext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [slNormalMatrix_apply, slMomentVec_apply]
    simp_rw [sum_fin_slExtended (P := 2), Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [slExtendedNodes_left, slExtendedNodes_interior, slExtendedNodes_right,
      hqb_l, hqb_i, hqb_r, xi, slEquidistantCenteredNode_two_unit, cLS]
    fin_cases r <;> dsimp <;> ring
  rw [slGeneralCenterStep_def]; exact congrFun hLS 0

/-- Exact $P = 2$ Modified Equation coefficient on `u₀(z) = (z - z₀) ^ 3` (`a ≠ 0`, `cfl ≠ 0`,
`dx ≠ 0`): divided truncation error equals `6 * slSecondOrderDispCoeff omega cfl a dx`. -/
theorem slGeneralCenterStep_P2_cubic_travelingWave (omega cfl : ℝ) {a dx : ℝ}
    (ha : a ≠ 0) (hcfl : cfl ≠ 0) (hdx : dx ≠ 0) (t xCenter z₀ : ℝ) :
    (slGeneralCenterStep (P := 2) omega a (slCflTimeStep cfl dx a) dx
        (slEquidistantCenteredNode 2 dx) (fun x ↦ (x - a * t - z₀) ^ 3) xCenter -
      (xCenter - a * (t + slCflTimeStep cfl dx a) - z₀) ^ 3) / slCflTimeStep cfl dx a =
      6 * slSecondOrderDispCoeff omega cfl a dx := by
  rw [slGeneralCenterStep_pow_succ_travelingWave 2 omega cfl ha hcfl hdx t xCenter z₀,
    slGeneralCenterStep_P2_unit_cubic, slSecondOrderDispCoeff_def]
  field_simp [hcfl]; ring

/-- **Quantitative $P = 2$ Modified Equation Remainder Theorem**: on any $C^4$ traveling wave
$u_0(x - a\,t)$ with $|u_0^{(4)}| \le M$ on the causal three-element neighborhood, the divided
truncation error at $P = 2$ matches
`slSecondOrderDispCoeff omega cfl a dx * iteratedDeriv 3 u₀ (xCenter - a * t)` up to
`C * M * dx ^ 3` where `C ≥ 0` depends only on `(omega, cfl, a)`. -/
theorem abs_slGeneralCenterStep_P2_sub_modifiedEq_le (omega cfl a : ℝ) (ha : 0 < a)
    (hcfl : 0 < cfl) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {dx : ℝ} (_hdx : 0 < dx) {u₀ : ℝ → ℝ} (_hu₀ : ContDiff ℝ 4 u₀) (t xCenter : ℝ) {M : ℝ}
        (_hM : ∀ ξ ∈ Set.Icc
            ((xCenter - a * t) - max cfl (5 / 4) * dx)
            ((xCenter - a * t) + max cfl (5 / 4) * dx),
          |iteratedDeriv 4 u₀ ξ| ≤ M),
        |(slGeneralCenterStep (P := 2) omega a (slCflTimeStep cfl dx a) dx
            (slEquidistantCenteredNode 2 dx) (fun x ↦ u₀ (x - a * t)) xCenter -
          u₀ (xCenter - a * (t + slCflTimeStep cfl dx a))) / slCflTimeStep cfl dx a -
          slSecondOrderDispCoeff omega cfl a dx * iteratedDeriv 3 u₀ (xCenter - a * t)| ≤
        C * M * dx ^ 3 := by
  let xiUnit := slEquidistantCenteredNode 2 1; let R : ℝ := max cfl (5 / 4)
  have hxiU : Function.Injective xiUnit := injective_slEquidistantCenteredNode 2 one_ne_zero
  have hB_nn : 0 ≤ slUnitElemBound omega cfl xiUnit := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hR_nn : 0 ≤ R := le_trans hcfl.le (le_max_left _ _)
  refine ⟨(slUnitElemBound omega cfl xiUnit + 1) * R ^ 4 / ((3 + 1).factorial : ℝ) * (a / cfl),
    by positivity, fun {dx} hdx {u₀} hu₀ t xCenter {M} hM ↦ ?_⟩
  let dt := slCflTimeStep cfl dx a; let z₀ : ℝ := xCenter - a * t
  let c₃ : ℝ := iteratedDeriv 3 u₀ z₀ / 6
  obtain ⟨p₂, hp₂_deg, hp₂_eval⟩ := taylorWithinEval_is_poly (u₀ := u₀) 2 z₀
  let rem : ℝ → ℝ := fun z ↦ u₀ z - taylorWithinEval u₀ 3 Set.univ z₀ z
  have hT3 : ∀ z, u₀ z = p₂.eval z + c₃ * (z - z₀) ^ 3 + rem z := fun z ↦ by
    dsimp [rem, c₃]; rw [taylorWithinEval_succ, hp₂_eval, iteratedDerivWithin_univ, smul_eq_mul]
    norm_num [Nat.factorial]; ring
  have hcub := slGeneralCenterStep_P2_cubic_travelingWave omega cfl ha.ne' hcfl.ne' hdx.ne'
    t xCenter z₀
  have hsplit : (slGeneralCenterStep (P := 2) omega a dt dx (slEquidistantCenteredNode 2 dx)
        (fun x ↦ u₀ (x - a * t)) xCenter - u₀ (xCenter - a * (t + dt))) / dt -
        slSecondOrderDispCoeff omega cfl a dx * iteratedDeriv 3 u₀ z₀ =
      (slGeneralCenterStep (P := 2) omega a dt dx (slEquidistantCenteredNode 2 dx)
        (fun x ↦ rem (x - a * t)) xCenter - rem (xCenter - a * (t + dt))) / dt := by
    rw [show (fun x ↦ u₀ (x - a * t)) =
          fun x ↦ (p₂.eval (x - a * t) + c₃ * (x - a * t - z₀) ^ 3) + rem (x - a * t) by
        ext x; exact hT3 _,
      slGeneralCenterStep_add, slGeneralCenterStep_add, slGeneralCenterStep_smul,
      slGeneralCenterStep_poly_travelingWave omega a dt dx
        (injective_slEquidistantCenteredNode 2 hdx.ne') hp₂_deg t xCenter,
      hT3 (xCenter - a * (t + dt))]
    have hcub' : c₃ * ((slGeneralCenterStep (P := 2) omega a dt dx (slEquidistantCenteredNode 2 dx)
          (fun x ↦ (x - a * t - z₀) ^ 3) xCenter - (xCenter - a * (t + dt) - z₀) ^ 3) / dt) =
        slSecondOrderDispCoeff omega cfl a dx * iteratedDeriv 3 u₀ z₀ := by
      rw [show dt = slCflTimeStep cfl dx a from rfl, hcub]; dsimp [c₃]; ring
    rw [← hcub']; ring
  rw [show slCflTimeStep cfl dx a = dt from rfl, show xCenter - a * t = z₀ from rfl, hsplit,
    show slEquidistantCenteredNode 2 dx = fun m ↦ xiUnit m * dx by
      ext m; simp only [xiUnit, slEquidistantCenteredNode_def, slEquidistantLocalNode_def]; ring]
  refine abs_slGeneralCenterStep_rem_div_dt_le omega cfl a ha hcfl hxiU (le_max_left _ _)
    (fun j ↦ le_trans (by fin_cases j <;>
      simp [xiUnit, slEquidistantCenteredNode_two_unit] <;> norm_num) (le_max_right _ _))
    hdx hu₀ t xCenter hM

/-- Leading dispersive Modified Equation coefficient for $P = 4$ on equidistant centered nodes:
$-\frac{5\,\Delta x^4\,a}{5544}\bigl((\omega - \frac{231}{25})\mathrm{cfl}^4 +
(\frac{5}{12}\omega + \frac{77}{60})\mathrm{cfl}^2 + \frac{\omega}{162} - \frac{77}{2700}\bigr)$. -/
def slFourthOrderDispCoeff (omega cfl a dx : ℝ) : ℝ :=
  -(5 * dx ^ 4 * a / 5544) * ((omega - 231 / 25) * cfl ^ 4 +
    (5 * omega / 12 + 77 / 60) * cfl ^ 2 + omega / 162 - 77 / 2700)
lemma slFourthOrderDispCoeff_def (omega cfl a dx : ℝ) :
    slFourthOrderDispCoeff omega cfl a dx =
      -(5 * dx ^ 4 * a / 5544) * ((omega - 231 / 25) * cfl ^ 4 +
        (5 * omega / 12 + 77 / 60) * cfl ^ 2 + omega / 162 - 77 / 2700) := by rfl

/-- Unique critical weight $\omega$ annihilating `slFourthOrderDispCoeff` (`a ≠ 0`, `dx ≠ 0`). -/
theorem slFourthOrderDispCoeff_eq_zero_iff (omega cfl : ℝ) {a dx : ℝ}
    (ha : a ≠ 0) (hdx : dx ≠ 0) :
    slFourthOrderDispCoeff omega cfl a dx = 0 ↔
      omega = (231 / 25 * cfl ^ 4 - 77 / 60 * cfl ^ 2 + 77 / 2700) /
        (cfl ^ 4 + 5 / 12 * cfl ^ 2 + 1 / 162) := by
  have hden : cfl ^ 4 + 5 / 12 * cfl ^ 2 + 1 / 162 ≠ 0 := by positivity
  have hpre : -(5 * dx ^ 4 * a / 5544) ≠ 0 := by
    have : dx ^ 4 ≠ 0 := pow_ne_zero 4 hdx; exact neg_ne_zero.mpr (by positivity)
  rw [slFourthOrderDispCoeff_def, mul_eq_zero, or_iff_right hpre, eq_div_iff hden]
  constructor <;> intro h <;> linarith

private lemma slEquidistantCenteredNode_four_unit (m : Fin 5) :
    slEquidistantCenteredNode 4 1 m = (![-1 / 3, -1 / 6, 0, 1 / 6, 1 / 3] : Fin 5 → ℝ) m := by
  fin_cases m <;> simp [slEquidistantCenteredNode_def, slEquidistantLocalNode_def] <;> norm_num

private lemma slGeneralCenterStep_P4_unit_quintic (omega cfl : ℝ) :
    slGeneralCenterStep (P := 4) omega 1 cfl 1 (slEquidistantCenteredNode 4 1) (fun y ↦ y ^ 5) 0 =
      -25 * cfl ^ 5 * omega / 231 - 125 * cfl ^ 3 * omega / 2772 - 5 * cfl ^ 3 / 36 -
        25 * cfl * omega / 37422 + cfl / 324 := by
  let xi := slEquidistantCenteredNode 4 1
  have hxi : Function.Injective xi := injective_slEquidistantCenteredNode 4 one_ne_zero
  let cPrev : Fin 5 → ℝ :=
    ![-5 * cfl ^ 4 - 365 * cfl ^ 3 / 36 - 10 * cfl ^ 2 - 1619 * cfl / 324 - 1,
      20 * cfl ^ 3 + 365 * cfl ^ 2 / 12 + 20 * cfl + 1619 / 324,
      -30 * cfl ^ 2 - 365 * cfl / 12 - 10, 20 * cfl + 365 / 36, -5]
  let cCurr : Fin 5 → ℝ :=
    ![-5 * cfl ^ 3 / 36 + cfl / 324, 5 * cfl ^ 2 / 12 - 1 / 324, -5 * cfl / 12, 5 / 36, 0]
  let cNext : Fin 5 → ℝ :=
    ![5 * cfl ^ 4 - 365 * cfl ^ 3 / 36 + 10 * cfl ^ 2 - 1619 * cfl / 324 + 1,
      -20 * cfl ^ 3 + 365 * cfl ^ 2 / 12 - 20 * cfl + 1619 / 324,
      30 * cfl ^ 2 - 365 * cfl / 12 + 10, 365 / 36 - 20 * cfl, 5]
  have hPrev : slAdvectedCoeffs xi (fun m ↦ (0 - 1 + xi m) ^ 5) (1 * cfl) = cPrev := by
    symm; apply eq_slAdvectedCoeffs_of_mulVec hxi; ext m; fin_cases m <;>
      simp [slAdvectedVandermonde_mulVec_apply, slMonomialEval_def, Fin.sum_univ_five,
        xi, slEquidistantCenteredNode_four_unit, cPrev] <;> ring
  have hCurr : slAdvectedCoeffs xi (fun m ↦ (0 + xi m) ^ 5) (1 * cfl) = cCurr := by
    symm; apply eq_slAdvectedCoeffs_of_mulVec hxi; ext m; fin_cases m <;>
      simp [slAdvectedVandermonde_mulVec_apply, slMonomialEval_def, Fin.sum_univ_five,
        xi, slEquidistantCenteredNode_four_unit, cCurr] <;> ring
  have hNext : slAdvectedCoeffs xi (fun m ↦ (0 + 1 + xi m) ^ 5) (1 * cfl) = cNext := by
    symm; apply eq_slAdvectedCoeffs_of_mulVec hxi; ext m; fin_cases m <;>
      simp [slAdvectedVandermonde_mulVec_apply, slMonomialEval_def, Fin.sum_univ_five,
        xi, slEquidistantCenteredNode_four_unit, cNext] <;> ring
  let qb := slElemExtendedValues omega 1 cfl 1 xi
    (fun m ↦ (0 - 1 + xi m) ^ 5) (fun m ↦ (0 + xi m) ^ 5) (fun m ↦ (0 + 1 + xi m) ^ 5)
  have hqb_l : qb (slLeftIdx 4) =
      -5 * cfl ^ 5 * omega / 2 - 5 * cfl ^ 4 / 2 - 25 * cfl ^ 3 * omega / 24 - 5 * cfl ^ 3 / 36 -
        5 * cfl ^ 2 / 4 - 5 * cfl * omega / 324 - 131 * cfl / 1296 - 1 / 32 := by
    simp only [qb, slElemExtendedValues_def, slExtendedValues_left, hPrev, hCurr,
      dotProduct_slBasisVec, slMonomialEval_def, weightedLFInterfaceValue_def,
      constAdvectionFlux_apply, cPrev, cCurr]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]; norm_num; ring
  have hqb_i : ∀ m : Fin 5, qb (slInteriorIdx m) =
      (![-5 * cfl ^ 3 / 36 - 5 * cfl ^ 2 / 36 - 7 * cfl / 162 - 1 / 243,
        -5 * cfl ^ 3 / 36 - 5 * cfl ^ 2 / 72 - 11 * cfl / 1296 - 1 / 7776,
        -5 * cfl ^ 3 / 36 + cfl / 324,
        -5 * cfl ^ 3 / 36 + 5 * cfl ^ 2 / 72 - 11 * cfl / 1296 + 1 / 7776,
        -5 * cfl ^ 3 / 36 + 5 * cfl ^ 2 / 36 - 7 * cfl / 162 + 1 / 243] : Fin 5 → ℝ) m := fun m ↦ by
    simp only [qb, slElemExtendedValues_def, slExtendedValues_interior, ← Matrix.mulVec_mulVec,
      ← slAdvectedCoeffs_def, hCurr, slVandermonde_mulVec_apply, slMonomialEval_def]
    rw [Fin.sum_univ_five]; fin_cases m <;>
      simp [xi, slEquidistantCenteredNode_four_unit, cCurr] <;> ring
  have hqb_r : qb (slRightIdx 4) =
      -5 * cfl ^ 5 * omega / 2 + 5 * cfl ^ 4 / 2 - 25 * cfl ^ 3 * omega / 24 - 5 * cfl ^ 3 / 36 +
        5 * cfl ^ 2 / 4 - 5 * cfl * omega / 324 - 131 * cfl / 1296 + 1 / 32 := by
    simp only [qb, slElemExtendedValues_def, slExtendedValues_right, hCurr, hNext,
      dotProduct_slBasisVec, slMonomialEval_def, weightedLFInterfaceValue_def,
      constAdvectionFlux_apply, cCurr, cNext]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]; norm_num; ring
  let cLS : Fin 5 → ℝ :=
    ![-25 * cfl ^ 5 * omega / 231 - 125 * cfl ^ 3 * omega / 2772 - 5 * cfl ^ 3 / 36 -
        25 * cfl * omega / 37422 + cfl / 324,
      -55 * cfl ^ 4 / 21 - 85 * cfl ^ 2 / 126 - 131 / 6804,
      195 * cfl ^ 5 * omega / 22 + 325 * cfl ^ 3 * omega / 88 + 65 * cfl * omega / 1188 -
        5 * cfl / 12,
      30 * cfl ^ 4 + 25 * cfl ^ 2 / 2 + 35 / 108,
      -810 * cfl ^ 5 * omega / 11 - 675 * cfl ^ 3 * omega / 22 - 5 * cfl * omega / 11]
  have hLS : slLeastSquaresCoeffs (slExtendedNodes (-1 / 2) xi (1 / 2)) qb = cLS := by
    symm; refine (posDef_slNormalMatrix (-1 / 2) hxi (1 / 2)).mulVec_injective ?_
    rw [slNormalMatrix_mulVec_slLeastSquaresCoeffs (-1 / 2) hxi (1 / 2) qb]
    ext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [slNormalMatrix_apply, slMomentVec_apply]
    simp_rw [sum_fin_slExtended (P := 4), Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [slExtendedNodes_left, slExtendedNodes_interior, slExtendedNodes_right,
      hqb_l, hqb_i, hqb_r, xi, slEquidistantCenteredNode_four_unit, cLS]
    fin_cases r <;> dsimp <;> ring
  rw [slGeneralCenterStep_def]; exact congrFun hLS 0

/-- Exact $P = 4$ Modified Equation coefficient on `u₀(z) = (z - z₀) ^ 5` (`a ≠ 0`, `cfl ≠ 0`,
`dx ≠ 0`): divided truncation error equals `120 * slFourthOrderDispCoeff omega cfl a dx`. -/
theorem slGeneralCenterStep_P4_quintic_travelingWave (omega cfl : ℝ) {a dx : ℝ}
    (ha : a ≠ 0) (hcfl : cfl ≠ 0) (hdx : dx ≠ 0) (t xCenter z₀ : ℝ) :
    (slGeneralCenterStep (P := 4) omega a (slCflTimeStep cfl dx a) dx
        (slEquidistantCenteredNode 4 dx) (fun x ↦ (x - a * t - z₀) ^ 5) xCenter -
      (xCenter - a * (t + slCflTimeStep cfl dx a) - z₀) ^ 5) / slCflTimeStep cfl dx a =
      120 * slFourthOrderDispCoeff omega cfl a dx := by
  rw [slGeneralCenterStep_pow_succ_travelingWave 4 omega cfl ha hcfl hdx t xCenter z₀,
    slGeneralCenterStep_P4_unit_quintic, slFourthOrderDispCoeff_def]
  field_simp [hcfl]; ring

/-- Literal $P = 4$ Modified Equation coefficient printed in `lf_generalspacing_Norder.tex` line
418 (omitting `-a` and reversing the overall sign). -/
def slFourthOrderPrintedDispCoeff (omega cfl dx : ℝ) : ℝ :=
  (5 * dx ^ 4 / 5544) * ((omega - 231 / 25) * cfl ^ 4 +
    (5 * omega / 12 + 77 / 60) * cfl ^ 2 + omega / 162 - 77 / 2700)
lemma slFourthOrderPrintedDispCoeff_def (omega cfl dx : ℝ) :
    slFourthOrderPrintedDispCoeff omega cfl dx =
      (5 * dx ^ 4 / 5544) * ((omega - 231 / 25) * cfl ^ 4 +
        (5 * omega / 12 + 77 / 60) * cfl ^ 2 + omega / 162 - 77 / 2700) := by rfl
@[simp, grind =] lemma slFourthOrderPrintedDispCoeff_apply (omega cfl dx : ℝ) :
    slFourthOrderPrintedDispCoeff omega cfl dx =
      (5 * dx ^ 4 / 5544) * ((omega - 231 / 25) * cfl ^ 4 +
        (5 * omega / 12 + 77 / 60) * cfl ^ 2 + omega / 162 - 77 / 2700) := by rfl

/-- Counterexample on $q(x, t) = (x - t)^5$ at $a = 1$, $\Delta x = 1$, $\mathrm{cfl} = 1$,
$\omega = 0$ (`lf_generalspacing_Norder.tex` line 418): the exact divided residual equals `70 / 81`,
whereas `120 * slFourthOrderPrintedDispCoeff 0 1 1 = -70 / 81`. -/
theorem slGeneralCenterStep_P4_quintic_erratum :
    IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x t ↦ (x - t) ^ 5) ∧
      (slGeneralCenterStep (P := 4) 0 1 (slCflTimeStep 1 1 1) 1
          (slEquidistantCenteredNode 4 1) (fun x ↦ (x - 1 * 0 - 0) ^ 5) 0 -
        (0 - 1 * (0 + slCflTimeStep 1 1 1) - 0) ^ 5) / slCflTimeStep 1 1 1 = 70 / 81 ∧
      120 * slFourthOrderPrintedDispCoeff 0 1 1 = -70 / 81 ∧
      (slGeneralCenterStep (P := 4) 0 1 (slCflTimeStep 1 1 1) 1
          (slEquidistantCenteredNode 4 1) (fun x ↦ (x - 1 * 0 - 0) ^ 5) 0 -
        (0 - 1 * (0 + slCflTimeStep 1 1 1) - 0) ^ 5) / slCflTimeStep 1 1 1 ≠
        120 * slFourthOrderPrintedDispCoeff 0 1 1 := by
  have hpde : IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x t ↦ (x - t) ^ 5) := by
    simpa only [one_mul] using isConservationLawOn_travelingWave 1 Set.univ (differentiable_pow 5)
  have hex : (slGeneralCenterStep (P := 4) 0 1 (slCflTimeStep 1 1 1) 1
        (slEquidistantCenteredNode 4 1) (fun x ↦ (x - 1 * 0 - 0) ^ 5) 0 -
      (0 - 1 * (0 + slCflTimeStep 1 1 1) - 0) ^ 5) / slCflTimeStep 1 1 1 = 70 / 81 := by
    rw [slGeneralCenterStep_P4_quintic_travelingWave 0 1 one_ne_zero one_ne_zero
      one_ne_zero 0 0 0, slFourthOrderDispCoeff_def]
    norm_num
  have hpr : 120 * slFourthOrderPrintedDispCoeff 0 1 1 = -70 / 81 := by
    rw [slFourthOrderPrintedDispCoeff_apply]; norm_num
  exact ⟨hpde, hex, hpr, by rw [hex, hpr]; norm_num⟩

end ExactSecondAndFourthOrderME

section EffectiveWavenumber

/-- Complex Fourier wave ansatz $\phi(x, t) = e^{(r - i s) t}\,e^{i \kappa x}$. -/
def slFourierAnsatz (r s kappa x t : ℝ) : ℂ :=
  Complex.exp (((r : ℂ) - Complex.I * (s : ℂ)) * (t : ℂ)) *
    Complex.exp (Complex.I * (kappa : ℂ) * (x : ℂ))
lemma slFourierAnsatz_def (r s kappa x t : ℝ) :
    slFourierAnsatz r s kappa x t =
      Complex.exp (((r : ℂ) - Complex.I * (s : ℂ)) * (t : ℂ)) *
        Complex.exp (Complex.I * (kappa : ℂ) * (x : ℂ)) := by rfl

/-- The complex Fourier mode `slFourierAnsatz r s kappa x t` is everywhere nonzero. -/
theorem slFourierAnsatz_ne_zero (r s kappa x t : ℝ) : slFourierAnsatz r s kappa x t ≠ 0 := by
  rw [slFourierAnsatz_def]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

private lemma hasDerivAt_cexp_const_mul_real (c : ℂ) (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (u : ℂ))) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) u :=
    Complex.ofRealCLM.hasDerivAt.const_mul c
  simpa only [Function.comp_def, mul_one, mul_comm (Complex.exp _)] using
    (Complex.hasDerivAt_exp (c * (u : ℂ))).comp u h1

private lemma deriv_slFourierAnsatz_t (r s kappa x t : ℝ) :
    deriv (fun τ ↦ slFourierAnsatz r s kappa x τ) t =
      ((r : ℂ) - Complex.I * (s : ℂ)) * slFourierAnsatz r s kappa x t := by
  simpa only [slFourierAnsatz_def, mul_assoc] using
    ((hasDerivAt_cexp_const_mul_real ((r : ℂ) - Complex.I * (s : ℂ)) t).mul_const
      (Complex.exp (Complex.I * (kappa : ℂ) * (x : ℂ)))).deriv

private lemma iteratedDeriv_slFourierAnsatz_x (m : ℕ) (r s kappa x t : ℝ) :
    iteratedDeriv m (fun y ↦ slFourierAnsatz r s kappa y t) x =
      (Complex.I * (kappa : ℂ)) ^ m * slFourierAnsatz r s kappa x t := by
  induction m generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun y ↦ slFourierAnsatz r s kappa y t) =
      fun y ↦ (Complex.I * (kappa : ℂ)) ^ k * slFourierAnsatz r s kappa y t from funext ih]
    have hx : HasDerivAt (fun y : ℝ ↦ slFourierAnsatz r s kappa y t)
        ((Complex.I * (kappa : ℂ)) * slFourierAnsatz r s kappa x t) x := by
      have hd := (hasDerivAt_cexp_const_mul_real (Complex.I * (kappa : ℂ)) x).const_mul
        (Complex.exp (((r : ℂ) - Complex.I * (s : ℂ)) * (t : ℂ)))
      have hcomm : Complex.exp (((r : ℂ) - Complex.I * (s : ℂ)) * (t : ℂ)) *
          ((Complex.I * (kappa : ℂ)) * Complex.exp (Complex.I * (kappa : ℂ) * (x : ℂ))) =
          (Complex.I * (kappa : ℂ)) * slFourierAnsatz r s kappa x t := by
        rw [slFourierAnsatz_def]; ring
      simpa only [slFourierAnsatz_def, hcomm] using hd
    rw [(hx.const_mul ((Complex.I * (kappa : ℂ)) ^ k)).deriv, pow_succ]; ring

/-- Substituting `slFourierAnsatz` into $\partial_t \phi + a\,\partial_x \phi$ yields
$((r - i s) + i a \kappa)\,\phi$. -/
theorem slFourierAnsatz_advection_residual (a r s kappa x t : ℝ) :
    deriv (fun τ ↦ slFourierAnsatz r s kappa x τ) t +
      (a : ℂ) * deriv (fun y ↦ slFourierAnsatz r s kappa y t) x =
      ((r : ℂ) - Complex.I * (s : ℂ) + Complex.I * (a : ℂ) * (kappa : ℂ)) *
        slFourierAnsatz r s kappa x t := by
  have hx : deriv (fun y ↦ slFourierAnsatz r s kappa y t) x =
      (Complex.I * (kappa : ℂ)) * slFourierAnsatz r s kappa x t := by
    simpa [iteratedDeriv_one] using iteratedDeriv_slFourierAnsatz_x 1 r s kappa x t
  rw [deriv_slFourierAnsatz_t, hx]; ring

/-- Exact advection dispersion relation: the residual vanishes iff $r = 0$ and $s = a\,\kappa$. -/
theorem slFourierAnsatz_advection_residual_eq_zero_iff (a r s kappa x t : ℝ) :
    deriv (fun τ ↦ slFourierAnsatz r s kappa x τ) t +
      (a : ℂ) * deriv (fun y ↦ slFourierAnsatz r s kappa y t) x = 0 ↔
      r = 0 ∧ s = a * kappa := by
  rw [slFourierAnsatz_advection_residual, mul_eq_zero,
    or_iff_left (slFourierAnsatz_ne_zero r s kappa x t)]
  constructor
  · intro h
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im] at him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; push_cast; ring

/-- Counterexamples refuting the printed `(r - i s t) + i κ` dispersion relation (`t` factor and
omitted wave speed `a`, `lf_generalspacing_Norder.tex` lines 439, 445): exact advection residuals
vanish at `(a = 1, r = 0, s = 1, κ = 1, t = 2)` and `(a = 2, r = 0, s = 2, κ = 1, t = 0)`, whereas
`((r : ℂ) - Complex.I * (s * t) + Complex.I * κ) * slFourierAnsatz r s κ x t ≠ 0`. -/
theorem slFourierAnsatz_printedDispersion_erratum :
    (deriv (fun τ ↦ slFourierAnsatz 0 1 1 0 τ) 2 +
        (1 : ℂ) * deriv (fun y ↦ slFourierAnsatz 0 1 1 y 2) 0 = 0 ∧
      ((0 : ℂ) - Complex.I * ((1 : ℂ) * (2 : ℂ)) + Complex.I * (1 : ℂ)) *
        slFourierAnsatz 0 1 1 0 2 ≠ 0) ∧
    (deriv (fun τ ↦ slFourierAnsatz 0 2 1 0 τ) 0 +
        (2 : ℂ) * deriv (fun y ↦ slFourierAnsatz 0 2 1 y 0) 0 = 0 ∧
      ((0 : ℂ) - Complex.I * ((2 : ℂ) * (0 : ℂ)) + Complex.I * (1 : ℂ)) *
        slFourierAnsatz 0 2 1 0 0 ≠ 0) := by
  refine ⟨⟨(slFourierAnsatz_advection_residual_eq_zero_iff 1 0 1 1 0 2).mpr ⟨rfl, by ring⟩, ?_⟩,
      ⟨(slFourierAnsatz_advection_residual_eq_zero_iff 2 0 2 1 0 0).mpr ⟨rfl, by ring⟩, ?_⟩⟩
  · refine mul_ne_zero ?_ (slFourierAnsatz_ne_zero 0 1 1 0 2)
    intro h; have := congrArg Complex.im h
    simp [Complex.I_im] at this; norm_num at this
  · refine mul_ne_zero ?_ (slFourierAnsatz_ne_zero 0 2 1 0 0)
    intro h; have := congrArg Complex.im h
    simp [Complex.I_im] at this

/-- Modified-Equation effective wavenumber
$\kappa^\star(\kappa) = \kappa + \frac{i}{a}\sum_{m=2}^M c_m\,(i\,\kappa)^m$. -/
def slEffectiveWavenumber (a : ℝ) (c : ℕ → ℝ) (M : ℕ) (kappa : ℝ) : ℂ :=
  (kappa : ℂ) + (Complex.I / (a : ℂ)) *
    ∑ m ∈ Finset.Icc 2 M, (c m : ℂ) * (Complex.I * (kappa : ℂ)) ^ m
lemma slEffectiveWavenumber_def (a : ℝ) (c : ℕ → ℝ) (M : ℕ) (kappa : ℝ) :
    slEffectiveWavenumber a c M kappa =
      (kappa : ℂ) + (Complex.I / (a : ℂ)) *
        ∑ m ∈ Finset.Icc 2 M, (c m : ℂ) * (Complex.I * (kappa : ℂ)) ^ m := by rfl

/-- Substituting `slFourierAnsatz` into the truncated Modified Equation (`a ≠ 0`) factors as
$((r - i s) + i a \kappa^\star)\,\phi$. -/
theorem slFourierAnsatz_modifiedEq_residual {a : ℝ} (ha : a ≠ 0) (c : ℕ → ℝ) (M : ℕ)
    (r s kappa x t : ℝ) :
    deriv (fun τ ↦ slFourierAnsatz r s kappa x τ) t +
      (a : ℂ) * deriv (fun y ↦ slFourierAnsatz r s kappa y t) x -
      ∑ m ∈ Finset.Icc 2 M, (c m : ℂ) *
        iteratedDeriv m (fun y ↦ slFourierAnsatz r s kappa y t) x =
      ((r : ℂ) - Complex.I * (s : ℂ) +
        Complex.I * (a : ℂ) * slEffectiveWavenumber a c M kappa) *
        slFourierAnsatz r s kappa x t := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hsum : ∑ m ∈ Finset.Icc 2 M, (c m : ℂ) *
        iteratedDeriv m (fun y ↦ slFourierAnsatz r s kappa y t) x =
      (∑ m ∈ Finset.Icc 2 M, (c m : ℂ) * (Complex.I * (kappa : ℂ)) ^ m) *
        slFourierAnsatz r s kappa x t := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [iteratedDeriv_slFourierAnsatz_x]; ring
  have hcoeff : Complex.I * (a : ℂ) * (Complex.I / (a : ℂ)) = -1 := by
    field_simp [haC]; linear_combination Complex.I_mul_I
  rw [slFourierAnsatz_advection_residual, hsum, slEffectiveWavenumber_def]
  linear_combination
    -(∑ m ∈ Finset.Icc 2 M, (c m : ℂ) * (Complex.I * (kappa : ℂ)) ^ m) *
      slFourierAnsatz r s kappa x t * hcoeff

/-- Dispersion/diffusion extraction from $(r - i s) + i a \kappa^\star = 0$ (`a ≠ 0`):
$-\mathrm{Re}(\kappa^\star) = -s / a$ and $\mathrm{Im}(\kappa^\star) = r / a$. -/
theorem slEffectiveWavenumber_re_im_of_dispersion {a : ℝ} (ha : a ≠ 0) (c : ℕ → ℝ) (M : ℕ)
    (r s kappa : ℝ)
    (hdisp : (r : ℂ) - Complex.I * (s : ℂ) +
      Complex.I * (a : ℂ) * slEffectiveWavenumber a c M kappa = 0) :
    -(slEffectiveWavenumber a c M kappa).re = -s / a ∧
      (slEffectiveWavenumber a c M kappa).im = r / a := by
  have hre := congrArg Complex.re hdisp; have him := congrArg Complex.im hdisp
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im] at him
  exact ⟨(eq_div_iff ha).mpr (by linarith), (eq_div_iff ha).mpr (by linarith)⟩

/-- Parity decomposition of `slEffectiveWavenumber`: even-order terms `m = 2 * k` contribute purely
to the imaginary part (numerical diffusion `r / a`), while odd-order terms `m = 2 * k + 1`
contribute purely to the real part (numerical dispersion `s / a - kappa`). -/
theorem slEffectiveWavenumber_even_im_and_odd_re (a : ℝ) (c : ℕ → ℝ) (M : ℕ) (kappa : ℝ) :
    (slEffectiveWavenumber a c M kappa).re - kappa =
      (1 / a) * ∑ m ∈ (Finset.Icc 2 M).filter Odd,
        (-1 : ℝ) ^ ((m + 1) / 2) * c m * kappa ^ m ∧
    (slEffectiveWavenumber a c M kappa).im =
      (1 / a) * ∑ m ∈ (Finset.Icc 2 M).filter Even,
        (-1 : ℝ) ^ (m / 2) * c m * kappa ^ m := by
  have hodd : ∀ k : ℕ, (Complex.I / (a : ℂ)) * ((c (2 * k + 1) : ℂ) *
      (Complex.I * (kappa : ℂ)) ^ (2 * k + 1)) =
      (((1 / a) * ((-1 : ℝ) ^ (k + 1) * c (2 * k + 1) * kappa ^ (2 * k + 1)) : ℝ) : ℂ) := by
    intro k; rw [mul_pow, pow_succ, pow_mul, Complex.I_sq]; push_cast
    linear_combination (1 / (a : ℂ)) * ((-1 : ℂ) ^ k * (c (2 * k + 1) : ℂ) *
      (kappa : ℂ) ^ (2 * k + 1)) * Complex.I_mul_I
  have heven : ∀ k : ℕ, (Complex.I / (a : ℂ)) * ((c (2 * k) : ℂ) *
      (Complex.I * (kappa : ℂ)) ^ (2 * k)) =
      Complex.I * (((1 / a) * ((-1 : ℝ) ^ k * c (2 * k) * kappa ^ (2 * k)) : ℝ) : ℂ) := by
    intro k; rw [mul_pow, pow_mul, Complex.I_sq]; push_cast; ring
  have hre : ∀ m : ℕ, ((Complex.I / (a : ℂ)) * ((c m : ℂ) * (Complex.I * (kappa : ℂ)) ^ m)).re =
      if Odd m then (1 / a) * ((-1 : ℝ) ^ ((m + 1) / 2) * c m * kappa ^ m) else 0 := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩), ← two_mul,
        heven, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        hodd, Complex.ofReal_re]
  have him : ∀ m : ℕ, ((Complex.I / (a : ℂ)) * ((c m : ℂ) * (Complex.I * (kappa : ℂ)) ^ m)).im =
      if Even m then (1 / a) * ((-1 : ℝ) ^ (m / 2) * c m * kappa ^ m) else 0 := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h, ← two_mul, show (2 * k) / 2 = k by omega,
        heven, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩),
        hodd, Complex.ofReal_im]
  rw [slEffectiveWavenumber_def, Finset.mul_sum]
  exact ⟨by rw [Complex.add_re, Complex.ofReal_re, add_sub_cancel_left, Complex.re_sum,
              Finset.mul_sum]; simp_rw [hre, Finset.sum_ite, Finset.sum_const_zero, add_zero],
         by rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_sum, Finset.mul_sum]
            simp_rw [him, Finset.sum_ite, Finset.sum_const_zero, add_zero]⟩

end EffectiveWavenumber

end Papers.arxiv_2212_11407
end
