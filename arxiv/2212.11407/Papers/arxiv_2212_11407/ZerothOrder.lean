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

public import Papers.arxiv_2212_11407.Defs

/-!
# Explicit High-Order Semi-Lagrangian Nodal Method: Zeroth-Order ($P = 0$) Scheme and Analysis

This module formalizes in Lean with standard axioms the zeroth-order ($P = 0$) explicit
semi-Lagrangian nodal discretization, its conservative three-point stencil, Modified Equation
consistency analysis, and sharp Von Neumann and periodic $\ell^2_{\Delta x}$ stability theory from
Section 3.1 of Gustaaf B. Jacobs, Hareshram Natarajan, Pavel Popov, and David A. Kopriva,
*Analysis of an Explicit, High-Order Semi-Lagrangian Nodal Method* (`arXiv:2212.11407v1`).

## Main declarations

- **Characteristic confinement & $P = 0$ projection**: `slZero_refToElem_chebyshevNode`,
  `slZero_advectedCenter_mem_Ioo`, `slZero_elemToRef_advectedCenter_mem_Ioo`,
  `slZero_advectedCenter_mem_Icc`, `slZero_advectedCenter_eq_rightFace`, `slZeroProjectedValue`,
  `slZero_projectedNodalValues_eq`.
- **Three-point least-squares update**: `slZeroFitError`, `slZeroAvgUpdate`,
  `slZeroFitError_eq_slBoundaryFitError`, `slZero_slLeastSquaresCoeffs_eq_avgUpdate`,
  `slZero_eval_slLeastSquaresPoly_eq_avgUpdate`, `hasDerivAt_slZeroFitError`,
  `deriv_slZeroFitError_eq_zero_iff`, `slZeroFitError_eq_min_add_sq`,
  `slZeroFitError_avgUpdate_lt_of_ne`.
- **Scaled $3\times$ Lax–Friedrichs coupling, conservative flux & remarks**: `slZeroFaceLF`,
  `slZeroFaceLF_eq_weightedLFInterfaceValue`, `slZeroStep`, `slZeroAvgUpdate_faceLF_eq_slZeroStep`,
  `slZero_leastSquares_element_eq_slZeroStep`, `slZeroNumericalFlux`, `slZeroStep_eq_flux_diff`,
  `sum_Icc_slZeroStep_eq_sub_boundaryFlux`, `sum_Icc_slZeroStep_eq_of_boundaryFlux_eq`,
  `slZeroShiftPerm`, `slZeroPeriodicStep`, `slZeroPeriodicStep_eq_slZeroStep_of_periodic`,
  `sum_slZeroPeriodicStep`, `slZero_avgStencil_sub_center`, `slZero_laxFriedrichs_avg_sub_center`,
  `slZeroStep_sub_laxFriedrichsInterfaceValue`, `slZeroAvgUpdate_upwindInterfaceValue_of_nonneg`,
  `slZeroAvgUpdate_upwindInterfaceValue_of_lt`, `slZero_upwind_linearWave_truncationError_ne_zero`.
- **Modified Equation analysis & erratum resolution**: `slZeroDiffCoeff`, `slZeroDispCoeff`,
  `slZeroPrintedDiffCoeff`, `slZeroPrintedDispCoeff`, `slZeroTruncationError`,
  `slZeroTruncationError_affine_travelingWave`, `slZeroTruncationError_quadratic_travelingWave`,
  `slZeroTruncationError_cubic_travelingWave`, `abs_slZeroTruncationError_sub_modifiedEq_le`,
  `abs_slZeroTruncationError_sub_modifiedEq_le_of_isConservationLawOn`, `slZeroDiffCoeff_cfl`,
  `slZeroDispCoeff_cfl`, `slZeroDiffCoeff_cfl_nonneg_iff`, `abs_slZeroTruncationError_cfl_le`,
  `tendsto_slZeroDiffCoeff_atTop`, `slZeroTruncationError_quadratic_erratum_quarter`,
  `slZeroTruncationError_cubic_erratum_quarter`,
  `slZeroTruncationError_quadratic_neg_at_three_fifths`.
- **Von Neumann & periodic $\ell^2_{\Delta x}$ stability**: `slZeroAmplification`,
  `slZero_fourierMode_action`, `slZeroStep_cos_eq_re`, `slZeroStep_sin_eq_im`,
  `norm_sq_slZeroAmplification`, `one_sub_norm_sq_slZeroAmplification`,
  `slZero_vonNeumann_stable_iff`, `one_lt_norm_slZeroAmplification_pi_div_six_of_le`,
  `exists_one_lt_norm_slZeroAmplification_three_fifths`,
  `exists_one_lt_norm_slZeroAmplification_sixtyOne_div_hundred`, `slZeroPeriodicStep_sum_sq_sub`,
  `isPeriodicL2NonExpansive_slZeroPeriodicStep`, `periodicGridL2Norm_iterate_slZeroPeriodicStep_le`,
  `not_isPeriodicL2NonExpansive_slZeroPeriodicStep_three_fifths`.

## Source correspondence

- `main.tex` (`arXiv:2212.11407v1`, Section 3.1):
  - `\label{eq:cfl_P0}`, `\label{eq:SL_projected}` (lines 272–296):
    `slZero_refToElem_chebyshevNode`, `slZero_advectedCenter_mem_Ioo`,
    `slZero_elemToRef_advectedCenter_mem_Ioo`, `slZero_advectedCenter_mem_Icc`,
    `slZero_advectedCenter_eq_rightFace`, `slZeroProjectedValue`, `slZero_projectedNodalValues_eq`.
  - `\label{eq:SL_LS}` (lines 297–308): `slZeroFitError`, `slZeroAvgUpdate`,
    `slZeroFitError_eq_slBoundaryFitError`, `slZero_slLeastSquaresCoeffs_eq_avgUpdate`,
    `slZero_eval_slLeastSquaresPoly_eq_avgUpdate`, `hasDerivAt_slZeroFitError`,
    `deriv_slZeroFitError_eq_zero_iff`, `slZeroFitError_eq_min_add_sq`,
    `slZeroFitError_avgUpdate_lt_of_ne`.
  - `\label{eq:SL0_riemann_sol}`, and Remarks
    (lines 312–351): `slZeroFaceLF`, `slZeroFaceLF_eq_weightedLFInterfaceValue`, `slZeroStep`,
    `slZeroAvgUpdate_faceLF_eq_slZeroStep`, `slZero_leastSquares_element_eq_slZeroStep`,
    `slZeroNumericalFlux`, `slZeroStep_eq_flux_diff`, `sum_Icc_slZeroStep_eq_sub_boundaryFlux`,
    `sum_Icc_slZeroStep_eq_of_boundaryFlux_eq`, `slZeroShiftPerm`, `slZeroPeriodicStep`,
    `sum_slZeroPeriodicStep`, `slZero_avgStencil_sub_center`,
    `slZero_laxFriedrichs_avg_sub_center`, `slZeroStep_sub_laxFriedrichsInterfaceValue`,
    `slZeroAvgUpdate_upwindInterfaceValue_of_nonneg`,
    `slZero_upwind_linearWave_truncationError_ne_zero`.
  - `\label{eq:SL_LF_equivalent}` and Section 3.1.1 Modified Equation and Von Neumann stability
    (lines 352–374): `slZeroDiffCoeff`, `slZeroDispCoeff`, `slZeroPrintedDiffCoeff`,
    `slZeroPrintedDispCoeff`, `slZeroTruncationError`,
    `abs_slZeroTruncationError_sub_modifiedEq_le`, `slZeroDiffCoeff_cfl`, `slZeroDispCoeff_cfl`,
    `slZeroDiffCoeff_cfl_nonneg_iff`, `abs_slZeroTruncationError_cfl_le`,
    `tendsto_slZeroDiffCoeff_atTop`, `slZeroAmplification`, `slZero_vonNeumann_stable_iff`,
    `isPeriodicL2NonExpansive_slZeroPeriodicStep`.

## Formalization Notes

- In `arXiv:2212.11407v1`, Section 3.1.1, `\label{eq:SL_LF_equivalent}` and the two subsequent
  displayed equations (`main.tex` lines 355–372), the $P = 0$ Modified Equation prints diffusion
  coefficient $\frac{1}{3}\frac{\Delta x^2}{\Delta t} - \frac{1}{2}\Delta t\,a^2$
  (`slZeroPrintedDiffCoeff`, leading to the diffusion-positivity bound
  $\Delta t \le \sqrt{2/3}\,\Delta x / a$) and dispersion coefficient
  $\frac{1}{6}\Delta x^2\,a + \frac{1}{6}\Delta t^2\,a^3$ (`slZeroPrintedDispCoeff`). Because
  $\frac{Q_{i-1}^n + 4 Q_i^n + Q_{i+1}^n}{6} - Q_i^n = \frac{1}{6}(Q_{i-1}^n - 2 Q_i^n + Q_{i+1}^n)$
  has leading coefficient $1/6$ rather than $1/3$ (`slZero_avgStencil_sub_center`) and the centered
  advection difference carries a minus sign in
  $-\frac{a\,\Delta t}{2\,\Delta x}(Q_{i+1}^n - Q_{i-1}^n)$,
  the exact Taylor coefficients on smooth solutions of $q_t + a\,q_x = 0$ are
  $\frac{1}{6}\frac{\Delta x^2}{\Delta t} - \frac{1}{2}\Delta t\,a^2$ (`slZeroDiffCoeff`) and
  $-\frac{1}{6}\Delta x^2\,a + \frac{1}{6}\Delta t^2\,a^3$ (`slZeroDispCoeff`), proved in
  `abs_slZeroTruncationError_sub_modifiedEq_le`. On $q(x, t) = (x - t)^2$ at $a = 1$,
  $\Delta x = 1$, $\Delta t = 3/5 \le \sqrt{2/3}$, the divided truncation error is $-2/45 < 0$
  (`slZeroTruncationError_quadratic_neg_at_three_fifths`), and on $q(x, t) = (x - t)^3$ at
  $a = 1$, $\Delta x = 1$, $\Delta t = 1/4$, it is $-15/16 < 0$
  (`slZeroTruncationError_cubic_erratum_quarter`). With the repaired `slZeroDiffCoeff`,
  nonnegativity of the Modified Equation diffusion coefficient holds if and only if
  $\mathrm{cfl} \le 1 / \sqrt{3}$ (`slZeroDiffCoeff_cfl_nonneg_iff`), matching the exact Von
  Neumann threshold (`slZero_vonNeumann_stable_iff`).
-/

public section

open scoped Matrix

noncomputable section

namespace Papers.arxiv_2212_11407

open NumericalAnalysis

section ZerothOrderProjection

/-- At $P = 0$, the single Chebyshev–Gauss reference node `chebyshevGaussRefNode 0 0` maps under
`slRefToElem xCenter dx` to the physical element center `xCenter`. -/
theorem slZero_refToElem_chebyshevNode (xCenter dx : ℝ) :
    slRefToElem xCenter dx (chebyshevGaussRefNode 0 0) = xCenter := by
  rw [chebyshevGaussRefNode_zero, slRefToElem_apply]; ring

/-- Under the strict $P = 0$ semi-Lagrangian CFL condition `0 ≤ dt ≤ cfl * dx / a` with
`cfl < 1 / 2` (`0 < dx`, `0 < a`), the advected center node `xCenter + dt * a` stays strictly
between `slElemLeftFace xCenter dx` and `slElemRightFace xCenter dx`. -/
theorem slZero_advectedCenter_mem_Ioo {dx a cfl dt : ℝ} (hdx : 0 < dx) (ha : 0 < a)
    (hcfl : cfl < 1 / 2) (hdt₀ : 0 ≤ dt) (hdt : dt ≤ cfl * dx / a) (xCenter : ℝ) :
    xCenter + dt * a ∈ Set.Ioo (slElemLeftFace xCenter dx) (slElemRightFace xCenter dx) := by
  have hnonneg : 0 ≤ dt * a := mul_nonneg hdt₀ ha.le
  have hstep : dt * a ≤ cfl * dx := (le_div_iff₀ ha).mp hdt
  have hcfl_dx : cfl * dx < (1 / 2) * dx := mul_lt_mul_of_pos_right hcfl hdx
  rw [Set.mem_Ioo, slElemLeftFace_apply, slElemRightFace_apply]
  exact ⟨by linarith, by linarith⟩

/-- In reference coordinates on `(0, 1)`, the advected center `xCenter + dt * a` maps strictly
inside `Set.Ioo 0 1` whenever `0 < dx`, `0 < a`, `cfl < 1 / 2`, and `0 ≤ dt ≤ cfl * dx / a`. -/
theorem slZero_elemToRef_advectedCenter_mem_Ioo {dx a cfl dt : ℝ} (hdx : 0 < dx) (ha : 0 < a)
    (hcfl : cfl < 1 / 2) (hdt₀ : 0 ≤ dt) (hdt : dt ≤ cfl * dx / a) (xCenter : ℝ) :
    slElemToRef xCenter dx (xCenter + dt * a) ∈ Set.Ioo 0 1 := by
  obtain ⟨hl, hr⟩ := slZero_advectedCenter_mem_Ioo hdx ha hcfl hdt₀ hdt xCenter
  rw [slElemLeftFace_apply] at hl; rw [slElemRightFace_apply] at hr
  rw [Set.mem_Ioo, slElemToRef_apply, lt_div_iff₀ hdx, div_lt_iff₀ hdx]
  exact ⟨by linarith, by linarith⟩

/-- Under the non-strict $P = 0$ CFL bound `cfl ≤ 1 / 2` (`0 ≤ dx`, `0 < a`, `0 ≤ dt`,
`dt ≤ cfl * dx / a`), `xCenter + dt * a` lies in the closed element
`Set.Icc (slElemLeftFace xCenter dx) (slElemRightFace xCenter dx)`. -/
theorem slZero_advectedCenter_mem_Icc {dx a cfl dt : ℝ} (hdx : 0 ≤ dx) (ha : 0 < a)
    (hcfl : cfl ≤ 1 / 2) (hdt₀ : 0 ≤ dt) (hdt : dt ≤ cfl * dx / a) (xCenter : ℝ) :
    xCenter + dt * a ∈ Set.Icc (slElemLeftFace xCenter dx) (slElemRightFace xCenter dx) := by
  have hnonneg : 0 ≤ dt * a := mul_nonneg hdt₀ ha.le
  have hstep : dt * a ≤ cfl * dx := (le_div_iff₀ ha).mp hdt
  have hcfl_dx : cfl * dx ≤ (1 / 2) * dx := mul_le_mul_of_nonneg_right hcfl hdx
  rw [Set.mem_Icc, slElemLeftFace_apply, slElemRightFace_apply]
  exact ⟨by linarith, by linarith⟩

/-- Boundary sharpness at `cfl = 1 / 2`: when `dt = (1 / 2) * dx / a` (`a ≠ 0`), the advected
center node `xCenter + dt * a` lands exactly on the right element face
`slElemRightFace xCenter dx`. -/
theorem slZero_advectedCenter_eq_rightFace {a : ℝ} (ha : a ≠ 0) (xCenter dx : ℝ) :
    xCenter + ((1 / 2) * dx / a) * a = slElemRightFace xCenter dx := by
  rw [slElemRightFace_apply, div_mul_cancel₀ _ ha]; ring

/-- Zeroth-order ($P = 0$) projected interior nodal value $Q_i^\star = Q_i^n$. -/
def slZeroProjectedValue (q : ℝ) : ℝ := q
lemma slZeroProjectedValue_def (q : ℝ) : slZeroProjectedValue q = q := by rfl
@[simp, grind =] lemma slZeroProjectedValue_apply (q : ℝ) : slZeroProjectedValue q = q := by rfl

/-- Exact bridge between the general-order Lagrange advection-projection operator
`slProjectedNodalValues` at $P = 0$ (`Fin 1`) and `slZeroProjectedValue`. -/
theorem slZero_projectedNodalValues_eq (xi Q : Fin 1 → ℝ) (shift : ℝ) :
    slProjectedNodalValues xi Q shift 0 = slZeroProjectedValue (Q 0) := by
  rw [slProjectedNodalValues_zero_order, slZeroProjectedValue_apply]

end ZerothOrderProjection

section ZerothOrderLeastSquares

/-- Three-point squared residual
$\epsilon(Q_i^{n+1}) = (Q_{i-1/2}^\dagger - Q_i^{n+1})^2 + (Q_i^\star - Q_i^{n+1})^2 +
(Q_{i+1/2}^\dagger - Q_i^{n+1})^2$ of the $P = 0$ element least-squares update. -/
def slZeroFitError (qLeft qStar qRight qNext : ℝ) : ℝ :=
  (qLeft - qNext) ^ 2 + (qStar - qNext) ^ 2 + (qRight - qNext) ^ 2
lemma slZeroFitError_def (qLeft qStar qRight qNext : ℝ) :
    slZeroFitError qLeft qStar qRight qNext =
      (qLeft - qNext) ^ 2 + (qStar - qNext) ^ 2 + (qRight - qNext) ^ 2 := by rfl
@[simp, grind =] lemma slZeroFitError_self (q : ℝ) : slZeroFitError q q q q = 0 := by
  rw [slZeroFitError_def]; ring

/-- Nonnegativity of the three-point squared residual `slZeroFitError`. -/
theorem slZeroFitError_nonneg (qLeft qStar qRight qNext : ℝ) :
    0 ≤ slZeroFitError qLeft qStar qRight qNext := by
  rw [slZeroFitError_def]; positivity

/-- Three-point arithmetic-mean least-squares update
$Q_i^{n+1} = (Q_{i-1/2}^\dagger + Q_i^\star + Q_{i+1/2}^\dagger) / 3$ at $P = 0$. -/
def slZeroAvgUpdate (qLeft qStar qRight : ℝ) : ℝ := (qLeft + qStar + qRight) / 3
lemma slZeroAvgUpdate_def (qLeft qStar qRight : ℝ) :
    slZeroAvgUpdate qLeft qStar qRight = (qLeft + qStar + qRight) / 3 := by rfl
@[simp, grind =] lemma slZeroAvgUpdate_self (q : ℝ) : slZeroAvgUpdate q q q = q := by
  rw [slZeroAvgUpdate_def]; ring

private lemma slMonomialEval_fin_one (c : Fin 1 → ℝ) (x : ℝ) : slMonomialEval c x = c 0 := by
  rw [slMonomialEval_def, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]

/-- Exact bridge at $P = 0$: `slZeroFitError` coincides with the general $(P + 3)$-point boundary
least-squares objective `slBoundaryFitError` on `slExtendedNodes` and `slExtendedValues`. -/
theorem slZeroFitError_eq_slBoundaryFitError (xLeft xCenter xRight qLeft qStar qRight qNext : ℝ) :
    slZeroFitError qLeft qStar qRight qNext =
      slBoundaryFitError (slExtendedNodes xLeft (fun _ : Fin 1 ↦ xCenter) xRight)
        (slExtendedValues qLeft (fun _ : Fin 1 ↦ qStar) qRight) (fun _ : Fin 1 ↦ qNext) := by
  rw [slBoundaryFitError_def, sum_fin_slExtended, Fin.sum_univ_one]
  simp only [slExtendedValues_left, slExtendedValues_interior, slExtendedValues_right,
    slMonomialEval_fin_one, slZeroFitError_def]

/-- Exact bridge at $P = 0$: the closed-form normal-equation solution `slLeastSquaresCoeffs` on
any three-point element stencil `[xLeft, xCenter, xRight]` equals `slZeroAvgUpdate`. -/
theorem slZero_slLeastSquaresCoeffs_eq_avgUpdate (xLeft xCenter xRight qLeft qStar qRight : ℝ) :
    slLeastSquaresCoeffs (slExtendedNodes xLeft (fun _ : Fin 1 ↦ xCenter) xRight)
        (slExtendedValues qLeft (fun _ : Fin 1 ↦ qStar) qRight) 0 =
      slZeroAvgUpdate qLeft qStar qRight := by
  let xb := slExtendedNodes xLeft (fun _ : Fin 1 ↦ xCenter) xRight
  let qb := slExtendedValues qLeft (fun _ : Fin 1 ↦ qStar) qRight
  have hxi : Function.Injective (fun _ : Fin 1 ↦ xCenter) := Function.injective_of_subsingleton _
  have hnorm := congrFun (slNormalMatrix_mulVec_slLeastSquaresCoeffs xLeft hxi xRight qb) 0
  have hlhs : (slNormalMatrix xb *ᵥ slLeastSquaresCoeffs xb qb) 0 =
      3 * slLeastSquaresCoeffs xb qb 0 := by
    have hsum : (slNormalMatrix xb *ᵥ slLeastSquaresCoeffs xb qb) 0 =
        slNormalMatrix xb 0 0 * slLeastSquaresCoeffs xb qb 0 :=
      Fin.sum_univ_one (fun j : Fin 1 ↦ slNormalMatrix xb 0 j * slLeastSquaresCoeffs xb qb j)
    rw [hsum, slNormalMatrix_zero_zero]; norm_num
  have hrhs : slMomentVec xb qb 0 = qLeft + qStar + qRight := by
    rw [slMomentVec_apply, sum_fin_slExtended, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, qb, slExtendedValues_left,
      slExtendedValues_interior, slExtendedValues_right]
  rw [hlhs, hrhs] at hnorm; rw [slZeroAvgUpdate_def]; linarith

/-- Evaluating the $P = 0$ least-squares polynomial `slLeastSquaresPoly` at any coordinate `x`
yields the constant `slZeroAvgUpdate qLeft qStar qRight`. -/
theorem slZero_eval_slLeastSquaresPoly_eq_avgUpdate
    (xLeft xCenter xRight qLeft qStar qRight x : ℝ) :
    (slLeastSquaresPoly (slExtendedNodes xLeft (fun _ : Fin 1 ↦ xCenter) xRight)
        (slExtendedValues qLeft (fun _ : Fin 1 ↦ qStar) qRight)).eval x =
      slZeroAvgUpdate qLeft qStar qRight := by
  rw [eval_slLeastSquaresPoly, slMonomialEval_fin_one, slZero_slLeastSquaresCoeffs_eq_avgUpdate]

/-- Exact derivative
$\frac{d\epsilon}{dq}(q) = 2\,(3q - (q_{\mathrm{L}} + q_\star + q_{\mathrm{R}}))$
of the three-point least-squares residual `slZeroFitError`. -/
theorem hasDerivAt_slZeroFitError (qLeft qStar qRight q : ℝ) :
    HasDerivAt (slZeroFitError qLeft qStar qRight)
      (2 * (3 * q - (qLeft + qStar + qRight))) q := by
  have hsub (c : ℝ) := ((hasDerivAt_id' q).const_sub c).pow 2
  have hsum := ((hsub qLeft).add (hsub qStar)).add (hsub qRight)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv (by ring)
  simp only [slZeroFitError_def, Pi.add_apply, Pi.pow_apply]

/-- Formula for `deriv (slZeroFitError qLeft qStar qRight)` at any candidate value `q`. -/
theorem deriv_slZeroFitError (qLeft qStar qRight q : ℝ) :
    deriv (slZeroFitError qLeft qStar qRight) q = 2 * (3 * q - (qLeft + qStar + qRight)) :=
  (hasDerivAt_slZeroFitError qLeft qStar qRight q).deriv

/-- First-order optimality characterization: the derivative of `slZeroFitError qLeft qStar qRight`
vanishes at `q` if and only if `q = slZeroAvgUpdate qLeft qStar qRight`. -/
theorem deriv_slZeroFitError_eq_zero_iff (qLeft qStar qRight q : ℝ) :
    deriv (slZeroFitError qLeft qStar qRight) q = 0 ↔
      q = slZeroAvgUpdate qLeft qStar qRight := by
  rw [deriv_slZeroFitError, slZeroAvgUpdate_def]; constructor <;> intro h <;> linarith

/-- Exact completion of the square around `slZeroAvgUpdate`:
$\epsilon(q) = \epsilon(\bar q) + 3\,(q - \bar q)^2$. -/
theorem slZeroFitError_eq_min_add_sq (qLeft qStar qRight q : ℝ) :
    slZeroFitError qLeft qStar qRight q =
      slZeroFitError qLeft qStar qRight (slZeroAvgUpdate qLeft qStar qRight) +
        3 * (q - slZeroAvgUpdate qLeft qStar qRight) ^ 2 := by
  rw [slZeroFitError_def, slZeroFitError_def, slZeroAvgUpdate_def]; ring

/-- Global optimality of `slZeroAvgUpdate` for `slZeroFitError`. -/
theorem slZeroFitError_avgUpdate_le (qLeft qStar qRight q : ℝ) :
    slZeroFitError qLeft qStar qRight (slZeroAvgUpdate qLeft qStar qRight) ≤
      slZeroFitError qLeft qStar qRight q := by
  rw [slZeroFitError_eq_min_add_sq qLeft qStar qRight q]
  linarith [sq_nonneg (q - slZeroAvgUpdate qLeft qStar qRight)]

/-- Strict global optimality of `slZeroAvgUpdate` for `slZeroFitError` whenever
`q ≠ slZeroAvgUpdate qLeft qStar qRight`. -/
theorem slZeroFitError_avgUpdate_lt_of_ne {qLeft qStar qRight q : ℝ}
    (hq : q ≠ slZeroAvgUpdate qLeft qStar qRight) :
    slZeroFitError qLeft qStar qRight (slZeroAvgUpdate qLeft qStar qRight) <
      slZeroFitError qLeft qStar qRight q := by
  rw [slZeroFitError_eq_min_add_sq qLeft qStar qRight q]
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hq)]

end ZerothOrderLeastSquares

section ZerothOrderStencilAndConservation

/-- Scaled $3\times$ Lax–Friedrichs inter-element value
$Q_{i+1/2}^\dagger = \frac{Q_{i+1}^n + Q_i^n}{2} - \frac{3\,\Delta t}{2\,\Delta x}
\bigl(f(Q_{i+1}^n) - f(Q_i^n)\bigr)$ for the $P = 0$ semi-Lagrangian scheme. -/
def slZeroFaceLF (f : ℝ → ℝ) (dt dx qLeftElem qRightElem : ℝ) : ℝ :=
  (qRightElem + qLeftElem) / 2 - (3 * dt / (2 * dx)) * (f qRightElem - f qLeftElem)
lemma slZeroFaceLF_def (f : ℝ → ℝ) (dt dx qLeftElem qRightElem : ℝ) :
    slZeroFaceLF f dt dx qLeftElem qRightElem =
      (qRightElem + qLeftElem) / 2 - (3 * dt / (2 * dx)) * (f qRightElem - f qLeftElem) := by rfl
@[simp, grind =] lemma slZeroFaceLF_self (f : ℝ → ℝ) (dt dx q : ℝ) :
    slZeroFaceLF f dt dx q q = q := by rw [slZeroFaceLF_def]; ring

/-- Exact bridge equating `slZeroFaceLF` with `weightedLFInterfaceValue` at weight $\omega = 3$. -/
theorem slZeroFaceLF_eq_weightedLFInterfaceValue (f : ℝ → ℝ) (dt dx qL qR : ℝ) :
    slZeroFaceLF f dt dx qL qR = weightedLFInterfaceValue f 3 dt dx qL qR := by
  rw [slZeroFaceLF_def, weightedLFInterfaceValue_def]; ring

/-- Zeroth-order ($P = 0$) semi-Lagrangian one-step stencil on an infinite uniform grid `ℤ → ℝ`:
$Q_i^{n+1} = \frac{Q_{i-1}^n + 4 Q_i^n + Q_{i+1}^n}{6} -
\frac{\Delta t}{2\,\Delta x}\bigl(f(Q_{i+1}^n) - f(Q_{i-1}^n)\bigr)$. -/
def slZeroStep (f : ℝ → ℝ) (dt dx : ℝ) (Q : ℤ → ℝ) (i : ℤ) : ℝ :=
  (Q (i - 1) + 4 * Q i + Q (i + 1)) / 6 - (dt / (2 * dx)) * (f (Q (i + 1)) - f (Q (i - 1)))
lemma slZeroStep_def (f : ℝ → ℝ) (dt dx : ℝ) (Q : ℤ → ℝ) (i : ℤ) :
    slZeroStep f dt dx Q i =
      (Q (i - 1) + 4 * Q i + Q (i + 1)) / 6 -
        (dt / (2 * dx)) * (f (Q (i + 1)) - f (Q (i - 1))) := by rfl

/-- Constant grid states are fixed points of `slZeroStep`. -/
theorem slZeroStep_const (f : ℝ → ℝ) (dt dx c : ℝ) (i : ℤ) :
    slZeroStep f dt dx (fun _ ↦ c) i = c := by rw [slZeroStep_def]; ring

/-- Stencil derivation identity: averaging the left and right $3\times$-weighted Lax–Friedrichs
interface values `slZeroFaceLF` with the projected center value `slZeroProjectedValue (Q i)`
produces `slZeroStep f dt dx Q i` (`3` cancels the denominator of `slZeroAvgUpdate`). -/
theorem slZeroAvgUpdate_faceLF_eq_slZeroStep (f : ℝ → ℝ) (dt dx : ℝ) (Q : ℤ → ℝ) (i : ℤ) :
    slZeroAvgUpdate (slZeroFaceLF f dt dx (Q (i - 1)) (Q i)) (slZeroProjectedValue (Q i))
        (slZeroFaceLF f dt dx (Q i) (Q (i + 1))) = slZeroStep f dt dx Q i := by
  rw [slZeroAvgUpdate_def, slZeroFaceLF_def, slZeroFaceLF_def, slZeroProjectedValue_apply,
    slZeroStep_def]; ring

/-- End-to-end $P = 0$ bridge from the general-order operators: solving the three-point normal
equations `slLeastSquaresCoeffs` with interior `slProjectedNodalValues` on `chebyshevGaussRefNode 0`
and boundary constraints `weightedLFInterfaceValue f 3` reproduces `slZeroStep f dt dx Q i`. -/
theorem slZero_leastSquares_element_eq_slZeroStep (f : ℝ → ℝ)
    (dt dx xLeft xCenter xRight shift : ℝ) (Q : ℤ → ℝ) (i : ℤ) :
    slLeastSquaresCoeffs (slExtendedNodes xLeft (fun _ : Fin 1 ↦ xCenter) xRight)
        (slExtendedValues (weightedLFInterfaceValue f 3 dt dx (Q (i - 1)) (Q i))
          (slProjectedNodalValues (chebyshevGaussRefNode 0) (fun _ : Fin 1 ↦ Q i) shift)
          (weightedLFInterfaceValue f 3 dt dx (Q i) (Q (i + 1)))) 0 =
      slZeroStep f dt dx Q i := by
  have hproj : slProjectedNodalValues (chebyshevGaussRefNode 0) (fun _ : Fin 1 ↦ Q i) shift =
      fun _ : Fin 1 ↦ slZeroProjectedValue (Q i) := by
    ext m; have hm : m = 0 := Fin.ext (by omega); rw [hm, slZero_projectedNodalValues_eq]
  rw [hproj, slZero_slLeastSquaresCoeffs_eq_avgUpdate, ← slZeroFaceLF_eq_weightedLFInterfaceValue,
    ← slZeroFaceLF_eq_weightedLFInterfaceValue, slZeroAvgUpdate_faceLF_eq_slZeroStep]

/-- Consistent two-point numerical flux
$\hat F(Q_{\mathrm{L}}, Q_{\mathrm{R}}) = \frac{f(Q_{\mathrm{L}}) + f(Q_{\mathrm{R}})}{2} -
\frac{\Delta x}{6\,\Delta t}(Q_{\mathrm{R}} - Q_{\mathrm{L}})$ casting `slZeroStep` into
conservative finite-volume form. -/
def slZeroNumericalFlux (f : ℝ → ℝ) (dt dx qL qR : ℝ) : ℝ :=
  (f qL + f qR) / 2 - (dx / (6 * dt)) * (qR - qL)
lemma slZeroNumericalFlux_def (f : ℝ → ℝ) (dt dx qL qR : ℝ) :
    slZeroNumericalFlux f dt dx qL qR = (f qL + f qR) / 2 - (dx / (6 * dt)) * (qR - qL) := by rfl
@[simp, grind =] lemma slZeroNumericalFlux_self (f : ℝ → ℝ) (dt dx q : ℝ) :
    slZeroNumericalFlux f dt dx q q = f q := by rw [slZeroNumericalFlux_def]; ring

/-- Conservative flux-difference representation of `slZeroStep` when `dt ≠ 0` and `dx ≠ 0`. -/
theorem slZeroStep_eq_flux_diff (f : ℝ → ℝ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (Q : ℤ → ℝ) (i : ℤ) :
    slZeroStep f dt dx Q i =
      Q i - (dt / dx) * (slZeroNumericalFlux f dt dx (Q i) (Q (i + 1)) -
        slZeroNumericalFlux f dt dx (Q (i - 1)) (Q i)) := by
  rw [slZeroStep_def, slZeroNumericalFlux_def, slZeroNumericalFlux_def]; field_simp [hdt, hdx]; ring

private lemma sum_Icc_int_sub {a b : ℤ} (hab : a ≤ b) (G : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc a b, (G (i + 1) - G i) = G (b + 1) - G a := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ k ih =>
    have hmem : a + ↑(k + 1) ∉ Finset.Icc a (a + ↑k) := by simp
    have hins : Finset.Icc a (a + ↑(k + 1)) = insert (a + ↑(k + 1)) (Finset.Icc a (a + ↑k)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert hmem, ih (by omega),
      show a + ↑(k + 1) = a + (k : ℤ) + 1 by push_cast; ring]; ring

/-- Discrete telescoping conservation balance of `slZeroStep` over any finite cell interval
`Finset.Icc a b` (`a ≤ b`, `dt ≠ 0`, `dx ≠ 0`). -/
theorem sum_Icc_slZeroStep_eq_sub_boundaryFlux (f : ℝ → ℝ) {dt dx : ℝ} (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) {a b : ℤ} (hab : a ≤ b) (Q : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc a b, slZeroStep f dt dx Q i =
      (∑ i ∈ Finset.Icc a b, Q i) -
        (dt / dx) * (slZeroNumericalFlux f dt dx (Q b) (Q (b + 1)) -
          slZeroNumericalFlux f dt dx (Q (a - 1)) (Q a)) := by
  have hstep : ∀ i ∈ Finset.Icc a b, slZeroStep f dt dx Q i =
      Q i - (dt / dx) * (slZeroNumericalFlux f dt dx (Q (i + 1 - 1)) (Q (i + 1)) -
        slZeroNumericalFlux f dt dx (Q (i - 1)) (Q i)) := fun i _ ↦ by
    rw [add_sub_cancel_right]; exact slZeroStep_eq_flux_diff f hdt hdx Q i
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htele := sum_Icc_int_sub hab (fun j ↦ slZeroNumericalFlux f dt dx (Q (j - 1)) (Q j))
  rw [add_sub_cancel_right] at htele; rw [htele]

/-- Exact discrete mass conservation on `Finset.Icc a b` (`a ≤ b`, `dt ≠ 0`, `dx ≠ 0`) whenever
the left and right boundary numerical fluxes coincide. -/
theorem sum_Icc_slZeroStep_eq_of_boundaryFlux_eq (f : ℝ → ℝ) {dt dx : ℝ} (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) {a b : ℤ} (hab : a ≤ b) {Q : ℤ → ℝ}
    (hflux : slZeroNumericalFlux f dt dx (Q b) (Q (b + 1)) =
      slZeroNumericalFlux f dt dx (Q (a - 1)) (Q a)) :
    ∑ i ∈ Finset.Icc a b, slZeroStep f dt dx Q i = ∑ i ∈ Finset.Icc a b, Q i := by
  rw [sum_Icc_slZeroStep_eq_sub_boundaryFlux f hdt hdx hab Q, hflux, sub_self, mul_zero, sub_zero]

/-- Cyclic one-cell right shift `i ↦ (i + 1) mod N` on `Fin N`, with inverse `(i + N - 1) mod N`. -/
@[expose] def slZeroShiftPerm (N : ℕ) : Equiv.Perm (Fin N) where
  toFun i := ⟨((i : ℕ) + 1) % N, Nat.mod_lt _ i.pos⟩
  invFun i := ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ i.pos⟩
  left_inv i := by
    have hi : (i : ℕ) + 1 ≤ N := i.2
    ext; dsimp
    rcases lt_or_eq_of_le hi with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt, show (i : ℕ) + 1 + N - 1 = (i : ℕ) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
  right_inv i := by
    have hi : (i : ℕ) < N := i.2
    ext; dsimp
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N), show N - 1 + 1 = N by omega,
        Nat.mod_self]
    · rw [show (i : ℕ) + N - 1 = ((i : ℕ) - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (i : ℕ) - 1 < N), show (i : ℕ) - 1 + 1 = (i : ℕ) by omega,
        Nat.mod_eq_of_lt hi]
lemma slZeroShiftPerm_def (N : ℕ) :
    slZeroShiftPerm N =
      { toFun := fun i ↦ ⟨((i : ℕ) + 1) % N, Nat.mod_lt _ i.pos⟩
        invFun := fun i ↦ ⟨((i : ℕ) + N - 1) % N, Nat.mod_lt _ i.pos⟩
        left_inv := (slZeroShiftPerm N).left_inv
        right_inv := (slZeroShiftPerm N).right_inv } := by rfl
@[simp, grind =] lemma val_slZeroShiftPerm_apply {N : ℕ} (i : Fin N) :
    ((slZeroShiftPerm N i : Fin N) : ℕ) = ((i : ℕ) + 1) % N := by rfl
@[simp, grind =] lemma val_slZeroShiftPerm_symm_apply {N : ℕ} (i : Fin N) :
    (((slZeroShiftPerm N).symm i : Fin N) : ℕ) = ((i : ℕ) + N - 1) % N := by rfl

/-- Zeroth-order ($P = 0$) semi-Lagrangian one-step operator on a periodic `N`-cell uniform grid
`Fin N → ℝ`. -/
def slZeroPeriodicStep (f : ℝ → ℝ) (dt dx : ℝ) {N : ℕ} (Q : Fin N → ℝ) (i : Fin N) : ℝ :=
  (Q ((slZeroShiftPerm N).symm i) + 4 * Q i + Q (slZeroShiftPerm N i)) / 6 -
    (dt / (2 * dx)) * (f (Q (slZeroShiftPerm N i)) - f (Q ((slZeroShiftPerm N).symm i)))
lemma slZeroPeriodicStep_def (f : ℝ → ℝ) (dt dx : ℝ) {N : ℕ} (Q : Fin N → ℝ) (i : Fin N) :
    slZeroPeriodicStep f dt dx Q i =
      (Q ((slZeroShiftPerm N).symm i) + 4 * Q i + Q (slZeroShiftPerm N i)) / 6 -
        (dt / (2 * dx)) *
          (f (Q (slZeroShiftPerm N i)) - f (Q ((slZeroShiftPerm N).symm i))) := by rfl

/-- Constant periodic states are fixed points of `slZeroPeriodicStep`. -/
theorem slZeroPeriodicStep_const (f : ℝ → ℝ) (dt dx : ℝ) {N : ℕ} (c : ℝ)
    (i : Fin N) : slZeroPeriodicStep f dt dx (fun _ : Fin N ↦ c) i = c := by
  rw [slZeroPeriodicStep_def]; ring

/-- Compatibility between `slZeroPeriodicStep` on `Fin N → ℝ` and `slZeroStep` on `N`-periodic
grid functions `Q : ℤ → ℝ`. -/
theorem slZeroPeriodicStep_eq_slZeroStep_of_periodic {N : ℕ} (f : ℝ → ℝ) (dt dx : ℝ) {Q : ℤ → ℝ}
    (hper : ∀ j : ℤ, Q (j + (N : ℤ)) = Q j) (i : Fin N) :
    slZeroPeriodicStep f dt dx (fun m : Fin N ↦ Q (m : ℤ)) i = slZeroStep f dt dx Q (i : ℤ) := by
  have hi : (i : ℕ) < N := i.2
  have hle : (i : ℕ) + 1 ≤ N := i.2
  have hnext : Q ((slZeroShiftPerm N i : ℕ) : ℤ) = Q ((i : ℤ) + 1) := by
    rw [val_slZeroShiftPerm_apply]
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
    · rw [heq, Nat.mod_self, Nat.cast_zero, show (i : ℤ) + 1 = 0 + (N : ℤ) by omega, hper 0]
  have hprev : Q (((slZeroShiftPerm N).symm i : ℕ) : ℤ) = Q ((i : ℤ) - 1) := by
    rw [val_slZeroShiftPerm_symm_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N), Nat.cast_zero, zero_sub,
        show ((N - 1 : ℕ) : ℤ) = -1 + (N : ℤ) by omega, hper (-1)]
    · rw [show (i : ℕ) + N - 1 = ((i : ℕ) - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (i : ℕ) - 1 < N), Nat.cast_sub hpos, Nat.cast_one]
  rw [slZeroPeriodicStep_def, slZeroStep_def, hnext, hprev]

/-- Unconditional discrete mass conservation of `slZeroPeriodicStep` on any periodic grid `Fin N`
for every flux `f : ℝ → ℝ` and every `dt dx : ℝ`. -/
theorem sum_slZeroPeriodicStep (f : ℝ → ℝ) (dt dx : ℝ) {N : ℕ} (Q : Fin N → ℝ) :
    ∑ i : Fin N, slZeroPeriodicStep f dt dx Q i = ∑ i : Fin N, Q i := by
  let σ := slZeroShiftPerm N
  let H : Fin N → ℝ := fun j ↦ (Q (σ j) - Q j) / 6 - (dt / (2 * dx)) * (f (Q (σ j)) + f (Q j))
  have hpt : ∀ i : Fin N, slZeroPeriodicStep f dt dx Q i = Q i - (H (σ.symm i) - H i) := fun i ↦ by
    dsimp [H, σ]; rw [slZeroPeriodicStep_def, Equiv.apply_symm_apply]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_sub_distrib,
    sum_periodicFluxDiff_eq_zero σ.symm H, sub_zero]

/-- Centered-diffusion decomposition of the $P = 0$ semi-Lagrangian spatial average: subtracting
`Q i` leaves $(1 / 6)\,(Q_{i-1} - 2 Q_i + Q_{i+1})$. -/
theorem slZero_avgStencil_sub_center (Q : ℤ → ℝ) (i : ℤ) :
    (Q (i - 1) + 4 * Q i + Q (i + 1)) / 6 - Q i = (1 / 6) * (Q (i - 1) - 2 * Q i + Q (i + 1)) := by
  ring

/-- Centered-diffusion decomposition of the classical Lax–Friedrichs spatial average: subtracting
`Q i` leaves $(1 / 2)\,(Q_{i-1} - 2 Q_i + Q_{i+1})$, three times larger than `slZeroStep`. -/
theorem slZero_laxFriedrichs_avg_sub_center (Q : ℤ → ℝ) (i : ℤ) :
    (Q (i - 1) + Q (i + 1)) / 2 - Q i = (1 / 2) * (Q (i - 1) - 2 * Q i + Q (i + 1)) := by
  ring

/-- Exact difference between `slZeroStep` and the classical Eulerian Lax–Friedrichs update
`laxFriedrichsInterfaceValue f dt dx (Q (i - 1)) (Q (i + 1))`, isolating the $1 / 3$ reduction in
discrete numerical viscosity. -/
theorem slZeroStep_sub_laxFriedrichsInterfaceValue (f : ℝ → ℝ) (dt dx : ℝ) (Q : ℤ → ℝ) (i : ℤ) :
    slZeroStep f dt dx Q i - laxFriedrichsInterfaceValue f dt dx (Q (i - 1)) (Q (i + 1)) =
      -(1 / 3) * (Q (i - 1) - 2 * Q i + Q (i + 1)) := by
  rw [slZeroStep_def, laxFriedrichsInterfaceValue_def]; ring

/-- Degeneracy of naive pure-upwind interface coupling at $P = 0$ for `0 ≤ a`: substituting
`upwindInterfaceValue a` into `slZeroAvgUpdate` yields $(Q_{i-1} + 2 Q_i) / 3$, eliminating both
the wave speed `a` and the time step `dt`. -/
theorem slZeroAvgUpdate_upwindInterfaceValue_of_nonneg {a : ℝ} (ha : 0 ≤ a) (Q : ℤ → ℝ) (i : ℤ) :
    slZeroAvgUpdate (upwindInterfaceValue a (Q (i - 1)) (Q i)) (slZeroProjectedValue (Q i))
        (upwindInterfaceValue a (Q i) (Q (i + 1))) = (Q (i - 1) + 2 * Q i) / 3 := by
  rw [upwindInterfaceValue_of_nonneg ha, upwindInterfaceValue_of_nonneg ha,
    slZeroProjectedValue_apply, slZeroAvgUpdate_def]; ring

/-- Degeneracy of naive pure-upwind interface coupling at $P = 0$ for `a < 0`: substituting
`upwindInterfaceValue a` into `slZeroAvgUpdate` yields $(2 Q_i + Q_{i+1}) / 3$, independent of `a`
and `dt`. -/
theorem slZeroAvgUpdate_upwindInterfaceValue_of_lt {a : ℝ} (ha : a < 0) (Q : ℤ → ℝ) (i : ℤ) :
    slZeroAvgUpdate (upwindInterfaceValue a (Q (i - 1)) (Q i)) (slZeroProjectedValue (Q i))
        (upwindInterfaceValue a (Q i) (Q (i + 1))) = (2 * Q i + Q (i + 1)) / 3 := by
  rw [upwindInterfaceValue_of_lt ha, upwindInterfaceValue_of_lt ha,
    slZeroProjectedValue_apply, slZeroAvgUpdate_def]; ring

/-- Linear-advection inconsistency of naive pure-upwind coupling at $P = 0$: on the exact
traveling wave $q(x, t) = x - a\,t$ (`0 ≤ a`, `dt ≠ 0`), the divided one-step error equals
$a - \Delta x / (3\,\Delta t)$, which is nonzero whenever $a\,\Delta t \ne \Delta x / 3$. -/
theorem slZero_upwind_linearWave_truncationError_ne_zero {a dt dx : ℝ} (ha : 0 ≤ a)
    (hdt : dt ≠ 0) (hne : a * dt ≠ dx / 3) (t : ℝ) (i : ℤ) :
    (slZeroAvgUpdate
        (upwindInterfaceValue a (uniformGridNode dx (i - 1) - a * t)
          (uniformGridNode dx i - a * t))
        (slZeroProjectedValue (uniformGridNode dx i - a * t))
        (upwindInterfaceValue a (uniformGridNode dx i - a * t)
          (uniformGridNode dx (i + 1) - a * t)) -
      (uniformGridNode dx i - a * (t + dt))) / dt = a - dx / (3 * dt) ∧
      a - dx / (3 * dt) ≠ 0 := by
  rw [slZeroAvgUpdate_upwindInterfaceValue_of_nonneg ha (fun j ↦ uniformGridNode dx j - a * t) i]
  have hval : ((uniformGridNode dx (i - 1) - a * t + 2 * (uniformGridNode dx i - a * t)) / 3 -
      (uniformGridNode dx i - a * (t + dt))) / dt = a - dx / (3 * dt) := by
    simp only [uniformGridNode_apply, Int.cast_sub, Int.cast_one]; field_simp [hdt]; ring
  refine ⟨hval, fun hzero ↦ hne ?_⟩
  have hmul := congrArg (fun z ↦ z * dt) (sub_eq_zero.mp hzero)
  have hcancel : dx / (3 * dt) * dt = dx / 3 := by field_simp [hdt]
  linarith

end ZerothOrderStencilAndConservation

section ZerothOrderModifiedEquation

private lemma abs_le_one_div_sqrt_three_iff (x : ℝ) :
    |x| ≤ 1 / Real.sqrt 3 ↔ x ^ 2 ≤ 1 / 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hx
    have hmul : |x| * Real.sqrt 3 ≤ 1 := (le_div_iff₀ hsqrt_pos).mp hx
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, sq_abs, hsq3] at hsq; linarith
  · intro hx
    have hsq : |x| ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by rw [sq_abs, div_pow, one_pow, hsq3]; exact hx
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Sharp Modified Equation diffusion coefficient
$D_0(a, \Delta t, \Delta x) = \frac{1}{6}\frac{\Delta x^2}{\Delta t} - \frac{1}{2}\Delta t\,a^2$
of the $P = 0$ semi-Lagrangian scheme for linear advection $q_t + a\,q_x = 0$. -/
def slZeroDiffCoeff (a dt dx : ℝ) : ℝ := (1 / 6) * (dx ^ 2 / dt) - (1 / 2) * dt * a ^ 2
lemma slZeroDiffCoeff_def (a dt dx : ℝ) :
    slZeroDiffCoeff a dt dx = (1 / 6) * (dx ^ 2 / dt) - (1 / 2) * dt * a ^ 2 := by rfl

/-- Sharp Modified Equation dispersion coefficient
$E_0(a, \Delta t, \Delta x) = -\frac{1}{6}\Delta x^2\,a + \frac{1}{6}\Delta t^2\,a^3$
obtained by direct transport-PDE replacement ($q_{tt} = a^2 q_{xx}$, $q_{ttt} = -a^3 q_{xxx}$). -/
def slZeroDispCoeff (a dt dx : ℝ) : ℝ := -(1 / 6) * dx ^ 2 * a + (1 / 6) * dt ^ 2 * a ^ 3
lemma slZeroDispCoeff_def (a dt dx : ℝ) :
    slZeroDispCoeff a dt dx = -(1 / 6) * dx ^ 2 * a + (1 / 6) * dt ^ 2 * a ^ 3 := by rfl

/-- Literal diffusion coefficient
$\frac{1}{3}\frac{\Delta x^2}{\Delta t} - \frac{1}{2}\Delta t\,a^2$ printed in Section 3.1.1
with leading factor $1/3$ instead of $1/6$. -/
def slZeroPrintedDiffCoeff (a dt dx : ℝ) : ℝ := (1 / 3) * (dx ^ 2 / dt) - (1 / 2) * dt * a ^ 2
lemma slZeroPrintedDiffCoeff_def (a dt dx : ℝ) :
    slZeroPrintedDiffCoeff a dt dx = (1 / 3) * (dx ^ 2 / dt) - (1 / 2) * dt * a ^ 2 := by rfl

/-- Literal dispersion coefficient $\frac{1}{6}\Delta x^2\,a + \frac{1}{6}\Delta t^2\,a^3$
printed in Section 3.1.1 with $+\frac{1}{6}\Delta x^2\,a$ instead of $-\frac{1}{6}\Delta x^2\,a$. -/
def slZeroPrintedDispCoeff (a dt dx : ℝ) : ℝ := (1 / 6) * dx ^ 2 * a + (1 / 6) * dt ^ 2 * a ^ 3
lemma slZeroPrintedDispCoeff_def (a dt dx : ℝ) :
    slZeroPrintedDispCoeff a dt dx = (1 / 6) * dx ^ 2 * a + (1 / 6) * dt ^ 2 * a ^ 3 := by rfl

/-- Divided one-step truncation residual
$(\mathrm{slZeroStep}\,f\,\Delta t\,\Delta x\,Q^n\,i - q(x_i, t + \Delta t)) / \Delta t$
comparing one step of `slZeroStep` from $Q^n_j = q(x_j, t)$ against $q(x_i, t + \Delta t)$. -/
def slZeroTruncationError (f : ℝ → ℝ) (dt dx : ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) (i : ℤ) : ℝ :=
  (slZeroStep f dt dx (fun j ↦ q (uniformGridNode dx j) t) i -
    q (uniformGridNode dx i) (t + dt)) / dt
lemma slZeroTruncationError_def (f : ℝ → ℝ) (dt dx : ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) (i : ℤ) :
    slZeroTruncationError f dt dx q t i =
      (slZeroStep f dt dx (fun j ↦ q (uniformGridNode dx j) t) i -
        q (uniformGridNode dx i) (t + dt)) / dt := by rfl
@[simp, grind =] lemma slZeroTruncationError_apply (f : ℝ → ℝ) (dt dx : ℝ) (q : ℝ → ℝ → ℝ)
    (t : ℝ) (i : ℤ) :
    slZeroTruncationError f dt dx q t i =
      (slZeroStep f dt dx (fun j ↦ q (uniformGridNode dx j) t) i -
        q (uniformGridNode dx i) (t + dt)) / dt := by rfl

/-- Exactness of `slZeroStep (constAdvectionFlux a)` (`dt ≠ 0`, `dx ≠ 0`) on every affine
traveling wave $q(x, \tau) = c_1\,(x - a\,\tau) + c_0$. -/
theorem slZeroTruncationError_affine_travelingWave (a : ℝ) {dt dx : ℝ} (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) (c₁ c₀ t : ℝ) (i : ℤ) :
    slZeroTruncationError (constAdvectionFlux a) dt dx
        (fun x τ ↦ c₁ * (x - a * τ) + c₀) t i = 0 := by
  rw [slZeroTruncationError_apply, slZeroStep_def]
  simp only [constAdvectionFlux_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_add,
    Int.cast_one]
  field_simp [hdt, hdx]; ring

/-- On the centered quadratic traveling wave
$q(x, \tau) = ((x - a\,\tau) - (x_i - a\,t))^2$ (`dt ≠ 0`, `dx ≠ 0`), `slZeroTruncationError`
evaluates to $2\,\mathrm{slZeroDiffCoeff}\,a\,\Delta t\,\Delta x$. -/
theorem slZeroTruncationError_quadratic_travelingWave (a : ℝ) {dt dx : ℝ} (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) (t : ℝ) (i : ℤ) :
    slZeroTruncationError (constAdvectionFlux a) dt dx
        (fun x τ ↦ (x - a * τ - (uniformGridNode dx i - a * t)) ^ 2) t i =
      2 * slZeroDiffCoeff a dt dx := by
  rw [slZeroTruncationError_apply, slZeroStep_def, slZeroDiffCoeff_def]
  simp only [constAdvectionFlux_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_add,
    Int.cast_one]
  field_simp [hdt, hdx]; ring

/-- On the centered cubic traveling wave
$q(x, \tau) = ((x - a\,\tau) - (x_i - a\,t))^3$ (`dt ≠ 0`, `dx ≠ 0`), `slZeroTruncationError`
evaluates to $6\,\mathrm{slZeroDispCoeff}\,a\,\Delta t\,\Delta x$. -/
theorem slZeroTruncationError_cubic_travelingWave (a : ℝ) {dt dx : ℝ} (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) (t : ℝ) (i : ℤ) :
    slZeroTruncationError (constAdvectionFlux a) dt dx
        (fun x τ ↦ (x - a * τ - (uniformGridNode dx i - a * t)) ^ 3) t i =
      6 * slZeroDispCoeff a dt dx := by
  rw [slZeroTruncationError_apply, slZeroStep_def, slZeroDispCoeff_def]
  simp only [constAdvectionFlux_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_add,
    Int.cast_one]
  field_simp [hdt, hdx]; ring

private lemma taylorWithinEval_univ_one_eq (u₀ : ℝ → ℝ) (z₀ h : ℝ) :
    taylorWithinEval u₀ 1 Set.univ z₀ (z₀ + h) = u₀ z₀ + iteratedDeriv 1 u₀ z₀ * h := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, smul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma taylorWithinEval_univ_three_eq (u₀ : ℝ → ℝ) (z₀ h : ℝ) :
    taylorWithinEval u₀ 3 Set.univ z₀ (z₀ + h) =
      u₀ z₀ + iteratedDeriv 1 u₀ z₀ * h + (1 / 2) * iteratedDeriv 2 u₀ z₀ * h ^ 2 +
        (1 / 6) * iteratedDeriv 3 u₀ z₀ * h ^ 3 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, smul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma abs_sub_taylorWithinEval_of_bound {u₀ : ℝ → ℝ} {n : ℕ} (hu₀ : ContDiff ℝ (n + 1) u₀)
    {z₀ R M h : ℝ} (hh : |h| ≤ R)
    (hM : ∀ ξ ∈ Set.Icc (z₀ - R) (z₀ + R), |iteratedDeriv (n + 1) u₀ ξ| ≤ M) :
    |u₀ (z₀ + h) - taylorWithinEval u₀ n Set.univ z₀ (z₀ + h)| ≤
      M * |h| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hh_b := abs_le.mp hh
  have hsub : Set.uIcc z₀ (z₀ + h) ⊆ Set.Icc (z₀ - R) (z₀ + R) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  simpa only [add_sub_cancel_left] using TauCeti.abs_sub_taylorWithinEval_le (f := u₀) (n := n)
    (M := M) (x₀ := z₀) (x := z₀ + h) (fun _ _ ↦ hu₀.contDiffAt)
    (fun ξ hξ ↦ hM ξ (hsub (Set.uIoo_subset_uIcc_self hξ)))

private lemma abs_slZero_remainder_comb_le {a dt dx rPlus rMinus rTime B_sp B_t : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hrPlus : |rPlus| ≤ B_sp) (hrMinus : |rMinus| ≤ B_sp)
    (hrTime : |rTime| ≤ B_t) :
    |(rPlus + rMinus) / (6 * dt) - (a / (2 * dx)) * (rPlus - rMinus) - rTime / dt| ≤
      B_sp / (3 * dt) + |a| * B_sp / dx + B_t / dt := by
  have hsum : |rPlus + rMinus| ≤ 2 * B_sp := (abs_add_le _ _).trans (by linarith)
  have hdiff : |rPlus - rMinus| ≤ 2 * B_sp := (abs_sub _ _).trans (by linarith)
  have h1 : |(rPlus + rMinus) / (6 * dt)| ≤ B_sp / (3 * dt) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 6 * dt)]
    exact (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq (by field_simp [hdt.ne']; ring)
  have h2 : |(a / (2 * dx)) * (rPlus - rMinus)| ≤ |a| * B_sp / dx := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * dx)]
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp [hdx.ne'])
  have h3 : |rTime / dt| ≤ B_t / dt := by
    rw [abs_div, abs_of_pos hdt]; exact div_le_div_of_nonneg_right hrTime hdt.le
  linarith [abs_sub ((rPlus + rMinus) / (6 * dt) - (a / (2 * dx)) * (rPlus - rMinus)) (rTime / dt),
    abs_sub ((rPlus + rMinus) / (6 * dt)) ((a / (2 * dx)) * (rPlus - rMinus))]

/-- **Quantitative Fourth-Order Modified Equation Theorem** for `slZeroStep` on any smooth
traveling-wave solution $q(x, \tau) = u_0(x - a\,\tau)$ (`ContDiff ℝ 4 u₀`, `0 < dt`, `0 < dx`):
if $|u_0^{(4)}| \le M$ on $[z_0 - R, z_0 + R]$ where $z_0 = x_i - a\,t$ and
$R = \max(\Delta x, |a|\,\Delta t)$, the divided truncation error matches
$\mathrm{slZeroDiffCoeff}\,u_0''(z_0) + \mathrm{slZeroDispCoeff}\,u_0'''(z_0)$ up to
$M\,\bigl(\frac{\Delta x^4}{72\,\Delta t} + \frac{|a|\,\Delta x^3}{24} +
\frac{|a|^4\,\Delta t^3}{24}\bigr)$. -/
theorem abs_slZeroTruncationError_sub_modifiedEq_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 4 u₀)
    (a : ℝ) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (t : ℝ) (i : ℤ) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (uniformGridNode dx i - max dx (|a| * dt))
      (uniformGridNode dx i + max dx (|a| * dt)), |iteratedDeriv 4 u₀ (y - a * t)| ≤ M) :
    |slZeroTruncationError (constAdvectionFlux a) dt dx (fun x τ ↦ u₀ (x - a * τ)) t i -
        (slZeroDiffCoeff a dt dx * iteratedDeriv 2 u₀ (uniformGridNode dx i - a * t) +
          slZeroDispCoeff a dt dx * iteratedDeriv 3 u₀ (uniformGridNode dx i - a * t))| ≤
      M * (dx ^ 4 / (72 * dt) + |a| * dx ^ 3 / 24 + |a| ^ 4 * dt ^ 3 / 24) := by
  let z₀ : ℝ := uniformGridNode dx i - a * t
  let R : ℝ := max dx (|a| * dt)
  have hz₀_def : z₀ = uniformGridNode dx i - a * t := by rfl
  have hM_z : ∀ ξ ∈ Set.Icc (z₀ - R) (z₀ + R), |iteratedDeriv 4 u₀ ξ| ≤ M := fun ξ hξ ↦ by
    simpa only [show ξ + a * t - a * t = ξ by ring] using hM (ξ + a * t)
      ⟨by linarith [hξ.1, hz₀_def], by linarith [hξ.2, hz₀_def]⟩
  let rPlus : ℝ := u₀ (z₀ + dx) - taylorWithinEval u₀ 3 Set.univ z₀ (z₀ + dx)
  let rMinus : ℝ := u₀ (z₀ + (-dx)) - taylorWithinEval u₀ 3 Set.univ z₀ (z₀ + (-dx))
  let rTime : ℝ := u₀ (z₀ + (-(a * dt))) - taylorWithinEval u₀ 3 Set.univ z₀ (z₀ + (-(a * dt)))
  have hrPlus : |rPlus| ≤ M * dx ^ 4 / 24 := by
    simpa only [rPlus, abs_of_pos hdx,
      show ((3 + 1).factorial : ℝ) = 24 by norm_num [Nat.factorial]]
      using abs_sub_taylorWithinEval_of_bound (n := 3) (h := dx) hu₀
        (by rw [abs_of_pos hdx]; exact le_max_left _ _) hM_z
  have hrMinus : |rMinus| ≤ M * dx ^ 4 / 24 := by
    simpa only [rMinus, abs_neg, abs_of_pos hdx,
      show ((3 + 1).factorial : ℝ) = 24 by norm_num [Nat.factorial]]
      using abs_sub_taylorWithinEval_of_bound (n := 3) (h := -dx) hu₀
        (by rw [abs_neg, abs_of_pos hdx]; exact le_max_left _ _) hM_z
  have hrTime : |rTime| ≤ M * (|a| * dt) ^ 4 / 24 := by
    simpa only [rTime, abs_neg, abs_mul, abs_of_pos hdt,
      show ((3 + 1).factorial : ℝ) = 24 by norm_num [Nat.factorial]]
      using abs_sub_taylorWithinEval_of_bound (n := 3) (h := -(a * dt)) hu₀
        (by rw [abs_neg, abs_mul, abs_of_pos hdt]; exact le_max_right _ _) hM_z
  have hshift_m : uniformGridNode dx (i - 1) - a * t = z₀ + (-dx) := by
    rw [hz₀_def]; simp only [uniformGridNode_apply, Int.cast_sub, Int.cast_one]; ring
  have hshift_p : uniformGridNode dx (i + 1) - a * t = z₀ + dx := by
    rw [hz₀_def]; simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hshift_t : uniformGridNode dx i - a * (t + dt) = z₀ + (-(a * dt)) := by rw [hz₀_def]; ring
  have hdecomp : slZeroTruncationError (constAdvectionFlux a) dt dx
        (fun x τ ↦ u₀ (x - a * τ)) t i -
        (slZeroDiffCoeff a dt dx * iteratedDeriv 2 u₀ (uniformGridNode dx i - a * t) +
          slZeroDispCoeff a dt dx * iteratedDeriv 3 u₀ (uniformGridNode dx i - a * t)) =
      (rPlus + rMinus) / (6 * dt) - (a / (2 * dx)) * (rPlus - rMinus) - rTime / dt := by
    rw [slZeroTruncationError_apply, slZeroStep_def, slZeroDiffCoeff_def, slZeroDispCoeff_def]
    simp only [constAdvectionFlux_apply, hshift_m, hshift_p, hshift_t, ← hz₀_def]
    have u_p : u₀ (z₀ + dx) = taylorWithinEval u₀ 3 Set.univ z₀ (z₀ + dx) + rPlus := by
      dsimp [rPlus]; ring
    have u_m : u₀ (z₀ + (-dx)) = taylorWithinEval u₀ 3 Set.univ z₀ (z₀ + (-dx)) + rMinus := by
      dsimp [rMinus]; ring
    have u_t : u₀ (z₀ + (-(a * dt))) =
        taylorWithinEval u₀ 3 Set.univ z₀ (z₀ + (-(a * dt))) + rTime := by dsimp [rTime]; ring
    rw [u_p, u_m, u_t, taylorWithinEval_univ_three_eq, taylorWithinEval_univ_three_eq,
      taylorWithinEval_univ_three_eq]; field_simp [hdt.ne', hdx.ne']; ring
  rw [hdecomp]
  exact (abs_slZero_remainder_comb_le hdt hdx hrPlus hrMinus hrTime).trans_eq
    (by field_simp [hdt.ne', hdx.ne']; ring)

/-- Modified Equation bound directly for any global classical solution `q` of
`IsConservationLawOn (constAdvectionFlux a) Set.univ q` with jointly differentiable `(x, τ) ↦ q x τ`
and `C^4` initial profile `y ↦ q y 0`. -/
theorem abs_slZeroTruncationError_sub_modifiedEq_le_of_isConservationLawOn {a : ℝ}
    {q : ℝ → ℝ → ℝ} (hq : IsConservationLawOn (constAdvectionFlux a) Set.univ q)
    (hdiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry q) p)
    (hq₀ : ContDiff ℝ 4 (fun y ↦ q y 0)) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (t : ℝ) (i : ℤ) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (uniformGridNode dx i - max dx (|a| * dt))
      (uniformGridNode dx i + max dx (|a| * dt)),
      |iteratedDeriv 4 (fun z ↦ q z 0) (y - a * t)| ≤ M) :
    |slZeroTruncationError (constAdvectionFlux a) dt dx q t i -
        (slZeroDiffCoeff a dt dx *
            iteratedDeriv 2 (fun z ↦ q z 0) (uniformGridNode dx i - a * t) +
          slZeroDispCoeff a dt dx *
            iteratedDeriv 3 (fun z ↦ q z 0) (uniformGridNode dx i - a * t))| ≤
      M * (dx ^ 4 / (72 * dt) + |a| * dx ^ 3 / 24 + |a| ^ 4 * dt ^ 3 / 24) := by
  have hchar : q = fun x τ ↦ q (x - a * τ) 0 := by
    ext x τ
    simpa only [sub_add_cancel] using isConservationLawOn_const_along_characteristic convex_univ hq
      (x₀ := x - a * τ) (t := τ) trivial trivial (fun r _ ↦ hdiff (x - a * τ + a * r, r))
  nth_rw 1 [hchar]; exact abs_slZeroTruncationError_sub_modifiedEq_le hq₀ a hdt hdx t i hM

/-- Under CFL time stepping $\Delta t = \mathrm{cfl}\,\Delta x / a$ (`a ≠ 0`, `cfl ≠ 0`),
`slZeroDiffCoeff` simplifies to $\frac{\Delta x\,a}{6\,\mathrm{cfl}}(1 - 3\,\mathrm{cfl}^2)$. -/
theorem slZeroDiffCoeff_cfl {a cfl : ℝ} (ha : a ≠ 0) (hcfl : cfl ≠ 0) (dx : ℝ) :
    slZeroDiffCoeff a (slCflTimeStep cfl dx a) dx =
      (dx * a / (6 * cfl)) * (1 - 3 * cfl ^ 2) := by
  rw [slCflTimeStep_apply, slZeroDiffCoeff_def]
  by_cases hdx : dx = 0
  · subst hdx; simp
  · field_simp [ha, hcfl, hdx]; ring

/-- Under CFL time stepping $\Delta t = \mathrm{cfl}\,\Delta x / a$ (`a ≠ 0`),
`slZeroDispCoeff` simplifies to $-\frac{1}{6}\,\Delta x^2\,a\,(1 - \mathrm{cfl}^2)$. -/
theorem slZeroDispCoeff_cfl {a : ℝ} (ha : a ≠ 0) (cfl dx : ℝ) :
    slZeroDispCoeff a (slCflTimeStep cfl dx a) dx =
      -(1 / 6) * dx ^ 2 * a * (1 - cfl ^ 2) := by
  rw [slCflTimeStep_apply, slZeroDispCoeff_def]; field_simp [ha]; ring

/-- Exact Modified Equation diffusion-nonnegativity threshold (`0 < a`, `0 < dx`, `0 < cfl`):
`0 ≤ slZeroDiffCoeff a (slCflTimeStep cfl dx a) dx` holds if and only if
`cfl ≤ 1 / Real.sqrt 3`, matching the exact Von Neumann stability bound. -/
theorem slZeroDiffCoeff_cfl_nonneg_iff {a dx cfl : ℝ} (ha : 0 < a) (hdx : 0 < dx)
    (hcfl : 0 < cfl) :
    0 ≤ slZeroDiffCoeff a (slCflTimeStep cfl dx a) dx ↔ cfl ≤ 1 / Real.sqrt 3 := by
  rw [slZeroDiffCoeff_cfl ha.ne' hcfl.ne' dx, mul_nonneg_iff_of_pos_left (by positivity)]
  nth_rw 2 [← abs_of_pos hcfl]; rw [abs_le_one_div_sqrt_three_iff]
  constructor <;> intro h <;> linarith

/-- **First-Order $\mathcal{O}(\Delta x)$ Consistency** of `slZeroStep` under CFL scaling
$\Delta t = \mathrm{cfl}\,\Delta x / a$ (`0 < a`, `0 < dx`, `0 < cfl`) on any $C^2$ traveling-wave
profile `u₀` with $|u_0''| \le M_2$. -/
theorem abs_slZeroTruncationError_cfl_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 2 u₀)
    {a dx cfl : ℝ} (ha : 0 < a) (hdx : 0 < dx) (hcfl : 0 < cfl) (t : ℝ) (i : ℤ) {M₂ : ℝ}
    (hM₂ : ∀ y ∈ Set.Icc (uniformGridNode dx i - max 1 cfl * dx)
      (uniformGridNode dx i + max 1 cfl * dx), |iteratedDeriv 2 u₀ (y - a * t)| ≤ M₂) :
    |slZeroTruncationError (constAdvectionFlux a) (slCflTimeStep cfl dx a) dx
        (fun x τ ↦ u₀ (x - a * τ)) t i| ≤
      M₂ * a * (1 / (6 * cfl) + 1 / 2 + cfl / 2) * dx := by
  rw [slCflTimeStep_apply]
  let dt : ℝ := cfl * dx / a
  have hdt_def : dt = cfl * dx / a := by rfl
  have hdt : 0 < dt := by positivity
  have hadt : a * dt = cfl * dx := by rw [hdt_def]; field_simp [ha.ne']
  let z₀ : ℝ := uniformGridNode dx i - a * t
  have hz₀_def : z₀ = uniformGridNode dx i - a * t := by rfl
  let R : ℝ := max 1 cfl * dx
  have hdx_le_R : dx ≤ R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 cfl) hdx.le
  have hadt_le_R : cfl * dx ≤ R := mul_le_mul_of_nonneg_right (le_max_right 1 cfl) hdx.le
  have hM_z : ∀ ξ ∈ Set.Icc (z₀ - R) (z₀ + R), |iteratedDeriv 2 u₀ ξ| ≤ M₂ := fun ξ hξ ↦ by
    simpa only [show ξ + a * t - a * t = ξ by ring] using hM₂ (ξ + a * t)
      ⟨by linarith [hξ.1, hz₀_def], by linarith [hξ.2, hz₀_def]⟩
  let rPlus : ℝ := u₀ (z₀ + dx) - taylorWithinEval u₀ 1 Set.univ z₀ (z₀ + dx)
  let rMinus : ℝ := u₀ (z₀ + (-dx)) - taylorWithinEval u₀ 1 Set.univ z₀ (z₀ + (-dx))
  let rTime : ℝ := u₀ (z₀ + (-(cfl * dx))) - taylorWithinEval u₀ 1 Set.univ z₀ (z₀ + (-(cfl * dx)))
  have hrPlus : |rPlus| ≤ M₂ * dx ^ 2 / 2 := by
    simpa only [rPlus, abs_of_pos hdx, show ((1 + 1).factorial : ℝ) = 2 by norm_num [Nat.factorial]]
      using abs_sub_taylorWithinEval_of_bound (n := 1) (h := dx) hu₀
        (by rw [abs_of_pos hdx]; exact hdx_le_R) hM_z
  have hrMinus : |rMinus| ≤ M₂ * dx ^ 2 / 2 := by
    simpa only [rMinus, abs_neg, abs_of_pos hdx,
      show ((1 + 1).factorial : ℝ) = 2 by norm_num [Nat.factorial]]
      using abs_sub_taylorWithinEval_of_bound (n := 1) (h := -dx) hu₀
        (by rw [abs_neg, abs_of_pos hdx]; exact hdx_le_R) hM_z
  have hrTime : |rTime| ≤ M₂ * (cfl * dx) ^ 2 / 2 := by
    simpa only [rTime, abs_neg, abs_of_pos (by positivity : 0 < cfl * dx),
      show ((1 + 1).factorial : ℝ) = 2 by norm_num [Nat.factorial]]
      using abs_sub_taylorWithinEval_of_bound (n := 1) (h := -(cfl * dx)) hu₀
        (by rw [abs_neg, abs_of_pos (by positivity : 0 < cfl * dx)]; exact hadt_le_R) hM_z
  have hshift_m : uniformGridNode dx (i - 1) - a * t = z₀ + (-dx) := by
    rw [hz₀_def]; simp only [uniformGridNode_apply, Int.cast_sub, Int.cast_one]; ring
  have hshift_p : uniformGridNode dx (i + 1) - a * t = z₀ + dx := by
    rw [hz₀_def]; simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hshift_t : uniformGridNode dx i - a * (t + dt) = z₀ + (-(cfl * dx)) := by
    rw [hz₀_def]; linarith [hadt]
  have hdecomp : slZeroTruncationError (constAdvectionFlux a) dt dx
        (fun x τ ↦ u₀ (x - a * τ)) t i =
      (rPlus + rMinus) / (6 * dt) - (a / (2 * dx)) * (rPlus - rMinus) - rTime / dt := by
    rw [slZeroTruncationError_apply, slZeroStep_def]
    simp only [constAdvectionFlux_apply, hshift_m, hshift_p, hshift_t, ← hz₀_def]
    have u_p : u₀ (z₀ + dx) = (u₀ z₀ + iteratedDeriv 1 u₀ z₀ * dx) + rPlus := by
      dsimp [rPlus]; rw [taylorWithinEval_univ_one_eq]; ring
    have u_m : u₀ (z₀ + (-dx)) = (u₀ z₀ + iteratedDeriv 1 u₀ z₀ * (-dx)) + rMinus := by
      dsimp [rMinus]; rw [taylorWithinEval_univ_one_eq]; ring
    have u_t : u₀ (z₀ + (-(cfl * dx))) =
        (u₀ z₀ + iteratedDeriv 1 u₀ z₀ * (-(cfl * dx))) + rTime := by
      dsimp [rTime]; rw [taylorWithinEval_univ_one_eq]; ring
    rw [u_p, u_m, u_t, hdt_def]; field_simp [ha.ne', hdx.ne', hcfl.ne']; ring
  change |slZeroTruncationError (constAdvectionFlux a) dt dx (fun x τ ↦ u₀ (x - a * τ)) t i| ≤ _
  rw [hdecomp]
  refine (abs_slZero_remainder_comb_le hdt hdx hrPlus hrMinus hrTime).trans_eq ?_
  rw [abs_of_pos ha, hdt_def]; field_simp [ha.ne', hdx.ne', hcfl.ne']; ring

/-- Fixed-grid vanishing-time-step blow-up of numerical diffusion: for any fixed nonzero grid
spacing `dx ≠ 0`, `slZeroDiffCoeff a dt dx → +∞` as `dt → 0⁺`. -/
theorem tendsto_slZeroDiffCoeff_atTop (a : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    Filter.Tendsto (fun dt ↦ slZeroDiffCoeff a dt dx) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_ne_zero hdx
  let M : ℝ := max B 0 + a ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  refine Metric.mem_nhdsWithin_iff.mpr
    ⟨min 1 (dx ^ 2 / (6 * M)), lt_min zero_lt_one (by positivity), fun dt ⟨hball, hdt_pos⟩ ↦ ?_⟩
  rw [Set.mem_Ioi] at hdt_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hdt_pos] at hball
  have hdt_le1 : dt ≤ 1 := hball.le.trans (min_le_left _ _)
  have hmul : 6 * M * dt ≤ dx ^ 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 6 * M)).mp (hball.le.trans (min_le_right _ _))]
  have hdiv : M ≤ (1 / 6) * (dx ^ 2 / dt) :=
    ((le_div_iff₀ hdt_pos).mpr (show M * dt ≤ dx ^ 2 / 6 by linarith)).trans_eq (by ring)
  have hadt : (1 / 2) * dt * a ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  change B ≤ slZeroDiffCoeff a dt dx; rw [slZeroDiffCoeff_def]
  dsimp [M] at hdiv; linarith [le_max_left B 0]

/-- Erratum witness inside the strict characteristic-confinement regime (`cfl = 1 / 4 < 1 / 2`):
on the exact linear-advection solution $q(x, \tau) = (x - \tau)^2$ at $a = 1$, $\Delta x = 1$,
$\Delta t = 1 / 4$, the divided truncation error is $13 / 12$, whereas
$2\,\mathrm{slZeroPrintedDiffCoeff}\,1\,(1/4)\,1 = 29 / 12$. -/
theorem slZeroTruncationError_quadratic_erratum_quarter :
    IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 2) ∧
      slZeroTruncationError (constAdvectionFlux 1) (1 / 4) 1 (fun x τ ↦ (x - τ) ^ 2) 0 0 =
        13 / 12 ∧
      slZeroTruncationError (constAdvectionFlux 1) (1 / 4) 1 (fun x τ ↦ (x - τ) ^ 2) 0 0 ≠
        2 * slZeroPrintedDiffCoeff 1 (1 / 4) 1 := by
  have hpde : IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 2) := by
    simpa only [one_mul] using isConservationLawOn_travelingWave 1 Set.univ (differentiable_pow 2)
  have herr : slZeroTruncationError (constAdvectionFlux 1) (1 / 4) 1
      (fun x τ ↦ (x - τ) ^ 2) 0 0 = 13 / 12 := by
    rw [slZeroTruncationError_apply, slZeroStep_def]
    simp only [constAdvectionFlux_apply, uniformGridNode_apply]; norm_num
  exact ⟨hpde, herr, by rw [herr, slZeroPrintedDiffCoeff_def]; norm_num⟩

/-- Erratum witness for the dispersion sign (`cfl = 1 / 4 < 1 / 2`): on the exact linear-advection
solution $q(x, \tau) = (x - \tau)^3$ at $a = 1$, $\Delta x = 1$, $\Delta t = 1 / 4$, the divided
truncation error is $-15 / 16 < 0$, opposite in sign to
$6\,\mathrm{slZeroPrintedDispCoeff}\,1\,(1/4)\,1 = 17 / 16 > 0$. -/
theorem slZeroTruncationError_cubic_erratum_quarter :
    IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 3) ∧
      slZeroTruncationError (constAdvectionFlux 1) (1 / 4) 1 (fun x τ ↦ (x - τ) ^ 3) 0 0 =
        -15 / 16 ∧
      6 * slZeroPrintedDispCoeff 1 (1 / 4) 1 = 17 / 16 ∧
      slZeroTruncationError (constAdvectionFlux 1) (1 / 4) 1 (fun x τ ↦ (x - τ) ^ 3) 0 0 ≠
        6 * slZeroPrintedDispCoeff 1 (1 / 4) 1 := by
  have hpde : IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 3) := by
    simpa only [one_mul] using isConservationLawOn_travelingWave 1 Set.univ (differentiable_pow 3)
  have herr : slZeroTruncationError (constAdvectionFlux 1) (1 / 4) 1
      (fun x τ ↦ (x - τ) ^ 3) 0 0 = -15 / 16 := by
    rw [slZeroTruncationError_apply, slZeroStep_def]
    simp only [constAdvectionFlux_apply, uniformGridNode_apply]; norm_num
  have hprint : 6 * slZeroPrintedDispCoeff 1 (1 / 4) 1 = 17 / 16 := by
    rw [slZeroPrintedDispCoeff_def]; norm_num
  exact ⟨hpde, herr, hprint, by rw [herr, hprint]; norm_num⟩

/-- Counterexample refuting both `slZeroPrintedDiffCoeff` and the claimed $\Delta t \le
\sqrt{2 / 3}\,\Delta x / a$ diffusion-positivity bound: at $a = 1$, $\Delta x = 1$,
$\Delta t = 3 / 5$, one has $3 / 5 \le \sqrt{2 / 3}$ and
$0 < \mathrm{slZeroPrintedDiffCoeff}\,1\,(3/5)\,1$, yet on $q(x, \tau) = (x - \tau)^2$ (where
$\partial_x^2 q \equiv 2 > 0$ and $\partial_x^k q \equiv 0$ for $k \ge 3$) the actual divided
truncation error is $-2 / 45 < 0$ (anti-diffusive). -/
theorem slZeroTruncationError_quadratic_neg_at_three_fifths :
    (3 / 5 : ℝ) ≤ Real.sqrt (2 / 3) * 1 / 1 ∧
      0 < slZeroPrintedDiffCoeff 1 (3 / 5) 1 ∧
      slZeroTruncationError (constAdvectionFlux 1) (3 / 5) 1 (fun x τ ↦ (x - τ) ^ 2) 0 0 =
        -2 / 45 ∧
      slZeroTruncationError (constAdvectionFlux 1) (3 / 5) 1 (fun x τ ↦ (x - τ) ^ 2) 0 0 < 0 := by
  have hle : (3 / 5 : ℝ) ≤ Real.sqrt (2 / 3) * 1 / 1 := by
    rw [mul_one, div_one]
    have hsq : (3 / 5 : ℝ) ^ 2 ≤ Real.sqrt (2 / 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
  have hprint : 0 < slZeroPrintedDiffCoeff 1 (3 / 5) 1 := by
    rw [slZeroPrintedDiffCoeff_def]; norm_num
  have herr : slZeroTruncationError (constAdvectionFlux 1) (3 / 5) 1
      (fun x τ ↦ (x - τ) ^ 2) 0 0 = -2 / 45 := by
    rw [slZeroTruncationError_apply, slZeroStep_def]
    simp only [constAdvectionFlux_apply, uniformGridNode_apply]; norm_num
  exact ⟨hle, hprint, herr, by rw [herr]; norm_num⟩

end ZerothOrderModifiedEquation

section ZerothOrderVonNeumannAndL2Stability

/-- Complex Von Neumann Fourier amplification factor
$G(\mathrm{cfl}, \theta) = \frac{2 + \cos\theta}{3} - i\,\mathrm{cfl}\,\sin\theta$
of `slZeroStep (constAdvectionFlux a)` at wavenumber phase $\theta = k\,\Delta x$. -/
def slZeroAmplification (cfl theta : ℝ) : ℂ :=
  (((2 + Real.cos theta) / 3 : ℝ) : ℂ) - Complex.I * ((cfl * Real.sin theta : ℝ) : ℂ)
lemma slZeroAmplification_def (cfl theta : ℝ) :
    slZeroAmplification cfl theta =
      (((2 + Real.cos theta) / 3 : ℝ) : ℂ) - Complex.I * ((cfl * Real.sin theta : ℝ) : ℂ) := by rfl
@[simp, grind =] lemma slZeroAmplification_re (cfl theta : ℝ) :
    (slZeroAmplification cfl theta).re = (2 + Real.cos theta) / 3 := by
  rw [slZeroAmplification_def]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
@[simp, grind =] lemma slZeroAmplification_im (cfl theta : ℝ) :
    (slZeroAmplification cfl theta).im = -(cfl * Real.sin theta) := by
  rw [slZeroAmplification_def]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]; ring
@[simp, grind =] lemma slZeroAmplification_zero_right (cfl : ℝ) :
    slZeroAmplification cfl 0 = 1 := by
  rw [slZeroAmplification_def, Real.cos_zero, Real.sin_zero]; push_cast; norm_num

/-- Complex Fourier eigenmode action: applying the `slZeroStep` linear-advection stencil weights
to $z_j = e^{i\,j\,\theta}$ (`dx ≠ 0`) multiplies the mode by
`slZeroAmplification (courantNumber a dt dx) theta`. -/
theorem slZero_fourierMode_action (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (theta : ℝ) (j : ℤ) :
    ((Complex.exp (Complex.I * ((j - 1 : ℤ) : ℂ) * (theta : ℂ)) +
        4 * Complex.exp (Complex.I * (j : ℂ) * (theta : ℂ)) +
        Complex.exp (Complex.I * ((j + 1 : ℤ) : ℂ) * (theta : ℂ))) / 6 -
      ((a * dt / (2 * dx) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((j + 1 : ℤ) : ℂ) * (theta : ℂ)) -
          Complex.exp (Complex.I * ((j - 1 : ℤ) : ℂ) * (theta : ℂ)))) =
      slZeroAmplification (courantNumber a dt dx) theta *
        Complex.exp (Complex.I * (j : ℂ) * (theta : ℂ)) := by
  let z0 : ℂ := Complex.exp (Complex.I * (j : ℂ) * (theta : ℂ))
  have hp : Complex.exp (Complex.I * ((j + 1 : ℤ) : ℂ) * (theta : ℂ)) =
      z0 * Complex.exp ((theta : ℂ) * Complex.I) := by
    dsimp [z0]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm : Complex.exp (Complex.I * ((j - 1 : ℤ) : ℂ) * (theta : ℂ)) =
      z0 * Complex.exp (-(theta : ℂ) * Complex.I) := by
    dsimp [z0]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hp, hm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, slZeroAmplification_def, courantNumber_apply]
  have hcfl : ((a * dt / (2 * dx) : ℝ) : ℂ) = ((a * dt / dx : ℝ) : ℂ) / 2 := by
    push_cast; field_simp [hdx]
  rw [hcfl]; push_cast; ring

/-- Action of `slZeroStep (constAdvectionFlux a) dt dx` (`dx ≠ 0`) on the discrete cosine mode
`j ↦ Real.cos (j * theta)`. -/
theorem slZeroStep_cos_eq_re (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (theta : ℝ) (j : ℤ) :
    slZeroStep (constAdvectionFlux a) dt dx (fun k ↦ Real.cos ((k : ℝ) * theta)) j =
      (slZeroAmplification (courantNumber a dt dx) theta *
        Complex.exp (Complex.I * (j : ℂ) * (theta : ℂ))).re := by
  have hmode := congrArg Complex.re (slZero_fourierMode_action a dt hdx theta j)
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hmode
  have hre : ∀ k : ℤ, (Complex.exp (Complex.I * (k : ℂ) * (theta : ℂ))).re =
      Real.cos ((k : ℝ) * theta) := fun k ↦ by
    rw [show Complex.I * (k : ℂ) * (theta : ℂ) = (((k : ℝ) * theta : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re ((k : ℝ) * theta)
  rw [← hmode, slZeroStep_def]
  simp only [constAdvectionFlux_apply, Complex.sub_re, Complex.div_ofNat_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]; ring

/-- Action of `slZeroStep (constAdvectionFlux a) dt dx` (`dx ≠ 0`) on the discrete sine mode
`j ↦ Real.sin (j * theta)`. -/
theorem slZeroStep_sin_eq_im (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (theta : ℝ) (j : ℤ) :
    slZeroStep (constAdvectionFlux a) dt dx (fun k ↦ Real.sin ((k : ℝ) * theta)) j =
      (slZeroAmplification (courantNumber a dt dx) theta *
        Complex.exp (Complex.I * (j : ℂ) * (theta : ℂ))).im := by
  have hmode := congrArg Complex.im (slZero_fourierMode_action a dt hdx theta j)
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num] at hmode
  have him : ∀ k : ℤ, (Complex.exp (Complex.I * (k : ℂ) * (theta : ℂ))).im =
      Real.sin ((k : ℝ) * theta) := fun k ↦ by
    rw [show Complex.I * (k : ℂ) * (theta : ℂ) = (((k : ℝ) * theta : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I_im ((k : ℝ) * theta)
  rw [← hmode, slZeroStep_def]
  simp only [constAdvectionFlux_apply, Complex.sub_im, Complex.div_ofNat_im, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]; ring

/-- Exact squared modulus
$|G(\mathrm{cfl}, \theta)|^2 = \bigl(\frac{2 + \cos\theta}{3}\bigr)^2 +
\mathrm{cfl}^2\,\sin^2\theta$ of `slZeroAmplification`. -/
theorem norm_sq_slZeroAmplification (cfl theta : ℝ) :
    ‖slZeroAmplification cfl theta‖ ^ 2 =
      ((2 + Real.cos theta) / 3) ^ 2 + cfl ^ 2 * Real.sin theta ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, slZeroAmplification_re, slZeroAmplification_im]; ring

/-- Factored Von Neumann dissipation identity:
$1 - |G(\mathrm{cfl}, \theta)|^2 =
(1 - \cos\theta)\,\bigl(\frac{\cos\theta + 5}{9} - \mathrm{cfl}^2\,(1 + \cos\theta)\bigr)$. -/
theorem one_sub_norm_sq_slZeroAmplification (cfl theta : ℝ) :
    1 - ‖slZeroAmplification cfl theta‖ ^ 2 =
      (1 - Real.cos theta) * ((Real.cos theta + 5) / 9 - cfl ^ 2 * (1 + Real.cos theta)) := by
  rw [norm_sq_slZeroAmplification, Real.sin_sq]; ring

/-- **Sharp Von Neumann Stability Theorem** for the $P = 0$ semi-Lagrangian method:
`‖slZeroAmplification cfl theta‖ ≤ 1` holds for all phase angles `theta : ℝ` if and only if
`|cfl| ≤ 1 / Real.sqrt 3`. -/
theorem slZero_vonNeumann_stable_iff (cfl : ℝ) :
    (∀ theta : ℝ, ‖slZeroAmplification cfl theta‖ ≤ 1) ↔ |cfl| ≤ 1 / Real.sqrt 3 := by
  rw [abs_le_one_div_sqrt_three_iff]
  constructor
  · intro h
    let θSeq : ℕ → ℝ := fun n ↦ (Real.pi / 2) * (1 / ((n : ℝ) + 1))
    have hbound : ∀ n : ℕ, cfl ^ 2 * (1 + Real.cos (θSeq n)) ≤
        (Real.cos (θSeq n) + 5) / 9 := fun n ↦ by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hθ_pos : 0 < θSeq n := by dsimp [θSeq]; positivity
      have hfrac_le1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hθ_lt_pi : θSeq n < Real.pi := by
        have hle : θSeq n ≤ Real.pi / 2 := by
          simpa only [θSeq, mul_one] using mul_le_mul_of_nonneg_left hfrac_le1 (by positivity)
        linarith
      have hcos_lt : Real.cos (θSeq n) < 1 := by
        simpa only [Real.cos_zero] using Real.strictAntiOn_cos
          (Set.left_mem_Icc.mpr hpi.le) ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
      have hnorm_sq : ‖slZeroAmplification cfl (θSeq n)‖ ^ 2 ≤ 1 := by
        nlinarith [h (θSeq n), norm_nonneg (slZeroAmplification cfl (θSeq n))]
      have hprod : 0 ≤ (1 - Real.cos (θSeq n)) *
          ((Real.cos (θSeq n) + 5) / 9 - cfl ^ 2 * (1 + Real.cos (θSeq n))) := by
        rw [← one_sub_norm_sq_slZeroAmplification]; linarith
      linarith [nonneg_of_mul_nonneg_right hprod (by linarith)]
    have hθ_lim : Filter.Tendsto θSeq Filter.atTop (nhds 0) := by
      simpa only [θSeq, mul_zero] using
        (tendsto_const_nhds (x := Real.pi / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hcos_lim : Filter.Tendsto (fun n : ℕ ↦ Real.cos (θSeq n)) Filter.atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.cos_zero] using
        (Real.continuous_cos.tendsto 0).comp hθ_lim
    have hlhs : Filter.Tendsto (fun n : ℕ ↦ cfl ^ 2 * (1 + Real.cos (θSeq n)))
        Filter.atTop (nhds (cfl ^ 2 * (1 + 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hcos_lim)
    have hrhs : Filter.Tendsto (fun n : ℕ ↦ (Real.cos (θSeq n) + 5) / 9)
        Filter.atTop (nhds ((1 + 5 : ℝ) / 9)) := (hcos_lim.add tendsto_const_nhds).div_const 9
    linarith [le_of_tendsto_of_tendsto' hlhs hrhs hbound]
  · intro hsq_le theta
    have hcos_le : Real.cos theta ≤ 1 := Real.cos_le_one theta
    have hcos_ge : -1 ≤ Real.cos theta := Real.neg_one_le_cos theta
    have hdiss : 0 ≤ 1 - ‖slZeroAmplification cfl theta‖ ^ 2 := by
      rw [one_sub_norm_sq_slZeroAmplification]
      refine mul_nonneg (by linarith) ?_
      linarith [mul_le_mul_of_nonneg_right hsq_le (by linarith : 0 ≤ 1 + Real.cos theta)]
    exact (abs_le_of_sq_le_sq' (by linarith : ‖slZeroAmplification cfl theta‖ ^ 2 ≤ 1 ^ 2)
      zero_le_one).2

/-- Explicit mode amplification above `1` at wavenumber $\theta = \pi / 6$ whenever
`3 / 5 ≤ |cfl|` (`0.6 ≤ |cfl|`). -/
theorem one_lt_norm_slZeroAmplification_pi_div_six_of_le {cfl : ℝ} (hcfl : 3 / 5 ≤ |cfl|) :
    1 < ‖slZeroAmplification cfl (Real.pi / 6)‖ := by
  have hcfl_sq : (9 / 25 : ℝ) ≤ cfl ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 5) hcfl 2
    rw [sq_abs] at h; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (88 : ℝ) < 56 * Real.sqrt 3 := by
    by_contra hle; push Not at hle
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, hsq3] at hsq; norm_num at hsq
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    by_contra hle; push Not at hle
    have hsq := pow_le_pow_left₀ (by norm_num) hle 2
    rw [hsq3] at hsq; norm_num at hsq
  have hneg : 1 - ‖slZeroAmplification cfl (Real.pi / 6)‖ ^ 2 < 0 := by
    rw [one_sub_norm_sq_slZeroAmplification, Real.cos_pi_div_six]
    refine mul_neg_of_pos_of_neg (by linarith) ?_
    linarith [mul_le_mul_of_nonneg_right hcfl_sq (by positivity : 0 ≤ 1 + Real.sqrt 3 / 2)]
  by_contra hle; push Not at hle
  nlinarith [norm_nonneg (slZeroAmplification cfl (Real.pi / 6))]

/-- Von Neumann instability witness at `cfl = 3 / 5` (`0.6`). -/
theorem exists_one_lt_norm_slZeroAmplification_three_fifths :
    ∃ theta : ℝ, 1 < ‖slZeroAmplification (3 / 5) theta‖ :=
  ⟨Real.pi / 6, one_lt_norm_slZeroAmplification_pi_div_six_of_le (by norm_num)⟩

/-- Von Neumann instability witness above `0.6` (`cfl = 61 / 100 > 0.6`). -/
theorem exists_one_lt_norm_slZeroAmplification_sixtyOne_div_hundred :
    ∃ theta : ℝ, 1 < ‖slZeroAmplification (61 / 100) theta‖ :=
  ⟨Real.pi / 6, one_lt_norm_slZeroAmplification_pi_div_six_of_le (by norm_num)⟩

/-- **Exact Discrete Periodic Energy-Dissipation Identity** for `slZeroPeriodicStep` on `Fin N`:
for any `dx ≠ 0` and Courant number $\lambda = a\,\Delta t / \Delta x$,
$\sum_i Q_i^2 - \sum_i (Q_i^{n+1})^2 =
\frac{1/3 - \lambda^2}{4}\sum_i (Q_{i+1} - Q_{i-1})^2 +
\frac{1}{18}\sum_i (Q_{i-1} - 2 Q_i + Q_{i+1})^2$. -/
theorem slZeroPeriodicStep_sum_sq_sub {N : ℕ} (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (Q : Fin N → ℝ) :
    (∑ i : Fin N, (Q i) ^ 2) -
        (∑ i : Fin N, (slZeroPeriodicStep (constAdvectionFlux a) dt dx Q i) ^ 2) =
      ((1 / 3 - courantNumber a dt dx ^ 2) / 4) *
        (∑ i : Fin N, (Q (slZeroShiftPerm N i) - Q ((slZeroShiftPerm N).symm i)) ^ 2) +
      (1 / 18) *
        (∑ i : Fin N,
          (Q ((slZeroShiftPerm N).symm i) - 2 * Q i + Q (slZeroShiftPerm N i)) ^ 2) := by
  let σ := slZeroShiftPerm N
  let lam := courantNumber a dt dx
  have hstep : ∀ i : Fin N, slZeroPeriodicStep (constAdvectionFlux a) dt dx Q i =
      (Q (σ.symm i) + 4 * Q i + Q (σ i)) / 6 - (lam / 2) * (Q (σ i) - Q (σ.symm i)) := fun i ↦ by
    rw [slZeroPeriodicStep_def]
    simp only [constAdvectionFlux_apply, σ, lam, courantNumber_apply]; field_simp [hdx]
  let G : Fin N → ℝ := fun j ↦
    (1 / 6 + lam / 6) * (Q j) ^ 2 - (1 / 6 - lam / 6) * (Q (σ j)) ^ 2 +
      (2 * lam / 3) * (Q j * Q (σ j))
  have hpt : ∀ i : Fin N,
      (Q i) ^ 2 - (slZeroPeriodicStep (constAdvectionFlux a) dt dx Q i) ^ 2 =
        ((1 / 3 - lam ^ 2) / 4) * (Q (σ i) - Q (σ.symm i)) ^ 2 +
          (1 / 18) * (Q (σ.symm i) - 2 * Q i + Q (σ i)) ^ 2 -
          (G (σ.symm i) - G i) := fun i ↦ by
    rw [hstep i]; dsimp [G]; rw [Equiv.apply_symm_apply]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_periodicFluxDiff_eq_zero σ.symm G, sub_zero]

/-- **Unconditional Periodic $\ell^2_{\Delta x}$ Non-Expansiveness under the Sharp $1 / \sqrt{3}$
CFL Bound**: for every grid size `N : ℕ`, `0 < dx`, and `|courantNumber a dt dx| ≤ 1 / Real.sqrt 3`,
`slZeroPeriodicStep (constAdvectionFlux a) dt dx` is non-expansive in `periodicGridL2Norm dx`. -/
theorem isPeriodicL2NonExpansive_slZeroPeriodicStep {dx : ℝ} (hdx : 0 < dx) {a dt : ℝ}
    (hcfl : |courantNumber a dt dx| ≤ 1 / Real.sqrt 3) (N : ℕ) :
    IsPeriodicL2NonExpansive dx (slZeroPeriodicStep (constAdvectionFlux a) dt dx (N := N)) := by
  intro Q
  have hsq_le : courantNumber a dt dx ^ 2 ≤ 1 / 3 := (abs_le_one_div_sqrt_three_iff _).mp hcfl
  have hsum_nonneg : 0 ≤ (∑ i : Fin N, (Q i) ^ 2) -
      (∑ i : Fin N, (slZeroPeriodicStep (constAdvectionFlux a) dt dx Q i) ^ 2) := by
    rw [slZeroPeriodicStep_sum_sq_sub a dt hdx.ne' Q]
    exact add_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [periodicGridL2Norm_apply, periodicGridL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  rw [periodicGridL2NormSq_apply, periodicGridL2NormSq_apply]
  exact mul_le_mul_of_nonneg_left (by linarith) hdx.le

/-- Multi-step discrete $\ell^2_{\Delta x}$ stability of `slZeroPeriodicStep` across `n : ℕ`
time steps whenever `0 < dx` and `|courantNumber a dt dx| ≤ 1 / Real.sqrt 3`. -/
theorem periodicGridL2Norm_iterate_slZeroPeriodicStep_le {dx : ℝ} (hdx : 0 < dx) {a dt : ℝ}
    (hcfl : |courantNumber a dt dx| ≤ 1 / Real.sqrt 3) {N : ℕ} (n : ℕ) (Q : Fin N → ℝ) :
    periodicGridL2Norm dx ((slZeroPeriodicStep (constAdvectionFlux a) dt dx)^[n] Q) ≤
      periodicGridL2Norm dx Q :=
  isPeriodicL2NonExpansive_iterate (isPeriodicL2NonExpansive_slZeroPeriodicStep hdx hcfl N) n Q

/-- Finite-grid periodic $\ell^2_{\Delta x}$ instability witness at `cfl = 3 / 5 = 0.6`: for any
`0 < dx`, `slZeroPeriodicStep (constAdvectionFlux 1) ((3 / 5) * dx) dx` on `Fin 10` is not
`IsPeriodicL2NonExpansive dx`. -/
theorem not_isPeriodicL2NonExpansive_slZeroPeriodicStep_three_fifths {dx : ℝ} (hdx : 0 < dx) :
    ¬ IsPeriodicL2NonExpansive dx
      (slZeroPeriodicStep (constAdvectionFlux 1) ((3 / 5) * dx) dx (N := 10)) := by
  intro hstable
  let Q : Fin 10 → ℝ := ![10, 8, 3, -3, -8, -10, -8, -3, 3, 8]
  have hsq_le := pow_le_pow_left₀ (periodicGridL2Norm_nonneg dx _) (hstable Q) 2
  rw [sq_periodicGridL2Norm hdx.le, sq_periodicGridL2Norm hdx.le, periodicGridL2NormSq_apply,
    periodicGridL2NormSq_apply] at hsq_le
  have hsum_le := le_of_mul_le_mul_left hsq_le hdx
  have hident := slZeroPeriodicStep_sum_sq_sub 1 ((3 / 5) * dx) hdx.ne' Q
  have hcfl : courantNumber 1 ((3 / 5) * dx) dx = 3 / 5 := by
    rw [courantNumber_apply]; field_simp [hdx.ne']
  have hd1 : ∑ i : Fin 10, (Q (slZeroShiftPerm 10 i) - Q ((slZeroShiftPerm 10).symm i)) ^ 2 =
      680 := by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num [Q, slZeroShiftPerm]
  have hd2 : ∑ i : Fin 10,
      (Q ((slZeroShiftPerm 10).symm i) - 2 * Q i + Q (slZeroShiftPerm 10 i)) ^ 2 = 72 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num [Q, slZeroShiftPerm]
  rw [hcfl, hd1, hd2] at hident; linarith

end ZerothOrderVonNeumannAndL2Stability

end Papers.arxiv_2212_11407

end
