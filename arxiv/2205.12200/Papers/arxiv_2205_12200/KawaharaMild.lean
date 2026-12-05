module

public import Papers.arxiv_2205_12200.BoundaryLift
public import Papers.arxiv_2205_12200.ObservabilityDecay

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Lifted Nonlinear RHS, Mild Kawahara Solutions, and Improper Duhamel Kernel Estimates

Homogenized and boundary-forced mild-solution formulations together with improper Duhamel
smoothing-kernel integrability and bounds for the boundary-forced Kawahara equation on
`I = (0, 1)` (`|α| < 1`), following Roberto de A. Capistrano-Filho and Isadora Maria de Jesus,
*Massera's theorems for a higher order dispersive system* (`arXiv:2205.12200v1`, *Acta Applicandae
Mathematicae* 185, 5 (2023)), proved under standard Lean axioms.

## Main declarations

* `liftedRhs`, `continuous_liftedRhs`, `norm_liftedRhs_le`, `liftedRhs_shift`: total lifted
  `L²(I)` nonlinearity `(-y y_x - a y_x - b y + f)(s)`, its continuity, Agmon-Sobolev norm
  estimate, and time-shift covariance.
* `liftToHomogeneous`, `lowerFromHomogeneous`, `IsLiftedMildSolution`, `IsKawaharaMildSolution`:
  boundary homogenization `y(t) = u(t) - a(t) = u(t) + φ(t) A_α`, mild-solution predicates,
  `intervalIntegral` equivalence, exact boundary trace preservation
  (`u(0, t) = φ(t)`, `u(1, t) = u_x(0, t) = u_x(1, t) = 0`), and time-shift covariance.
* `exp_neg_quarter_mul_sqrt_le`, `integrableOn_exp_neg_half_mul_Ioi`,
  `integral_exp_neg_half_mul_Ioi`, `integrableOn_exp_neg_half_mul_rpow_neg_half_Ioi`,
  `integrableOn_exp_neg_half_mul_sqrt_inv_Ioi`, `integral_exp_neg_half_mul_sqrt_inv_Ioi_le`,
  `integrableOn_duhamelKernel_Ioi`, `integral_duhamelKernel_Ioi_le`: improper Duhamel smoothing
  kernel integrability and exact exponential-integral bounds on `(0, ∞)`.

## Source correspondence

* Section 2.3 (`main.tex` L380–409, `\eqref{eq8}`):
  `liftedRhs`, `liftToHomogeneous`, `lowerFromHomogeneous`, `IsLiftedMildSolution`,
  `IsKawaharaMildSolution`, and boundary-trace preservation.
* Section 2.3 (`main.tex` L413–435, `\eqref{eq9}`–`\eqref{eq11}`):
  `exp_neg_quarter_mul_sqrt_le`, `integral_exp_neg_half_mul_Ioi`,
  `integral_exp_neg_half_mul_sqrt_inv_Ioi_le`, `integrableOn_duhamelKernel_Ioi`,
  `integral_duhamelKernel_Ioi_le`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Topology Interval

namespace Papers.arxiv_2205_12200

/-! ### 1. Lifted nonlinear RHS `(-y y_x - a y_x - b y + f)(s)` -/

/-- Total lifted `L²(I)` right-hand side `(-y y_x - a y_x - b y + f)(s)` for a trajectory
`y : SolutionSpace` and boundary forcing `φ : ContDiffBoundedOne`. -/
def liftedRhs (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) (s : ℝ) : L2Space :=
  -burgerNonlin (y s) - advectTerm (liftedCoeffA α φ s) (y s) -
    reactTerm (liftedCoeffB α φ s) (y s) + valueHkL 2 (liftedForcingF α φ s)

/-- Definitional expansion of `liftedRhs`. -/
theorem liftedRhs_def (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) (s : ℝ) :
    liftedRhs α φ y s =
      -burgerNonlin (y s) - advectTerm (liftedCoeffA α φ s) (y s) -
        reactTerm (liftedCoeffB α φ s) (y s) + valueHkL 2 (liftedForcingF α φ s) := by rfl

/-- Pointwise evaluation of `liftedRhs`. -/
@[simp]
theorem liftedRhs_apply (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) (s : ℝ) :
    liftedRhs α φ y s =
      -burgerNonlin (y s) - advectTerm (liftedCoeffA α φ s) (y s) -
        reactTerm (liftedCoeffB α φ s) (y s) + valueHkL 2 (liftedForcingF α φ s) := by rfl

/-- Continuity in time `s ↦ liftedRhs α φ y s` from `ℝ` to `L²(I)`. -/
theorem continuous_liftedRhs (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) :
    Continuous (liftedRhs α φ y) := by
  have h1 : Continuous fun s : ℝ ↦ -burgerNonlin (y s) :=
    (continuous_burgerNonlin_comp y).neg
  have h2 : Continuous fun s : ℝ ↦ advectTerm (liftedCoeffA α φ s) (y s) :=
    continuous_advectTerm_comp (liftedCoeffA α φ) y
  have h3 : Continuous fun s : ℝ ↦ reactTerm (liftedCoeffB α φ s) (y s) :=
    continuous_reactTerm_comp (liftedCoeffB α φ) y
  have h4 : Continuous fun s : ℝ ↦ valueHkL 2 (liftedForcingF α φ s) :=
    (valueHkL 2).continuous.comp (liftedForcingF α φ).continuous
  exact ((h1.sub h2).sub h3).add h4

/-- Agmon-Sobolev `L²(I)` bound on `liftedRhs α φ y s`. -/
theorem norm_liftedRhs_le (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) (s : ℝ) :
    ‖liftedRhs α φ y s‖ ≤
      Real.sqrt 2 * ‖y s‖ ^ 2 + Real.sqrt 2 * ‖liftedCoeffA α φ s‖ * ‖y s‖ +
        Real.sqrt 2 * ‖liftedCoeffB α φ s‖ * ‖y s‖ + ‖liftedForcingF α φ s‖ := by
  rw [liftedRhs_apply]
  have h1 : ‖-burgerNonlin (y s)‖ ≤ Real.sqrt 2 * ‖y s‖ ^ 2 := by
    rw [norm_neg]; exact norm_burgerNonlin_le (y s)
  have h2 : ‖advectTerm (liftedCoeffA α φ s) (y s)‖ ≤
      Real.sqrt 2 * ‖liftedCoeffA α φ s‖ * ‖y s‖ :=
    norm_advectTerm_le (liftedCoeffA α φ s) (y s)
  have h3 : ‖reactTerm (liftedCoeffB α φ s) (y s)‖ ≤
      Real.sqrt 2 * ‖liftedCoeffB α φ s‖ * ‖y s‖ :=
    norm_reactTerm_le (liftedCoeffB α φ s) (y s)
  have h4 : ‖valueHkL 2 (liftedForcingF α φ s)‖ ≤ ‖liftedForcingF α φ s‖ :=
    norm_valueHkL_apply_le 2 (liftedForcingF α φ s)
  have htri : ‖-burgerNonlin (y s) - advectTerm (liftedCoeffA α φ s) (y s) -
      reactTerm (liftedCoeffB α φ s) (y s) + valueHkL 2 (liftedForcingF α φ s)‖ ≤
      ‖-burgerNonlin (y s)‖ + ‖advectTerm (liftedCoeffA α φ s) (y s)‖ +
        ‖reactTerm (liftedCoeffB α φ s) (y s)‖ + ‖valueHkL 2 (liftedForcingF α φ s)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_sub_le _ _
  linarith

/-- Time-translation covariance of `liftedRhs`. -/
theorem liftedRhs_shift (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) (h s : ℝ) :
    liftedRhs α (φ.shift h) (solutionShift h y) s = liftedRhs α φ y (s + h) := by
  rw [liftedRhs_apply, liftedRhs_apply, ← solutionShift_liftedCoeffA α φ h,
    ← solutionShift_liftedCoeffB α φ h, ← solutionShift_liftedForcingF α φ h,
    solutionShift_apply, solutionShift_apply, solutionShift_apply, solutionShift_apply]

/-! ### 2. Homogenization and mild solutions -/

/-- Boundary-homogenization transform sending a boundary-forced trajectory `u` to
`y(t) = u(t) + φ(t) A_α = u(t) - a(t)`. -/
def liftToHomogeneous (α : ℝ) (φ : ContDiffBoundedOne) (u : SolutionSpace) : SolutionSpace :=
  u - liftedCoeffA α φ

/-- Inverse boundary-lowering transform sending a homogenized trajectory `y` to
`u(t) = y(t) - φ(t) A_α = y(t) + a(t)`. -/
def lowerFromHomogeneous (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) : SolutionSpace :=
  y + liftedCoeffA α φ

/-- Definitional expansion of `liftToHomogeneous`. -/
theorem liftToHomogeneous_def (α : ℝ) (φ : ContDiffBoundedOne) (u : SolutionSpace) :
    liftToHomogeneous α φ u = u - liftedCoeffA α φ := by rfl

/-- Definitional expansion of `lowerFromHomogeneous`. -/
theorem lowerFromHomogeneous_def (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) :
    lowerFromHomogeneous α φ y = y + liftedCoeffA α φ := by rfl

/-- Pointwise evaluation `liftToHomogeneous α φ u t = u t + φ(t) A_α`. -/
theorem liftToHomogeneous_apply (α : ℝ) (φ : ContDiffBoundedOne) (u : SolutionSpace) (t : ℝ) :
    liftToHomogeneous α φ u t = u t + (φ t) • kawaharaLiftHk α 2 := by
  change (u - liftedCoeffA α φ) t = _
  rw [sub_apply, liftedCoeffA_apply, neg_smul, sub_neg_eq_add]

/-- Pointwise evaluation `lowerFromHomogeneous α φ y t = y t - φ(t) A_α`. -/
theorem lowerFromHomogeneous_apply (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) (t : ℝ) :
    lowerFromHomogeneous α φ y t = y t - (φ t) • kawaharaLiftHk α 2 := by
  change (y + liftedCoeffA α φ) t = _
  rw [add_apply, liftedCoeffA_apply, neg_smul, ← sub_eq_add_neg]

/-- `lowerFromHomogeneous α φ` is a left inverse to `liftToHomogeneous α φ`. -/
@[simp]
theorem lowerFromHomogeneous_liftToHomogeneous (α : ℝ) (φ : ContDiffBoundedOne)
    (u : SolutionSpace) :
    lowerFromHomogeneous α φ (liftToHomogeneous α φ u) = u := by
  rw [lowerFromHomogeneous_def, liftToHomogeneous_def, sub_add_cancel]

/-- `lowerFromHomogeneous α φ` is a right inverse to `liftToHomogeneous α φ`. -/
@[simp]
theorem liftToHomogeneous_lowerFromHomogeneous (α : ℝ) (φ : ContDiffBoundedOne)
    (y : SolutionSpace) :
    liftToHomogeneous α φ (lowerFromHomogeneous α φ y) = y := by
  rw [liftToHomogeneous_def, lowerFromHomogeneous_def, add_sub_cancel_right]

/-- Time-translation covariance of `liftToHomogeneous`. -/
@[simp]
theorem solutionShift_liftToHomogeneous (α : ℝ) (φ : ContDiffBoundedOne)
    (u : SolutionSpace) (h : ℝ) :
    solutionShift h (liftToHomogeneous α φ u) =
      liftToHomogeneous α (φ.shift h) (solutionShift h u) := by
  rw [liftToHomogeneous_def, liftToHomogeneous_def, solutionShift_map_sub,
    solutionShift_liftedCoeffA]

/-- Time-translation covariance of `lowerFromHomogeneous`. -/
@[simp]
theorem solutionShift_lowerFromHomogeneous (α : ℝ) (φ : ContDiffBoundedOne)
    (y : SolutionSpace) (h : ℝ) :
    solutionShift h (lowerFromHomogeneous α φ y) =
      lowerFromHomogeneous α (φ.shift h) (solutionShift h y) := by
  rw [lowerFromHomogeneous_def, lowerFromHomogeneous_def, solutionShift_map_add,
    solutionShift_liftedCoeffA]

/-- A bounded continuous trajectory `y : SolutionSpace` is a mild solution of the homogenized
Kawahara system with forcing `φ` if `y(t) ∈ H²_α(I)` for all `t ∈ ℝ` and for all `r ≤ t`,
`y(t) = S(t - r) y(r) + ∫_r^t S(t - s) (-y y_x - a y_x - b y + f)(s) ds` in `L²(I)`. -/
def IsLiftedMildSolution (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (y : SolutionSpace) : Prop :=
  (∀ t : ℝ, y t ∈ hkAlphaSubmodule α 2) ∧
    ∀ (r t : ℝ), r ≤ t →
      valueHkL 2 (y t) =
        (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - r)
            (valueHkL 2 (y r)) +
          ∫ s in Set.Ioc r t,
            (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - s)
              (liftedRhs α φ y s)

/-- Definitional expansion of `IsLiftedMildSolution`. -/
theorem isLiftedMildSolution_def (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (y : SolutionSpace) :
    IsLiftedMildSolution α hα φ y =
      ((∀ t : ℝ, y t ∈ hkAlphaSubmodule α 2) ∧
        ∀ (r t : ℝ), r ≤ t →
          valueHkL 2 (y t) =
            (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - r)
                (valueHkL 2 (y r)) +
              ∫ s in Set.Ioc r t,
                (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - s)
                  (liftedRhs α φ y s)) := by rfl

/-- Characterization of `IsLiftedMildSolution`. -/
@[simp]
theorem isLiftedMildSolution_iff {α : ℝ} {hα : |α| < 1} {φ : ContDiffBoundedOne}
    {y : SolutionSpace} :
    IsLiftedMildSolution α hα φ y ↔
      (∀ t : ℝ, y t ∈ hkAlphaSubmodule α 2) ∧
        ∀ (r t : ℝ), r ≤ t →
          valueHkL 2 (y t) =
            (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - r)
                (valueHkL 2 (y r)) +
              ∫ s in Set.Ioc r t,
                (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - s)
                  (liftedRhs α φ y s) := by rfl

/-- Interval-integral formulation of `IsLiftedMildSolution`. -/
theorem isLiftedMildSolution_iff_intervalIntegral {α : ℝ} {hα : |α| < 1}
    {φ : ContDiffBoundedOne} {y : SolutionSpace} :
    IsLiftedMildSolution α hα φ y ↔
      (∀ t : ℝ, y t ∈ hkAlphaSubmodule α 2) ∧
        ∀ (r t : ℝ), r ≤ t →
          valueHkL 2 (y t) =
            (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - r)
                (valueHkL 2 (y r)) +
              ∫ s in r..t,
                (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator (t - s)
                  (liftedRhs α φ y s) := by
  rw [isLiftedMildSolution_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun r t ↦ imp_congr_right fun hrt ↦ ?_
  rw [intervalIntegral.integral_of_le hrt]

/-- A bounded continuous trajectory `u : SolutionSpace` is a mild solution of the boundary-forced
Kawahara equation with Dirichlet input `u(0, t) = φ(t)` if its homogenized lift
`y = liftToHomogeneous α φ u` satisfies `IsLiftedMildSolution α hα φ y`. -/
def IsKawaharaMildSolution (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (u : SolutionSpace) : Prop :=
  IsLiftedMildSolution α hα φ (liftToHomogeneous α φ u)

/-- Definitional expansion of `IsKawaharaMildSolution`. -/
theorem isKawaharaMildSolution_def (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (u : SolutionSpace) :
    IsKawaharaMildSolution α hα φ u =
      IsLiftedMildSolution α hα φ (liftToHomogeneous α φ u) := by rfl

/-- Characterization of `IsKawaharaMildSolution`. -/
@[simp]
theorem isKawaharaMildSolution_iff {α : ℝ} {hα : |α| < 1} {φ : ContDiffBoundedOne}
    {u : SolutionSpace} :
    IsKawaharaMildSolution α hα φ u ↔
      IsLiftedMildSolution α hα φ (liftToHomogeneous α φ u) := by rfl

private lemma eq_sub_lift_of_isKawaharaMildSolution {α : ℝ} {φ : ContDiffBoundedOne}
    (u : SolutionSpace) (t : ℝ) :
    u t = liftToHomogeneous α φ u t - (φ t) • kawaharaLiftHk α 2 := by
  have hu_eq : u = lowerFromHomogeneous α φ (liftToHomogeneous α φ u) :=
    (lowerFromHomogeneous_liftToHomogeneous α φ u).symm
  conv_lhs => rw [hu_eq, lowerFromHomogeneous_apply]

/-- Left Dirichlet boundary trace `u(0, t) = φ(t)` for any mild Kawahara solution. -/
theorem traceZeroL_zero_of_isKawaharaMildSolution {α : ℝ} {hα : |α| < 1}
    {φ : ContDiffBoundedOne} {u : SolutionSpace} (hu : IsKawaharaMildSolution α hα φ u)
    (t : ℝ) :
    traceZeroL 0 2 (by decide) (u t) = φ t := by
  have hy := (mem_hkAlphaSubmodule_two_iff.mp (hu.1 t)).1
  rw [eq_sub_lift_of_isKawaharaMildSolution u t, map_sub, map_smul, hy,
    traceZeroL_zero_kawaharaLiftHk α (by decide), smul_eq_mul]
  ring

/-- Right Dirichlet boundary trace `u(1, t) = 0` for any mild Kawahara solution. -/
theorem traceOneL_zero_of_isKawaharaMildSolution {α : ℝ} {hα : |α| < 1}
    {φ : ContDiffBoundedOne} {u : SolutionSpace} (hu : IsKawaharaMildSolution α hα φ u)
    (t : ℝ) :
    traceOneL 0 2 (by decide) (u t) = 0 := by
  have hy := (mem_hkAlphaSubmodule_two_iff.mp (hu.1 t)).2.1
  rw [eq_sub_lift_of_isKawaharaMildSolution u t, map_sub, map_smul, hy,
    traceOneL_zero_kawaharaLiftHk hα (by decide), smul_eq_mul]
  ring

/-- Left Neumann boundary trace `u_x(0, t) = 0` for any mild Kawahara solution. -/
theorem traceZeroL_one_of_isKawaharaMildSolution {α : ℝ} {hα : |α| < 1}
    {φ : ContDiffBoundedOne} {u : SolutionSpace} (hu : IsKawaharaMildSolution α hα φ u)
    (t : ℝ) :
    traceZeroL 1 2 (by decide) (u t) = 0 := by
  have hy := (mem_hkAlphaSubmodule_two_iff.mp (hu.1 t)).2.2.1
  rw [eq_sub_lift_of_isKawaharaMildSolution u t, map_sub, map_smul, hy,
    traceZeroL_one_kawaharaLiftHk α (by decide), smul_eq_mul]
  ring

/-- Right Neumann boundary trace `u_x(1, t) = 0` for any mild Kawahara solution. -/
theorem traceOneL_one_of_isKawaharaMildSolution {α : ℝ} {hα : |α| < 1}
    {φ : ContDiffBoundedOne} {u : SolutionSpace} (hu : IsKawaharaMildSolution α hα φ u)
    (t : ℝ) :
    traceOneL 1 2 (by decide) (u t) = 0 := by
  have hy := (mem_hkAlphaSubmodule_two_iff.mp (hu.1 t)).2.2.2
  rw [eq_sub_lift_of_isKawaharaMildSolution u t, map_sub, map_smul, hy,
    traceOneL_one_kawaharaLiftHk hα (by decide), smul_eq_mul]
  ring

/-- Time-translation invariance of `IsLiftedMildSolution`: if `y` is a mild solution for forcing
`φ`, then `solutionShift h y` is a mild solution for `φ.shift h`. -/
theorem IsLiftedMildSolution.shift {α : ℝ} {hα : |α| < 1} {φ : ContDiffBoundedOne}
    {y : SolutionSpace} (hy : IsLiftedMildSolution α hα φ y) (h : ℝ) :
    IsLiftedMildSolution α hα (φ.shift h) (solutionShift h y) := by
  rw [isLiftedMildSolution_iff_intervalIntegral]
  refine ⟨fun t ↦ ?_, fun r t hrt ↦ ?_⟩
  · rw [solutionShift_apply]
    exact hy.1 (t + h)
  · let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
    have h1 : valueHkL 2 (solutionShift h y t) =
        S.realOperator ((t + h) - (r + h)) (valueHkL 2 (y (r + h))) +
          ∫ s in (r + h)..(t + h), S.realOperator ((t + h) - s) (liftedRhs α φ y s) := by
      rw [solutionShift_apply]
      exact (isLiftedMildSolution_iff_intervalIntegral.mp hy).2 (r + h) (t + h)
        (by linarith)
    have htr : (t + h) - (r + h) = t - r := by ring
    have hint :
        (∫ s in r..t, S.realOperator (t - s) (liftedRhs α (φ.shift h) (solutionShift h y) s)) =
          ∫ s in (r + h)..(t + h), S.realOperator ((t + h) - s) (liftedRhs α φ y s) := by
      have hfun :
          (fun s : ℝ ↦ S.realOperator (t - s) (liftedRhs α (φ.shift h) (solutionShift h y) s)) =
            fun s : ℝ ↦ S.realOperator ((t + h) - (s + h)) (liftedRhs α φ y (s + h)) := by
        ext s
        rw [liftedRhs_shift, show (t + h) - (s + h) = t - s by ring]
      rw [hfun]
      exact intervalIntegral.integral_comp_add_right
        (fun u ↦ S.realOperator ((t + h) - u) (liftedRhs α φ y u)) h
    rw [h1, htr, solutionShift_apply, hint]

/-- Time-translation invariance of `IsKawaharaMildSolution`. -/
theorem IsKawaharaMildSolution.shift {α : ℝ} {hα : |α| < 1} {φ : ContDiffBoundedOne}
    {u : SolutionSpace} (hu : IsKawaharaMildSolution α hα φ u) (h : ℝ) :
    IsKawaharaMildSolution α hα (φ.shift h) (solutionShift h u) := by
  rw [isKawaharaMildSolution_iff, ← solutionShift_liftToHomogeneous]
  exact (isKawaharaMildSolution_iff.mp hu).shift h

/-! ### 3. Improper Duhamel kernel integrability and exact bounds -/

/-- Pointwise bound `e^{-(ω/4) τ} √τ ≤ √(2 e⁻¹ / ω)` for `ω > 0` and `τ ≥ 0`. -/
theorem exp_neg_quarter_mul_sqrt_le {ω : ℝ} (hω : 0 < ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-(ω / 4) * τ) * Real.sqrt τ ≤ Real.sqrt (2 * Real.exp (-1) / ω) := by
  have hexp_le : (ω / 2) * τ ≤ Real.exp (-1) * Real.exp ((ω / 2) * τ) := by
    have h := Real.add_one_le_exp ((ω / 2) * τ - 1)
    have hadd : Real.exp ((ω / 2) * τ - 1) = Real.exp (-1) * Real.exp ((ω / 2) * τ) := by
      rw [sub_eq_add_neg, add_comm, Real.exp_add]
    linarith
  have hmul : Real.exp (-(ω / 2) * τ) * τ ≤ 2 * Real.exp (-1) / ω := by
    have hpos : 0 < Real.exp ((ω / 2) * τ) := Real.exp_pos _
    have hinv : Real.exp (-(ω / 2) * τ) = (Real.exp ((ω / 2) * τ))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    rw [hinv, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hpos]
    calc τ ≤ (2 / ω) * ((ω / 2) * τ) := by field_simp [hω.ne']; rfl
      _ ≤ (2 / ω) * (Real.exp (-1) * Real.exp ((ω / 2) * τ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 * Real.exp (-1) / ω) * Real.exp ((ω / 2) * τ) := by ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_
  rw [mul_pow, Real.sq_sqrt hτ, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have harg : ((2 : ℕ) : ℝ) * (-(ω / 4) * τ) = -(ω / 2) * τ := by push_cast; ring
  rwa [harg]

/-- Integrability of `τ ↦ e^{-(ω/2) τ}` on `(0, ∞)` for `ω > 0`. -/
theorem integrableOn_exp_neg_half_mul_Ioi {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-(ω / 2) * τ)) (Set.Ioi 0) volume :=
  integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (half_pos hω)) 0

/-- Exact improper integral `∫_0^∞ e^{-(ω/2) τ} dτ = 2 / ω` for `ω > 0`. -/
theorem integral_exp_neg_half_mul_Ioi {ω : ℝ} (hω : 0 < ω) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(ω / 2) * τ) = 2 / ω := by
  rw [integral_exp_mul_Ioi (neg_neg_iff_pos.mpr (half_pos hω)) 0]
  simp only [mul_zero, Real.exp_zero, neg_div]
  field_simp [hω.ne']

/-- Integrability of `τ ↦ e^{-(ω/2) τ} τ^{-1/2}` on `(0, ∞)` for `ω > 0`. -/
theorem integrableOn_exp_neg_half_mul_rpow_neg_half_Ioi {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-(ω / 2) * τ) * τ ^ (-(1 / 2 : ℝ)))
      (Set.Ioi 0) volume := by
  have hiUnion : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
    ext τ
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hτ ↦ by
        rcases lt_or_ge τ 1 with hlt | hge
        · exact Or.inl ⟨hτ, hlt⟩
        · exact Or.inr hge,
      fun h ↦ h.elim And.left (lt_of_lt_of_le zero_lt_one)⟩
  rw [hiUnion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hbase : IntegrableOn (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    have hcont : Continuous fun τ : ℝ ↦ Real.exp (-(ω / 2) * τ) := by fun_prop
    refine hbase.mono' (hcont.aestronglyMeasurable.mul hbase.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hexp_le : Real.exp (-(ω / 2) * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hτ.1.le _) hexp_le
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hexp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(ω / 2) * τ)) (Set.Ioi 1) volume :=
      integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (half_pos hω)) 1
    have hcont : ContinuousOn (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) :=
      continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (zero_lt_one.trans hτ).ne'
    refine hexp.mono' (Continuous.aestronglyMeasurable (by fun_prop) |>.mul
        (hcont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hle1 : τ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have h1τ : (1 : ℝ) ≤ τ := hτ.le
      have : τ ^ (-(1 / 2 : ℝ)) ≤ τ ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1τ (by norm_num)
      simpa using this
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hτ).le _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hle1

/-- Integrability of `τ ↦ e^{-(ω/2) τ} √(1 / τ)` on `(0, ∞)` for `ω > 0`. -/
theorem integrableOn_exp_neg_half_mul_sqrt_inv_Ioi {ω : ℝ} (hω : 0 < ω) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ))
      (Set.Ioi 0) volume := by
  refine (integrableOn_exp_neg_half_mul_rpow_neg_half_Ioi hω).congr_fun ?_ measurableSet_Ioi
  intro τ hτ
  dsimp only
  rw [Real.sqrt_eq_rpow, one_div, one_div, Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]

/-- Exact bound `∫_0^∞ e^{-(ω/2) τ} √(1 / τ) dτ ≤ 4 √(2 e⁻¹ / ω)` for `ω > 0`. -/
theorem integral_exp_neg_half_mul_sqrt_inv_Ioi_le {ω : ℝ} (hω : 0 < ω) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ) ≤
      4 * Real.sqrt (2 * Real.exp (-1) / ω) := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)
  let h : ℝ → ℝ := fun τ ↦ ω * Real.exp (-(ω / 2) * τ) * Real.sqrt τ
  let F : ℝ → ℝ := fun τ ↦ 2 * Real.sqrt τ * Real.exp (-(ω / 2) * τ)
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    integrableOn_exp_neg_half_mul_sqrt_inv_Ioi hω
  have hdom_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(ω / 4) * τ)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (by linarith)) 0
  have hh_le_dom : ∀ τ ∈ Set.Ioi (0 : ℝ),
      h τ ≤ ω * Real.sqrt (2 * Real.exp (-1) / ω) * Real.exp (-(ω / 4) * τ) := fun τ hτ ↦ by
    have hsplit : Real.exp (-(ω / 2) * τ) =
        Real.exp (-(ω / 4) * τ) * Real.exp (-(ω / 4) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbd := exp_neg_quarter_mul_sqrt_le hω hτ.le
    calc ω * Real.exp (-(ω / 2) * τ) * Real.sqrt τ
        = ω * (Real.exp (-(ω / 4) * τ) * Real.sqrt τ) * Real.exp (-(ω / 4) * τ) := by
          rw [hsplit]; ring
      _ ≤ ω * Real.sqrt (2 * Real.exp (-1) / ω) * Real.exp (-(ω / 4) * τ) := by
          gcongr
  have hh_int : IntegrableOn h (Set.Ioi 0) volume := by
    refine (hdom_int.const_mul (ω * Real.sqrt (2 * Real.exp (-1) / ω))).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hnn : 0 ≤ h τ := by dsimp [h]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hh_le_dom τ hτ
  have hh_int_bound : ∫ τ in Set.Ioi (0 : ℝ), h τ ≤ 4 * Real.sqrt (2 * Real.exp (-1) / ω) := by
    have hconst : ∫ τ in Set.Ioi (0 : ℝ),
        ω * Real.sqrt (2 * Real.exp (-1) / ω) * Real.exp (-(ω / 4) * τ) =
        4 * Real.sqrt (2 * Real.exp (-1) / ω) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_iff_pos.mpr (by linarith)) 0]
      simp only [mul_zero, Real.exp_zero, neg_div]
      field_simp [hω.ne']
    rw [← hconst]
    exact setIntegral_mono_on hh_int
      (hdom_int.const_mul (ω * Real.sqrt (2 * Real.exp (-1) / ω))) measurableSet_Ioi hh_le_dom
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have h_rate : Tendsto (fun τ : ℝ ↦ Real.exp (-(ω / 4) * τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr (by linarith : 0 < ω / 4)))
    have h_mul : Tendsto (fun τ : ℝ ↦ (2 * Real.sqrt (2 * Real.exp (-1) / ω)) *
        Real.exp (-(ω / 4) * τ)) atTop (𝓝 0) := by
      simpa using h_rate.const_mul (2 * Real.sqrt (2 * Real.exp (-1) / ω))
    refine squeeze_zero' (Eventually.of_forall fun τ ↦ ?_) ?_ h_mul
    · dsimp [F]; positivity
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with τ hτ
      have hsplit : Real.exp (-(ω / 2) * τ) =
          Real.exp (-(ω / 4) * τ) * Real.exp (-(ω / 4) * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hbd := exp_neg_quarter_mul_sqrt_le hω hτ
      calc 2 * Real.sqrt τ * Real.exp (-(ω / 2) * τ)
          = 2 * (Real.exp (-(ω / 4) * τ) * Real.sqrt τ) * Real.exp (-(ω / 4) * τ) := by
            rw [hsplit]; ring
        _ ≤ 2 * Real.sqrt (2 * Real.exp (-1) / ω) * Real.exp (-(ω / 4) * τ) := by
            gcongr
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ∫ τ in Set.Ioi ε, g τ ≤ ∫ τ in Set.Ioi (0 : ℝ), h τ := fun ε hε ↦ by
    have hcont : ContinuousWithinAt F (Set.Ici ε) ε := by fun_prop
    have hderiv : ∀ τ ∈ Set.Ioi ε, HasDerivAt F (g τ - h τ) τ := fun τ hτ ↦ by
      have hτ_pos : 0 < τ := hε.trans hτ
      have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt τ)) τ :=
        Real.hasDerivAt_sqrt hτ_pos.ne'
      have hlin : HasDerivAt (fun s : ℝ ↦ -(ω / 2) * s) (-(ω / 2)) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-(ω / 2))
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(ω / 2) * s))
          (-(ω / 2) * Real.exp (-(ω / 2) * τ)) τ := by
        simpa [mul_comm] using hlin.exp
      have hF' := ((hsq.const_mul (2 : ℝ)).mul hexp)
      refine hF'.congr_deriv ?_
      have hsqrt_inv : Real.sqrt (1 / τ) = 1 / Real.sqrt τ := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      dsimp [g, h]
      rw [hsqrt_inv]
      field_simp [(Real.sqrt_pos.mpr hτ_pos).ne']
      ring
    have hsub : Set.Ioi ε ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hε.le
    have hg_eps : IntegrableOn g (Set.Ioi ε) volume := hg_int.mono_set hsub
    have hh_eps : IntegrableOn h (Set.Ioi ε) volume := hh_int.mono_set hsub
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hg_eps.sub hh_eps) hF_tend
    rw [integral_sub hg_eps hh_eps] at hibp
    have hF_nn : 0 ≤ F ε := by dsimp [F]; positivity
    have hle_zero : ∫ τ in Set.Ioi ε, h τ ≤ ∫ τ in Set.Ioi (0 : ℝ), h τ :=
      setIntegral_mono_set hh_int (Eventually.of_forall fun τ ↦ by dsimp [h]; positivity)
        hsub.eventuallySubset
    linarith
  have htend_Ioi : Tendsto (fun n : ℕ ↦ ∫ τ in Set.Ioi (1 / ((n : ℝ) + 1)), g τ) atTop
      (𝓝 (∫ τ in Set.Ioi (0 : ℝ), g τ)) := by
    let φ : ℕ → Set ℝ := fun n ↦ Set.Ioi (1 / ((n : ℝ) + 1))
    have ha : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hcov : AECover (volume.restrict (Set.Ioi (0 : ℝ))) atTop φ :=
      MeasureTheory.aecover_Ioi_of_Ioi ha
    have hlim := hcov.integral_tendsto_of_countably_generated hg_int
    refine hlim.congr fun n ↦ ?_
    rw [Measure.restrict_restrict (hcov.measurableSet n)]
    have hinter : Set.Ioi (1 / ((n : ℝ) + 1)) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (1 / ((n : ℝ) + 1)) :=
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (by positivity))
    rw [hinter]
  have hge_lim : ∫ τ in Set.Ioi (0 : ℝ), g τ ≤ ∫ τ in Set.Ioi (0 : ℝ), h τ :=
    le_of_tendsto htend_Ioi (Eventually.of_forall fun n ↦ h_eps _ (by positivity))
  exact hge_lim.trans hh_int_bound

/-- Integrability of the combined Duhamel kernel `e^{-(ω/2) τ} √((1 / (1 - α²)) (2 / τ) + 1)`
on `(0, ∞)` for `ω > 0` and `|α| < 1`. -/
theorem integrableOn_duhamelKernel_Ioi {ω α : ℝ} (hω : 0 < ω) (hα : |α| < 1) :
    IntegrableOn
      (fun τ : ℝ ↦ Real.exp (-(ω / 2) * τ) * Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1))
      (Set.Ioi 0) volume := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  let c : ℝ := Real.sqrt (2 / (1 - α ^ 2))
  have hdom : IntegrableOn
      (fun τ : ℝ ↦ c * (Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) +
        Real.exp (-(ω / 2) * τ)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_neg_half_mul_sqrt_inv_Ioi hω).const_mul c).add
      (integrableOn_exp_neg_half_mul_Ioi hω)
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ Real.exp (-(ω / 2) * τ) * Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1))
      (volume.restrict (Set.Ioi 0)) := by
    refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (((continuousOn_const.div continuousOn_id
      (fun x hx ↦ (Set.mem_Ioi.mp hx).ne')).const_mul
      (1 / (1 - α ^ 2))).add continuousOn_const).sqrt
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hτ_pos : 0 < τ := hτ
  have hsub : Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1) ≤ c * Real.sqrt (1 / τ) + 1 := by
    have hsplit : (1 / (1 - α ^ 2)) * (2 / τ) = (2 / (1 - α ^ 2)) * (1 / τ) := by ring
    have hle := Real.sqrt_add_le_add_sqrt ((2 / (1 - α ^ 2)) * (1 / τ)) 1
    rw [Real.sqrt_one, Real.sqrt_mul (by positivity)] at hle
    rwa [hsplit]
  have hnn : 0 ≤ Real.exp (-(ω / 2) * τ) * Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc Real.exp (-(ω / 2) * τ) * Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)
      ≤ Real.exp (-(ω / 2) * τ) * (c * Real.sqrt (1 / τ) + 1) :=
        mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
    _ = c * (Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) + Real.exp (-(ω / 2) * τ) := by ring

/-- Exact improper Duhamel kernel bound on `(0, ∞)` for `ω > 0` and `|α| < 1`. -/
theorem integral_duhamelKernel_Ioi_le {ω α : ℝ} (hω : 0 < ω) (hα : |α| < 1) :
    ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-(ω / 2) * τ) * Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1) ≤
      (4 * Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) + 2) *
        (1 / Real.sqrt ω + 1 / ω) := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  let c : ℝ := Real.sqrt (2 / (1 - α ^ 2))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hint_main := integrableOn_duhamelKernel_Ioi hω hα
  have hint_dom : IntegrableOn
      (fun τ : ℝ ↦ c * (Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) +
        Real.exp (-(ω / 2) * τ)) (Set.Ioi 0) volume :=
    ((integrableOn_exp_neg_half_mul_sqrt_inv_Ioi hω).const_mul c).add
      (integrableOn_exp_neg_half_mul_Ioi hω)
  have hmono :
      ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-(ω / 2) * τ) * Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1) ≤
        ∫ τ in Set.Ioi (0 : ℝ),
          (c * (Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) + Real.exp (-(ω / 2) * τ)) := by
    refine setIntegral_mono_on hint_main hint_dom measurableSet_Ioi fun τ _ ↦ ?_
    have hsplit : (1 / (1 - α ^ 2)) * (2 / τ) = (2 / (1 - α ^ 2)) * (1 / τ) := by ring
    have hsub : Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1) ≤ c * Real.sqrt (1 / τ) + 1 := by
      have hle := Real.sqrt_add_le_add_sqrt ((2 / (1 - α ^ 2)) * (1 / τ)) 1
      rw [Real.sqrt_one, Real.sqrt_mul (by positivity)] at hle
      rwa [hsplit]
    calc Real.exp (-(ω / 2) * τ) * Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)
        ≤ Real.exp (-(ω / 2) * τ) * (c * Real.sqrt (1 / τ) + 1) :=
          mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      _ = c * (Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) + Real.exp (-(ω / 2) * τ) := by ring
  have hsplit_int :
      ∫ τ in Set.Ioi (0 : ℝ),
          (c * (Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) + Real.exp (-(ω / 2) * τ)) =
        c * (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) +
          ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(ω / 2) * τ) := by
    rw [integral_add ((integrableOn_exp_neg_half_mul_sqrt_inv_Ioi hω).const_mul c)
        (integrableOn_exp_neg_half_mul_Ioi hω), integral_const_mul]
  have hsqrt_prod :
      c * Real.sqrt (2 * Real.exp (-1) / ω) =
        Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) * (1 / Real.sqrt ω) := by
    have h1 : Real.sqrt (2 * Real.exp (-1) / ω) =
        Real.sqrt (2 * Real.exp (-1)) * (1 / Real.sqrt ω) := by
      rw [Real.sqrt_div (by positivity), one_div, div_eq_mul_inv]
    have h2 : c * Real.sqrt (2 * Real.exp (-1)) =
        Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) := by
      dsimp [c]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [h1, ← mul_assoc, h2]
  have hbd1 : c * (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(ω / 2) * τ) * Real.sqrt (1 / τ)) ≤
      4 * Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) * (1 / Real.sqrt ω) := by
    have h := mul_le_mul_of_nonneg_left (integral_exp_neg_half_mul_sqrt_inv_Ioi_le hω) hc_nn
    linarith [hsqrt_prod]
  have hbd2 : ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(ω / 2) * τ) = 2 * (1 / ω) := by
    rw [integral_exp_neg_half_mul_Ioi hω]; ring
  have hA : 0 ≤ 4 * Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) := by positivity
  have hB : 0 ≤ (1 / Real.sqrt ω) := by positivity
  have hC : 0 ≤ (1 / ω) := by positivity
  have hpoly :
      4 * Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) * (1 / Real.sqrt ω) + 2 * (1 / ω) ≤
        (4 * Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) + 2) * (1 / Real.sqrt ω + 1 / ω) := by
    nlinarith
  linarith [hmono, hsplit_int, hbd1, hbd2, hpoly]

end Papers.arxiv_2205_12200
