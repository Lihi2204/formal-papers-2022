module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12158.LowThrust
public import Papers.arxiv_2202_12158.StochasticControl
public import Papers.arxiv_2202_12158.TubeTranscription

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tube Stochastic Optimal Control: Deterministic Control Chance Constraints

This module formalizes the unscented-transform deterministic control constraints and smoothed
variance regularization from Section 3.5 of Ozaki, Campagnola, and Funase (`arXiv:2202.12158v1`):

* `Papers.arxiv_2202_12158.tsocControlNormSqMean`,
  `Papers.arxiv_2202_12158.tsocControlNormSqVar`: UT mean and variance of squared Euclidean
  control norm `‖u_k‖²`.
* `Papers.arxiv_2202_12158.tsocControlConstraint`,
  `Papers.arxiv_2202_12158.tsocControlConstraintSmooth`: unregularized and variance-smoothed
  `3σ` deterministic control constraints (`C_k(U_k) ≤ 0`), relaxation bounds, and interval bounds.
* `Papers.arxiv_2202_12158.isChanceConstraintFeasible_gaussianReal_of_tsocControlConstraint`,
  `Papers.arxiv_2202_12158.isChanceConstraintFeasible_of_tsocControlConstraint`:
  Gaussian (`0.997`)
  and distribution-free Cantelli (`9 / 10`) chance-constraint satisfaction guarantees.
* `Papers.arxiv_2202_12158.tsocControlNormSqVarLiteral`,
  `Papers.arxiv_2202_12158.tsocControlNormSqVarLiteral_eq`,
  `Papers.arxiv_2202_12158.tsocControlNormSqVarLiteral_earthMars_ne`: exact discrepancy proof for
  Section 3.5 Eq. (32) line 1.

## Source correspondence

Anchored to `arXiv:2202.12158v1`, `contents/3_tsoc_by_ut.tex`.

## Formalization Notes

In `contents/3_tsoc_by_ut.tex` Section 3.5, Eq. (32) line 1 writes
`‖U_k^{(i)}‖² - u_{UB}² - E[‖μ_k(x_k)‖²]` inside the squared deviation, omitting `- u_{UB}²` from
the subtracted expectation `E[c]`. For weights summing to `1`, the literal expression equals
`tsocControlNormSqVar + u_{UB}⁴` (`tsocControlNormSqVarLiteral_eq`), differing from the intended
variance whenever `u_{UB} ≠ 0` (`tsocControlNormSqVarLiteral_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Deterministic control constraints and Section 3.5 erratum -/

section ControlConstraints

/-- Unscented transform mean of squared Euclidean control norm `∑_i c_x^{(i)} ‖U_k^{(i)}‖²`. -/
noncomputable def tsocControlNormSqMean {nx nu : ℕ} (κx : ℝ)
    (U : SigmaControl nx nu) : ℝ :=
  ∑ i : Fin (2 * nx + 1), utWeight nx κx i * (U i ⬝ᵥ U i)

/-- Definitional unfolding of `tsocControlNormSqMean`. -/
theorem tsocControlNormSqMean_def {nx nu : ℕ} (κx : ℝ) (U : SigmaControl nx nu) :
    tsocControlNormSqMean κx U = ∑ i : Fin (2 * nx + 1), utWeight nx κx i * (U i ⬝ᵥ U i) :=
  rfl

@[simp, grind =]
lemma tsocControlNormSqMean_zero {nx nu : ℕ} (κx : ℝ) :
    tsocControlNormSqMean κx (0 : SigmaControl nx nu) = 0 := by
  simp [tsocControlNormSqMean_def]

/-- Nonnegativity of `tsocControlNormSqMean` for nonnegative UT weights. -/
theorem tsocControlNormSqMean_nonneg {nx nu : ℕ} {κx : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (U : SigmaControl nx nu) :
    0 ≤ tsocControlNormSqMean κx U := by
  rw [tsocControlNormSqMean_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (utWeight_nonneg_of_nonneg hx hκx i) ?_
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (U i r)

/-- On a constant control sigma-point ensemble `fun _ ↦ u₀`, `tsocControlNormSqMean` equals
`u₀ ⬝ᵥ u₀`. -/
theorem tsocControlNormSqMean_const {nx nu : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (u₀ : Fin nu → ℝ) :
    tsocControlNormSqMean κx (fun _ : Fin (2 * nx + 1) ↦ u₀) = u₀ ⬝ᵥ u₀ := by
  rw [tsocControlNormSqMean_def, ← Finset.sum_mul, sum_utWeight nx hx, one_mul]

/-- Unscented transform variance of the squared Euclidean control norm `‖U_k‖²` (matching the
simplified expression in Section 3.5 Eq. (32) second line). -/
noncomputable def tsocControlNormSqVar {nx nu : ℕ} (κx : ℝ)
    (U : SigmaControl nx nu) : ℝ :=
  let m := tsocControlNormSqMean κx U
  ∑ i : Fin (2 * nx + 1), utWeight nx κx i * ((U i ⬝ᵥ U i) - m) ^ 2

/-- Definitional unfolding of `tsocControlNormSqVar`. -/
theorem tsocControlNormSqVar_def {nx nu : ℕ} (κx : ℝ) (U : SigmaControl nx nu) :
    tsocControlNormSqVar κx U =
      ∑ i : Fin (2 * nx + 1),
        utWeight nx κx i * ((U i ⬝ᵥ U i) - tsocControlNormSqMean κx U) ^ 2 :=
  rfl

@[simp, grind =]
lemma tsocControlNormSqVar_zero {nx nu : ℕ} (κx : ℝ) :
    tsocControlNormSqVar κx (0 : SigmaControl nx nu) = 0 := by
  simp [tsocControlNormSqVar_def]

/-- Nonnegativity of `tsocControlNormSqVar` whenever all UT weights are nonnegative. -/
theorem tsocControlNormSqVar_nonneg {nx nu : ℕ} {κx : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (U : SigmaControl nx nu) :
    0 ≤ tsocControlNormSqVar κx U := by
  rw [tsocControlNormSqVar_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (utWeight_nonneg_of_nonneg hx hκx i) (sq_nonneg _)

/-- On a constant control sigma-point ensemble, `tsocControlNormSqVar` vanishes whenever
`nx + κx ≠ 0`. -/
theorem tsocControlNormSqVar_const {nx nu : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (u₀ : Fin nu → ℝ) :
    tsocControlNormSqVar κx (fun _ : Fin (2 * nx + 1) ↦ u₀) = 0 := by
  rw [tsocControlNormSqVar_def, tsocControlNormSqMean_const hx]
  simp

/-- Interval variance bound: if `a ≤ U i ⬝ᵥ U i ≤ b` for every sigma point `i` under nonnegative
UT weights summing to `1`, then `tsocControlNormSqMean` lies in `[a, b]` and
`tsocControlNormSqVar ≤ (b - a)^2`. -/
theorem tsocControlNormSqVar_le_of_bounds {nx nu : ℕ} {κx : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) {a b : ℝ} {U : SigmaControl nx nu}
    (hbounds : ∀ i : Fin (2 * nx + 1), a ≤ U i ⬝ᵥ U i ∧ U i ⬝ᵥ U i ≤ b) :
    a ≤ tsocControlNormSqMean κx U ∧ tsocControlNormSqMean κx U ≤ b ∧
      tsocControlNormSqVar κx U ≤ (b - a) ^ 2 := by
  have hsum : ∑ i : Fin (2 * nx + 1), utWeight nx κx i = 1 := sum_utWeight nx hx.ne'
  have ha : a ≤ tsocControlNormSqMean κx U := by
    calc
      a = ∑ i : Fin (2 * nx + 1), utWeight nx κx i * a := by
        rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ tsocControlNormSqMean κx U :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hbounds i).1 (utWeight_nonneg_of_nonneg hx hκx i)
  have hb : tsocControlNormSqMean κx U ≤ b := by
    calc
      tsocControlNormSqMean κx U ≤ ∑ i : Fin (2 * nx + 1), utWeight nx κx i * b :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hbounds i).2 (utWeight_nonneg_of_nonneg hx hκx i)
      _ = b := by rw [← Finset.sum_mul, hsum, one_mul]
  have hvar : tsocControlNormSqVar κx U ≤ (b - a) ^ 2 := by
    calc
      tsocControlNormSqVar κx U
        ≤ ∑ i : Fin (2 * nx + 1), utWeight nx κx i * (b - a) ^ 2 := by
          rw [tsocControlNormSqVar_def]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
            (utWeight_nonneg_of_nonneg hx hκx i)
          have h1 := (hbounds i).1
          have h2 := (hbounds i).2
          nlinarith
      _ = (b - a) ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  exact ⟨ha, hb, hvar⟩

/-- Unregularized $3\sigma$ deterministic control norm-squared constraint
`C_k(U_k) = E[‖u_k‖²] + 3 √(V[‖u_k‖²]) - u_{UB}²`. -/
noncomputable def tsocControlConstraint {nx nu : ℕ} (κx uUB : ℝ)
    (U : SigmaControl nx nu) : ℝ :=
  tsocControlNormSqMean κx U + 3 * Real.sqrt (tsocControlNormSqVar κx U) - uUB ^ 2

/-- Definitional unfolding of `tsocControlConstraint`. -/
theorem tsocControlConstraint_def {nx nu : ℕ} (κx uUB : ℝ) (U : SigmaControl nx nu) :
    tsocControlConstraint κx uUB U =
      tsocControlNormSqMean κx U + 3 * Real.sqrt (tsocControlNormSqVar κx U) - uUB ^ 2 :=
  rfl

@[simp, grind =]
lemma tsocControlConstraint_zero {nx nu : ℕ} (κx uUB : ℝ) :
    tsocControlConstraint κx uUB (0 : SigmaControl nx nu) = -uUB ^ 2 := by
  simp [tsocControlConstraint_def]

/-- Rewrites `tsocControlConstraint` in the standard $3\sigma$ mean-plus-std form
`(E[‖u_k‖²] - u_{UB}²) + 3 √(V[‖u_k‖²])`. -/
theorem tsocControlConstraint_eq_three_sigma {nx nu : ℕ} (κx uUB : ℝ)
    (U : SigmaControl nx nu) :
    tsocControlConstraint κx uUB U =
      (tsocControlNormSqMean κx U - uUB ^ 2) + 3 * Real.sqrt (tsocControlNormSqVar κx U) := by
  rw [tsocControlConstraint_def]
  ring

/-- On a constant control sigma-point ensemble `fun _ ↦ u₀`, `tsocControlConstraint` equals
`u₀ ⬝ᵥ u₀ - uUB²` whenever `nx + κx ≠ 0`. -/
theorem tsocControlConstraint_const {nx nu : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (uUB : ℝ) (u₀ : Fin nu → ℝ) :
    tsocControlConstraint κx uUB (fun _ : Fin (2 * nx + 1) ↦ u₀) = u₀ ⬝ᵥ u₀ - uUB ^ 2 := by
  rw [tsocControlConstraint_def, tsocControlNormSqMean_const hx, tsocControlNormSqVar_const hx,
    Real.sqrt_zero, mul_zero, add_zero]

/-- Constant-policy feasibility equivalence for `tsocControlConstraint`. -/
theorem tsocControlConstraint_const_le_zero_iff {nx nu : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (uUB : ℝ) (u₀ : Fin nu → ℝ) :
    tsocControlConstraint κx uUB (fun _ : Fin (2 * nx + 1) ↦ u₀) ≤ 0 ↔ u₀ ⬝ᵥ u₀ ≤ uUB ^ 2 := by
  rw [tsocControlConstraint_const hx]
  exact sub_nonpos

/-- Interval upper bound on `tsocControlConstraint`: if `a ≤ U i ⬝ᵥ U i ≤ b` for all `i`, then
`tsocControlConstraint κx uUB U ≤ b + 3 * (b - a) - uUB ^ 2`. -/
theorem tsocControlConstraint_le_of_bounds {nx nu : ℕ} {κx : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (uUB : ℝ) {a b : ℝ} {U : SigmaControl nx nu}
    (hbounds : ∀ i : Fin (2 * nx + 1), a ≤ U i ⬝ᵥ U i ∧ U i ⬝ᵥ U i ≤ b) :
    tsocControlConstraint κx uUB U ≤ b + 3 * (b - a) - uUB ^ 2 := by
  obtain ⟨ha, hb, hvar⟩ := tsocControlNormSqVar_le_of_bounds hx hκx hbounds
  have hba : 0 ≤ b - a := by
    have h0 := hbounds 0
    linarith
  have hsqrt : Real.sqrt (tsocControlNormSqVar κx U) ≤ b - a :=
    Real.sqrt_le_iff.mpr ⟨hba, hvar⟩
  rw [tsocControlConstraint_def]
  linarith

/-- Variance-regularized smooth deterministic $3\sigma$ control constraint
`smoothedChanceBound 3 ε (E[‖u_k‖²] - u_{UB}²) (V[‖u_k‖²])`. -/
noncomputable def tsocControlConstraintSmooth {nx nu : ℕ} (κx ε uUB : ℝ)
    (U : SigmaControl nx nu) : ℝ :=
  smoothedChanceBound 3 ε (tsocControlNormSqMean κx U - uUB ^ 2) (tsocControlNormSqVar κx U)

/-- Definitional unfolding of `tsocControlConstraintSmooth`. -/
theorem tsocControlConstraintSmooth_def {nx nu : ℕ} (κx ε uUB : ℝ) (U : SigmaControl nx nu) :
    tsocControlConstraintSmooth κx ε uUB U =
      smoothedChanceBound 3 ε (tsocControlNormSqMean κx U - uUB ^ 2)
        (tsocControlNormSqVar κx U) :=
  rfl

@[simp, grind =]
lemma tsocControlConstraintSmooth_zero_eps {nx nu : ℕ} (κx uUB : ℝ) (U : SigmaControl nx nu) :
    tsocControlConstraintSmooth κx 0 uUB U = tsocControlConstraint κx uUB U := by
  rw [tsocControlConstraintSmooth_def, smoothedChanceBound_zero_eps,
    tsocControlConstraint_eq_three_sigma]

/-- The smoothed constraint `tsocControlConstraintSmooth` is always a relaxation (upper-bounded by)
the unregularized $3\sigma$ constraint `tsocControlConstraint` for `ε ≥ 0` and nonnegative UT
weights. -/
theorem tsocControlConstraintSmooth_le {nx nu : ℕ} {κx ε : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (hε : 0 ≤ ε)
    (uUB : ℝ) (U : SigmaControl nx nu) :
    tsocControlConstraintSmooth κx ε uUB U ≤ tsocControlConstraint κx uUB U := by
  rw [tsocControlConstraintSmooth_def, tsocControlConstraint_eq_three_sigma]
  exact smoothedChanceBound_le_exact (by norm_num) hε (tsocControlNormSqVar_nonneg hx hκx U) _

/-- Uniform smoothing gap: `tsocControlConstraint - tsocControlConstraintSmooth ≤ 3 √ε`. -/
theorem tsocControlConstraint_sub_smooth_le {nx nu : ℕ} {κx ε : ℝ} (hε : 0 ≤ ε)
    (uUB : ℝ) (U : SigmaControl nx nu) :
    tsocControlConstraint κx uUB U - tsocControlConstraintSmooth κx ε uUB U ≤ 3 * Real.sqrt ε := by
  rw [tsocControlConstraintSmooth_def, tsocControlConstraint_eq_three_sigma]
  exact exact_sub_smoothedChanceBound_le (by norm_num) hε _ _

/-- On a constant control sigma-point ensemble `fun _ ↦ u₀`, `tsocControlConstraintSmooth` equals
`u₀ ⬝ᵥ u₀ - uUB²` identically for every `ε` whenever `nx + κx ≠ 0`. -/
theorem tsocControlConstraintSmooth_const {nx nu : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (ε uUB : ℝ) (u₀ : Fin nu → ℝ) :
    tsocControlConstraintSmooth κx ε uUB (fun _ : Fin (2 * nx + 1) ↦ u₀) =
      u₀ ⬝ᵥ u₀ - uUB ^ 2 := by
  rw [tsocControlConstraintSmooth_def, tsocControlNormSqMean_const hx,
    tsocControlNormSqVar_const hx,
    smoothedChanceBound_zero_var]

/-- Constant-policy feasibility equivalence for `tsocControlConstraintSmooth`. -/
theorem tsocControlConstraintSmooth_const_le_zero_iff {nx nu : ℕ} {κx : ℝ}
    (hx : (nx : ℝ) + κx ≠ 0) (ε uUB : ℝ) (u₀ : Fin nu → ℝ) :
    tsocControlConstraintSmooth κx ε uUB (fun _ : Fin (2 * nx + 1) ↦ u₀) ≤ 0 ↔
      u₀ ⬝ᵥ u₀ ≤ uUB ^ 2 := by
  rw [tsocControlConstraintSmooth_const hx]
  exact sub_nonpos

/-- Interval upper bound on `tsocControlConstraintSmooth` for `ε ≥ 0` and nonnegative UT
weights. -/
theorem tsocControlConstraintSmooth_le_of_bounds {nx nu : ℕ} {κx ε : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (hε : 0 ≤ ε)
    (uUB : ℝ) {a b : ℝ} {U : SigmaControl nx nu}
    (hbounds : ∀ i : Fin (2 * nx + 1), a ≤ U i ⬝ᵥ U i ∧ U i ⬝ᵥ U i ≤ b) :
    tsocControlConstraintSmooth κx ε uUB U ≤ b + 3 * (b - a) - uUB ^ 2 :=
  (tsocControlConstraintSmooth_le hx hκx hε uUB U).trans
    (tsocControlConstraint_le_of_bounds hx hκx uUB hbounds)

/-- Gaussian chance-constraint guarantee: if `Y` follows the Gaussian distribution whose mean and
variance match the UT moments of `c(u) = ‖u‖² - u_{UB}²` and `tsocControlConstraint κx uUB U ≤ 0`,
then `P(Y ≤ 0) ≥ 0.997`. -/
theorem isChanceConstraintFeasible_gaussianReal_of_tsocControlConstraint {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {nx nu : ℕ} {κx : ℝ}
    (hx : 0 < (nx : ℝ) + κx) (hκx : 0 ≤ κx) (uUB : ℝ) (U : SigmaControl nx nu)
    {Y : Ω → ℝ}
    (hY : HasLaw Y (gaussianReal (tsocControlNormSqMean κx U - uUB ^ 2)
      ⟨tsocControlNormSqVar κx U, tsocControlNormSqVar_nonneg hx hκx U⟩) P)
    (hcons : tsocControlConstraint κx uUB U ≤ 0) :
    IsChanceConstraintFeasible P Y 0.997 := by
  rw [tsocControlConstraint_eq_three_sigma] at hcons
  exact isChanceConstraintFeasible_of_hasLaw_gaussianReal_of_three_sigma hY hcons

/-- Distribution-free Cantelli chance-constraint guarantee: any `L²` random variable `Y` whose mean
and variance are bounded by the UT moments under `tsocControlConstraint κx uUB U ≤ 0` satisfies
`P(Y ≤ 0) ≥ 9 / 10`. -/
theorem isChanceConstraintFeasible_of_tsocControlConstraint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nx nu : ℕ} (κx uUB : ℝ) (U : SigmaControl nx nu)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hmean : ∫ ω, Y ω ∂P = tsocControlNormSqMean κx U - uUB ^ 2)
    (hvar : variance Y P = tsocControlNormSqVar κx U)
    (hcons : tsocControlConstraint κx uUB U ≤ 0) :
    IsChanceConstraintFeasible P Y (9 / 10) := by
  refine isChanceConstraintFeasible_nine_tenths_of_three_sigma hY ?_
  rw [hmean, hvar, ← tsocControlConstraint_eq_three_sigma]
  exact hcons

/-- Literal intermediate expression from Section 3.5 Eq. (32) line 185 of `arXiv:2202.12158v1`,
which writes `‖U^{(i)}‖² - u_{UB}² - E[‖μ_k(x_k)‖²]` inside the square rather than subtracting
`E[‖μ_k(x_k)‖² - u_{UB}²]`. -/
noncomputable def tsocControlNormSqVarLiteral {nx nu : ℕ} (κx uUB : ℝ)
    (U : SigmaControl nx nu) : ℝ :=
  ∑ i : Fin (2 * nx + 1),
    utWeight nx κx i * ((U i ⬝ᵥ U i) - uUB ^ 2 - tsocControlNormSqMean κx U) ^ 2

/-- Definitional unfolding of `tsocControlNormSqVarLiteral`. -/
theorem tsocControlNormSqVarLiteral_def {nx nu : ℕ} (κx uUB : ℝ) (U : SigmaControl nx nu) :
    tsocControlNormSqVarLiteral κx uUB U =
      ∑ i : Fin (2 * nx + 1),
        utWeight nx κx i * ((U i ⬝ᵥ U i) - uUB ^ 2 - tsocControlNormSqMean κx U) ^ 2 :=
  rfl

@[simp, grind =]
lemma tsocControlNormSqVarLiteral_zero {nx nu : ℕ} (κx uUB : ℝ) :
    tsocControlNormSqVarLiteral κx uUB (0 : SigmaControl nx nu) =
      (∑ i : Fin (2 * nx + 1), utWeight nx κx i) * uUB ^ 4 := by
  simp only [tsocControlNormSqVarLiteral_def, Pi.zero_apply, dotProduct_zero,
    tsocControlNormSqMean_zero, zero_sub, sub_zero, even_two, Even.neg_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact discrepancy formula for Section 3.5 Eq. (32) line 185: whenever the UT weights sum to
`1`, `tsocControlNormSqVarLiteral κx uUB U = tsocControlNormSqVar κx U + uUB ^ 4`. -/
theorem tsocControlNormSqVarLiteral_eq {nx nu : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    (uUB : ℝ) (U : SigmaControl nx nu) :
    tsocControlNormSqVarLiteral κx uUB U = tsocControlNormSqVar κx U + uUB ^ 4 := by
  set m := tsocControlNormSqMean κx U
  have hsum : ∑ i : Fin (2 * nx + 1), utWeight nx κx i = 1 := sum_utWeight nx hx
  have hzero : ∑ i : Fin (2 * nx + 1), utWeight nx κx i * ((U i ⬝ᵥ U i) - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, m,
      tsocControlNormSqMean_def, sub_self]
  have hexp : ∀ i : Fin (2 * nx + 1),
      utWeight nx κx i * ((U i ⬝ᵥ U i) - uUB ^ 2 - m) ^ 2 =
        utWeight nx κx i * ((U i ⬝ᵥ U i) - m) ^ 2 -
          (2 * uUB ^ 2) * (utWeight nx κx i * ((U i ⬝ᵥ U i) - m)) +
          utWeight nx κx i * uUB ^ 4 := by
    intro i
    ring
  rw [tsocControlNormSqVarLiteral_def]
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hzero, mul_zero, sub_zero, hsum, one_mul, tsocControlNormSqVar_def, m]

/-- Whenever `nx + κx ≠ 0` and `uUB ≠ 0`, the literal Section 3.5 Eq. (32) line 185 expression
strictly exceeds the intended variance `tsocControlNormSqVar`. -/
theorem tsocControlNormSqVarLiteral_ne {nx nu : ℕ} {κx : ℝ} (hx : (nx : ℝ) + κx ≠ 0)
    {uUB : ℝ} (hu : uUB ≠ 0) (U : SigmaControl nx nu) :
    tsocControlNormSqVarLiteral κx uUB U ≠ tsocControlNormSqVar κx U := by
  rw [tsocControlNormSqVarLiteral_eq hx uUB U]
  have hpos : 0 < uUB ^ 4 := pow_pos (sq_pos_iff.mpr hu) 2 |>.trans_eq (by ring)
  linarith

/-- Concrete Earth–Mars benchmark instance showing that the literal Eq. (32) line 185 expression
differs from `tsocControlNormSqVar` by `earthMarsUUB ^ 4 > 0`. -/
theorem tsocControlNormSqVarLiteral_earthMars_ne (U : SigmaControl 4 2) :
    tsocControlNormSqVarLiteral earthMarsKappa earthMarsUUB U =
      tsocControlNormSqVar earthMarsKappa U + earthMarsUUB ^ 4 ∧
      tsocControlNormSqVarLiteral earthMarsKappa earthMarsUUB U ≠
        tsocControlNormSqVar earthMarsKappa U := by
  have hx : ((4 : ℕ) : ℝ) + earthMarsKappa ≠ 0 := by
    rw [earthMarsKappa_def]
    norm_num
  have hu : earthMarsUUB ≠ 0 := by
    rw [earthMarsUUB_def]
    norm_num
  exact ⟨tsocControlNormSqVarLiteral_eq hx earthMarsUUB U,
    tsocControlNormSqVarLiteral_ne hx hu U⟩

end ControlConstraints

end Papers.arxiv_2202_12158
