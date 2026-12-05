module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huidrom Malemnganbi and M. Kuber Singh,
"Leakage Inventory Model without shortages under fuzzy parameters", arXiv:2202.09286 (v1),
https://arxiv.org/abs/2202.09286. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Crisp Leakage Inventory Model Without Shortages

Formalization of the deterministic (crisp) leakage inventory model without shortages and its
economic order quantity (EOQ) optimum from Huidrom Malemnganbi and M. Kuber Singh,
*Leakage Inventory Model without shortages under fuzzy parameters* (`arXiv:2202.09286v1`).

## Main declarations

- **Continuous-time stock trajectories and cycle durations**:
  - `Optimization.crispNoLeakCycleTime`, `Optimization.crispNoLeakStock`,
    `Optimization.crispTotalHoldingCost`, `Optimization.crispBaseAvgCost`,
    `Optimization.integral_crispNoLeakStock_eq_crispTotalHoldingCost`,
    `Optimization.crispBaseAvgCost_eq_div_cycleTime`.
  - `Optimization.crispDepletionTime`, `Optimization.crispLeakStock`,
    `Optimization.crispNoLeakCycleTime_sub_crispDepletionTime`,
    `Optimization.crispLeakageLoss`, `Optimization.crispLeakageLoss_eq`,
    `Optimization.crispLeakageLoss_eq_mul_depletionTime`,
    `Optimization.crispLeakageLoss_eq_integral`.
  - `Optimization.crispLeakageAvgCost`, `Optimization.crispLeakageAvgCost_eq`,
    `Optimization.crispTotalCost`, `Optimization.crispBaseAvgCost_add_crispLeakageAvgCost`,
    `Optimization.crispTotalCost_zero_leakage`.
- **Parametric EOQ calculus**:
  - `Optimization.eoqObjective`, `Optimization.eoqMinimizer`,
    `Optimization.hasDerivAt_eoqObjective`, `Optimization.deriv_eoqObjective_eq_zero_iff`,
    `Optimization.iteratedDeriv_two_eoqObjective`, `Optimization.strictConvexOn_eoqObjective`,
    `Optimization.eoqObjective_sub_min_eq_sq`, `Optimization.isMinOn_eoqObjective`,
    `Optimization.eoqObjective_eq_min_iff`.
- **Crisp optimal order quantity, minimum total cost, and numerical benchmark**:
  - `Optimization.crispOptOrderQty`, `Optimization.crispMinTotalCost`,
    `Optimization.crispOptOrderQty_pos`, `Optimization.crispMinTotalCost_eq_sqrt`,
    `Optimization.crispMinTotalCost_pos`, `Optimization.hasDerivAt_crispTotalCost`,
    `Optimization.deriv_crispTotalCost_eq_zero_iff`,
    `Optimization.iteratedDeriv_two_crispTotalCost`,
    `Optimization.iteratedDeriv_two_crispTotalCost_pos`,
    `Optimization.strictConvexOn_crispTotalCost`, `Optimization.isMinOn_crispTotalCost`,
    `Optimization.crispMinTotalCost_le`, `Optimization.crispTotalCost_eq_crispMinTotalCost_iff`.
  - `Optimization.crispOptOrderQty_benchmark_bounds`,
    `Optimization.crispMinTotalCost_benchmark_bounds`.

## Source correspondence

- Section 2 (`main.tex` lines 33–48), review of Tomba and Geeta's leakage inventory model without
  shortages:
  - No-leakage cycle time `t = q / φ`, stock trajectory `q - φ τ`, holding cost `(1 / 2) h t q`,
    and base average cost `(1 / 2) h q + s φ / q` (`main.tex` lines 39–40):
    `crispNoLeakCycleTime`, `mul_crispNoLeakCycleTime`, `crispNoLeakStock`,
    `crispNoLeakStock_cycleTime`, `hasDerivAt_crispNoLeakStock`, `crispTotalHoldingCost`,
    `integral_crispNoLeakStock_eq_crispTotalHoldingCost`, `crispBaseAvgCost`,
    `crispBaseAvgCost_eq_div_cycleTime`.
  - Depletion time with leakage `t₁ = q / (φ + ψ)` and stock trajectory `q - (φ + ψ) τ`
    (`main.tex` line 41): `crispDepletionTime`, `mul_crispDepletionTime`, `crispLeakStock`,
    `hasDerivAt_crispLeakStock`, `crispLeakStock_depletionTime`.
  - Cycle-time reduction `t - t₁ = ψ q / (φ (φ + ψ))` (`main.tex` line 42):
    `crispNoLeakCycleTime_sub_crispDepletionTime`.
  - Leakage quantity `(t - t₁) φ = ψ q / (φ + ψ) = ψ t₁` (`main.tex` line 43):
    `crispLeakageLoss`, `crispLeakageLoss_eq`, `crispLeakageLoss_eq_mul_depletionTime`,
    `crispLeakageLoss_eq_integral`.
  - Average additional cost `(t - t₁) h q / (2 t) = ψ h q / (2 (φ + ψ))` and Equation (1)
    `TC = q h / 2 + φ s / q + ψ q h / (2 (φ + ψ))` (`main.tex` lines 44–48):
    `crispLeakageAvgCost`, `crispLeakageAvgCost_eq`, `crispTotalCost`,
    `crispBaseAvgCost_add_crispLeakageAvgCost`, `crispTotalCost_zero_leakage`.
- Section 5 (`main.tex` lines 211–215), crisp optimal order quantity `q*_c`, minimum cost `Z*_c`,
  and numerical benchmark (`φ = 600`, `h = 10`, `s = 100`, `ψ = 10`):
  `crispOptOrderQty`, `crispMinTotalCost`, `crispOptOrderQty_pos`, `crispMinTotalCost_eq_sqrt`,
  `crispMinTotalCost_pos`, `hasDerivAt_crispTotalCost`, `deriv_crispTotalCost_eq_zero_iff`,
  `iteratedDeriv_two_crispTotalCost`, `isMinOn_crispTotalCost`, `crispMinTotalCost_le`,
  `crispTotalCost_eq_crispMinTotalCost_iff`, `crispOptOrderQty_benchmark_bounds`,
  `crispMinTotalCost_benchmark_bounds`.
-/

public section

namespace Papers.arxiv_2202_09286.Optimization

/-! ### 1. Continuous-time inventory trajectories, cycle durations, and crisp total cost -/

/-- Cycle duration `q / φ` of an instantaneous-replenishment inventory run of order quantity `q`
under uniform demand rate `φ` without leakage. -/
noncomputable def crispNoLeakCycleTime (q φ : ℝ) : ℝ := q / φ

theorem crispNoLeakCycleTime_def (q φ : ℝ) : crispNoLeakCycleTime q φ = q / φ := by rfl

@[simp, grind =]
theorem crispNoLeakCycleTime_zero_left (φ : ℝ) : crispNoLeakCycleTime 0 φ = 0 := by
  simp [crispNoLeakCycleTime_def]

@[simp, grind =]
theorem crispNoLeakCycleTime_zero_right (q : ℝ) : crispNoLeakCycleTime q 0 = 0 := by
  simp [crispNoLeakCycleTime_def]

/-- Demand rate `φ` multiplied by the no-leakage cycle duration `crispNoLeakCycleTime q φ` recovers
the order quantity `q` whenever `φ ≠ 0`. -/
theorem mul_crispNoLeakCycleTime {q φ : ℝ} (hφ : φ ≠ 0) :
    φ * crispNoLeakCycleTime q φ = q := by
  rw [crispNoLeakCycleTime_def]
  exact mul_div_cancel₀ q hφ

/-- Positivity of the no-leakage cycle duration for positive order quantity `q` and positive demand
rate `φ`. -/
theorem crispNoLeakCycleTime_pos {q φ : ℝ} (hq : 0 < q) (hφ : 0 < φ) :
    0 < crispNoLeakCycleTime q φ := by
  rw [crispNoLeakCycleTime_def]
  exact div_pos hq hφ

/-- Instantaneous on-hand stock level `q - φ * τ` at elapsed time `τ` during an inventory cycle
with initial order quantity `q` and uniform demand rate `φ` without leakage. -/
noncomputable def crispNoLeakStock (q φ τ : ℝ) : ℝ := q - φ * τ

theorem crispNoLeakStock_def (q φ τ : ℝ) : crispNoLeakStock q φ τ = q - φ * τ := by rfl

@[simp, grind =]
theorem crispNoLeakStock_zero (q φ : ℝ) : crispNoLeakStock q φ 0 = q := by
  simp [crispNoLeakStock_def]

/-- Without leakage, the stock trajectory `crispNoLeakStock q φ` reaches zero at the cycle duration
`crispNoLeakCycleTime q φ` whenever `φ ≠ 0`. -/
theorem crispNoLeakStock_cycleTime {q φ : ℝ} (hφ : φ ≠ 0) :
    crispNoLeakStock q φ (crispNoLeakCycleTime q φ) = 0 := by
  rw [crispNoLeakStock_def, mul_crispNoLeakCycleTime hφ, sub_self]

/-- The no-leakage stock trajectory `crispNoLeakStock q φ` has constant time derivative `-φ` at
every time `τ`. -/
theorem hasDerivAt_crispNoLeakStock (q φ τ : ℝ) :
    HasDerivAt (crispNoLeakStock q φ) (-φ) τ := by
  rw [show crispNoLeakStock q φ = fun x ↦ q - φ * x from funext (crispNoLeakStock_def q φ)]
  have h1 : HasDerivAt (fun _ : ℝ ↦ q) 0 τ := hasDerivAt_const τ q
  have h2 : HasDerivAt (fun x : ℝ ↦ φ * x) (φ * 1) τ := (hasDerivAt_id τ).const_mul φ
  convert h1.fun_sub h2 using 1
  ring

/-- Total holding cost `(1 / 2) * h * t * q` over a cycle of duration `t` for order quantity `q`
and unit holding cost `h` per unit time. -/
noncomputable def crispTotalHoldingCost (h t q : ℝ) : ℝ := (1 / 2 : ℝ) * h * t * q

theorem crispTotalHoldingCost_def (h t q : ℝ) :
    crispTotalHoldingCost h t q = (1 / 2 : ℝ) * h * t * q := by rfl

@[simp, grind =]
theorem crispTotalHoldingCost_zero_left (t q : ℝ) : crispTotalHoldingCost 0 t q = 0 := by
  simp [crispTotalHoldingCost_def]

@[simp, grind =]
theorem crispTotalHoldingCost_zero_middle (h q : ℝ) : crispTotalHoldingCost h 0 q = 0 := by
  simp [crispTotalHoldingCost_def]

@[simp, grind =]
theorem crispTotalHoldingCost_zero_right (h t : ℝ) : crispTotalHoldingCost h t 0 = 0 := by
  simp [crispTotalHoldingCost_def]

/-- Integrating the instantaneous holding cost rate `h * crispNoLeakStock q φ τ` over the cycle
`[0, crispNoLeakCycleTime q φ]` yields `crispTotalHoldingCost h (crispNoLeakCycleTime q φ) q`
whenever `φ ≠ 0`. -/
theorem integral_crispNoLeakStock_eq_crispTotalHoldingCost {h q φ : ℝ} (hφ : φ ≠ 0) :
    (∫ τ in (0 : ℝ)..crispNoLeakCycleTime q φ, h * crispNoLeakStock q φ τ) =
      crispTotalHoldingCost h (crispNoLeakCycleTime q φ) q := by
  let F : ℝ → ℝ := fun τ ↦ h * q * τ - (1 / 2 : ℝ) * h * φ * τ ^ 2
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (crispNoLeakCycleTime q φ),
      HasDerivAt F (h * crispNoLeakStock q φ τ) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x : ℝ ↦ h * q * x) (h * q * 1) τ :=
      (hasDerivAt_id τ).const_mul (h * q)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * h * φ * x ^ 2)
        ((1 / 2 : ℝ) * h * φ * (2 * τ ^ (2 - 1))) τ :=
      (hasDerivAt_pow 2 τ).const_mul ((1 / 2 : ℝ) * h * φ)
    convert h1.sub h2 using 1
    simp only [crispNoLeakStock_def]
    ring
  have hint : IntervalIntegrable (fun τ ↦ h * crispNoLeakStock q φ τ) MeasureTheory.volume
      0 (crispNoLeakCycleTime q φ) := by
    have hcont : Continuous (fun τ ↦ h * (q - φ * τ)) := by fun_prop
    simpa only [crispNoLeakStock_def] using hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, crispNoLeakCycleTime_def, crispTotalHoldingCost_def]
  field_simp [hφ]
  ring

/-- Base average total cost per unit time `(1 / 2) * h * q + s * φ / q` without leakage, for order
quantity `q`, unit holding cost `h`, setup cost `s`, and demand rate `φ`. -/
noncomputable def crispBaseAvgCost (q h s φ : ℝ) : ℝ := (1 / 2 : ℝ) * h * q + s * φ / q

theorem crispBaseAvgCost_def (q h s φ : ℝ) :
    crispBaseAvgCost q h s φ = (1 / 2 : ℝ) * h * q + s * φ / q := by rfl

/-- Dividing the sum of cycle holding cost and setup cost `s` by the no-leakage cycle duration
yields `crispBaseAvgCost q h s φ` whenever `q ≠ 0` and `φ ≠ 0`. -/
theorem crispBaseAvgCost_eq_div_cycleTime {q h s φ : ℝ} (hq : q ≠ 0) (hφ : φ ≠ 0) :
    (crispTotalHoldingCost h (crispNoLeakCycleTime q φ) q + s) /
        crispNoLeakCycleTime q φ =
      crispBaseAvgCost q h s φ := by
  simp only [crispTotalHoldingCost_def, crispNoLeakCycleTime_def, crispBaseAvgCost_def]
  field_simp [hq, hφ]

/-- Depletion time `q / (φ + ψ)` in which an initial order quantity `q` reduces to zero under
uniform demand rate `φ` and uniform leakage rate `ψ`. -/
noncomputable def crispDepletionTime (q φ ψ : ℝ) : ℝ := q / (φ + ψ)

theorem crispDepletionTime_def (q φ ψ : ℝ) : crispDepletionTime q φ ψ = q / (φ + ψ) := by rfl

@[simp, grind =]
theorem crispDepletionTime_zero_left (φ ψ : ℝ) : crispDepletionTime 0 φ ψ = 0 := by
  simp [crispDepletionTime_def]

@[simp, grind =]
theorem crispDepletionTime_zero_leakage (q φ : ℝ) :
    crispDepletionTime q φ 0 = crispNoLeakCycleTime q φ := by
  simp [crispDepletionTime_def, crispNoLeakCycleTime_def]

/-- Positivity of the depletion time for positive order quantity `q` and positive combined outflow
rate `φ + ψ`. -/
theorem crispDepletionTime_pos {q φ ψ : ℝ} (hq : 0 < q) (hφψ : 0 < φ + ψ) :
    0 < crispDepletionTime q φ ψ := by
  rw [crispDepletionTime_def]
  exact div_pos hq hφψ

/-- Combined outflow rate `φ + ψ` multiplied by `crispDepletionTime q φ ψ` recovers the order
quantity `q` whenever `φ + ψ ≠ 0`. -/
theorem mul_crispDepletionTime {q φ ψ : ℝ} (hφψ : φ + ψ ≠ 0) :
    (φ + ψ) * crispDepletionTime q φ ψ = q := by
  rw [crispDepletionTime_def]
  exact mul_div_cancel₀ q hφψ

/-- Instantaneous on-hand stock level `q - (φ + ψ) * τ` at elapsed time `τ` under uniform demand
rate `φ` and uniform leakage rate `ψ`. -/
noncomputable def crispLeakStock (q φ ψ τ : ℝ) : ℝ := q - (φ + ψ) * τ

theorem crispLeakStock_def (q φ ψ τ : ℝ) : crispLeakStock q φ ψ τ = q - (φ + ψ) * τ := by rfl

@[simp, grind =]
theorem crispLeakStock_zero (q φ ψ : ℝ) : crispLeakStock q φ ψ 0 = q := by
  simp [crispLeakStock_def]

@[simp, grind =]
theorem crispLeakStock_zero_leakage (q φ τ : ℝ) :
    crispLeakStock q φ 0 τ = crispNoLeakStock q φ τ := by
  simp [crispLeakStock_def, crispNoLeakStock_def]

/-- Under demand rate `φ` and leakage rate `ψ`, the stock trajectory `crispLeakStock q φ ψ` has
constant time derivative `-(φ + ψ)` at every time `τ`. -/
theorem hasDerivAt_crispLeakStock (q φ ψ τ : ℝ) :
    HasDerivAt (crispLeakStock q φ ψ) (-(φ + ψ)) τ := by
  rw [show crispLeakStock q φ ψ = crispNoLeakStock q (φ + ψ) from
    funext fun x ↦ by rw [crispLeakStock_def, crispNoLeakStock_def]]
  exact hasDerivAt_crispNoLeakStock q (φ + ψ) τ

/-- Under demand rate `φ` and leakage rate `ψ`, the stock trajectory `crispLeakStock q φ ψ` reaches
zero at `crispDepletionTime q φ ψ` whenever `φ + ψ ≠ 0`. -/
theorem crispLeakStock_depletionTime {q φ ψ : ℝ} (hφψ : φ + ψ ≠ 0) :
    crispLeakStock q φ ψ (crispDepletionTime q φ ψ) = 0 := by
  rw [crispLeakStock_def, mul_crispDepletionTime hφψ, sub_self]

/-- Reduction in cycle duration due to leakage: the difference between the no-leakage cycle time
`crispNoLeakCycleTime q φ` and the depletion time `crispDepletionTime q φ ψ` equals
`ψ * q / (φ * (φ + ψ))` whenever `φ ≠ 0` and `φ + ψ ≠ 0`. -/
theorem crispNoLeakCycleTime_sub_crispDepletionTime {q φ ψ : ℝ}
    (hφ : φ ≠ 0) (hφψ : φ + ψ ≠ 0) :
    crispNoLeakCycleTime q φ - crispDepletionTime q φ ψ = ψ * q / (φ * (φ + ψ)) := by
  simp only [crispNoLeakCycleTime_def, crispDepletionTime_def]
  field_simp [hφ, hφψ]
  ring

/-- Quantity `(crispNoLeakCycleTime q φ - crispDepletionTime q φ ψ) * φ` lost due to leakage over a
single inventory cycle with order quantity `q`, demand rate `φ`, and leakage rate `ψ`. -/
noncomputable def crispLeakageLoss (q φ ψ : ℝ) : ℝ :=
  (crispNoLeakCycleTime q φ - crispDepletionTime q φ ψ) * φ

theorem crispLeakageLoss_def (q φ ψ : ℝ) :
    crispLeakageLoss q φ ψ = (crispNoLeakCycleTime q φ - crispDepletionTime q φ ψ) * φ := by rfl

@[simp, grind =]
theorem crispLeakageLoss_zero_leakage (q φ : ℝ) : crispLeakageLoss q φ 0 = 0 := by
  simp [crispLeakageLoss_def]

/-- Closed-form expression `ψ * q / (φ + ψ)` for the quantity lost due to leakage over a cycle
whenever `φ ≠ 0` and `φ + ψ ≠ 0`. -/
theorem crispLeakageLoss_eq {q φ ψ : ℝ} (hφ : φ ≠ 0) (hφψ : φ + ψ ≠ 0) :
    crispLeakageLoss q φ ψ = ψ * q / (φ + ψ) := by
  rw [crispLeakageLoss_def, crispNoLeakCycleTime_sub_crispDepletionTime hφ hφψ]
  field_simp [hφ, hφψ]

/-- The quantity lost due to leakage equals the leakage rate `ψ` multiplied by the depletion time
`crispDepletionTime q φ ψ` whenever `φ ≠ 0` and `φ + ψ ≠ 0`. -/
theorem crispLeakageLoss_eq_mul_depletionTime {q φ ψ : ℝ} (hφ : φ ≠ 0) (hφψ : φ + ψ ≠ 0) :
    crispLeakageLoss q φ ψ = ψ * crispDepletionTime q φ ψ := by
  rw [crispLeakageLoss_eq hφ hφψ, crispDepletionTime_def, mul_div_assoc]

/-- The quantity lost due to leakage equals the integral of the constant leakage rate `ψ` over the
active depletion interval `[0, crispDepletionTime q φ ψ]` whenever `φ ≠ 0` and `φ + ψ ≠ 0`. -/
theorem crispLeakageLoss_eq_integral {q φ ψ : ℝ} (hφ : φ ≠ 0) (hφψ : φ + ψ ≠ 0) :
    crispLeakageLoss q φ ψ = ∫ _ in (0 : ℝ)..crispDepletionTime q φ ψ, ψ := by
  rw [crispLeakageLoss_eq_mul_depletionTime hφ hφψ, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm]

/-- Average additional cost per unit time incurred due to leakage over a cycle of order quantity
`q`, unit holding cost `h`, demand rate `φ`, and leakage rate `ψ`. -/
noncomputable def crispLeakageAvgCost (q h φ ψ : ℝ) : ℝ :=
  (crispNoLeakCycleTime q φ - crispDepletionTime q φ ψ) * h * q /
    (2 * crispNoLeakCycleTime q φ)

theorem crispLeakageAvgCost_def (q h φ ψ : ℝ) :
    crispLeakageAvgCost q h φ ψ =
      (crispNoLeakCycleTime q φ - crispDepletionTime q φ ψ) * h * q /
        (2 * crispNoLeakCycleTime q φ) := by rfl

@[simp, grind =]
theorem crispLeakageAvgCost_zero_leakage (q h φ : ℝ) : crispLeakageAvgCost q h φ 0 = 0 := by
  simp [crispLeakageAvgCost_def]

/-- Closed-form expression `ψ * h * q / (2 * (φ + ψ))` for the average additional cost incurred due
to leakage whenever `q ≠ 0`, `φ ≠ 0`, and `φ + ψ ≠ 0`. -/
theorem crispLeakageAvgCost_eq {q h φ ψ : ℝ} (hq : q ≠ 0) (hφ : φ ≠ 0) (hφψ : φ + ψ ≠ 0) :
    crispLeakageAvgCost q h φ ψ = ψ * h * q / (2 * (φ + ψ)) := by
  rw [crispLeakageAvgCost_def, crispNoLeakCycleTime_sub_crispDepletionTime hφ hφψ,
    crispNoLeakCycleTime_def]
  field_simp [hq, hφ, hφψ]

/-- Deterministic average total cost per unit time
`q * h / 2 + φ * s / q + ψ * q * h / (2 * (φ + ψ))` for order quantity `q`, unit holding cost `h`,
setup cost `s`, demand rate `φ`, and leakage rate `ψ`. -/
noncomputable def crispTotalCost (q h s φ ψ : ℝ) : ℝ :=
  q * h / 2 + φ * s / q + ψ * q * h / (2 * (φ + ψ))

theorem crispTotalCost_def (q h s φ ψ : ℝ) :
    crispTotalCost q h s φ ψ = q * h / 2 + φ * s / q + ψ * q * h / (2 * (φ + ψ)) := by rfl

/-- Adding the base average cost without leakage and the average additional cost due to leakage
yields `crispTotalCost q h s φ ψ` whenever `q ≠ 0`, `φ ≠ 0`, and `φ + ψ ≠ 0`. -/
theorem crispBaseAvgCost_add_crispLeakageAvgCost {q h s φ ψ : ℝ}
    (hq : q ≠ 0) (hφ : φ ≠ 0) (hφψ : φ + ψ ≠ 0) :
    crispBaseAvgCost q h s φ + crispLeakageAvgCost q h φ ψ = crispTotalCost q h s φ ψ := by
  rw [crispLeakageAvgCost_eq hq hφ hφψ, crispBaseAvgCost_def, crispTotalCost_def]
  ring

/-- When the leakage rate `ψ` is zero, `crispTotalCost q h s φ 0` reduces to the classical EOQ
average cost `crispBaseAvgCost q h s φ`. -/
@[simp, grind =]
theorem crispTotalCost_zero_leakage (q h s φ : ℝ) :
    crispTotalCost q h s φ 0 = crispBaseAvgCost q h s φ := by
  simp only [crispTotalCost_def, crispBaseAvgCost_def]
  ring

/-! ### 2. Parametric EOQ calculus on `(0, ∞)` -/

/-- Parametric economic order quantity (EOQ) objective `a * q + b / q` combining a linear term
`a * q` and a reciprocal term `b / q`. -/
noncomputable def eoqObjective (a b q : ℝ) : ℝ := a * q + b / q

theorem eoqObjective_def (a b q : ℝ) : eoqObjective a b q = a * q + b / q := by rfl

/-- Minimizer `√(b / a)` of the parametric EOQ objective `eoqObjective a b` on `(0, ∞)` for `0 < a`
and `0 < b`. -/
noncomputable def eoqMinimizer (a b : ℝ) : ℝ := Real.sqrt (b / a)

theorem eoqMinimizer_def (a b : ℝ) : eoqMinimizer a b = Real.sqrt (b / a) := by rfl

/-- Positivity of `eoqMinimizer a b` for `0 < a` and `0 < b`. -/
theorem eoqMinimizer_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < eoqMinimizer a b := by
  rw [eoqMinimizer_def]
  exact Real.sqrt_pos.mpr (div_pos hb ha)

/-- Squaring `eoqMinimizer a b` recovers `b / a` when `0 ≤ a` and `0 ≤ b`. -/
theorem sq_eoqMinimizer {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    eoqMinimizer a b ^ 2 = b / a := by
  rw [eoqMinimizer_def]
  exact Real.sq_sqrt (div_nonneg hb ha)

/-- Value `2 * √(a * b)` of `eoqObjective a b` at `eoqMinimizer a b` for `0 < a` and `0 < b`. -/
theorem eoqObjective_eoqMinimizer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    eoqObjective a b (eoqMinimizer a b) = 2 * Real.sqrt (a * b) := by
  have hq : eoqMinimizer a b ≠ 0 := (eoqMinimizer_pos ha hb).ne'
  have hsq : eoqMinimizer a b ^ 2 = b / a := sq_eoqMinimizer ha.le hb.le
  have hmul : a * eoqMinimizer a b = Real.sqrt (a * b) := by
    have hpos : 0 ≤ a * eoqMinimizer a b := mul_nonneg ha.le (eoqMinimizer_pos ha hb).le
    rw [← Real.sqrt_sq hpos, mul_pow, hsq]
    congr 1
    field_simp [ha.ne']
  rw [eoqObjective_def]
  have hdiv : b / eoqMinimizer a b = a * eoqMinimizer a b := by
    rw [div_eq_iff hq]
    calc
      b = a * (b / a) := by field_simp [ha.ne']
      _ = a * eoqMinimizer a b ^ 2 := by rw [hsq]
      _ = a * eoqMinimizer a b * eoqMinimizer a b := by ring
  rw [hdiv, hmul]
  ring

/-- First derivative `a - b / q ^ 2` of `eoqObjective a b` at any `q ≠ 0`. -/
theorem hasDerivAt_eoqObjective (a b : ℝ) {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (eoqObjective a b) (a - b / q ^ 2) q := by
  rw [show eoqObjective a b = fun x ↦ a * x + b * x⁻¹ from by
    ext x
    rw [eoqObjective_def, div_eq_mul_inv]]
  have h1 : HasDerivAt (fun x : ℝ ↦ a * x) (a * 1) q := (hasDerivAt_id q).const_mul a
  have h2 : HasDerivAt (fun x : ℝ ↦ b * x⁻¹) (b * -(q ^ 2)⁻¹) q :=
    (hasDerivAt_inv hq).const_mul b
  convert h1.add h2 using 1
  ring

/-- Explicit formula for `deriv (eoqObjective a b) q` at any `q ≠ 0`. -/
theorem deriv_eoqObjective (a b : ℝ) {q : ℝ} (hq : q ≠ 0) :
    deriv (eoqObjective a b) q = a - b / q ^ 2 :=
  (hasDerivAt_eoqObjective a b hq).deriv

/-- On `(0, ∞)` with `0 < a` and `0 < b`, the first derivative of `eoqObjective a b` vanishes at
`q` if and only if `q = eoqMinimizer a b`. -/
theorem deriv_eoqObjective_eq_zero_iff {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    deriv (eoqObjective a b) q = 0 ↔ q = eoqMinimizer a b := by
  rw [deriv_eoqObjective a b hq.ne', eoqMinimizer_def, sub_eq_zero, eq_comm,
    div_eq_iff (pow_ne_zero 2 hq.ne')]
  constructor
  · intro h
    have hsq : q ^ 2 = b / a := by
      rw [eq_div_iff ha.ne']
      linarith
    rw [← hsq, Real.sqrt_sq hq.le]
  · intro h
    rw [h, Real.sq_sqrt (div_nonneg hb.le ha.le)]
    field_simp [ha.ne']

/-- Second derivative `2 * b / q ^ 3` of `eoqObjective a b` at any `q ≠ 0`. -/
theorem iteratedDeriv_two_eoqObjective (a b : ℝ) {q : ℝ} (hq : q ≠ 0) :
    iteratedDeriv 2 (eoqObjective a b) q = 2 * b / q ^ 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (eoqObjective a b) =ᶠ[nhds q] fun x ↦ a - b * (x ^ 2)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hq] with x hx
    rw [deriv_eoqObjective a b hx, div_eq_mul_inv]
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun x : ℝ ↦ a - b * (x ^ 2)⁻¹) (2 * b / q ^ 3) q := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * q ^ (2 - 1)) q := hasDerivAt_pow 2 q
    have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * q ^ (2 - 1)) / (q ^ 2) ^ 2) q :=
      hpow.inv (pow_ne_zero 2 hq)
    have hsub := (hasDerivAt_const q a).sub (hinv.const_mul b)
    convert hsub using 1
    field_simp [hq]
    ring
  exact hd.deriv

/-- Strict positivity of the second derivative of `eoqObjective a b` on `(0, ∞)` when `0 < b`. -/
theorem iteratedDeriv_two_eoqObjective_pos (a : ℝ) {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    0 < iteratedDeriv 2 (eoqObjective a b) q := by
  rw [iteratedDeriv_two_eoqObjective a b hq.ne']
  positivity

/-- Strict convexity of `eoqObjective a b` on `(0, ∞)` whenever `0 < b`. -/
theorem strictConvexOn_eoqObjective (a : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictConvexOn ℝ (Set.Ioi 0) (eoqObjective a b) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ fun q hq ↦ ?_
  · intro q hq
    exact (hasDerivAt_eoqObjective a b (Set.mem_Ioi.mp hq).ne').continuousAt.continuousWithinAt
  · rw [← iteratedDeriv_eq_iterate]
    exact iteratedDeriv_two_eoqObjective_pos a hb hq

/-- Algebraic completion-of-the-square identity expressing the optimality gap of `eoqObjective a b`
above `2 * √(a * b)` as `a * (q - eoqMinimizer a b) ^ 2 / q` for `0 < a`, `0 ≤ b`, and `q ≠ 0`. -/
theorem eoqObjective_sub_min_eq_sq {a b q : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hq : q ≠ 0) :
    eoqObjective a b q - 2 * Real.sqrt (a * b) = a * (q - eoqMinimizer a b) ^ 2 / q := by
  have hsq : eoqMinimizer a b ^ 2 = b / a := sq_eoqMinimizer ha.le hb
  have hmul : a * eoqMinimizer a b = Real.sqrt (a * b) := by
    have hpos : 0 ≤ a * eoqMinimizer a b := by
      rw [eoqMinimizer_def]
      positivity
    rw [← Real.sqrt_sq hpos, mul_pow, hsq]
    congr 1
    field_simp [ha.ne']
  rw [eoqObjective_def]
  field_simp [hq]
  calc
    a * q ^ 2 + b - q * 2 * Real.sqrt (a * b)
      = a * q ^ 2 - 2 * (a * eoqMinimizer a b) * q + a * (b / a) := by
          rw [hmul]
          field_simp [ha.ne']
          ring
    _ = a * q ^ 2 - 2 * (a * eoqMinimizer a b) * q + a * eoqMinimizer a b ^ 2 := by rw [hsq]
    _ = a * (q - eoqMinimizer a b) ^ 2 := by ring

/-- Global optimality of `eoqMinimizer a b` for `eoqObjective a b` over `(0, ∞)` when `0 < a` and
`0 < b`. -/
theorem isMinOn_eoqObjective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMinOn (eoqObjective a b) (Set.Ioi 0) (eoqMinimizer a b) := by
  intro q hq
  have hq_pos : 0 < q := Set.mem_Ioi.mp hq
  rw [Set.mem_ofPred_eq, eoqObjective_eoqMinimizer ha hb]
  have hgap := eoqObjective_sub_min_eq_sq ha hb.le hq_pos.ne'
  have hnonneg : 0 ≤ a * (q - eoqMinimizer a b) ^ 2 / q := by positivity
  linarith

/-- On `(0, ∞)` with `0 < a` and `0 < b`, `eoqObjective a b q` attains the minimum value
`2 * √(a * b)` if and only if `q = eoqMinimizer a b`. -/
theorem eoqObjective_eq_min_iff {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    eoqObjective a b q = 2 * Real.sqrt (a * b) ↔ q = eoqMinimizer a b := by
  rw [← sub_eq_zero, eoqObjective_sub_min_eq_sq ha hb.le hq.ne', div_eq_zero_iff,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (Or.inr h)⟩
  rcases h with (ha0 | hq_eq) | hq0
  · exact absurd ha0 ha.ne'
  · exact hq_eq
  · exact absurd hq0 hq.ne'

/-! ### 3. Crisp optimal order quantity, minimum total cost, and numerical benchmark -/

/-- Optimal order quantity `√(2 * s * φ / (h * (1 + ψ / (φ + ψ))))` minimizing the deterministic
leakage inventory cost `crispTotalCost` on `(0, ∞)`. -/
noncomputable def crispOptOrderQty (h s φ ψ : ℝ) : ℝ :=
  Real.sqrt (2 * s * φ / (h * (1 + ψ / (φ + ψ))))

theorem crispOptOrderQty_def (h s φ ψ : ℝ) :
    crispOptOrderQty h s φ ψ = Real.sqrt (2 * s * φ / (h * (1 + ψ / (φ + ψ)))) := by rfl

/-- Minimum average total cost per unit time `crispTotalCost (crispOptOrderQty h s φ ψ) h s φ ψ` in
the deterministic leakage inventory model. -/
noncomputable def crispMinTotalCost (h s φ ψ : ℝ) : ℝ :=
  crispTotalCost (crispOptOrderQty h s φ ψ) h s φ ψ

theorem crispMinTotalCost_def (h s φ ψ : ℝ) :
    crispMinTotalCost h s φ ψ = crispTotalCost (crispOptOrderQty h s φ ψ) h s φ ψ := by rfl

/-- Representation of `crispTotalCost q h s φ ψ` as an instance of `eoqObjective` with linear
coefficient `h * (1 + ψ / (φ + ψ)) / 2` and reciprocal coefficient `s * φ`. -/
theorem crispTotalCost_eq_eoqObjective (q h s φ ψ : ℝ) :
    crispTotalCost q h s φ ψ = eoqObjective (h * (1 + ψ / (φ + ψ)) / 2) (s * φ) q := by
  simp only [crispTotalCost_def, eoqObjective_def, div_eq_mul_inv, mul_inv]
  ring

/-- Identification of `crispOptOrderQty h s φ ψ` with `eoqMinimizer` for linear coefficient
`h * (1 + ψ / (φ + ψ)) / 2` and reciprocal coefficient `s * φ`. -/
theorem crispOptOrderQty_eq_eoqMinimizer (h s φ ψ : ℝ) :
    crispOptOrderQty h s φ ψ = eoqMinimizer (h * (1 + ψ / (φ + ψ)) / 2) (s * φ) := by
  rw [crispOptOrderQty_def, eoqMinimizer_def]
  congr 1
  rw [div_div_eq_mul_div]
  ring

private lemma crispTotalCost_fun_eq_eoqObjective (h s φ ψ : ℝ) :
    (fun q ↦ crispTotalCost q h s φ ψ) =
      eoqObjective (h * (1 + ψ / (φ + ψ)) / 2) (s * φ) := by
  ext q
  exact crispTotalCost_eq_eoqObjective q h s φ ψ

private lemma crispLinearCoeff_pos {h φ ψ : ℝ} (hh : 0 < h) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    0 < h * (1 + ψ / (φ + ψ)) / 2 := by
  have hφψ : 0 < φ + ψ := by linarith
  have hfrac : 0 ≤ ψ / (φ + ψ) := div_nonneg hψ hφψ.le
  positivity

/-- Strict positivity of `crispOptOrderQty h s φ ψ` when `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`. -/
theorem crispOptOrderQty_pos {h s φ ψ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    0 < crispOptOrderQty h s φ ψ := by
  rw [crispOptOrderQty_eq_eoqMinimizer]
  exact eoqMinimizer_pos (crispLinearCoeff_pos hh hφ hψ) (mul_pos hs hφ)

/-- Closed-form square-root formula `√(2 * s * φ * h * (1 + ψ / (φ + ψ)))` for
`crispMinTotalCost h s φ ψ` when `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`. -/
theorem crispMinTotalCost_eq_sqrt {h s φ ψ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    crispMinTotalCost h s φ ψ = Real.sqrt (2 * s * φ * h * (1 + ψ / (φ + ψ))) := by
  rw [crispMinTotalCost_def, crispTotalCost_eq_eoqObjective, crispOptOrderQty_eq_eoqMinimizer,
    eoqObjective_eoqMinimizer (crispLinearCoeff_pos hh hφ hψ) (mul_pos hs hφ)]
  have h2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by positivity)).symm
  nth_rw 1 [h2]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Strict positivity of `crispMinTotalCost h s φ ψ` when `0 < h`, `0 < s`, `0 < φ`, and
`0 ≤ ψ`. -/
theorem crispMinTotalCost_pos {h s φ ψ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    0 < crispMinTotalCost h s φ ψ := by
  rw [crispMinTotalCost_eq_sqrt hh hs hφ hψ]
  have hφψ : 0 < φ + ψ := by linarith
  have hfrac : 0 ≤ ψ / (φ + ψ) := div_nonneg hψ hφψ.le
  exact Real.sqrt_pos.mpr (by positivity)

/-- First derivative of `q ↦ crispTotalCost q h s φ ψ` at any `q ≠ 0`. -/
theorem hasDerivAt_crispTotalCost (h s φ ψ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (fun q ↦ crispTotalCost q h s φ ψ)
      (h / 2 - φ * s / q ^ 2 + ψ * h / (2 * (φ + ψ))) q := by
  rw [crispTotalCost_fun_eq_eoqObjective]
  convert hasDerivAt_eoqObjective (h * (1 + ψ / (φ + ψ)) / 2) (s * φ) hq using 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- On `(0, ∞)` under `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`, the first derivative of
`q ↦ crispTotalCost q h s φ ψ` vanishes at `q` if and only if `q = crispOptOrderQty h s φ ψ`. -/
theorem deriv_crispTotalCost_eq_zero_iff {h s φ ψ q : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) (hq : 0 < q) :
    deriv (fun q ↦ crispTotalCost q h s φ ψ) q = 0 ↔ q = crispOptOrderQty h s φ ψ := by
  rw [crispTotalCost_fun_eq_eoqObjective, crispOptOrderQty_eq_eoqMinimizer]
  exact deriv_eoqObjective_eq_zero_iff (crispLinearCoeff_pos hh hφ hψ) (mul_pos hs hφ) hq

/-- Second derivative `2 * s * φ / q ^ 3` of `q ↦ crispTotalCost q h s φ ψ` at any `q ≠ 0`. -/
theorem iteratedDeriv_two_crispTotalCost (h s φ ψ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    iteratedDeriv 2 (fun q ↦ crispTotalCost q h s φ ψ) q = 2 * s * φ / q ^ 3 := by
  rw [crispTotalCost_fun_eq_eoqObjective, iteratedDeriv_two_eoqObjective _ _ hq]
  ring

/-- Strict positivity of the second derivative of `q ↦ crispTotalCost q h s φ ψ` on `(0, ∞)` when
`0 < s` and `0 < φ`. -/
theorem iteratedDeriv_two_crispTotalCost_pos (h ψ : ℝ) {s φ q : ℝ}
    (hs : 0 < s) (hφ : 0 < φ) (hq : 0 < q) :
    0 < iteratedDeriv 2 (fun q ↦ crispTotalCost q h s φ ψ) q := by
  rw [iteratedDeriv_two_crispTotalCost h s φ ψ hq.ne']
  positivity

/-- Strict convexity of `q ↦ crispTotalCost q h s φ ψ` on `(0, ∞)` when `0 < s` and `0 < φ`. -/
theorem strictConvexOn_crispTotalCost (h ψ : ℝ) {s φ : ℝ} (hs : 0 < s) (hφ : 0 < φ) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun q ↦ crispTotalCost q h s φ ψ) := by
  rw [crispTotalCost_fun_eq_eoqObjective]
  exact strictConvexOn_eoqObjective _ (mul_pos hs hφ)

/-- Global optimality of `crispOptOrderQty h s φ ψ` for `q ↦ crispTotalCost q h s φ ψ` on `(0, ∞)`
when `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`. -/
theorem isMinOn_crispTotalCost {h s φ ψ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    IsMinOn (fun q ↦ crispTotalCost q h s φ ψ) (Set.Ioi 0) (crispOptOrderQty h s φ ψ) := by
  rw [crispTotalCost_fun_eq_eoqObjective, crispOptOrderQty_eq_eoqMinimizer]
  exact isMinOn_eoqObjective (crispLinearCoeff_pos hh hφ hψ) (mul_pos hs hφ)

/-- Lower bound `crispMinTotalCost h s φ ψ ≤ crispTotalCost q h s φ ψ` for every `0 < q` when
`0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`. -/
theorem crispMinTotalCost_le {h s φ ψ q : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) (hq : 0 < q) :
    crispMinTotalCost h s φ ψ ≤ crispTotalCost q h s φ ψ := by
  rw [crispMinTotalCost_def]
  exact isMinOn_crispTotalCost hh hs hφ hψ hq

/-- Uniqueness of the crisp optimal order quantity on `(0, ∞)`: under `0 < h`, `0 < s`, `0 < φ`,
and `0 ≤ ψ`, `crispTotalCost q h s φ ψ = crispMinTotalCost h s φ ψ` holds if and only if
`q = crispOptOrderQty h s φ ψ`. -/
theorem crispTotalCost_eq_crispMinTotalCost_iff {h s φ ψ q : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) (hq : 0 < q) :
    crispTotalCost q h s φ ψ = crispMinTotalCost h s φ ψ ↔ q = crispOptOrderQty h s φ ψ := by
  rw [crispMinTotalCost_def, crispTotalCost_eq_eoqObjective, crispTotalCost_eq_eoqObjective,
    crispOptOrderQty_eq_eoqMinimizer,
    eoqObjective_eoqMinimizer (crispLinearCoeff_pos hh hφ hψ) (mul_pos hs hφ)]
  exact eoqObjective_eq_min_iff (crispLinearCoeff_pos hh hφ hψ) (mul_pos hs hφ) hq

/-- Tight integer enclosure `108 < crispOptOrderQty 10 100 600 10 < 109` for the crisp optimal
order quantity at `h = 10`, `s = 100`, `φ = 600`, and `ψ = 10`. -/
theorem crispOptOrderQty_benchmark_bounds :
    108 < crispOptOrderQty 10 100 600 10 ∧ crispOptOrderQty 10 100 600 10 < 109 := by
  rw [crispOptOrderQty_def]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Tight integer enclosure `1104 < crispMinTotalCost 10 100 600 10 < 1105` for the crisp minimum
average total cost at `h = 10`, `s = 100`, `φ = 600`, and `ψ = 10`. -/
theorem crispMinTotalCost_benchmark_bounds :
    1104 < crispMinTotalCost 10 100 600 10 ∧ crispMinTotalCost 10 100 600 10 < 1105 := by
  rw [crispMinTotalCost_eq_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end Papers.arxiv_2202_09286.Optimization
