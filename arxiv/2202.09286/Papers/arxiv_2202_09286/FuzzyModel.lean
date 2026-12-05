module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huidrom Malemnganbi and M. Kuber Singh,
"Leakage Inventory Model without shortages under fuzzy parameters", arXiv:2202.09286 (v1),
https://arxiv.org/abs/2202.09286. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_09286.CrispModel
public import Papers.arxiv_2202_09286.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fuzzy Leakage Inventory Model Without Shortages

Formalization of the fuzzy leakage inventory model without shortages, its Yao–Wu signed-distance
defuzzification, its economic order quantity (EOQ) optimization, and its vanishing-fuzziness limit
recovering the deterministic model from Huidrom Malemnganbi and M. Kuber Singh, *Leakage Inventory
Model without shortages under fuzzy parameters* (`arXiv:2202.09286v1`).

## Main declarations

- **Fuzzy demand rate, leakage rate, combined outflow rate, and leakage ratio**:
  - `Optimization.fuzzyDemandRate`, `Optimization.fuzzyLeakageRate`,
    `Optimization.fuzzyTotalDemandLeakage`, `Optimization.fuzzyTotalDemandLeakage_eq_triangular`.
  - `Optimization.isContinuousIntervalFuzzySet_fuzzyDemandRate`,
    `Optimization.isContinuousIntervalFuzzySet_fuzzyLeakageRate`,
    `Optimization.isContinuousIntervalFuzzySet_fuzzyTotalDemandLeakage`.
  - `Optimization.cutLower_fuzzyDemandRate`, `Optimization.cutUpper_fuzzyDemandRate`,
    `Optimization.cutLower_fuzzyLeakageRate`, `Optimization.cutUpper_fuzzyLeakageRate`,
    `Optimization.cutLower_fuzzyTotalDemandLeakage`,
    `Optimization.cutUpper_fuzzyTotalDemandLeakage`,
    `Optimization.cutLower_fuzzyLeakageRate_pos`,
    `Optimization.cutLower_fuzzyTotalDemandLeakage_pos`,
    `Optimization.cutLower_lt_cutUpper_fuzzyTotalDemandLeakage`.
  - `Optimization.fuzzyLeakageRatio`,
    `Optimization.isContinuousIntervalFuzzySet_fuzzyLeakageRatio`,
    `Optimization.cutLower_fuzzyLeakageRatio`, `Optimization.cutUpper_fuzzyLeakageRatio`,
    `Optimization.cutLower_fuzzyLeakageRatio_pos`, `Optimization.cutUpper_fuzzyLeakageRatio_pos`.
- **Fuzzy total cost and signed-distance defuzzification**:
  - `Optimization.fuzzyTotalCost`, `Optimization.isContinuousIntervalFuzzySet_fuzzyTotalCost`,
    `Optimization.defuzzTotalCost`, `Optimization.defuzzTotalCost_eq_signedDist_sum`.
  - `Optimization.defuzzDemandRate`, `Optimization.signedDist_fuzzyDemandRate`,
    `Optimization.defuzzDemandRate_pos`.
  - `Optimization.defuzzLeakageRatio`, `Optimization.leakageRatioIntegrand`,
    `Optimization.signedDist_fuzzyLeakageRatio_eq_integral`,
    `Optimization.defuzzLeakageRatio_eq_integral`,
    `Optimization.signedDist_fuzzyLeakageRatio_eq`,
    `Optimization.signedDist_fuzzyLeakageRatio_pos`,
    `Optimization.defuzzLeakageRatio_pos`, `Optimization.defuzzTotalCost_eq`.
- **Optimal order quantity, minimum total cost, convexity, and vanishing-fuzziness limit**:
  - `Optimization.fuzzyOptOrderQty`, `Optimization.fuzzyMinTotalCost`,
    `Optimization.defuzzTotalCost_eq_eoqObjective`,
    `Optimization.fuzzyOptOrderQty_eq_eoqMinimizer`, `Optimization.fuzzyOptOrderQty_pos`.
  - `Optimization.hasDerivAt_defuzzTotalCost`, `Optimization.deriv_defuzzTotalCost`,
    `Optimization.deriv_defuzzTotalCost_eq_zero_iff`,
    `Optimization.iteratedDeriv_two_defuzzTotalCost`,
    `Optimization.iteratedDeriv_two_defuzzTotalCost_pos`,
    `Optimization.strictConvexOn_defuzzTotalCost`.
  - `Optimization.fuzzyMinTotalCost_eq`, `Optimization.fuzzyMinTotalCost_eq_sqrt`,
    `Optimization.fuzzyMinTotalCost_pos`, `Optimization.isMinOn_defuzzTotalCost`,
    `Optimization.fuzzyMinTotalCost_le`,
    `Optimization.defuzzTotalCost_eq_fuzzyMinTotalCost_iff`.
  - `Optimization.defuzzDemandRate_same`, `Optimization.tendsto_defuzzDemandRate`,
    `Optimization.tendsto_defuzzLeakageRatio`, `Optimization.tendsto_fuzzyOptOrderQty`,
    `Optimization.tendsto_fuzzyMinTotalCost`.

## Source correspondence

All references are to Section 4 (`main.tex` lines 142–206) of `arXiv:2202.09286v1`:

- Triangular fuzzy demand rate `\tilde{\phi}` and leakage rate `\tilde{\psi}` (`main.tex` line 143):
  `fuzzyDemandRate`, `fuzzyLeakageRate`, `isContinuousIntervalFuzzySet_fuzzyDemandRate`,
  `isContinuousIntervalFuzzySet_fuzzyLeakageRate`.
- Equation (8), fuzzy total cost `\tilde{TC}` (`main.tex` lines 145–147): `fuzzyTotalCost`,
  `isContinuousIntervalFuzzySet_fuzzyTotalCost`.
- Equation (9), signed-distance defuzzification `Z(q) = d(\tilde{TC}, \tilde{0})` (`main.tex`
  lines 148–151): `defuzzTotalCost`, `defuzzTotalCost_eq_signedDist_sum`.
- Equations (10) and (17), `d(\tilde{\phi}, \tilde{0}) = \phi + (\Delta_2 - \Delta_1) / 4`
  (`main.tex` lines 152–154, 191): `defuzzDemandRate`, `signedDist_fuzzyDemandRate`,
  `defuzzDemandRate_pos`.
- Combined fuzzy outflow rate `\tilde{\eta} = \tilde{\phi} + \tilde{\psi}`, Equations (11) and (12)
  for `\Delta_5 = \Delta_1 + \Delta_3` and `\Delta_6 = \Delta_2 + \Delta_4`, and `\alpha`-cut
  endpoints `\psi_L(\alpha)`, `\psi_U(\alpha)`, `\eta_L(\alpha)`, `\eta_U(\alpha)` (`main.tex`
  lines 155–170): `fuzzyTotalDemandLeakage`, `fuzzyTotalDemandLeakage_eq_triangular`,
  `isContinuousIntervalFuzzySet_fuzzyTotalDemandLeakage`, `cutLower_fuzzyLeakageRate`,
  `cutUpper_fuzzyLeakageRate`, `cutLower_fuzzyTotalDemandLeakage`,
  `cutUpper_fuzzyTotalDemandLeakage`, `cutLower_fuzzyLeakageRate_pos`,
  `cutLower_fuzzyTotalDemandLeakage_pos`, `cutLower_lt_cutUpper_fuzzyTotalDemandLeakage`.
- Equations (13) and (14), `\alpha`-cut endpoints of `\tilde{\psi} / (\tilde{\phi} + \tilde{\psi})`
  (`main.tex` lines 171–176): `fuzzyLeakageRatio`,
  `isContinuousIntervalFuzzySet_fuzzyLeakageRatio`, `cutLower_fuzzyLeakageRatio`,
  `cutUpper_fuzzyLeakageRatio`.
- Equations (15) and (18), closed-form signed distance `\zeta` of
  `\tilde{\psi} / (\tilde{\phi} + \tilde{\psi})` and strict positivity (`main.tex` lines 177–185,
  192): `leakageRatioIntegrand`, `defuzzLeakageRatio`, `signedDist_fuzzyLeakageRatio_eq_integral`,
  `defuzzLeakageRatio_eq_integral`, `signedDist_fuzzyLeakageRatio_eq`,
  `cutLower_fuzzyLeakageRatio_pos`, `cutUpper_fuzzyLeakageRatio_pos`,
  `signedDist_fuzzyLeakageRatio_pos`, `defuzzLeakageRatio_pos`.
- Equation (16), closed-form defuzzified cost `Z(q)` (`main.tex` lines 186–189):
  `defuzzTotalCost_eq`.
- First- and second-order optimality conditions, Equation (19) for `q^*`, and Equation (20) for
  `Z^*` (`main.tex` lines 194–206): `fuzzyOptOrderQty`, `fuzzyMinTotalCost`,
  `defuzzTotalCost_eq_eoqObjective`, `fuzzyOptOrderQty_eq_eoqMinimizer`, `fuzzyOptOrderQty_pos`,
  `hasDerivAt_defuzzTotalCost`, `deriv_defuzzTotalCost`, `deriv_defuzzTotalCost_eq_zero_iff`,
  `iteratedDeriv_two_defuzzTotalCost`, `iteratedDeriv_two_defuzzTotalCost_pos`,
  `strictConvexOn_defuzzTotalCost`, `fuzzyMinTotalCost_eq`, `fuzzyMinTotalCost_eq_sqrt`,
  `fuzzyMinTotalCost_pos`, `isMinOn_defuzzTotalCost`, `fuzzyMinTotalCost_le`,
  `defuzzTotalCost_eq_fuzzyMinTotalCost_iff`.
-/

public section

namespace Papers.arxiv_2202_09286.Optimization

/-! ### 1. Fuzzy demand rate, leakage rate, combined outflow rate, and leakage ratio -/

/-- Triangular fuzzy demand rate with support `[φ - Δ₁, φ + Δ₂]` and mode `φ`. -/
noncomputable def fuzzyDemandRate (φ Δ₁ Δ₂ : ℝ) : ℝ → ℝ :=
  _root_.FuzzySet.triangularMembership (φ - Δ₁) φ (φ + Δ₂)

theorem fuzzyDemandRate_def (φ Δ₁ Δ₂ : ℝ) :
    fuzzyDemandRate φ Δ₁ Δ₂ = _root_.FuzzySet.triangularMembership (φ - Δ₁) φ (φ + Δ₂) := by rfl

/-- Triangular fuzzy leakage rate with support `[ψ - Δ₃, ψ + Δ₄]` and mode `ψ`. -/
noncomputable def fuzzyLeakageRate (ψ Δ₃ Δ₄ : ℝ) : ℝ → ℝ :=
  _root_.FuzzySet.triangularMembership (ψ - Δ₃) ψ (ψ + Δ₄)

theorem fuzzyLeakageRate_def (ψ Δ₃ Δ₄ : ℝ) :
    fuzzyLeakageRate ψ Δ₃ Δ₄ = _root_.FuzzySet.triangularMembership (ψ - Δ₃) ψ (ψ + Δ₄) := by rfl

/-- Combined fuzzy demand-plus-leakage outflow rate defined as the Minkowski-cut sum of
`fuzzyDemandRate φ Δ₁ Δ₂` and `fuzzyLeakageRate ψ Δ₃ Δ₄`. -/
noncomputable def fuzzyTotalDemandLeakage (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ → ℝ :=
  FuzzySet.fuzzyAdd (fuzzyDemandRate φ Δ₁ Δ₂) (fuzzyLeakageRate ψ Δ₃ Δ₄)

theorem fuzzyTotalDemandLeakage_def (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      FuzzySet.fuzzyAdd (fuzzyDemandRate φ Δ₁ Δ₂) (fuzzyLeakageRate ψ Δ₃ Δ₄) := by rfl

/-- When `0 < Δ₁`, `0 < Δ₂`, `0 < Δ₃`, and `0 < Δ₄`, `fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄` is
the triangular fuzzy number with mode `φ + ψ`, left spread `Δ₁ + Δ₃`, and right spread `Δ₂ + Δ₄`. -/
theorem fuzzyTotalDemandLeakage_eq_triangular {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄) :
    fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      _root_.FuzzySet.triangularMembership
        ((φ + ψ) - (Δ₁ + Δ₃)) (φ + ψ) ((φ + ψ) + (Δ₂ + Δ₄)) := by
  rw [fuzzyTotalDemandLeakage_def, fuzzyDemandRate_def, fuzzyLeakageRate_def,
    FuzzySet.fuzzyAdd_triangularMembership (by linarith) (by linarith) (by linarith) (by linarith)]
  congr 1 <;> ring

/-- For `0 < Δ₁` and `0 < Δ₂`, `fuzzyDemandRate φ Δ₁ Δ₂` belongs to
`FuzzySet.IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyDemandRate (φ : ℝ) {Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    FuzzySet.IsContinuousIntervalFuzzySet (fuzzyDemandRate φ Δ₁ Δ₂) := by
  rw [fuzzyDemandRate_def]
  exact FuzzySet.isContinuousIntervalFuzzySet_triangularMembership (by linarith) (by linarith)

/-- For `0 < Δ₃` and `0 < Δ₄`, `fuzzyLeakageRate ψ Δ₃ Δ₄` belongs to
`FuzzySet.IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyLeakageRate (ψ : ℝ) {Δ₃ Δ₄ : ℝ}
    (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄) :
    FuzzySet.IsContinuousIntervalFuzzySet (fuzzyLeakageRate ψ Δ₃ Δ₄) := by
  rw [fuzzyLeakageRate_def]
  exact FuzzySet.isContinuousIntervalFuzzySet_triangularMembership (by linarith) (by linarith)

/-- For positive spreads `Δ₁, Δ₂, Δ₃, Δ₄`, `fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄` belongs to
`FuzzySet.IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyTotalDemandLeakage (φ ψ : ℝ) {Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄) :
    FuzzySet.IsContinuousIntervalFuzzySet (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by
  rw [fuzzyTotalDemandLeakage_def]
  exact FuzzySet.isContinuousIntervalFuzzySet_fuzzyAdd
    (isContinuousIntervalFuzzySet_fuzzyDemandRate φ hΔ₁ hΔ₂)
    (isContinuousIntervalFuzzySet_fuzzyLeakageRate ψ hΔ₃ hΔ₄)

/-- Lower `α`-cut endpoint `(φ - Δ₁) + Δ₁ * α` of `fuzzyDemandRate φ Δ₁ Δ₂` for `α ∈ [0, 1]`. -/
theorem cutLower_fuzzyDemandRate {φ Δ₁ Δ₂ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutLower (fuzzyDemandRate φ Δ₁ Δ₂) α = (φ - Δ₁) + Δ₁ * α := by
  rw [fuzzyDemandRate_def,
    FuzzySet.cutLower_triangularMembership (by linarith) (by linarith) hα]
  ring

/-- Upper `α`-cut endpoint `(φ + Δ₂) - Δ₂ * α` of `fuzzyDemandRate φ Δ₁ Δ₂` for `α ∈ [0, 1]`. -/
theorem cutUpper_fuzzyDemandRate {φ Δ₁ Δ₂ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutUpper (fuzzyDemandRate φ Δ₁ Δ₂) α = (φ + Δ₂) - Δ₂ * α := by
  rw [fuzzyDemandRate_def,
    FuzzySet.cutUpper_triangularMembership (by linarith) (by linarith) hα]
  ring

/-- Lower `α`-cut endpoint `(ψ - Δ₃) + Δ₃ * α` of `fuzzyLeakageRate ψ Δ₃ Δ₄` for `α ∈ [0, 1]`. -/
theorem cutLower_fuzzyLeakageRate {ψ Δ₃ Δ₄ α : ℝ}
    (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutLower (fuzzyLeakageRate ψ Δ₃ Δ₄) α = (ψ - Δ₃) + Δ₃ * α := by
  rw [fuzzyLeakageRate_def,
    FuzzySet.cutLower_triangularMembership (by linarith) (by linarith) hα]
  ring

/-- Upper `α`-cut endpoint `(ψ + Δ₄) - Δ₄ * α` of `fuzzyLeakageRate ψ Δ₃ Δ₄` for `α ∈ [0, 1]`. -/
theorem cutUpper_fuzzyLeakageRate {ψ Δ₃ Δ₄ α : ℝ}
    (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutUpper (fuzzyLeakageRate ψ Δ₃ Δ₄) α = (ψ + Δ₄) - Δ₄ * α := by
  rw [fuzzyLeakageRate_def,
    FuzzySet.cutUpper_triangularMembership (by linarith) (by linarith) hα]
  ring

/-- Lower `α`-cut endpoint `((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α` of
`fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄` for `α ∈ [0, 1]`. -/
theorem cutLower_fuzzyTotalDemandLeakage {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutLower (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α =
      ((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α := by
  rw [fuzzyTotalDemandLeakage_eq_triangular hΔ₁ hΔ₂ hΔ₃ hΔ₄,
    FuzzySet.cutLower_triangularMembership (by linarith) (by linarith) hα]
  ring

/-- Upper `α`-cut endpoint `((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α` of
`fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄` for `α ∈ [0, 1]`. -/
theorem cutUpper_fuzzyTotalDemandLeakage {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutUpper (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α =
      ((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α := by
  rw [fuzzyTotalDemandLeakage_eq_triangular hΔ₁ hΔ₂ hΔ₃ hΔ₄,
    FuzzySet.cutUpper_triangularMembership (by linarith) (by linarith) hα]
  ring

/-- Strict positivity of `FuzzySet.cutLower (fuzzyLeakageRate ψ Δ₃ Δ₄) α` on `[0, 1]` when
`0 < Δ₃ < ψ` and `0 < Δ₄`. -/
theorem cutLower_fuzzyLeakageRate_pos {ψ Δ₃ Δ₄ α : ℝ}
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 < FuzzySet.cutLower (fuzzyLeakageRate ψ Δ₃ Δ₄) α := by
  rw [cutLower_fuzzyLeakageRate hΔ₃ hΔ₄ hα]
  nlinarith [hα.1]

/-- Strict positivity of `FuzzySet.cutLower (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α` on
`[0, 1]` when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem cutLower_fuzzyTotalDemandLeakage_pos {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 < FuzzySet.cutLower (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α := by
  rw [cutLower_fuzzyTotalDemandLeakage hΔ₁ hΔ₂ hΔ₃ hΔ₄ hα]
  nlinarith [hα.1]

/-- On the half-open interval `[0, 1)`, the lower `α`-cut endpoint of
`fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄` is strictly less than the upper `α`-cut endpoint for
positive spreads `Δ₁, Δ₂, Δ₃, Δ₄`. -/
theorem cutLower_lt_cutUpper_fuzzyTotalDemandLeakage {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    FuzzySet.cutLower (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α <
      FuzzySet.cutUpper (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α := by
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
  rw [cutLower_fuzzyTotalDemandLeakage hΔ₁ hΔ₂ hΔ₃ hΔ₄ hα_Icc,
    cutUpper_fuzzyTotalDemandLeakage hΔ₁ hΔ₂ hΔ₃ hΔ₄ hα_Icc]
  nlinarith [hα.2]

/-- Fuzzy ratio of leakage rate to combined demand-plus-leakage rate, defined via Minkowski-cut
division `FuzzySet.fuzzyDiv`. -/
noncomputable def fuzzyLeakageRatio (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ → ℝ :=
  FuzzySet.fuzzyDiv (fuzzyLeakageRate ψ Δ₃ Δ₄) (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄)

theorem fuzzyLeakageRatio_def (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      FuzzySet.fuzzyDiv (fuzzyLeakageRate ψ Δ₃ Δ₄)
        (fuzzyTotalDemandLeakage φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by rfl

/-- When `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`, `fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄`
belongs to `FuzzySet.IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyLeakageRatio {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    FuzzySet.IsContinuousIntervalFuzzySet (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by
  rw [fuzzyLeakageRatio_def]
  exact FuzzySet.isContinuousIntervalFuzzySet_fuzzyDiv
    (isContinuousIntervalFuzzySet_fuzzyLeakageRate ψ hΔ₃ hΔ₄)
    (isContinuousIntervalFuzzySet_fuzzyTotalDemandLeakage φ ψ hΔ₁ hΔ₂ hΔ₃ hΔ₄)
    (fun _ hα ↦ (cutLower_fuzzyLeakageRate_pos hΔ₃ hψ hΔ₄ hα).le)
    (fun _ hα ↦ cutLower_fuzzyTotalDemandLeakage_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hα)

/-- Lower `α`-cut endpoint of `fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` on `[0, 1]` when `0 < Δ₁ < φ`,
`0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem cutLower_fuzzyLeakageRatio {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutLower (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α =
      ((ψ - Δ₃) + Δ₃ * α) / (((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α) := by
  rw [fuzzyLeakageRatio_def,
    FuzzySet.cutLower_fuzzyDiv
      (isContinuousIntervalFuzzySet_fuzzyLeakageRate ψ hΔ₃ hΔ₄)
      (isContinuousIntervalFuzzySet_fuzzyTotalDemandLeakage φ ψ hΔ₁ hΔ₂ hΔ₃ hΔ₄)
      (fun _ hβ ↦ (cutLower_fuzzyLeakageRate_pos hΔ₃ hψ hΔ₄ hβ).le)
      (fun _ hβ ↦ cutLower_fuzzyTotalDemandLeakage_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hβ) hα,
    cutLower_fuzzyLeakageRate hΔ₃ hΔ₄ hα,
    cutUpper_fuzzyTotalDemandLeakage hΔ₁ hΔ₂ hΔ₃ hΔ₄ hα]

/-- Upper `α`-cut endpoint of `fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` on `[0, 1]` when `0 < Δ₁ < φ`,
`0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem cutUpper_fuzzyLeakageRatio {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.cutUpper (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α =
      ((ψ + Δ₄) - Δ₄ * α) / (((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α) := by
  rw [fuzzyLeakageRatio_def,
    FuzzySet.cutUpper_fuzzyDiv
      (isContinuousIntervalFuzzySet_fuzzyLeakageRate ψ hΔ₃ hΔ₄)
      (isContinuousIntervalFuzzySet_fuzzyTotalDemandLeakage φ ψ hΔ₁ hΔ₂ hΔ₃ hΔ₄)
      (fun _ hβ ↦ (cutLower_fuzzyLeakageRate_pos hΔ₃ hψ hΔ₄ hβ).le)
      (fun _ hβ ↦ cutLower_fuzzyTotalDemandLeakage_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hβ) hα,
    cutUpper_fuzzyLeakageRate hΔ₃ hΔ₄ hα,
    cutLower_fuzzyTotalDemandLeakage hΔ₁ hΔ₂ hΔ₃ hΔ₄ hα]

/-- Strict positivity of the lower `α`-cut endpoint of `fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` on
`[0, 1]` when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem cutLower_fuzzyLeakageRatio_pos {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 < FuzzySet.cutLower (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α := by
  rw [cutLower_fuzzyLeakageRatio hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hα]
  exact div_pos (by nlinarith [hα.1]) (by nlinarith [hα.2])

/-- Strict positivity of the upper `α`-cut endpoint of `fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` on
`[0, 1]` when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem cutUpper_fuzzyLeakageRatio_pos {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 < FuzzySet.cutUpper (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) α := by
  rw [cutUpper_fuzzyLeakageRatio hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hα]
  exact div_pos (by nlinarith [hα.2]) (by nlinarith [hα.1])

/-! ### 2. Fuzzy total cost set and signed-distance defuzzified total cost -/

/-- Fuzzy average total cost per unit time for order quantity `q`, unit holding cost `h`, setup
cost `s`, fuzzy demand rate `fuzzyDemandRate φ Δ₁ Δ₂`, and fuzzy leakage ratio
`fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄`. -/
noncomputable def fuzzyTotalCost (q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ → ℝ :=
  FuzzySet.fuzzyAdd
    (FuzzySet.fuzzyAdd
      (FuzzySet.fuzzyPoint (q * h / 2))
      (FuzzySet.fuzzySMul (s / q) (fuzzyDemandRate φ Δ₁ Δ₂)))
    (FuzzySet.fuzzySMul (q * h / 2) (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄))

theorem fuzzyTotalCost_def (q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    fuzzyTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      FuzzySet.fuzzyAdd
        (FuzzySet.fuzzyAdd
          (FuzzySet.fuzzyPoint (q * h / 2))
          (FuzzySet.fuzzySMul (s / q) (fuzzyDemandRate φ Δ₁ Δ₂)))
        (FuzzySet.fuzzySMul (q * h / 2) (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄)) := by rfl

/-- When `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`, `fuzzyTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄`
belongs to `FuzzySet.IsContinuousIntervalFuzzySet`. -/
theorem isContinuousIntervalFuzzySet_fuzzyTotalCost (q h s : ℝ) {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    FuzzySet.IsContinuousIntervalFuzzySet (fuzzyTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by
  rw [fuzzyTotalCost_def]
  exact FuzzySet.isContinuousIntervalFuzzySet_fuzzyAdd
    (FuzzySet.isContinuousIntervalFuzzySet_fuzzyAdd
      (FuzzySet.isContinuousIntervalFuzzySet_fuzzyPoint (q * h / 2))
      (FuzzySet.isContinuousIntervalFuzzySet_fuzzySMul (s / q)
        (isContinuousIntervalFuzzySet_fuzzyDemandRate φ hΔ₁ hΔ₂)))
    (FuzzySet.isContinuousIntervalFuzzySet_fuzzySMul (q * h / 2)
      (isContinuousIntervalFuzzySet_fuzzyLeakageRatio hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄))

/-- Defuzzified average total cost per unit time defined as the Yao–Wu signed distance of
`fuzzyTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` to `FuzzySet.fuzzyZero`. -/
noncomputable def defuzzTotalCost (q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ :=
  FuzzySet.signedDist (fuzzyTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄)

theorem defuzzTotalCost_def (q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      FuzzySet.signedDist (fuzzyTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by rfl

/-- Decomposition of `defuzzTotalCost` into a linear combination of the signed distances of
`fuzzyDemandRate` and `fuzzyLeakageRatio` when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and
`0 < Δ₄`. -/
theorem defuzzTotalCost_eq_signedDist_sum {q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      q * h / 2 + (s / q) * FuzzySet.signedDist (fuzzyDemandRate φ Δ₁ Δ₂) +
        (q * h / 2) * FuzzySet.signedDist (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by
  have hpt := FuzzySet.isContinuousIntervalFuzzySet_fuzzyPoint (q * h / 2)
  have hdem := isContinuousIntervalFuzzySet_fuzzyDemandRate φ hΔ₁ hΔ₂
  have hrat := isContinuousIntervalFuzzySet_fuzzyLeakageRatio hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  have hsdem := FuzzySet.isContinuousIntervalFuzzySet_fuzzySMul (s / q) hdem
  have hsrat := FuzzySet.isContinuousIntervalFuzzySet_fuzzySMul (q * h / 2) hrat
  rw [defuzzTotalCost_def, fuzzyTotalCost_def,
    FuzzySet.signedDist_fuzzyAdd (FuzzySet.isContinuousIntervalFuzzySet_fuzzyAdd hpt hsdem) hsrat,
    FuzzySet.signedDist_fuzzyAdd hpt hsdem,
    FuzzySet.signedDist_fuzzyPoint,
    FuzzySet.signedDist_fuzzySMul (s / q) hdem,
    FuzzySet.signedDist_fuzzySMul (q * h / 2) hrat]

/-! ### 3. Closed-form signed distances of fuzzy demand rate and fuzzy leakage ratio -/

/-- Closed-form Yao–Wu signed distance `φ + (Δ₂ - Δ₁) / 4` of the triangular fuzzy demand rate. -/
noncomputable def defuzzDemandRate (φ Δ₁ Δ₂ : ℝ) : ℝ := φ + (Δ₂ - Δ₁) / 4

theorem defuzzDemandRate_def (φ Δ₁ Δ₂ : ℝ) :
    defuzzDemandRate φ Δ₁ Δ₂ = φ + (Δ₂ - Δ₁) / 4 := by rfl

/-- For `0 < Δ₁` and `0 < Δ₂`, the signed distance of `fuzzyDemandRate φ Δ₁ Δ₂` equals
`defuzzDemandRate φ Δ₁ Δ₂`. -/
theorem signedDist_fuzzyDemandRate {φ Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    FuzzySet.signedDist (fuzzyDemandRate φ Δ₁ Δ₂) = defuzzDemandRate φ Δ₁ Δ₂ := by
  rw [fuzzyDemandRate_def,
    FuzzySet.signedDist_triangularMembership (by linarith) (by linarith),
    defuzzDemandRate_def]
  ring

/-- Strict positivity of `defuzzDemandRate φ Δ₁ Δ₂` when `0 < Δ₁ < φ` and `0 < Δ₂`. -/
theorem defuzzDemandRate_pos {φ Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) :
    0 < defuzzDemandRate φ Δ₁ Δ₂ := by
  rw [defuzzDemandRate_def]
  linarith

/-- Closed-form logarithmic expression for the Yao–Wu signed distance of
`fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` with `η = φ + ψ`, `Δ₅ = Δ₁ + Δ₃`, and `Δ₆ = Δ₂ + Δ₄`. -/
noncomputable def defuzzLeakageRatio (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ :=
  let η := φ + ψ
  let Δ₅ := Δ₁ + Δ₃
  let Δ₆ := Δ₂ + Δ₄
  (1 / 2 : ℝ) *
    (((ψ * Δ₆ + η * Δ₃) / Δ₆ ^ 2) * Real.log ((η + Δ₆) / η) +
      ((ψ * Δ₅ + η * Δ₄) / Δ₅ ^ 2) * Real.log (η / (η - Δ₅)) -
      Δ₃ / Δ₆ - Δ₄ / Δ₅)

theorem defuzzLeakageRatio_def (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      (1 / 2 : ℝ) *
        (((ψ * (Δ₂ + Δ₄) + (φ + ψ) * Δ₃) / (Δ₂ + Δ₄) ^ 2) *
            Real.log ((φ + ψ + (Δ₂ + Δ₄)) / (φ + ψ)) +
          ((ψ * (Δ₁ + Δ₃) + (φ + ψ) * Δ₄) / (Δ₁ + Δ₃) ^ 2) *
            Real.log ((φ + ψ) / (φ + ψ - (Δ₁ + Δ₃))) -
          Δ₃ / (Δ₂ + Δ₄) - Δ₄ / (Δ₁ + Δ₃)) := by rfl

/-- Sum of the lower and upper `α`-cut rational endpoint functions of
`fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄`. -/
noncomputable def leakageRatioIntegrand (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ) : ℝ :=
  ((ψ - Δ₃) + Δ₃ * α) / (((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α) +
    ((ψ + Δ₄) - Δ₄ * α) / (((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α)

theorem leakageRatioIntegrand_def (φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α : ℝ) :
    leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α =
      ((ψ - Δ₃) + Δ₃ * α) / (((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α) +
        ((ψ + Δ₄) - Δ₄ * α) / (((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α) := by rfl

private lemma continuousOn_leakageRatioIntegrand {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    ContinuousOn (leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄) (Set.Icc 0 1) := by
  have hrew : leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      fun α ↦ ((ψ - Δ₃) + Δ₃ * α) / (((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α) +
        ((ψ + Δ₄) - Δ₄ * α) / (((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α) :=
    funext (leakageRatioIntegrand_def φ ψ Δ₁ Δ₂ Δ₃ Δ₄)
  rw [hrew]
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun α hα ↦ ?_
    exact (by nlinarith [hα.2] : 0 < ((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α).ne'
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun α hα ↦ ?_
    exact (by nlinarith [hα.1] : 0 < ((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α).ne'

/-- Integral representation `(1 / 2) * ∫ α in 0..1, leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α` for the
Yao–Wu signed distance of `fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` when `0 < Δ₁ < φ`, `0 < Δ₂`,
`0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem signedDist_fuzzyLeakageRatio_eq_integral {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    FuzzySet.signedDist (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) =
      (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α := by
  rw [FuzzySet.signedDist_def]
  congr 1
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le zero_le_one]
  intro α hα
  dsimp only
  rw [cutLower_fuzzyLeakageRatio hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hα,
    cutUpper_fuzzyLeakageRatio hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hα,
    leakageRatioIntegrand_def]

private lemma hasDerivAt_lowerRatioAntideriv {ψ η Δ₃ Δ₆ α : ℝ}
    (hΔ₆ : Δ₆ ≠ 0) (hu : (η + Δ₆) - Δ₆ * α ≠ 0) :
    HasDerivAt
      (fun x ↦ -((ψ * Δ₆ + η * Δ₃) / Δ₆ ^ 2) * Real.log ((η + Δ₆) - Δ₆ * x) - (Δ₃ / Δ₆) * x)
      (((ψ - Δ₃) + Δ₃ * α) / ((η + Δ₆) - Δ₆ * α)) α := by
  have hdu : HasDerivAt (fun x : ℝ ↦ (η + Δ₆) - Δ₆ * x) (0 - Δ₆ * 1) α :=
    (hasDerivAt_const α (η + Δ₆)).fun_sub ((hasDerivAt_id' α).const_mul Δ₆)
  have hF1 := (hdu.log hu).const_mul (-((ψ * Δ₆ + η * Δ₃) / Δ₆ ^ 2))
  have hF2 := (hasDerivAt_id' α).const_mul (Δ₃ / Δ₆)
  refine (hF1.fun_sub hF2).congr_deriv ?_
  field_simp [hΔ₆, hu]
  ring

private lemma hasDerivAt_upperRatioAntideriv {ψ η Δ₄ Δ₅ α : ℝ}
    (hΔ₅ : Δ₅ ≠ 0) (hv : (η - Δ₅) + Δ₅ * α ≠ 0) :
    HasDerivAt
      (fun x ↦ ((ψ * Δ₅ + η * Δ₄) / Δ₅ ^ 2) * Real.log ((η - Δ₅) + Δ₅ * x) - (Δ₄ / Δ₅) * x)
      (((ψ + Δ₄) - Δ₄ * α) / ((η - Δ₅) + Δ₅ * α)) α := by
  have hdv : HasDerivAt (fun x : ℝ ↦ (η - Δ₅) + Δ₅ * x) (0 + Δ₅ * 1) α :=
    (hasDerivAt_const α (η - Δ₅)).fun_add ((hasDerivAt_id' α).const_mul Δ₅)
  have hF3 := (hdv.log hv).const_mul ((ψ * Δ₅ + η * Δ₄) / Δ₅ ^ 2)
  have hF4 := (hasDerivAt_id' α).const_mul (Δ₄ / Δ₅)
  refine (hF3.fun_sub hF4).congr_deriv ?_
  field_simp [hΔ₅, hv]
  ring

/-- Evaluation of `(1 / 2) * ∫ α in 0..1, leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α` to the
closed-form logarithmic expression `defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` via the fundamental theorem
of calculus when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem defuzzLeakageRatio_eq_integral {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..1, leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α := by
  have hη : 0 < φ + ψ := by linarith
  have hΔ₅ : 0 < Δ₁ + Δ₃ := by linarith
  have hΔ₆ : 0 < Δ₂ + Δ₄ := by linarith
  have hη₅ : 0 < (φ + ψ) - (Δ₁ + Δ₃) := by linarith
  have hη₆ : 0 < (φ + ψ) + (Δ₂ + Δ₄) := by linarith
  let F : ℝ → ℝ := fun α ↦
    (-((ψ * (Δ₂ + Δ₄) + (φ + ψ) * Δ₃) / (Δ₂ + Δ₄) ^ 2) *
        Real.log (((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α) - (Δ₃ / (Δ₂ + Δ₄)) * α) +
      (((ψ * (Δ₁ + Δ₃) + (φ + ψ) * Δ₄) / (Δ₁ + Δ₃) ^ 2) *
        Real.log (((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α) - (Δ₄ / (Δ₁ + Δ₃)) * α)
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α) α := by
    rw [Set.uIcc_of_le zero_le_one]
    intro α hα
    have hu : 0 < ((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α := by nlinarith [hα.2]
    have hv : 0 < ((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α := by nlinarith [hα.1]
    rw [leakageRatioIntegrand_def]
    exact (hasDerivAt_lowerRatioAntideriv hΔ₆.ne' hu.ne').fun_add
      (hasDerivAt_upperRatioAntideriv hΔ₅.ne' hv.ne')
  have hint : IntervalIntegrable (leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄) MeasureTheory.volume 0 1 :=
    (continuousOn_leakageRatioIntegrand hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄).intervalIntegrable_of_Icc
      zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, defuzzLeakageRatio_def]
  dsimp only [F]
  have h1 : ((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * 1 = φ + ψ := by ring
  have h2 : ((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * 0 = (φ + ψ) + (Δ₂ + Δ₄) := by ring
  have h3 : ((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * 1 = φ + ψ := by ring
  have h4 : ((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * 0 = (φ + ψ) - (Δ₁ + Δ₃) := by ring
  rw [h1, h2, h3, h4, Real.log_div hη₆.ne' hη.ne', Real.log_div hη.ne' hη₅.ne']
  ring

/-- Closed-form Yao–Wu signed distance identity equating
`FuzzySet.signedDist (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄)` to `defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄`
when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem signedDist_fuzzyLeakageRatio_eq {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    FuzzySet.signedDist (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) =
      defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [signedDist_fuzzyLeakageRatio_eq_integral hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    ← defuzzLeakageRatio_eq_integral hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄]

/-- Strict positivity of `FuzzySet.signedDist (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄)` when
`0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem signedDist_fuzzyLeakageRatio_pos {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    0 < FuzzySet.signedDist (fuzzyLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) :=
  FuzzySet.signedDist_pos_of_cutLower_pos
    (isContinuousIntervalFuzzySet_fuzzyLeakageRatio hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄)
    (fun _ hα ↦ cutLower_fuzzyLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hα)

/-- Strict positivity of `defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄` when `0 < Δ₁ < φ`, `0 < Δ₂`,
`0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem defuzzLeakageRatio_pos {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    0 < defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [← signedDist_fuzzyLeakageRatio_eq hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄]
  exact signedDist_fuzzyLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄

/-- Closed-form expression for the defuzzified total cost `defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` in
terms of `defuzzDemandRate` and `defuzzLeakageRatio` when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and
`0 < Δ₄`. -/
theorem defuzzTotalCost_eq {q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      q * h / 2 + (s / q) * defuzzDemandRate φ Δ₁ Δ₂ +
        (q * h / 2) * defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [defuzzTotalCost_eq_signedDist_sum hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    signedDist_fuzzyDemandRate hΔ₁ hΔ₂,
    signedDist_fuzzyLeakageRatio_eq hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄]

/-! ### 4. Optimal order quantity, minimum total cost, convexity, and crisp limit -/

/-- Optimal order quantity minimizing the defuzzified leakage inventory cost `defuzzTotalCost` on
`(0, ∞)`. -/
noncomputable def fuzzyOptOrderQty (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ :=
  Real.sqrt (2 * s * defuzzDemandRate φ Δ₁ Δ₂ /
    (h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄)))

theorem fuzzyOptOrderQty_def (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      Real.sqrt (2 * s * defuzzDemandRate φ Δ₁ Δ₂ /
        (h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄))) := by rfl

/-- Minimum defuzzified average total cost per unit time evaluated at `fuzzyOptOrderQty`. -/
noncomputable def fuzzyMinTotalCost (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ :=
  defuzzTotalCost (fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄

theorem fuzzyMinTotalCost_def (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      defuzzTotalCost (fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by rfl

/-- Representation of `defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` as an instance of `eoqObjective` with
linear coefficient `h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) / 2` and reciprocal coefficient
`s * defuzzDemandRate φ Δ₁ Δ₂` when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem defuzzTotalCost_eq_eoqObjective {q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      eoqObjective (h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) / 2)
        (s * defuzzDemandRate φ Δ₁ Δ₂) q := by
  rw [defuzzTotalCost_eq hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄, eoqObjective_def]
  simp only [div_eq_mul_inv]
  ring

/-- Identification of `fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` with `eoqMinimizer` for linear
coefficient `h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) / 2` and reciprocal coefficient
`s * defuzzDemandRate φ Δ₁ Δ₂`. -/
theorem fuzzyOptOrderQty_eq_eoqMinimizer (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      eoqMinimizer (h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) / 2)
        (s * defuzzDemandRate φ Δ₁ Δ₂) := by
  rw [fuzzyOptOrderQty_def, eoqMinimizer_def]
  congr 1
  rw [div_div_eq_mul_div]
  ring

private lemma defuzzTotalCost_fun_eq_eoqObjective (h s : ℝ) {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) =
      eoqObjective (h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) / 2)
        (s * defuzzDemandRate φ Δ₁ Δ₂) := by
  ext q
  exact defuzzTotalCost_eq_eoqObjective hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄

private lemma fuzzyLinearCoeff_pos {h φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    0 < h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) / 2 := by
  have hζ := defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  positivity

private lemma fuzzyRecipCoeff_pos {s φ Δ₁ Δ₂ : ℝ}
    (hs : 0 < s) (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) :
    0 < s * defuzzDemandRate φ Δ₁ Δ₂ :=
  mul_pos hs (defuzzDemandRate_pos hΔ₁ hφ hΔ₂)

/-- Strict positivity of `fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` when `0 < h`, `0 < s`,
`0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem fuzzyOptOrderQty_pos {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    0 < fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [fuzzyOptOrderQty_eq_eoqMinimizer]
  exact eoqMinimizer_pos (fuzzyLinearCoeff_pos hh hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄)
    (fuzzyRecipCoeff_pos hs hΔ₁ hφ hΔ₂)

/-- First derivative of `q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` at any `q ≠ 0` when
`0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem hasDerivAt_defuzzTotalCost (h s : ℝ) {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ q : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hq : q ≠ 0) :
    HasDerivAt (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄)
      (h / 2 - s * defuzzDemandRate φ Δ₁ Δ₂ / q ^ 2 +
        h * defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ / 2) q := by
  rw [defuzzTotalCost_fun_eq_eoqObjective h s hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄]
  convert hasDerivAt_eoqObjective
      (h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) / 2)
      (s * defuzzDemandRate φ Δ₁ Δ₂) hq using 1
  ring

/-- Explicit formula for `deriv (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) q` at any `q ≠ 0`
when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem deriv_defuzzTotalCost (h s : ℝ) {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ q : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hq : q ≠ 0) :
    deriv (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) q =
      h / 2 - s * defuzzDemandRate φ Δ₁ Δ₂ / q ^ 2 +
        h * defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ / 2 :=
  (hasDerivAt_defuzzTotalCost h s hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hq).deriv

/-- On `(0, ∞)` under `0 < h`, `0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`, the
first derivative of `q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` vanishes at `q` if and only if
`q = fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄`. -/
theorem deriv_defuzzTotalCost_eq_zero_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ q : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hq : 0 < q) :
    deriv (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) q = 0 ↔
      q = fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [defuzzTotalCost_fun_eq_eoqObjective h s hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    fuzzyOptOrderQty_eq_eoqMinimizer]
  exact deriv_eoqObjective_eq_zero_iff (fuzzyLinearCoeff_pos hh hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄)
    (fuzzyRecipCoeff_pos hs hΔ₁ hφ hΔ₂) hq

/-- Second derivative `2 * s * defuzzDemandRate φ Δ₁ Δ₂ / q ^ 3` of
`q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` at any `q ≠ 0` when `0 < Δ₁ < φ`, `0 < Δ₂`,
`0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem iteratedDeriv_two_defuzzTotalCost (h s : ℝ) {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ q : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hq : q ≠ 0) :
    iteratedDeriv 2 (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) q =
      2 * s * defuzzDemandRate φ Δ₁ Δ₂ / q ^ 3 := by
  rw [defuzzTotalCost_fun_eq_eoqObjective h s hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    iteratedDeriv_two_eoqObjective _ _ hq]
  ring

/-- Strict positivity of the second derivative of `q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` on
`(0, ∞)` when `0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem iteratedDeriv_two_defuzzTotalCost_pos (h : ℝ) {s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ q : ℝ} (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hq : 0 < q) :
    0 < iteratedDeriv 2 (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) q := by
  rw [iteratedDeriv_two_defuzzTotalCost h s hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hq.ne']
  have hδ := defuzzDemandRate_pos hΔ₁ hφ hΔ₂
  positivity

/-- Strict convexity of `q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` on `(0, ∞)` when `0 < s`,
`0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem strictConvexOn_defuzzTotalCost (h : ℝ) {s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ} (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by
  rw [defuzzTotalCost_fun_eq_eoqObjective h s hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄]
  exact strictConvexOn_eoqObjective _ (fuzzyRecipCoeff_pos hs hΔ₁ hφ hΔ₂)

/-- Expanded three-term formula for `fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` evaluated at
`fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` when `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem fuzzyMinTotalCost_eq {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ * h / 2 +
        (s / fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) * defuzzDemandRate φ Δ₁ Δ₂ +
        (fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ * h / 2) *
          defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [fuzzyMinTotalCost_def, defuzzTotalCost_eq hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄]

/-- Closed-form square-root formula for `fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` when `0 < h`,
`0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem fuzzyMinTotalCost_eq_sqrt {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      Real.sqrt
        (2 * s * defuzzDemandRate φ Δ₁ Δ₂ * h *
          (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄)) := by
  have ha := fuzzyLinearCoeff_pos hh hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  have hb := fuzzyRecipCoeff_pos hs hΔ₁ hφ hΔ₂
  rw [fuzzyMinTotalCost_def, defuzzTotalCost_eq_eoqObjective hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    fuzzyOptOrderQty_eq_eoqMinimizer, eoqObjective_eoqMinimizer ha hb]
  have h2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by positivity)).symm
  nth_rw 1 [h2]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Strict positivity of `fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` when `0 < h`, `0 < s`,
`0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem fuzzyMinTotalCost_pos {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    0 < fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [fuzzyMinTotalCost_eq_sqrt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄]
  have hδ := defuzzDemandRate_pos hΔ₁ hφ hΔ₂
  have hζ := defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  exact Real.sqrt_pos.mpr (by positivity)

/-- Global optimality of `fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` for
`q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` over `(0, ∞)` when `0 < h`, `0 < s`, `0 < Δ₁ < φ`,
`0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem isMinOn_defuzzTotalCost {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂) (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    IsMinOn (fun q ↦ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) (Set.Ioi 0)
      (fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by
  rw [defuzzTotalCost_fun_eq_eoqObjective h s hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    fuzzyOptOrderQty_eq_eoqMinimizer]
  exact isMinOn_eoqObjective (fuzzyLinearCoeff_pos hh hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄)
    (fuzzyRecipCoeff_pos hs hΔ₁ hφ hΔ₂)

/-- Lower bound `fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ ≤ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` for
every `0 < q` when `0 < h`, `0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`. -/
theorem fuzzyMinTotalCost_le {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ q : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hq : 0 < q) :
    fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ ≤ defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [fuzzyMinTotalCost_def]
  exact isMinOn_defuzzTotalCost hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hq

/-- Uniqueness of the fuzzy optimal order quantity on `(0, ∞)`: under `0 < h`, `0 < s`,
`0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄`,
`defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ = fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄` holds if and only
if `q = fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄`. -/
theorem defuzzTotalCost_eq_fuzzyMinTotalCost_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ q : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hq : 0 < q) :
    defuzzTotalCost q h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ = fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ ↔
      q = fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  have ha := fuzzyLinearCoeff_pos hh hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  have hb := fuzzyRecipCoeff_pos hs hΔ₁ hφ hΔ₂
  rw [fuzzyMinTotalCost_def, defuzzTotalCost_eq_eoqObjective hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    defuzzTotalCost_eq_eoqObjective hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    fuzzyOptOrderQty_eq_eoqMinimizer, eoqObjective_eoqMinimizer ha hb]
  exact eoqObjective_eq_min_iff ha hb hq

/-! ### 5. Vanishing-fuzziness limit recovering the crisp model -/

/-- Under symmetric spreads `Δ₁ = Δ₂ = ε`, `defuzzDemandRate φ ε ε` coincides identically with the
crisp demand rate `φ`. -/
@[simp, grind =]
theorem defuzzDemandRate_same (φ ε : ℝ) : defuzzDemandRate φ ε ε = φ := by
  rw [defuzzDemandRate_def]
  ring

/-- As `ε → 0` within `(0, ∞)`, `defuzzDemandRate φ ε ε` converges to the crisp demand rate `φ`. -/
theorem tendsto_defuzzDemandRate (φ : ℝ) :
    Filter.Tendsto (fun ε ↦ defuzzDemandRate φ ε ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds φ) := by
  simp only [defuzzDemandRate_same]
  exact tendsto_const_nhds

private lemma norm_leakageRatioIntegrand_sub_le {φ ψ ε α : ℝ}
    (hφ : 0 < φ) (hψ : 0 < ψ) (hε : 0 < ε) (hε4 : 4 * ε < φ + ψ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ‖leakageRatioIntegrand φ ψ ε ε ε ε α - 2 * ψ / (φ + ψ)‖ ≤
      3 * (φ + 3 * ψ) / (φ + ψ) ^ 2 * ε := by
  let η := φ + ψ
  have hη : 0 < η := by dsimp [η]; linarith
  let t := 1 - α
  have ht0 : 0 ≤ t := sub_nonneg.mpr hα.2
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [hα.1]
  let u := ((φ + ψ) + (ε + ε)) - (ε + ε) * α
  let v := ((φ + ψ) - (ε + ε)) + (ε + ε) * α
  have hu_eq : u = η + 2 * ε * t := by dsimp [u, η, t]; ring
  have hv_eq : v = η - 2 * ε * t := by dsimp [v, η, t]; ring
  have hu_ge : η ≤ u := by rw [hu_eq]; nlinarith
  have hv_ge : η / 2 ≤ v := by rw [hv_eq]; nlinarith
  have hu_pos : 0 < u := hη.trans_le hu_ge
  have hv_pos : 0 < v := (half_pos hη).trans_le hv_ge
  have hdiff : leakageRatioIntegrand φ ψ ε ε ε ε α - 2 * ψ / (φ + ψ) =
      (((ψ - ε) + ε * α) / u - ψ / η) + (((ψ + ε) - ε * α) / v - ψ / η) := by
    rw [leakageRatioIntegrand_def]
    dsimp [u, v, η]
    ring
  have hterm1 : ((ψ - ε) + ε * α) / u - ψ / η = -(ε * t * (φ + 3 * ψ)) / (u * η) := by
    rw [div_sub_div _ _ hu_pos.ne' hη.ne']
    congr 1
    dsimp [u, η, t]
    ring
  have hterm2 : ((ψ + ε) - ε * α) / v - ψ / η = ε * t * (φ + 3 * ψ) / (v * η) := by
    rw [div_sub_div _ _ hv_pos.ne' hη.ne']
    congr 1
    dsimp [v, η, t]
    ring
  have hnum_nonneg : 0 ≤ ε * t * (φ + 3 * ψ) := by positivity
  have hnum_le : ε * t * (φ + 3 * ψ) ≤ ε * (φ + 3 * ψ) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le ht1) (by positivity)
  have hb1 : ‖((ψ - ε) + ε * α) / u - ψ / η‖ ≤ (φ + 3 * ψ) / η ^ 2 * ε := by
    rw [hterm1, neg_div, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hnum_nonneg (mul_pos hu_pos hη).le)]
    have hden : η ^ 2 ≤ u * η := by nlinarith
    calc
      ε * t * (φ + 3 * ψ) / (u * η)
        ≤ ε * (φ + 3 * ψ) / (u * η) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hu_pos hη).le
      _ ≤ ε * (φ + 3 * ψ) / η ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hη) hden
      _ = (φ + 3 * ψ) / η ^ 2 * ε := by ring
  have hb2 : ‖((ψ + ε) - ε * α) / v - ψ / η‖ ≤ 2 * (φ + 3 * ψ) / η ^ 2 * ε := by
    rw [hterm2, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hnum_nonneg (mul_pos hv_pos hη).le)]
    have hden : η ^ 2 / 2 ≤ v * η := by nlinarith
    calc
      ε * t * (φ + 3 * ψ) / (v * η)
        ≤ ε * (φ + 3 * ψ) / (v * η) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hv_pos hη).le
      _ ≤ ε * (φ + 3 * ψ) / (η ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos (sq_pos_of_pos hη)) hden
      _ = 2 * (φ + 3 * ψ) / η ^ 2 * ε := by
          rw [div_div_eq_mul_div]
          ring
  rw [hdiff]
  calc
    ‖(((ψ - ε) + ε * α) / u - ψ / η) + (((ψ + ε) - ε * α) / v - ψ / η)‖
      ≤ ‖((ψ - ε) + ε * α) / u - ψ / η‖ + ‖((ψ + ε) - ε * α) / v - ψ / η‖ := norm_add_le _ _
    _ ≤ (φ + 3 * ψ) / η ^ 2 * ε + 2 * (φ + 3 * ψ) / η ^ 2 * ε := add_le_add hb1 hb2
    _ = 3 * (φ + 3 * ψ) / (φ + ψ) ^ 2 * ε := by dsimp [η]; ring

/-- As `ε → 0` within `(0, ∞)` for `0 < φ` and `0 < ψ`, `defuzzLeakageRatio φ ψ ε ε ε ε` converges
to the crisp leakage ratio `ψ / (φ + ψ)`. -/
theorem tendsto_defuzzLeakageRatio {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) :
    Filter.Tendsto (fun ε ↦ defuzzLeakageRatio φ ψ ε ε ε ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ / (φ + ψ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := (3 / 2 : ℝ) * (φ + 3 * ψ) / (φ + ψ) ^ 2
  let δ₀ : ℝ := min (min φ ψ) ((φ + ψ) / 5)
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min (lt_min hφ hψ) (by positivity)
  have hev : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ‖defuzzLeakageRatio φ ψ ε ε ε ε - ψ / (φ + ψ)‖ ≤ C * ε := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε ⟨hε0, hεδ⟩
    have hεφ : ε < φ := hεδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hεψ : ε < ψ := hεδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε5 : ε < (φ + ψ) / 5 := hεδ.trans_le (min_le_right _ _)
    have hε4 : 4 * ε < φ + ψ := by linarith
    have hint1 : IntervalIntegrable (leakageRatioIntegrand φ ψ ε ε ε ε) MeasureTheory.volume 0 1 :=
      (continuousOn_leakageRatioIntegrand hε0 hεφ hε0 hε0 hεψ hε0).intervalIntegrable_of_Icc
        zero_le_one
    have hconst_int : (1 / 2 : ℝ) * (∫ _ in (0 : ℝ)..1, 2 * ψ / (φ + ψ)) = ψ / (φ + ψ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [defuzzLeakageRatio_eq_integral hε0 hεφ hε0 hε0 hεψ hε0, ← hconst_int, ← mul_sub,
      ← intervalIntegral.integral_sub hint1 intervalIntegrable_const, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 3 * (φ + 3 * ψ) / (φ + ψ) ^ 2 * ε) fun α hα ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hα
        exact norm_leakageRatioIntegrand_sub_le hφ hψ hε0 hε4 ⟨hα.1.le, hα.2⟩
    rw [sub_zero, abs_one, mul_one] at hbound
    calc
      (1 / 2 : ℝ) * ‖∫ α in (0 : ℝ)..1, (leakageRatioIntegrand φ ψ ε ε ε ε α - 2 * ψ / (φ + ψ))‖
        ≤ (1 / 2 : ℝ) * (3 * (φ + 3 * ψ) / (φ + ψ) ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = C * ε := by dsimp [C]; ring
  have hzero : Filter.Tendsto (fun ε : ℝ ↦ C * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id'.const_mul C).tendsto 0)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hev hzero

/-- As `ε → 0` within `(0, ∞)` for `0 < h`, `0 < φ`, and `0 < ψ`, the fuzzy optimal order quantity
`fuzzyOptOrderQty h s φ ψ ε ε ε ε` converges to `crispOptOrderQty h s φ ψ`. -/
theorem tendsto_fuzzyOptOrderQty (s : ℝ) {h φ ψ : ℝ} (hh : 0 < h) (hφ : 0 < φ) (hψ : 0 < ψ) :
    Filter.Tendsto (fun ε ↦ fuzzyOptOrderQty h s φ ψ ε ε ε ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (crispOptOrderQty h s φ ψ)) := by
  have hrew : (fun ε ↦ fuzzyOptOrderQty h s φ ψ ε ε ε ε) =
      fun ε ↦ Real.sqrt (2 * s * defuzzDemandRate φ ε ε /
        (h * (1 + defuzzLeakageRatio φ ψ ε ε ε ε))) :=
    funext fun ε ↦ fuzzyOptOrderQty_def h s φ ψ ε ε ε ε
  rw [hrew, crispOptOrderQty_def]
  have hnum : Filter.Tendsto (fun ε ↦ 2 * s * defuzzDemandRate φ ε ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * s * φ)) :=
    (tendsto_defuzzDemandRate φ).const_mul (2 * s)
  have hden : Filter.Tendsto (fun ε ↦ h * (1 + defuzzLeakageRatio φ ψ ε ε ε ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h * (1 + ψ / (φ + ψ)))) :=
    ((tendsto_const_nhds.add (tendsto_defuzzLeakageRatio hφ hψ)).const_mul h)
  have hden_ne : h * (1 + ψ / (φ + ψ)) ≠ 0 := by positivity
  exact Real.continuous_sqrt.continuousAt.tendsto.comp (hnum.div hden hden_ne)

/-- As `ε → 0` within `(0, ∞)` for `0 < h`, `0 < s`, `0 < φ`, and `0 < ψ`, the fuzzy minimum total
cost `fuzzyMinTotalCost h s φ ψ ε ε ε ε` converges to `crispMinTotalCost h s φ ψ`. -/
theorem tendsto_fuzzyMinTotalCost {h s φ ψ : ℝ} (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ)
    (hψ : 0 < ψ) :
    Filter.Tendsto (fun ε ↦ fuzzyMinTotalCost h s φ ψ ε ε ε ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (crispMinTotalCost h s φ ψ)) := by
  rw [crispMinTotalCost_eq_sqrt hh hs hφ hψ.le]
  have hev : (fun ε ↦ Real.sqrt
      (2 * s * defuzzDemandRate φ ε ε * h * (1 + defuzzLeakageRatio φ ψ ε ε ε ε))) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      (fun ε ↦ fuzzyMinTotalCost h s φ ψ ε ε ε ε) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hφ hψ)] with ε ⟨hε0, hε_lt⟩
    exact (fuzzyMinTotalCost_eq_sqrt hh hs hε0 (hε_lt.trans_le (min_le_left _ _)) hε0
      hε0 (hε_lt.trans_le (min_le_right _ _)) hε0).symm
  refine Filter.Tendsto.congr' hev ?_
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    ((((tendsto_defuzzDemandRate φ).const_mul (2 * s)).mul_const h).mul
      (tendsto_const_nhds.add (tendsto_defuzzLeakageRatio hφ hψ)))

end Papers.arxiv_2202_09286.Optimization
