module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huidrom Malemnganbi and M. Kuber Singh,
"Leakage Inventory Model without shortages under fuzzy parameters", arXiv:2202.09286 (v1),
https://arxiv.org/abs/2202.09286. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_09286.FuzzyModel

/-!
# Numerical Benchmark and Sensitivity Analysis of the Fuzzy Leakage Inventory Model

Formalization of Section 5 ("Numerical example and sensitivity analysis", `main.tex` lines 207–255)
of Huidrom Malemnganbi and M. Kuber Singh, *Leakage Inventory Model without shortages under fuzzy
parameters* (`arXiv:2202.09286v1`), including relative percentage variations against the
deterministic baseline, exact analytical sensitivity laws for the optimal order quantity and
minimum average total cost, compiling counterexamples and sharp repaired laws for the Table 1 and
Observation 1 discrepancies, and general plus benchmark verification of Observation 2.

## Main declarations

- **Relative percentage variations and vanishing-fuzziness limits**:
  - `Optimization.relOrderQtyVar`, `Optimization.relOrderQtyVar_def`,
    `Optimization.relOrderQtyVar_zero_setup`, `Optimization.relTotalCostVar`,
    `Optimization.relTotalCostVar_def`.
  - `Optimization.relOrderQtyVar_lt_iff`, `Optimization.relTotalCostVar_lt_iff`,
    `Optimization.relOrderQtyVar_neg_iff`, `Optimization.relOrderQtyVar_pos_iff`,
    `Optimization.relTotalCostVar_pos_iff`, `Optimization.relTotalCostVar_neg_iff`.
  - `Optimization.tendsto_relOrderQtyVar_zero`, `Optimization.tendsto_relTotalCostVar_zero`.
- **Sensitivity laws for fixed demand spread and symmetric spreads**:
  - `Optimization.fuzzyOptOrderQty_lt_iff_defuzzLeakageRatio_gt`,
    `Optimization.fuzzyMinTotalCost_lt_iff_defuzzLeakageRatio_lt`,
    `Optimization.relOrderQtyVar_lt_iff_defuzzLeakageRatio_gt`,
    `Optimization.relTotalCostVar_lt_iff_defuzzLeakageRatio_lt`.
  - `Optimization.defuzzLeakageRatio_lt_of_right_spread_lt`,
    `Optimization.fuzzyOptOrderQty_gt_of_right_spread_lt`,
    `Optimization.relOrderQtyVar_gt_of_right_spread_lt`,
    `Optimization.fuzzyMinTotalCost_lt_of_right_spread_lt`,
    `Optimization.relTotalCostVar_lt_of_right_spread_lt`.
  - `Optimization.leakageRatioIntegrand_symm_eq`,
    `Optimization.crispLeakageRatio_lt_defuzzLeakageRatio_symm`,
    `Optimization.fuzzyOptOrderQty_symm_lt_crispOptOrderQty`,
    `Optimization.relOrderQtyVar_symm_neg`,
    `Optimization.crispMinTotalCost_lt_fuzzyMinTotalCost_symm`,
    `Optimization.relTotalCostVar_symm_pos`.
  - `Optimization.defuzzLeakageRatio_symm_strictMono_leakage`,
    `Optimization.fuzzyOptOrderQty_symm_strictAnti_leakage`,
    `Optimization.relOrderQtyVar_symm_strictAnti_leakage`,
    `Optimization.fuzzyMinTotalCost_symm_strictMono_leakage`,
    `Optimization.relTotalCostVar_symm_strictMono_leakage`.
  - `Optimization.defuzzLeakageRatio_symm_strictMono_demand`,
    `Optimization.fuzzyOptOrderQty_symm_strictAnti_demand`,
    `Optimization.relOrderQtyVar_symm_strictAnti_demand`,
    `Optimization.fuzzyMinTotalCost_symm_strictMono_demand`,
    `Optimization.relTotalCostVar_symm_strictMono_demand`.
- **Benchmark counterexamples and Observation 2 verification**:
  - `Optimization.erratum2_table1_leakageRatio_pos`,
    `Optimization.erratum2_obs1_table1_counterexample`.
  - `Optimization.fuzzyOptOrderQty_lt_iff_demand_div_lt`,
    `Optimization.fuzzyMinTotalCost_lt_iff_demand_mul_lt`,
    `Optimization.obs2_orderQty_and_cost_lt_iff`,
    `Optimization.defuzzLeakageRatio_table1_box_bounds`,
    `Optimization.obs2_table1_strict_increase`.

## Source correspondence

All references are to Section 5 (`main.tex` lines 207–255) of `arXiv:2202.09286v1`:

- Relative percentage variation formulas `Rel_q = (q^* - q^*_c) / q^*_c × 100` and
  `Rel_Z = (Z^* - Z^*_c) / Z^*_c × 100` (`main.tex` line 215): `relOrderQtyVar`,
  `relTotalCostVar`, `relOrderQtyVar_lt_iff`, `relTotalCostVar_lt_iff`,
  `relOrderQtyVar_neg_iff`, `relOrderQtyVar_pos_iff`, `relTotalCostVar_pos_iff`,
  `relTotalCostVar_neg_iff`, `tendsto_relOrderQtyVar_zero`, `tendsto_relTotalCostVar_zero`.
- Table 1 (`main.tex` lines 221–247) and Observation 1 (`main.tex` line 250), sensitivity of
  `q^*`, `Z^*`, `Rel_q`, and `Rel_Z` with respect to leakage spreads `(Δ₃, Δ₄)` at fixed demand
  spread `(Δ₁, Δ₂)` (repaired): `fuzzyOptOrderQty_lt_iff_defuzzLeakageRatio_gt`,
  `fuzzyMinTotalCost_lt_iff_defuzzLeakageRatio_lt`,
  `relOrderQtyVar_lt_iff_defuzzLeakageRatio_gt`,
  `relTotalCostVar_lt_iff_defuzzLeakageRatio_lt`,
  `defuzzLeakageRatio_lt_of_right_spread_lt`, `fuzzyOptOrderQty_gt_of_right_spread_lt`,
  `relOrderQtyVar_gt_of_right_spread_lt`, `fuzzyMinTotalCost_lt_of_right_spread_lt`,
  `relTotalCostVar_lt_of_right_spread_lt`, `leakageRatioIntegrand_symm_eq`,
  `crispLeakageRatio_lt_defuzzLeakageRatio_symm`,
  `defuzzLeakageRatio_symm_strictMono_leakage`,
  `fuzzyOptOrderQty_symm_strictAnti_leakage`,
  `fuzzyMinTotalCost_symm_strictMono_leakage`,
  `erratum2_table1_leakageRatio_pos`, `erratum2_obs1_table1_counterexample`.
- Observation 2 (`main.tex` line 251), joint increase of `q^*`, `Z^*`, `Rel_q`, and `Rel_Z` across
  the Table 1 demand-spread progressions `(100, 100) → (150, 200) → (200, 300)` at fixed
  `(Δ₃, Δ₄)`: `fuzzyOptOrderQty_lt_iff_demand_div_lt`,
  `fuzzyMinTotalCost_lt_iff_demand_mul_lt`, `obs2_orderQty_and_cost_lt_iff`,
  `defuzzLeakageRatio_table1_box_bounds`, `obs2_table1_strict_increase`.
-/

public section

namespace Papers.arxiv_2202_09286.Optimization

/-! ### 1. Relative percentage variations and vanishing-fuzziness limits -/

/-- Relative percentage variation `(q^* - q^*_c) / q^*_c * 100` between the fuzzy optimal order
quantity `fuzzyOptOrderQty` and the deterministic optimal order quantity `crispOptOrderQty`. -/
noncomputable def relOrderQtyVar (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ :=
  (fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ - crispOptOrderQty h s φ ψ) /
    crispOptOrderQty h s φ ψ * 100

theorem relOrderQtyVar_def (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      (fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ - crispOptOrderQty h s φ ψ) /
        crispOptOrderQty h s φ ψ * 100 := by rfl

@[simp, grind =]
theorem relOrderQtyVar_zero_setup (h φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    relOrderQtyVar h 0 φ ψ Δ₁ Δ₂ Δ₃ Δ₄ = 0 := by
  simp [relOrderQtyVar_def, fuzzyOptOrderQty_def, crispOptOrderQty_def]

/-- Relative percentage variation `(Z^* - Z^*_c) / Z^*_c * 100` between the fuzzy minimum average
total cost `fuzzyMinTotalCost` and the deterministic minimum average total cost
`crispMinTotalCost`. -/
noncomputable def relTotalCostVar (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) : ℝ :=
  (fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ - crispMinTotalCost h s φ ψ) /
    crispMinTotalCost h s φ ψ * 100

theorem relTotalCostVar_def (h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ) :
    relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ =
      (fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ - crispMinTotalCost h s φ ψ) /
        crispMinTotalCost h s φ ψ * 100 := by rfl

private lemma relPct_lt_iff {x y c : ℝ} (hc : 0 < c) :
    (x - c) / c * 100 < (y - c) / c * 100 ↔ x < y := by
  rw [mul_lt_mul_iff_left₀ (by norm_num : (0 : ℝ) < 100), div_lt_div_iff_of_pos_right hc,
    sub_lt_sub_iff_right]

private lemma relPct_neg_iff {x c : ℝ} (hc : 0 < c) :
    (x - c) / c * 100 < 0 ↔ x < c := by
  have h0 : (0 : ℝ) = (c - c) / c * 100 := by simp
  rw [h0, relPct_lt_iff hc]

private lemma relPct_pos_iff {x c : ℝ} (hc : 0 < c) :
    0 < (x - c) / c * 100 ↔ c < x := by
  have h0 : (0 : ℝ) = (c - c) / c * 100 := by simp
  rw [h0, relPct_lt_iff hc]

/-- Order preservation of `relOrderQtyVar` with respect to `fuzzyOptOrderQty` when `0 < h`,
`0 < s`, `0 < φ`, and `0 ≤ ψ`. -/
theorem relOrderQtyVar_lt_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₁' Δ₂' Δ₃' Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < relOrderQtyVar h s φ ψ Δ₁' Δ₂' Δ₃' Δ₄' ↔
      fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyOptOrderQty h s φ ψ Δ₁' Δ₂' Δ₃' Δ₄' := by
  rw [relOrderQtyVar_def, relOrderQtyVar_def]
  exact relPct_lt_iff (crispOptOrderQty_pos hh hs hφ hψ)

/-- Order preservation of `relTotalCostVar` with respect to `fuzzyMinTotalCost` when `0 < h`,
`0 < s`, `0 < φ`, and `0 ≤ ψ`. -/
theorem relTotalCostVar_lt_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₁' Δ₂' Δ₃' Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < relTotalCostVar h s φ ψ Δ₁' Δ₂' Δ₃' Δ₄' ↔
      fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyMinTotalCost h s φ ψ Δ₁' Δ₂' Δ₃' Δ₄' := by
  rw [relTotalCostVar_def, relTotalCostVar_def]
  exact relPct_lt_iff (crispMinTotalCost_pos hh hs hφ hψ)

/-- Negativity characterization of `relOrderQtyVar`: under `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`,
`relOrderQtyVar` is negative if and only if `fuzzyOptOrderQty` is strictly less than
`crispOptOrderQty`. -/
theorem relOrderQtyVar_neg_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < 0 ↔
      fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < crispOptOrderQty h s φ ψ := by
  rw [relOrderQtyVar_def]
  exact relPct_neg_iff (crispOptOrderQty_pos hh hs hφ hψ)

/-- Positivity characterization of `relOrderQtyVar`: under `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`,
`relOrderQtyVar` is positive if and only if `fuzzyOptOrderQty` strictly exceeds
`crispOptOrderQty`. -/
theorem relOrderQtyVar_pos_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    0 < relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ ↔
      crispOptOrderQty h s φ ψ < fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [relOrderQtyVar_def]
  exact relPct_pos_iff (crispOptOrderQty_pos hh hs hφ hψ)

/-- Positivity characterization of `relTotalCostVar`: under `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`,
`relTotalCostVar` is positive if and only if `fuzzyMinTotalCost` strictly exceeds
`crispMinTotalCost`. -/
theorem relTotalCostVar_pos_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    0 < relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ ↔
      crispMinTotalCost h s φ ψ < fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ := by
  rw [relTotalCostVar_def]
  exact relPct_pos_iff (crispMinTotalCost_pos hh hs hφ hψ)

/-- Negativity characterization of `relTotalCostVar`: under `0 < h`, `0 < s`, `0 < φ`, and `0 ≤ ψ`,
`relTotalCostVar` is negative if and only if `fuzzyMinTotalCost` is strictly less than
`crispMinTotalCost`. -/
theorem relTotalCostVar_neg_iff {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 ≤ ψ) :
    relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < 0 ↔
      fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < crispMinTotalCost h s φ ψ := by
  rw [relTotalCostVar_def]
  exact relPct_neg_iff (crispMinTotalCost_pos hh hs hφ hψ)

/-- As `ε → 0` within `(0, ∞)` for `0 < h`, `0 < s`, `0 < φ`, and `0 < ψ`, the relative order
quantity variation `relOrderQtyVar h s φ ψ ε ε ε ε` converges to `0`. -/
theorem tendsto_relOrderQtyVar_zero {h s φ ψ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 < ψ) :
    Filter.Tendsto (fun ε ↦ relOrderQtyVar h s φ ψ ε ε ε ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hrew : (fun ε ↦ relOrderQtyVar h s φ ψ ε ε ε ε) =
      fun ε ↦ (fuzzyOptOrderQty h s φ ψ ε ε ε ε - crispOptOrderQty h s φ ψ) /
        crispOptOrderQty h s φ ψ * 100 :=
    funext fun ε ↦ relOrderQtyVar_def h s φ ψ ε ε ε ε
  rw [hrew]
  have hc_ne : crispOptOrderQty h s φ ψ ≠ 0 := (crispOptOrderQty_pos hh hs hφ hψ.le).ne'
  have hlim := (((tendsto_fuzzyOptOrderQty s hh hφ hψ).sub
    (tendsto_const_nhds (x := crispOptOrderQty h s φ ψ))).div_const
    (crispOptOrderQty h s φ ψ)).mul_const 100
  simpa [sub_self, hc_ne] using hlim

/-- As `ε → 0` within `(0, ∞)` for `0 < h`, `0 < s`, `0 < φ`, and `0 < ψ`, the relative minimum
total cost variation `relTotalCostVar h s φ ψ ε ε ε ε` converges to `0`. -/
theorem tendsto_relTotalCostVar_zero {h s φ ψ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hφ : 0 < φ) (hψ : 0 < ψ) :
    Filter.Tendsto (fun ε ↦ relTotalCostVar h s φ ψ ε ε ε ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hrew : (fun ε ↦ relTotalCostVar h s φ ψ ε ε ε ε) =
      fun ε ↦ (fuzzyMinTotalCost h s φ ψ ε ε ε ε - crispMinTotalCost h s φ ψ) /
        crispMinTotalCost h s φ ψ * 100 :=
    funext fun ε ↦ relTotalCostVar_def h s φ ψ ε ε ε ε
  rw [hrew]
  have hc_ne : crispMinTotalCost h s φ ψ ≠ 0 := (crispMinTotalCost_pos hh hs hφ hψ.le).ne'
  have hlim := (((tendsto_fuzzyMinTotalCost hh hs hφ hψ).sub
    (tendsto_const_nhds (x := crispMinTotalCost h s φ ψ))).div_const
    (crispMinTotalCost h s φ ψ)).mul_const 100
  simpa [sub_self, hc_ne] using hlim

/-! ### 2. Sensitivity laws for fixed demand spread and upper leakage spread -/

private lemma div_lt_div_left_iff_of_pos {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    c / b < c / a ↔ a < b := by
  rw [div_lt_div_iff₀ hb ha, mul_lt_mul_iff_right₀ hc]

/-- For fixed `0 < h`, `0 < s`, and admissible demand spreads `0 < Δ₁ < φ`, `0 < Δ₂`, the fuzzy
optimal order quantity at leakage spreads `(Δ₃', Δ₄')` is strictly less than at `(Δ₃, Δ₄)` if and
only if `defuzzLeakageRatio` is strictly larger at `(Δ₃', Δ₄')`. -/
theorem fuzzyOptOrderQty_lt_iff_defuzzLeakageRatio_gt
    {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₃' Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hΔ₃' : 0 < Δ₃') (hψ' : Δ₃' < ψ) (hΔ₄' : 0 < Δ₄') :
    fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃' Δ₄' < fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ ↔
      defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃' Δ₄' := by
  have hδ := defuzzDemandRate_pos hΔ₁ hφ hΔ₂
  have hζ := defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  have hζ' := defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃' hψ' hΔ₄'
  have hnum : 0 < 2 * s * defuzzDemandRate φ Δ₁ Δ₂ := by positivity
  have hden : 0 < h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) := by positivity
  have hden' : 0 < h * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃' Δ₄') := by positivity
  rw [fuzzyOptOrderQty_def, fuzzyOptOrderQty_def,
    Real.sqrt_lt_sqrt_iff (div_nonneg hnum.le hden'.le),
    div_lt_div_left_iff_of_pos hnum hden hden',
    mul_lt_mul_iff_right₀ hh, add_lt_add_iff_left]

/-- For fixed `0 < h`, `0 < s`, and admissible demand spreads `0 < Δ₁ < φ`, `0 < Δ₂`, the fuzzy
minimum average total cost at leakage spreads `(Δ₃, Δ₄)` is strictly less than at `(Δ₃', Δ₄')` if
and only if `defuzzLeakageRatio` at `(Δ₃, Δ₄)` is strictly less than at `(Δ₃', Δ₄')`. -/
theorem fuzzyMinTotalCost_lt_iff_defuzzLeakageRatio_lt
    {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₃' Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hΔ₃' : 0 < Δ₃') (hψ' : Δ₃' < ψ) (hΔ₄' : 0 < Δ₄') :
    fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃' Δ₄' ↔
      defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃' Δ₄' := by
  have hδ := defuzzDemandRate_pos hΔ₁ hφ hΔ₂
  have hζ := defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  have hc : 0 < 2 * s * defuzzDemandRate φ Δ₁ Δ₂ * h := by positivity
  rw [fuzzyMinTotalCost_eq_sqrt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    fuzzyMinTotalCost_eq_sqrt hh hs hΔ₁ hφ hΔ₂ hΔ₃' hψ' hΔ₄',
    Real.sqrt_lt_sqrt_iff (by positivity),
    mul_lt_mul_iff_right₀ hc, add_lt_add_iff_left]

/-- For fixed `0 < h`, `0 < s`, and admissible demand spreads `0 < Δ₁ < φ`, `0 < Δ₂`, the relative
order quantity variation `relOrderQtyVar` at `(Δ₃', Δ₄')` is strictly less than at `(Δ₃, Δ₄)` if
and only if `defuzzLeakageRatio` is strictly larger at `(Δ₃', Δ₄')`. -/
theorem relOrderQtyVar_lt_iff_defuzzLeakageRatio_gt
    {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₃' Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hΔ₃' : 0 < Δ₃') (hψ' : Δ₃' < ψ) (hΔ₄' : 0 < Δ₄') :
    relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃' Δ₄' < relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ ↔
      defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃' Δ₄' := by
  rw [relOrderQtyVar_lt_iff hh hs (hΔ₁.trans hφ) (hΔ₃.trans hψ).le,
    fuzzyOptOrderQty_lt_iff_defuzzLeakageRatio_gt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₃' hψ' hΔ₄']

/-- For fixed `0 < h`, `0 < s`, and admissible demand spreads `0 < Δ₁ < φ`, `0 < Δ₂`, the relative
minimum cost variation `relTotalCostVar` at `(Δ₃, Δ₄)` is strictly less than at `(Δ₃', Δ₄')` if and
only if `defuzzLeakageRatio` at `(Δ₃, Δ₄)` is strictly less than at `(Δ₃', Δ₄')`. -/
theorem relTotalCostVar_lt_iff_defuzzLeakageRatio_lt
    {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₃' Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hΔ₃' : 0 < Δ₃') (hψ' : Δ₃' < ψ) (hΔ₄' : 0 < Δ₄') :
    relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃' Δ₄' ↔
      defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃' Δ₄' := by
  rw [relTotalCostVar_lt_iff hh hs (hΔ₁.trans hφ) (hΔ₃.trans hψ).le,
    fuzzyMinTotalCost_lt_iff_defuzzLeakageRatio_lt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₃' hψ' hΔ₄']

private lemma continuousOn_leakageRatioIntegrand_of_admissible {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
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

private lemma defuzzLeakageRatio_lt_of_integrand_le_and_half_lt
    {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₁' Δ₂' Δ₃' Δ₄' : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄)
    (hΔ₁' : 0 < Δ₁') (hφ' : Δ₁' < φ) (hΔ₂' : 0 < Δ₂')
    (hΔ₃' : 0 < Δ₃') (hψ' : Δ₃' < ψ) (hΔ₄' : 0 < Δ₄')
    (hle : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α ≤
        leakageRatioIntegrand φ ψ Δ₁' Δ₂' Δ₃' Δ₄' α)
    (hlt : leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ (1 / 2) <
      leakageRatioIntegrand φ ψ Δ₁' Δ₂' Δ₃' Δ₄' (1 / 2)) :
    defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < defuzzLeakageRatio φ ψ Δ₁' Δ₂' Δ₃' Δ₄' := by
  rw [defuzzLeakageRatio_eq_integral hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    defuzzLeakageRatio_eq_integral hΔ₁' hφ' hΔ₂' hΔ₃' hψ' hΔ₄',
    mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_leakageRatioIntegrand_of_admissible hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄)
    (continuousOn_leakageRatioIntegrand_of_admissible hΔ₁' hφ' hΔ₂' hΔ₃' hψ' hΔ₄')
    (fun α hα ↦ hle α ⟨hα.1.le, hα.2⟩)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hlt⟩

private lemma leakageRatioIntegrand_sub_right_spread {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₄' α : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hΔ₄' : Δ₄ < Δ₄')
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄' α -
        leakageRatioIntegrand φ ψ Δ₁ Δ₂ Δ₃ Δ₄ α =
      (Δ₄' - Δ₄) * (1 - α) *
        (1 / ((φ + ψ) - (Δ₁ + Δ₃) * (1 - α)) -
          (ψ - Δ₃ * (1 - α)) /
            (((φ + ψ) + (Δ₂ + Δ₄) * (1 - α)) * ((φ + ψ) + (Δ₂ + Δ₄') * (1 - α)))) := by
  have hφ_pos : 0 < φ := hΔ₁.trans hφ
  have hψ_pos : 0 < ψ := hΔ₃.trans hψ
  have hΔ₄'_pos : 0 < Δ₄' := hΔ₄.trans hΔ₄'
  have ht : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  let u := (φ + ψ) + (Δ₂ + Δ₄) * (1 - α)
  let u' := (φ + ψ) + (Δ₂ + Δ₄') * (1 - α)
  let v := (φ + ψ) - (Δ₁ + Δ₃) * (1 - α)
  let a := ψ - Δ₃ * (1 - α)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : 0 < u' := by dsimp [u']; positivity
  have hv : 0 < v := by dsimp [v]; nlinarith [hα.1]
  have h1 : ((ψ - Δ₃) + Δ₃ * α) / (((φ + ψ) + (Δ₂ + Δ₄')) - (Δ₂ + Δ₄') * α) = a / u' := by
    dsimp [a, u']; congr 1 <;> ring
  have h2 : ((ψ - Δ₃) + Δ₃ * α) / (((φ + ψ) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α) = a / u := by
    dsimp [a, u]; congr 1 <;> ring
  have h3 : ((ψ + Δ₄') - Δ₄' * α) / (((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α) =
      (ψ + Δ₄' * (1 - α)) / v := by
    dsimp [v]; congr 1 <;> ring
  have h4 : ((ψ + Δ₄) - Δ₄ * α) / (((φ + ψ) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α) =
      (ψ + Δ₄ * (1 - α)) / v := by
    dsimp [v]; congr 1 <;> ring
  have hsub_v : (ψ + Δ₄' * (1 - α)) / v - (ψ + Δ₄ * (1 - α)) / v =
      (Δ₄' - Δ₄) * (1 - α) * (1 / v) := by
    rw [← sub_div, mul_one_div]
    congr 1
    ring
  have hsub_u : a / u' - a / u = -(Δ₄' - Δ₄) * (1 - α) * (a / (u * u')) := by
    rw [div_sub_div _ _ hu'.ne' hu.ne', mul_div_assoc', mul_comm u u']
    congr 1
    dsimp [u, u']
    ring
  rw [leakageRatioIntegrand_def, leakageRatioIntegrand_def, h1, h2, h3, h4]
  calc
    (a / u' + (ψ + Δ₄' * (1 - α)) / v) - (a / u + (ψ + Δ₄ * (1 - α)) / v)
      = ((ψ + Δ₄' * (1 - α)) / v - (ψ + Δ₄ * (1 - α)) / v) + (a / u' - a / u) := by ring
    _ = (Δ₄' - Δ₄) * (1 - α) * (1 / v) + -(Δ₄' - Δ₄) * (1 - α) * (a / (u * u')) := by
        rw [hsub_v, hsub_u]
    _ = (Δ₄' - Δ₄) * (1 - α) * (1 / v - a / (u * u')) := by ring

/-- Universal strict monotonicity of `defuzzLeakageRatio` with respect to the upper leakage spread
`Δ₄` for any admissible parameters `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄ < Δ₄'`. -/
theorem defuzzLeakageRatio_lt_of_right_spread_lt {φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₄' : ℝ}
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hΔ₄' : Δ₄ < Δ₄') :
    defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄' := by
  have hpos_core : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      0 < 1 / ((φ + ψ) - (Δ₁ + Δ₃) * (1 - α)) -
        (ψ - Δ₃ * (1 - α)) /
          (((φ + ψ) + (Δ₂ + Δ₄) * (1 - α)) * ((φ + ψ) + (Δ₂ + Δ₄') * (1 - α))) := by
    intro α ⟨hα0, hα1⟩
    have ht0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hη : 0 < φ + ψ := by linarith
    have hu : φ + ψ ≤ (φ + ψ) + (Δ₂ + Δ₄) * (1 - α) := by nlinarith
    have hu' : φ + ψ ≤ (φ + ψ) + (Δ₂ + Δ₄') * (1 - α) := by nlinarith
    have hv_pos : 0 < (φ + ψ) - (Δ₁ + Δ₃) * (1 - α) := by nlinarith
    have hv_le : (φ + ψ) - (Δ₁ + Δ₃) * (1 - α) ≤ φ + ψ := by nlinarith
    have hψ_lt : ψ - Δ₃ * (1 - α) < φ + ψ := by nlinarith
    rw [sub_pos, div_lt_div_iff₀ (mul_pos (hη.trans_le hu) (hη.trans_le hu')) hv_pos, one_mul,
      mul_comm ((φ + ψ) + (Δ₂ + Δ₄) * (1 - α))]
    exact mul_lt_mul (hψ_lt.trans_le hu') (hv_le.trans hu) hv_pos (hη.trans_le hu').le
  refine defuzzLeakageRatio_lt_of_integrand_le_and_half_lt hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
    hΔ₁ hφ hΔ₂ hΔ₃ hψ (hΔ₄.trans hΔ₄') (fun α hα ↦ ?_) ?_
  · rw [← sub_nonneg, leakageRatioIntegrand_sub_right_spread hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₄' hα]
    exact mul_nonneg (mul_nonneg (sub_pos.mpr hΔ₄').le (sub_nonneg.mpr hα.2))
      (hpos_core α hα).le
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [← sub_pos, leakageRatioIntegrand_sub_right_spread hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₄' hhalf]
    exact mul_pos (mul_pos (sub_pos.mpr hΔ₄') (by norm_num)) (hpos_core (1 / 2) hhalf)

/-- Increasing the upper leakage spread from `Δ₄` to `Δ₄'` strictly decreases `fuzzyOptOrderQty`
for all `0 < h`, `0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄ < Δ₄'`. -/
theorem fuzzyOptOrderQty_gt_of_right_spread_lt {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hΔ₄' : Δ₄ < Δ₄') :
    fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄' < fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ :=
  (fuzzyOptOrderQty_lt_iff_defuzzLeakageRatio_gt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
    hΔ₃ hψ (hΔ₄.trans hΔ₄')).mpr
    (defuzzLeakageRatio_lt_of_right_spread_lt hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₄')

/-- Increasing the upper leakage spread from `Δ₄` to `Δ₄'` strictly decreases `relOrderQtyVar`
for all `0 < h`, `0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄ < Δ₄'`. -/
theorem relOrderQtyVar_gt_of_right_spread_lt {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hΔ₄' : Δ₄ < Δ₄') :
    relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄' < relOrderQtyVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ :=
  (relOrderQtyVar_lt_iff_defuzzLeakageRatio_gt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
    hΔ₃ hψ (hΔ₄.trans hΔ₄')).mpr
    (defuzzLeakageRatio_lt_of_right_spread_lt hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₄')

/-- Increasing the upper leakage spread from `Δ₄` to `Δ₄'` strictly increases `fuzzyMinTotalCost`
for all `0 < h`, `0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄ < Δ₄'`. -/
theorem fuzzyMinTotalCost_lt_of_right_spread_lt {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hΔ₄' : Δ₄ < Δ₄') :
    fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄' :=
  (fuzzyMinTotalCost_lt_iff_defuzzLeakageRatio_lt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
    hΔ₃ hψ (hΔ₄.trans hΔ₄')).mpr
    (defuzzLeakageRatio_lt_of_right_spread_lt hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₄')

/-- Increasing the upper leakage spread from `Δ₄` to `Δ₄'` strictly increases `relTotalCostVar`
for all `0 < h`, `0 < s`, `0 < Δ₁ < φ`, `0 < Δ₂`, `0 < Δ₃ < ψ`, and `0 < Δ₄ < Δ₄'`. -/
theorem relTotalCostVar_lt_of_right_spread_lt {h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ Δ₄' : ℝ}
    (hh : 0 < h) (hs : 0 < s)
    (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) (hΔ₄' : Δ₄ < Δ₄') :
    relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < relTotalCostVar h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄' :=
  (relTotalCostVar_lt_iff_defuzzLeakageRatio_lt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
    hΔ₃ hψ (hΔ₄.trans hΔ₄')).mpr
    (defuzzLeakageRatio_lt_of_right_spread_lt hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄ hΔ₄')

/-! ### 3. Symmetric-spread sensitivity laws and comparison with the crisp baseline -/

/-- Under symmetric demand spread `Δ₁ = Δ₂ = v` and symmetric leakage spread `Δ₃ = Δ₄ = u` with
`0 < v < φ` and `0 < u < ψ`, `leakageRatioIntegrand φ ψ v v u u α` simplifies on `[0, 1]` to a
single rational function of `(1 - α) ^ 2`. -/
theorem leakageRatioIntegrand_symm_eq {φ ψ v u α : ℝ}
    (hv : 0 < v) (hφ : v < φ) (hu : 0 < u) (hψ : u < ψ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    leakageRatioIntegrand φ ψ v v u u α =
      (2 * ψ * (φ + ψ) + 2 * (1 - α) ^ 2 * u * (v + u)) /
        ((φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2) := by
  have hd₁ : 0 < ((φ + ψ) + (v + u)) - (v + u) * α := by nlinarith [hα.2]
  have hd₂ : 0 < ((φ + ψ) - (v + u)) + (v + u) * α := by nlinarith [hα.1]
  have hprod : (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2 =
      (((φ + ψ) + (v + u)) - (v + u) * α) * (((φ + ψ) - (v + u)) + (v + u) * α) := by ring
  have hd₃ : 0 < (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2 := by
    rw [hprod]
    exact mul_pos hd₁ hd₂
  rw [leakageRatioIntegrand_def, div_add_div _ _ hd₁.ne' hd₂.ne',
    div_eq_div_iff (mul_ne_zero hd₁.ne' hd₂.ne') hd₃.ne']
  ring

/-- Under symmetric spreads `Δ₁ = Δ₂ = v` and `Δ₃ = Δ₄ = u` with `0 < v < φ` and `0 < u < ψ`, the
defuzzified leakage ratio strictly exceeds the deterministic leakage ratio `ψ / (φ + ψ)`. -/
theorem crispLeakageRatio_lt_defuzzLeakageRatio_symm {φ ψ v u : ℝ}
    (hv : 0 < v) (hφ : v < φ) (hu : 0 < u) (hψ : u < ψ) :
    ψ / (φ + ψ) < defuzzLeakageRatio φ ψ v v u u := by
  have hη : 0 < φ + ψ := by linarith
  have hconst : ψ / (φ + ψ) = (1 / 2 : ℝ) * ∫ _ in (0 : ℝ)..1, 2 * ψ / (φ + ψ) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hconst, defuzzLeakageRatio_eq_integral hv hφ hv hu hψ hu,
    mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hdiff : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      leakageRatioIntegrand φ ψ v v u u α - 2 * ψ / (φ + ψ) =
        2 * (1 - α) ^ 2 * (v + u) * (u * (φ + ψ) + ψ * (v + u)) /
          (((φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2) * (φ + ψ)) := by
    intro α hα
    have hd₁ : 0 < ((φ + ψ) + (v + u)) - (v + u) * α := by nlinarith [hα.2]
    have hd₂ : 0 < ((φ + ψ) - (v + u)) + (v + u) * α := by nlinarith [hα.1]
    have hd₃ : 0 < (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2 := by
      have hprod : (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2 =
          (((φ + ψ) + (v + u)) - (v + u) * α) * (((φ + ψ) - (v + u)) + (v + u) * α) := by ring
      rw [hprod]
      exact mul_pos hd₁ hd₂
    rw [leakageRatioIntegrand_symm_eq hv hφ hu hψ hα, div_sub_div _ _ hd₃.ne' hη.ne']
    congr 1
    ring
  have hden_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      0 < ((φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2) * (φ + ψ) := by
    intro α hα
    have hd₁ : 0 < ((φ + ψ) + (v + u)) - (v + u) * α := by nlinarith [hα.2]
    have hd₂ : 0 < ((φ + ψ) - (v + u)) + (v + u) * α := by nlinarith [hα.1]
    have hprod : (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v + u) ^ 2 =
        (((φ + ψ) + (v + u)) - (v + u) * α) * (((φ + ψ) - (v + u)) + (v + u) * α) := by ring
    rw [hprod]
    exact mul_pos (mul_pos hd₁ hd₂) hη
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    continuousOn_const
    (continuousOn_leakageRatioIntegrand_of_admissible hv hφ hv hu hψ hu)
    (fun α hα ↦ ?_) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
    rw [← sub_nonneg, hdiff α hα_Icc]
    have hψ_pos : 0 < ψ := hu.trans hψ
    have hd := hden_pos α hα_Icc
    positivity
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [← sub_pos, hdiff (1 / 2) hhalf]
    have hψ_pos : 0 < ψ := hu.trans hψ
    have hd := hden_pos (1 / 2) hhalf
    positivity

/-- Under symmetric spreads `Δ₁ = Δ₂ = v` and `Δ₃ = Δ₄ = u` with `0 < h`, `0 < s`, `0 < v < φ`, and
`0 < u < ψ`, the fuzzy optimal order quantity is strictly smaller than `crispOptOrderQty`. -/
theorem fuzzyOptOrderQty_symm_lt_crispOptOrderQty {h s φ ψ v u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ) (hu : 0 < u) (hψ : u < ψ) :
    fuzzyOptOrderQty h s φ ψ v v u u < crispOptOrderQty h s φ ψ := by
  have hφ_pos : 0 < φ := hv.trans hφ
  have hψ_pos : 0 < ψ := hu.trans hψ
  have hζ_lt := crispLeakageRatio_lt_defuzzLeakageRatio_symm hv hφ hu hψ
  have hζ_pos := defuzzLeakageRatio_pos hv hφ hv hu hψ hu
  have hnum : 0 < 2 * s * φ := by positivity
  have hden_c : 0 < h * (1 + ψ / (φ + ψ)) := by positivity
  have hden_f : 0 < h * (1 + defuzzLeakageRatio φ ψ v v u u) := by positivity
  rw [fuzzyOptOrderQty_def, crispOptOrderQty_def, defuzzDemandRate_same,
    Real.sqrt_lt_sqrt_iff (div_nonneg hnum.le hden_f.le),
    div_lt_div_left_iff_of_pos hnum hden_c hden_f,
    mul_lt_mul_iff_right₀ hh, add_lt_add_iff_left]
  exact hζ_lt

/-- Under symmetric spreads `Δ₁ = Δ₂ = v` and `Δ₃ = Δ₄ = u` with `0 < h`, `0 < s`, `0 < v < φ`, and
`0 < u < ψ`, the relative order quantity variation `relOrderQtyVar` is strictly negative. -/
theorem relOrderQtyVar_symm_neg {h s φ ψ v u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ) (hu : 0 < u) (hψ : u < ψ) :
    relOrderQtyVar h s φ ψ v v u u < 0 :=
  (relOrderQtyVar_neg_iff hh hs (hv.trans hφ) (hu.trans hψ).le).mpr
    (fuzzyOptOrderQty_symm_lt_crispOptOrderQty hh hs hv hφ hu hψ)

/-- Under symmetric spreads `Δ₁ = Δ₂ = v` and `Δ₃ = Δ₄ = u` with `0 < h`, `0 < s`, `0 < v < φ`, and
`0 < u < ψ`, the fuzzy minimum average total cost strictly exceeds `crispMinTotalCost`. -/
theorem crispMinTotalCost_lt_fuzzyMinTotalCost_symm {h s φ ψ v u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ) (hu : 0 < u) (hψ : u < ψ) :
    crispMinTotalCost h s φ ψ < fuzzyMinTotalCost h s φ ψ v v u u := by
  have hφ_pos : 0 < φ := hv.trans hφ
  have hψ_pos : 0 < ψ := hu.trans hψ
  have hc : 0 < 2 * s * φ * h := by positivity
  rw [crispMinTotalCost_eq_sqrt hh hs hφ_pos hψ_pos.le,
    fuzzyMinTotalCost_eq_sqrt hh hs hv hφ hv hu hψ hu, defuzzDemandRate_same,
    Real.sqrt_lt_sqrt_iff (by positivity),
    mul_lt_mul_iff_right₀ hc, add_lt_add_iff_left]
  exact crispLeakageRatio_lt_defuzzLeakageRatio_symm hv hφ hu hψ

/-- Under symmetric spreads `Δ₁ = Δ₂ = v` and `Δ₃ = Δ₄ = u` with `0 < h`, `0 < s`, `0 < v < φ`, and
`0 < u < ψ`, the relative minimum total cost variation `relTotalCostVar` is strictly positive. -/
theorem relTotalCostVar_symm_pos {h s φ ψ v u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ) (hu : 0 < u) (hψ : u < ψ) :
    0 < relTotalCostVar h s φ ψ v v u u :=
  (relTotalCostVar_pos_iff hh hs (hv.trans hφ) (hu.trans hψ).le).mpr
    (crispMinTotalCost_lt_fuzzyMinTotalCost_symm hh hs hv hφ hu hψ)

private lemma defuzzLeakageRatio_symm_lt_of_le_of_lt {φ ψ v₁ v₂ u₁ u₂ : ℝ}
    (hv₁ : 0 < v₁) (hvv : v₁ ≤ v₂) (hv₂ : v₂ < φ)
    (hu₁ : 0 < u₁) (huu : u₁ ≤ u₂) (hu₂ : u₂ < ψ)
    (hstrict : v₁ < v₂ ∨ u₁ < u₂) :
    defuzzLeakageRatio φ ψ v₁ v₁ u₁ u₁ < defuzzLeakageRatio φ ψ v₂ v₂ u₂ u₂ := by
  have hsum_lt : v₁ + u₁ < v₂ + u₂ := by
    rcases hstrict with hv_lt | hu_lt <;> linarith
  have hprod_lt : u₁ * (v₁ + u₁) < u₂ * (v₂ + u₂) :=
    mul_lt_mul' huu hsum_lt (by positivity) (hu₁.trans_le huu)
  have hsq_lt : (v₁ + u₁) ^ 2 < (v₂ + u₂) ^ 2 :=
    sq_lt_sq' (by linarith) hsum_lt
  have hden₂_pos : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      0 < (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v₂ + u₂) ^ 2 := by
    intro α hα
    have hd₁ : 0 < ((φ + ψ) + (v₂ + u₂)) - (v₂ + u₂) * α := by nlinarith [hα.2]
    have hd₂ : 0 < ((φ + ψ) - (v₂ + u₂)) + (v₂ + u₂) * α := by nlinarith [hα.1]
    have hprod : (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v₂ + u₂) ^ 2 =
        (((φ + ψ) + (v₂ + u₂)) - (v₂ + u₂) * α) * (((φ + ψ) - (v₂ + u₂)) + (v₂ + u₂) * α) := by
      ring
    rw [hprod]
    exact mul_pos hd₁ hd₂
  refine defuzzLeakageRatio_lt_of_integrand_le_and_half_lt
    hv₁ (hvv.trans_lt hv₂) hv₁ hu₁ (huu.trans_lt hu₂) hu₁
    (hv₁.trans_le hvv) hv₂ (hv₁.trans_le hvv) (hu₁.trans_le huu) hu₂ (hu₁.trans_le huu)
    (fun α hα ↦ ?_) ?_
  · rw [leakageRatioIntegrand_symm_eq hv₁ (hvv.trans_lt hv₂) hu₁ (huu.trans_lt hu₂) hα,
      leakageRatioIntegrand_symm_eq (hv₁.trans_le hvv) hv₂ (hu₁.trans_le huu) hu₂ hα]
    have ht_sq : 0 ≤ (1 - α) ^ 2 := sq_nonneg (1 - α)
    have hv₂_pos : 0 < v₂ := hv₁.trans_le hvv
    have hu₂_pos : 0 < u₂ := hu₁.trans_le huu
    have hφ_pos : 0 < φ := hv₂_pos.trans hv₂
    have hψ_pos : 0 < ψ := hu₂_pos.trans hu₂
    have hnum_le :
        2 * ψ * (φ + ψ) + 2 * (1 - α) ^ 2 * u₁ * (v₁ + u₁) ≤
          2 * ψ * (φ + ψ) + 2 * (1 - α) ^ 2 * u₂ * (v₂ + u₂) := by nlinarith
    have hden_le :
        (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v₂ + u₂) ^ 2 ≤
          (φ + ψ) ^ 2 - (1 - α) ^ 2 * (v₁ + u₁) ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) hnum_le (hden₂_pos α hα) hden_le
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [leakageRatioIntegrand_symm_eq hv₁ (hvv.trans_lt hv₂) hu₁ (huu.trans_lt hu₂) hhalf,
      leakageRatioIntegrand_symm_eq (hv₁.trans_le hvv) hv₂ (hu₁.trans_le huu) hu₂ hhalf]
    have hv₂_pos : 0 < v₂ := hv₁.trans_le hvv
    have hu₂_pos : 0 < u₂ := hu₁.trans_le huu
    have hφ_pos : 0 < φ := hv₂_pos.trans hv₂
    have hψ_pos : 0 < ψ := hu₂_pos.trans hu₂
    have hnum_lt :
        2 * ψ * (φ + ψ) + 2 * (1 - (1 / 2 : ℝ)) ^ 2 * u₁ * (v₁ + u₁) <
          2 * ψ * (φ + ψ) + 2 * (1 - (1 / 2 : ℝ)) ^ 2 * u₂ * (v₂ + u₂) := by linarith
    have hden_lt :
        (φ + ψ) ^ 2 - (1 - (1 / 2 : ℝ)) ^ 2 * (v₂ + u₂) ^ 2 <
          (φ + ψ) ^ 2 - (1 - (1 / 2 : ℝ)) ^ 2 * (v₁ + u₁) ^ 2 := by linarith
    exact div_lt_div₀ hnum_lt hden_lt.le (by positivity) (hden₂_pos (1 / 2) hhalf)

/-- Strict monotonicity of `defuzzLeakageRatio φ ψ v v u u` with respect to the symmetric leakage
spread `0 < u₁ < u₂ < ψ` for any fixed symmetric demand spread `0 < v < φ`. -/
theorem defuzzLeakageRatio_symm_strictMono_leakage {φ ψ v u₁ u₂ : ℝ}
    (hv : 0 < v) (hφ : v < φ) (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hψ : u₂ < ψ) :
    defuzzLeakageRatio φ ψ v v u₁ u₁ < defuzzLeakageRatio φ ψ v v u₂ u₂ :=
  defuzzLeakageRatio_symm_lt_of_le_of_lt hv le_rfl hφ hu₁ hu.le hψ (Or.inr hu)

/-- Strict decrease of `fuzzyOptOrderQty h s φ ψ v v u u` as the symmetric leakage spread increases
(`0 < u₁ < u₂ < ψ`) for any `0 < h`, `0 < s`, and `0 < v < φ`. -/
theorem fuzzyOptOrderQty_symm_strictAnti_leakage {h s φ ψ v u₁ u₂ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ)
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hψ : u₂ < ψ) :
    fuzzyOptOrderQty h s φ ψ v v u₂ u₂ < fuzzyOptOrderQty h s φ ψ v v u₁ u₁ :=
  (fuzzyOptOrderQty_lt_iff_defuzzLeakageRatio_gt hh hs hv hφ hv
    hu₁ (hu.trans hψ) hu₁ (hu₁.trans hu) hψ (hu₁.trans hu)).mpr
    (defuzzLeakageRatio_symm_strictMono_leakage hv hφ hu₁ hu hψ)

/-- Strict decrease of `relOrderQtyVar h s φ ψ v v u u` as the symmetric leakage spread increases
(`0 < u₁ < u₂ < ψ`) for any `0 < h`, `0 < s`, and `0 < v < φ`. -/
theorem relOrderQtyVar_symm_strictAnti_leakage {h s φ ψ v u₁ u₂ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ)
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hψ : u₂ < ψ) :
    relOrderQtyVar h s φ ψ v v u₂ u₂ < relOrderQtyVar h s φ ψ v v u₁ u₁ :=
  (relOrderQtyVar_lt_iff_defuzzLeakageRatio_gt hh hs hv hφ hv
    hu₁ (hu.trans hψ) hu₁ (hu₁.trans hu) hψ (hu₁.trans hu)).mpr
    (defuzzLeakageRatio_symm_strictMono_leakage hv hφ hu₁ hu hψ)

/-- Strict increase of `fuzzyMinTotalCost h s φ ψ v v u u` as the symmetric leakage spread increases
(`0 < u₁ < u₂ < ψ`) for any `0 < h`, `0 < s`, and `0 < v < φ`. -/
theorem fuzzyMinTotalCost_symm_strictMono_leakage {h s φ ψ v u₁ u₂ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ)
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hψ : u₂ < ψ) :
    fuzzyMinTotalCost h s φ ψ v v u₁ u₁ < fuzzyMinTotalCost h s φ ψ v v u₂ u₂ :=
  (fuzzyMinTotalCost_lt_iff_defuzzLeakageRatio_lt hh hs hv hφ hv
    hu₁ (hu.trans hψ) hu₁ (hu₁.trans hu) hψ (hu₁.trans hu)).mpr
    (defuzzLeakageRatio_symm_strictMono_leakage hv hφ hu₁ hu hψ)

/-- Strict increase of `relTotalCostVar h s φ ψ v v u u` as the symmetric leakage spread increases
(`0 < u₁ < u₂ < ψ`) for any `0 < h`, `0 < s`, and `0 < v < φ`. -/
theorem relTotalCostVar_symm_strictMono_leakage {h s φ ψ v u₁ u₂ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv : 0 < v) (hφ : v < φ)
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hψ : u₂ < ψ) :
    relTotalCostVar h s φ ψ v v u₁ u₁ < relTotalCostVar h s φ ψ v v u₂ u₂ :=
  (relTotalCostVar_lt_iff_defuzzLeakageRatio_lt hh hs hv hφ hv
    hu₁ (hu.trans hψ) hu₁ (hu₁.trans hu) hψ (hu₁.trans hu)).mpr
    (defuzzLeakageRatio_symm_strictMono_leakage hv hφ hu₁ hu hψ)

/-- Strict monotonicity of `defuzzLeakageRatio φ ψ v v u u` with respect to the symmetric demand
spread `0 < v₁ < v₂ < φ` for any fixed symmetric leakage spread `0 < u < ψ`. -/
theorem defuzzLeakageRatio_symm_strictMono_demand {φ ψ v₁ v₂ u : ℝ}
    (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hφ : v₂ < φ) (hu : 0 < u) (hψ : u < ψ) :
    defuzzLeakageRatio φ ψ v₁ v₁ u u < defuzzLeakageRatio φ ψ v₂ v₂ u u :=
  defuzzLeakageRatio_symm_lt_of_le_of_lt hv₁ hv.le hφ hu le_rfl hψ (Or.inl hv)

/-- Strict decrease of `fuzzyOptOrderQty h s φ ψ v v u u` as the symmetric demand spread increases
(`0 < v₁ < v₂ < φ`) for any `0 < h`, `0 < s`, and `0 < u < ψ`. -/
theorem fuzzyOptOrderQty_symm_strictAnti_demand {h s φ ψ v₁ v₂ u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hφ : v₂ < φ)
    (hu : 0 < u) (hψ : u < ψ) :
    fuzzyOptOrderQty h s φ ψ v₂ v₂ u u < fuzzyOptOrderQty h s φ ψ v₁ v₁ u u := by
  have hφ_pos : 0 < φ := (hv₁.trans hv).trans hφ
  have hζ₁ := defuzzLeakageRatio_pos hv₁ (hv.trans hφ) hv₁ hu hψ hu
  have hζ₂ := defuzzLeakageRatio_pos (hv₁.trans hv) hφ (hv₁.trans hv) hu hψ hu
  have hnum : 0 < 2 * s * φ := by positivity
  have hden₁ : 0 < h * (1 + defuzzLeakageRatio φ ψ v₁ v₁ u u) := by positivity
  have hden₂ : 0 < h * (1 + defuzzLeakageRatio φ ψ v₂ v₂ u u) := by positivity
  rw [fuzzyOptOrderQty_def, fuzzyOptOrderQty_def, defuzzDemandRate_same, defuzzDemandRate_same,
    Real.sqrt_lt_sqrt_iff (div_nonneg hnum.le hden₂.le),
    div_lt_div_left_iff_of_pos hnum hden₁ hden₂,
    mul_lt_mul_iff_right₀ hh, add_lt_add_iff_left]
  exact defuzzLeakageRatio_symm_strictMono_demand hv₁ hv hφ hu hψ

/-- Strict decrease of `relOrderQtyVar h s φ ψ v v u u` as the symmetric demand spread increases
(`0 < v₁ < v₂ < φ`) for any `0 < h`, `0 < s`, and `0 < u < ψ`. -/
theorem relOrderQtyVar_symm_strictAnti_demand {h s φ ψ v₁ v₂ u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hφ : v₂ < φ)
    (hu : 0 < u) (hψ : u < ψ) :
    relOrderQtyVar h s φ ψ v₂ v₂ u u < relOrderQtyVar h s φ ψ v₁ v₁ u u :=
  (relOrderQtyVar_lt_iff hh hs ((hv₁.trans hv).trans hφ) (hu.trans hψ).le).mpr
    (fuzzyOptOrderQty_symm_strictAnti_demand hh hs hv₁ hv hφ hu hψ)

/-- Strict increase of `fuzzyMinTotalCost h s φ ψ v v u u` as the symmetric demand spread increases
(`0 < v₁ < v₂ < φ`) for any `0 < h`, `0 < s`, and `0 < u < ψ`. -/
theorem fuzzyMinTotalCost_symm_strictMono_demand {h s φ ψ v₁ v₂ u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hφ : v₂ < φ)
    (hu : 0 < u) (hψ : u < ψ) :
    fuzzyMinTotalCost h s φ ψ v₁ v₁ u u < fuzzyMinTotalCost h s φ ψ v₂ v₂ u u := by
  have hφ_pos : 0 < φ := (hv₁.trans hv).trans hφ
  have hζ₁ := defuzzLeakageRatio_pos hv₁ (hv.trans hφ) hv₁ hu hψ hu
  have hc : 0 < 2 * s * φ * h := by positivity
  rw [fuzzyMinTotalCost_eq_sqrt hh hs hv₁ (hv.trans hφ) hv₁ hu hψ hu,
    fuzzyMinTotalCost_eq_sqrt hh hs (hv₁.trans hv) hφ (hv₁.trans hv) hu hψ hu,
    defuzzDemandRate_same, defuzzDemandRate_same,
    Real.sqrt_lt_sqrt_iff (by positivity),
    mul_lt_mul_iff_right₀ hc, add_lt_add_iff_left]
  exact defuzzLeakageRatio_symm_strictMono_demand hv₁ hv hφ hu hψ

/-- Strict increase of `relTotalCostVar h s φ ψ v v u u` as the symmetric demand spread increases
(`0 < v₁ < v₂ < φ`) for any `0 < h`, `0 < s`, and `0 < u < ψ`. -/
theorem relTotalCostVar_symm_strictMono_demand {h s φ ψ v₁ v₂ u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hφ : v₂ < φ)
    (hu : 0 < u) (hψ : u < ψ) :
    relTotalCostVar h s φ ψ v₁ v₁ u u < relTotalCostVar h s φ ψ v₂ v₂ u u :=
  (relTotalCostVar_lt_iff hh hs ((hv₁.trans hv).trans hφ) (hu.trans hψ).le).mpr
    (fuzzyMinTotalCost_symm_strictMono_demand hh hs hv₁ hv hφ hu hψ)

/-! ### 4. Benchmark counterexamples for the leakage-ratio sign and fixed-demand sensitivity -/

/-- At benchmark parameters `φ = 600` and `ψ = 10`, both `FuzzySet.signedDist (fuzzyLeakageRatio
600 10 Δ₁ Δ₂ Δ₃ Δ₄)` and `defuzzLeakageRatio 600 10 Δ₁ Δ₂ Δ₃ Δ₄` are strictly positive for all
`0 < Δ₁, Δ₂ < 600` and `0 < Δ₃, Δ₄ < 10`, and specifically exceed `16 / 1000` at
`(Δ₁, Δ₂, Δ₃, Δ₄) = (100, 100, 1, 2)`. -/
theorem erratum2_table1_leakageRatio_pos :
    (∀ ⦃Δ₁ Δ₂ Δ₃ Δ₄ : ℝ⦄,
      0 < Δ₁ → Δ₁ < 600 → 0 < Δ₂ → Δ₂ < 600 →
      0 < Δ₃ → Δ₃ < 10 → 0 < Δ₄ → Δ₄ < 10 →
        0 < FuzzySet.signedDist (fuzzyLeakageRatio 600 10 Δ₁ Δ₂ Δ₃ Δ₄) ∧
          0 < defuzzLeakageRatio 600 10 Δ₁ Δ₂ Δ₃ Δ₄) ∧
      (16 / 1000 : ℝ) < FuzzySet.signedDist (fuzzyLeakageRatio 600 10 100 100 1 2) ∧
      (16 / 1000 : ℝ) < defuzzLeakageRatio 600 10 100 100 1 2 := by
  have h12 : (16 / 1000 : ℝ) < defuzzLeakageRatio 600 10 100 100 1 2 := by
    calc
      (16 / 1000 : ℝ) < 10 / (600 + 10) := by norm_num
      _ < defuzzLeakageRatio 600 10 100 100 1 1 :=
          crispLeakageRatio_lt_defuzzLeakageRatio_symm (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
      _ < defuzzLeakageRatio 600 10 100 100 1 2 :=
          defuzzLeakageRatio_lt_of_right_spread_lt (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun _ _ _ _ hΔ₁ hφ hΔ₂ _ hΔ₃ hψ hΔ₄ _ ↦
    ⟨signedDist_fuzzyLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
      defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄⟩, ?_, h12⟩
  rwa [signedDist_fuzzyLeakageRatio_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]

/-- At benchmark parameters `(h, s, φ, ψ) = (10, 100, 600, 10)` and fixed demand spreads
`(Δ₁, Δ₂) = (100, 100)`, increasing the leakage spreads from `(1, 1)` to `(1, 2)` and from `(1, 1)`
to `(4, 4)` strictly decreases `fuzzyOptOrderQty` and `relOrderQtyVar` while strictly increasing
`fuzzyMinTotalCost` and `relTotalCostVar`. -/
theorem erratum2_obs1_table1_counterexample :
    (fuzzyOptOrderQty 10 100 600 10 100 100 1 2 <
        fuzzyOptOrderQty 10 100 600 10 100 100 1 1 ∧
      relOrderQtyVar 10 100 600 10 100 100 1 2 <
        relOrderQtyVar 10 100 600 10 100 100 1 1 ∧
      fuzzyMinTotalCost 10 100 600 10 100 100 1 1 <
        fuzzyMinTotalCost 10 100 600 10 100 100 1 2 ∧
      relTotalCostVar 10 100 600 10 100 100 1 1 <
        relTotalCostVar 10 100 600 10 100 100 1 2) ∧
    (fuzzyOptOrderQty 10 100 600 10 100 100 4 4 <
        fuzzyOptOrderQty 10 100 600 10 100 100 1 1 ∧
      relOrderQtyVar 10 100 600 10 100 100 4 4 <
        relOrderQtyVar 10 100 600 10 100 100 1 1 ∧
      fuzzyMinTotalCost 10 100 600 10 100 100 1 1 <
        fuzzyMinTotalCost 10 100 600 10 100 100 4 4 ∧
      relTotalCostVar 10 100 600 10 100 100 1 1 <
        relTotalCostVar 10 100 600 10 100 100 4 4) :=
  ⟨⟨fuzzyOptOrderQty_gt_of_right_spread_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    relOrderQtyVar_gt_of_right_spread_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fuzzyMinTotalCost_lt_of_right_spread_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    relTotalCostVar_lt_of_right_spread_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
   ⟨fuzzyOptOrderQty_symm_strictAnti_leakage (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    relOrderQtyVar_symm_strictAnti_leakage (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fuzzyMinTotalCost_symm_strictMono_leakage (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    relTotalCostVar_symm_strictMono_leakage (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩⟩

/-! ### 5. General criterion and benchmark verification for fixed leakage spreads -/

/-- Exact comparison criterion for `fuzzyOptOrderQty` across demand spread pairs `(Δ₁, Δ₂)` and
`(Δ₁', Δ₂')` at fixed leakage spreads `(Δ₃, Δ₄)` when `(Δ₁, Δ₂)` and `(Δ₃, Δ₄)` are admissible. -/
theorem fuzzyOptOrderQty_lt_iff_demand_div_lt
    {h s φ ψ Δ₁ Δ₂ Δ₁' Δ₂' Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyOptOrderQty h s φ ψ Δ₁' Δ₂' Δ₃ Δ₄ ↔
      defuzzDemandRate φ Δ₁ Δ₂ / (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) <
        defuzzDemandRate φ Δ₁' Δ₂' / (1 + defuzzLeakageRatio φ ψ Δ₁' Δ₂' Δ₃ Δ₄) := by
  have hδ := defuzzDemandRate_pos hΔ₁ hφ hΔ₂
  have hζ := defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  have hc : 0 < 2 * s / h := by positivity
  have hrew : ∀ d r : ℝ, 2 * s * d / (h * (1 + r)) = (2 * s / h) * (d / (1 + r)) := fun d r ↦
    (div_mul_div_comm (2 * s) h d (1 + r)).symm
  rw [fuzzyOptOrderQty_def, fuzzyOptOrderQty_def, hrew, hrew,
    Real.sqrt_lt_sqrt_iff (by positivity), mul_lt_mul_iff_right₀ hc]

/-- Exact comparison criterion for `fuzzyMinTotalCost` across two admissible demand spread pairs
`(Δ₁, Δ₂)` and `(Δ₁', Δ₂')` at fixed leakage spreads `(Δ₃, Δ₄)`. -/
theorem fuzzyMinTotalCost_lt_iff_demand_mul_lt
    {h s φ ψ Δ₁ Δ₂ Δ₁' Δ₂' Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₁' : 0 < Δ₁') (hφ' : Δ₁' < φ) (hΔ₂' : 0 < Δ₂')
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyMinTotalCost h s φ ψ Δ₁' Δ₂' Δ₃ Δ₄ ↔
      defuzzDemandRate φ Δ₁ Δ₂ * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) <
        defuzzDemandRate φ Δ₁' Δ₂' * (1 + defuzzLeakageRatio φ ψ Δ₁' Δ₂' Δ₃ Δ₄) := by
  have hδ := defuzzDemandRate_pos hΔ₁ hφ hΔ₂
  have hζ := defuzzLeakageRatio_pos hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄
  have hc : 0 < 2 * s * h := by positivity
  have hrew : ∀ d r : ℝ, 2 * s * d * h * (1 + r) = (2 * s * h) * (d * (1 + r)) := fun d r ↦ by
    ring
  rw [fuzzyMinTotalCost_eq_sqrt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄,
    fuzzyMinTotalCost_eq_sqrt hh hs hΔ₁' hφ' hΔ₂' hΔ₃ hψ hΔ₄,
    hrew, hrew, Real.sqrt_lt_sqrt_iff (by positivity), mul_lt_mul_iff_right₀ hc]

/-- Necessary and sufficient analytical condition for both `fuzzyOptOrderQty` and
`fuzzyMinTotalCost` to increase simultaneously when the demand spreads change from `(Δ₁, Δ₂)` to
`(Δ₁', Δ₂')` at fixed leakage spreads `(Δ₃, Δ₄)`. -/
theorem obs2_orderQty_and_cost_lt_iff
    {h s φ ψ Δ₁ Δ₂ Δ₁' Δ₂' Δ₃ Δ₄ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hΔ₁ : 0 < Δ₁) (hφ : Δ₁ < φ) (hΔ₂ : 0 < Δ₂)
    (hΔ₁' : 0 < Δ₁') (hφ' : Δ₁' < φ) (hΔ₂' : 0 < Δ₂')
    (hΔ₃ : 0 < Δ₃) (hψ : Δ₃ < ψ) (hΔ₄ : 0 < Δ₄) :
    (fuzzyOptOrderQty h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyOptOrderQty h s φ ψ Δ₁' Δ₂' Δ₃ Δ₄ ∧
        fuzzyMinTotalCost h s φ ψ Δ₁ Δ₂ Δ₃ Δ₄ < fuzzyMinTotalCost h s φ ψ Δ₁' Δ₂' Δ₃ Δ₄) ↔
      (defuzzDemandRate φ Δ₁ Δ₂ / (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) <
          defuzzDemandRate φ Δ₁' Δ₂' / (1 + defuzzLeakageRatio φ ψ Δ₁' Δ₂' Δ₃ Δ₄) ∧
        defuzzDemandRate φ Δ₁ Δ₂ * (1 + defuzzLeakageRatio φ ψ Δ₁ Δ₂ Δ₃ Δ₄) <
          defuzzDemandRate φ Δ₁' Δ₂' * (1 + defuzzLeakageRatio φ ψ Δ₁' Δ₂' Δ₃ Δ₄)) :=
  and_congr
    (fuzzyOptOrderQty_lt_iff_demand_div_lt hh hs hΔ₁ hφ hΔ₂ hΔ₃ hψ hΔ₄)
    (fuzzyMinTotalCost_lt_iff_demand_mul_lt hh hs hΔ₁ hφ hΔ₂ hΔ₁' hφ' hΔ₂' hΔ₃ hψ hΔ₄)

/-- Uniform rational enclosure `98 / 10000 ≤ defuzzLeakageRatio 600 10 Δ₁ Δ₂ Δ₃ Δ₄ ≤ 281 / 10000`
at `φ = 600` and `ψ = 10` across all spreads satisfying `0 < Δ₁ ≤ 200`, `0 < Δ₂ ≤ 300`,
`1 ≤ Δ₃ ≤ 7`, and `1 ≤ Δ₄ ≤ 6`. -/
theorem defuzzLeakageRatio_table1_box_bounds {Δ₁ Δ₂ Δ₃ Δ₄ : ℝ}
    (hΔ₁_pos : 0 < Δ₁) (hΔ₁_hi : Δ₁ ≤ 200) (hΔ₂_pos : 0 < Δ₂) (hΔ₂_hi : Δ₂ ≤ 300)
    (hΔ₃_lo : 1 ≤ Δ₃) (hΔ₃_hi : Δ₃ ≤ 7) (hΔ₄_lo : 1 ≤ Δ₄) (hΔ₄_hi : Δ₄ ≤ 6) :
    (98 / 10000 : ℝ) ≤ defuzzLeakageRatio 600 10 Δ₁ Δ₂ Δ₃ Δ₄ ∧
      defuzzLeakageRatio 600 10 Δ₁ Δ₂ Δ₃ Δ₄ ≤ 281 / 10000 := by
  have hφ : Δ₁ < 600 := by linarith
  have hΔ₃_pos : 0 < Δ₃ := by linarith
  have hψ : Δ₃ < 10 := by linarith
  have hΔ₄_pos : 0 < Δ₄ := by linarith
  have hint : IntervalIntegrable (leakageRatioIntegrand 600 10 Δ₁ Δ₂ Δ₃ Δ₄)
      MeasureTheory.volume 0 1 :=
    (continuousOn_leakageRatioIntegrand_of_admissible hΔ₁_pos hφ hΔ₂_pos
      hΔ₃_pos hψ hΔ₄_pos).intervalIntegrable_of_Icc zero_le_one
  have hpw : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (3 / 916 + 10 / 610 : ℝ) ≤ leakageRatioIntegrand 600 10 Δ₁ Δ₂ Δ₃ Δ₄ α ∧
        leakageRatioIntegrand 600 10 Δ₁ Δ₂ Δ₃ Δ₄ α ≤ 10 / 610 + 16 / 403 := by
    intro α ⟨hα0, hα1⟩
    rw [leakageRatioIntegrand_def]
    have ha_lo : 3 ≤ (10 - Δ₃) + Δ₃ * α := by nlinarith
    have ha_hi : (10 - Δ₃) + Δ₃ * α ≤ 10 := by nlinarith
    have hb_lo : 610 ≤ ((600 + 10) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α := by nlinarith
    have hb_hi : ((600 + 10) + (Δ₂ + Δ₄)) - (Δ₂ + Δ₄) * α ≤ 916 := by nlinarith
    have hc_lo : 10 ≤ (10 + Δ₄) - Δ₄ * α := by nlinarith
    have hc_hi : (10 + Δ₄) - Δ₄ * α ≤ 16 := by nlinarith
    have hd_lo : 403 ≤ ((600 + 10) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α := by nlinarith
    have hd_hi : ((600 + 10) - (Δ₁ + Δ₃)) + (Δ₁ + Δ₃) * α ≤ 610 := by nlinarith
    refine ⟨add_le_add (div_le_div₀ (by linarith) ha_lo (by linarith) hb_hi)
        (div_le_div₀ (by linarith) hc_lo (by linarith) hd_hi),
      add_le_add (div_le_div₀ (by norm_num) ha_hi (by norm_num) hb_lo)
        (div_le_div₀ (by norm_num) hc_hi (by norm_num) hd_lo)⟩
  rw [defuzzLeakageRatio_eq_integral hΔ₁_pos hφ hΔ₂_pos hΔ₃_pos hψ hΔ₄_pos]
  have hlo := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
    fun α hα ↦ (hpw α hα).1
  have hhi := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
    fun α hα ↦ (hpw α hα).2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma obs2_step_strict_increase (Δ₁ Δ₂ Δ₁' Δ₂' : ℝ) {Δ₃ Δ₄ : ℝ}
    (hΔ₁_pos : 0 < Δ₁) (hΔ₁_hi : Δ₁ ≤ 200) (hΔ₂_pos : 0 < Δ₂) (hΔ₂_hi : Δ₂ ≤ 300)
    (hΔ₁'_pos : 0 < Δ₁') (hΔ₁'_hi : Δ₁' ≤ 200) (hΔ₂'_pos : 0 < Δ₂') (hΔ₂'_hi : Δ₂' ≤ 300)
    (hΔ₃_lo : 1 ≤ Δ₃) (hΔ₃_hi : Δ₃ ≤ 7) (hΔ₄_lo : 1 ≤ Δ₄) (hΔ₄_hi : Δ₄ ≤ 6)
    (hgap : (10281 : ℝ) * defuzzDemandRate 600 Δ₁ Δ₂ <
      10098 * defuzzDemandRate 600 Δ₁' Δ₂') :
    fuzzyOptOrderQty 10 100 600 10 Δ₁ Δ₂ Δ₃ Δ₄ <
        fuzzyOptOrderQty 10 100 600 10 Δ₁' Δ₂' Δ₃ Δ₄ ∧
      fuzzyMinTotalCost 10 100 600 10 Δ₁ Δ₂ Δ₃ Δ₄ <
        fuzzyMinTotalCost 10 100 600 10 Δ₁' Δ₂' Δ₃ Δ₄ := by
  have hb₁ := defuzzLeakageRatio_table1_box_bounds hΔ₁_pos hΔ₁_hi hΔ₂_pos hΔ₂_hi
    hΔ₃_lo hΔ₃_hi hΔ₄_lo hΔ₄_hi
  have hb₂ := defuzzLeakageRatio_table1_box_bounds hΔ₁'_pos hΔ₁'_hi hΔ₂'_pos hΔ₂'_hi
    hΔ₃_lo hΔ₃_hi hΔ₄_lo hΔ₄_hi
  have hδ₁ := defuzzDemandRate_pos (φ := 600) hΔ₁_pos (by linarith) hΔ₂_pos
  have hδ₂ := defuzzDemandRate_pos (φ := 600) hΔ₁'_pos (by linarith) hΔ₂'_pos
  rw [obs2_orderQty_and_cost_lt_iff (by norm_num) (by norm_num)
    hΔ₁_pos (by linarith) hΔ₂_pos hΔ₁'_pos (by linarith) hΔ₂'_pos
    (by linarith) (by linarith) (by linarith),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  exact ⟨by nlinarith, by nlinarith⟩

/-- At benchmark parameters `(h, s, φ, ψ) = (10, 100, 600, 10)` and every leakage spread pair
`(Δ₃, Δ₄)` with `1 ≤ Δ₃ ≤ 7` and `1 ≤ Δ₄ ≤ 6`, all four quantities `fuzzyOptOrderQty`,
`fuzzyMinTotalCost`, `relOrderQtyVar`, and `relTotalCostVar` strictly increase along the demand
spread progression `(100, 100) → (150, 200) → (200, 300)`. -/
theorem obs2_table1_strict_increase {Δ₃ Δ₄ : ℝ}
    (hΔ₃_lo : 1 ≤ Δ₃) (hΔ₃_hi : Δ₃ ≤ 7) (hΔ₄_lo : 1 ≤ Δ₄) (hΔ₄_hi : Δ₄ ≤ 6) :
    (fuzzyOptOrderQty 10 100 600 10 100 100 Δ₃ Δ₄ <
        fuzzyOptOrderQty 10 100 600 10 150 200 Δ₃ Δ₄ ∧
      fuzzyOptOrderQty 10 100 600 10 150 200 Δ₃ Δ₄ <
        fuzzyOptOrderQty 10 100 600 10 200 300 Δ₃ Δ₄) ∧
    (fuzzyMinTotalCost 10 100 600 10 100 100 Δ₃ Δ₄ <
        fuzzyMinTotalCost 10 100 600 10 150 200 Δ₃ Δ₄ ∧
      fuzzyMinTotalCost 10 100 600 10 150 200 Δ₃ Δ₄ <
        fuzzyMinTotalCost 10 100 600 10 200 300 Δ₃ Δ₄) ∧
    (relOrderQtyVar 10 100 600 10 100 100 Δ₃ Δ₄ <
        relOrderQtyVar 10 100 600 10 150 200 Δ₃ Δ₄ ∧
      relOrderQtyVar 10 100 600 10 150 200 Δ₃ Δ₄ <
        relOrderQtyVar 10 100 600 10 200 300 Δ₃ Δ₄) ∧
    (relTotalCostVar 10 100 600 10 100 100 Δ₃ Δ₄ <
        relTotalCostVar 10 100 600 10 150 200 Δ₃ Δ₄ ∧
      relTotalCostVar 10 100 600 10 150 200 Δ₃ Δ₄ <
        relTotalCostVar 10 100 600 10 200 300 Δ₃ Δ₄) := by
  have h12 := obs2_step_strict_increase 100 100 150 200
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hΔ₃_lo hΔ₃_hi hΔ₄_lo hΔ₄_hi (by rw [defuzzDemandRate_def, defuzzDemandRate_def]; norm_num)
  have h23 := obs2_step_strict_increase 150 200 200 300
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hΔ₃_lo hΔ₃_hi hΔ₄_lo hΔ₄_hi (by rw [defuzzDemandRate_def, defuzzDemandRate_def]; norm_num)
  have hrq := fun {a₁ a₂ b₁ b₂ : ℝ} ↦
    (relOrderQtyVar_lt_iff (h := 10) (s := 100) (φ := 600) (ψ := 10)
      (Δ₁ := a₁) (Δ₂ := a₂) (Δ₃ := Δ₃) (Δ₄ := Δ₄) (Δ₁' := b₁) (Δ₂' := b₂) (Δ₃' := Δ₃) (Δ₄' := Δ₄)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
  have hrz := fun {a₁ a₂ b₁ b₂ : ℝ} ↦
    (relTotalCostVar_lt_iff (h := 10) (s := 100) (φ := 600) (ψ := 10)
      (Δ₁ := a₁) (Δ₂ := a₂) (Δ₃ := Δ₃) (Δ₄ := Δ₄) (Δ₁' := b₁) (Δ₂' := b₂) (Δ₃' := Δ₃) (Δ₄' := Δ₄)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
  exact ⟨⟨h12.1, h23.1⟩, ⟨h12.2, h23.2⟩, ⟨hrq h12.1, hrq h23.1⟩, ⟨hrz h12.2, hrz h23.2⟩⟩

end Papers.arxiv_2202_09286.Optimization
