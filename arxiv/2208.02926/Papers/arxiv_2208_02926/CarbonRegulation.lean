module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Mirzaee, Hamed Samarghandi, Keith
   Willoughby, "A robust optimization model for green supplier selection and order allocation in
   a closed-loop supply chain considering cap-and-trade mechanism", arXiv:2208.02926,
   https://arxiv.org/abs/2208.02926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02926.RobustSupplyChain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carbon Regulation Analysis: Scenario Cost Shifts and Cap Sensitivity

Formalization under standard Lean axioms of scenario-constant cost shifts and Section 4.3 of
Mirzaee, Samarghandi, and Willoughby (`arXiv:2208.02926`), extending
`Papers/arxiv_2208_02926/RobustSupplyChain.lean` (carbon-market price dichotomy and government
penalty comparison appear in `Papers/arxiv_2208_02926/CarbonMarketPenalty.lean`):

1. **Scenario-constant cost shifts and trading updates**: invariance of centered deviations,
   `IsYuLiAux`, and `linDeviation` under uniform scenario cost shifts, with exact `robustCostObj`
   translation.
2. **Section 4.3 (CAP sensitivity)**: `withCap` operator, cap independence of objectives,
   feasible-set and optimal-cost monotonicity, closed-form optimal period carbon trading
   (`optCarbonAlpha`, `optCarbonBeta`, `withOptCarbonTrade`), and Coasean cap-shift invariance.

## Main declarations

`costScenario_sub_mean_add_const`, `isYuLiAux_costScenario_add_const_iff`,
`robustCostObj_add_const`, `withCarbonTrade`, `withCarbonTradeAnchored`, `withCap`,
`robustCostObj_opt_antitone_cap`, `robustCostObj_opt_antitone_cap_core`,
`robustCostObj_opt_antitone_cap_literal`, `evalLiteralTotalObj_opt_antitone_cap`,
`evalAbsNormTotalObj_opt_antitone_cap`, `exists_shifting_utopia_nonantitone`,
`maxPeriodEmission`, `optCarbonAlpha`, `optCarbonBeta`, `withOptCarbonTrade`,
`withOptCarbonTradeAnchored`, `robustCostObj_withOptCarbonTrade_le`,
`coasean_capShift_uniformPrice_invariance`, `coasean_capShift_uniformPrice_invariance_core`,
`coasean_capShift_uniformPrice_invariance_literal`, `coasean_capShift_surplus_invariance`,
`coasean_capShift_deficit_invariance`.

## Source correspondence

- Section 4.3 (`main.tex:779-795`, Figure 4): sensitivity analysis on carbon emission cap `CAP_t`.

## Formalization Notes

Recorded separately in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02926

/-! ### 1. Scenario-constant cost shifts and carbon-trading updates -/

section CostShifts

/-- Under probability weights, adding a constant `c` preserves centered scenario cost deviations. -/
theorem costScenario_sub_mean_add_const {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {u u' : DecisionState I J T K S} {c : ℝ} (hPr : Optimization.IsProbWeights P.Pr)
    (hShift : ∀ s, costScenario P u' s = costScenario P u s + c) (s : Fin S) :
    costScenario P u' s - ∑ s', P.Pr s' * costScenario P u' s' =
      costScenario P u s - ∑ s', P.Pr s' * costScenario P u s' := by
  have hMean : (∑ s', P.Pr s' * costScenario P u' s') =
      (∑ s', P.Pr s' * costScenario P u s') + c := by
    simp only [hShift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hPr.sum_eq_one, one_mul]
  rw [hShift s, hMean]; ring

/-- Under probability weights, a scenario-constant shift of `costScenario` preserves `IsYuLiAux`. -/
theorem isYuLiAux_costScenario_add_const_iff {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u u' : DecisionState I J T K S} {c : ℝ}
    (hPr : Optimization.IsProbWeights P.Pr)
    (hShift : ∀ s, costScenario P u' s = costScenario P u s + c) (θ : Fin S → ℝ) :
    IsYuLiAux P.Pr (costScenario P u') θ ↔ IsYuLiAux P.Pr (costScenario P u) θ := by
  simp only [isYuLiAux_iff, costScenario_sub_mean_add_const hPr hShift]

/-- Under probability weights, a scenario-constant shift of `costScenario` preserves `linDeviation`.
-/
theorem linDeviation_costScenario_add_const {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u u' : DecisionState I J T K S} {c : ℝ}
    (hPr : Optimization.IsProbWeights P.Pr)
    (hShift : ∀ s, costScenario P u' s = costScenario P u s + c) (θ : Fin S → ℝ) :
    linDeviation P.Pr (costScenario P u') θ = linDeviation P.Pr (costScenario P u) θ := by
  simp only [linDeviation_def, costScenario_sub_mean_add_const hPr hShift]

/-- Under probability weights, a scenario-constant shift `c` translates `linSolRobust` by `c`. -/
theorem linSolRobust_costScenario_add_const {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u u' : DecisionState I J T K S} {c : ℝ}
    (hPr : Optimization.IsProbWeights P.Pr)
    (hShift : ∀ s, costScenario P u' s = costScenario P u s + c) (lam1 : ℝ) (θ : Fin S → ℝ) :
    linSolRobust P.Pr lam1 (costScenario P u') θ =
      linSolRobust P.Pr lam1 (costScenario P u) θ + c := by
  rw [linSolRobust_def, linSolRobust_def, linDeviation_costScenario_add_const hPr hShift]
  have hMean : (∑ s, P.Pr s * costScenario P u' s) =
      (∑ s, P.Pr s * costScenario P u s) + c := by
    simp only [hShift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hPr.sum_eq_one, one_mul]
  rw [hMean]; ring

/-- Under probability weights, a scenario-constant shift `c` with unchanged `theta1` and
`expectedInfeasibility` translates `robustCostObj` by exact `c`. -/
theorem robustCostObj_add_const {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {u u' : DecisionState I J T K S} {c : ℝ} (hPr : Optimization.IsProbWeights P.Pr)
    (hShift : ∀ s, costScenario P u' s = costScenario P u s + c) (hTh : u'.theta1 = u.theta1)
    (hInf : expectedInfeasibility P u' = expectedInfeasibility P u) (lam1 omega : ℝ) :
    robustCostObj P lam1 omega u' = robustCostObj P lam1 omega u + c := by
  rw [robustCostObj_eq_linSolRobust, robustCostObj_eq_linSolRobust, hTh, hInf,
    linSolRobust_costScenario_add_const hPr hShift]; ring

/-- Carbon-trading update replacing `(alpha, beta, tau, phi)` on `DecisionState`. -/
def withCarbonTrade {I J T K S : ℕ} (u : DecisionState I J T K S)
    (alpha' beta' tau' phi' : Fin T → ℝ) : DecisionState I J T K S :=
  { u with alpha := alpha', beta := beta', tau := tau', phi := phi' }

lemma withCarbonTrade_def {I J T K S : ℕ} (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) :
    withCarbonTrade u a' b' t' p' =
      { u with alpha := a', beta := b', tau := t', phi := p' } := by rfl

@[simp, grind =] lemma withCarbonTrade_alpha {I J T K S : ℕ} (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) : (withCarbonTrade u a' b' t' p').alpha = a' := by rfl
@[simp, grind =] lemma withCarbonTrade_beta {I J T K S : ℕ} (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) : (withCarbonTrade u a' b' t' p').beta = b' := by rfl
@[simp, grind =] lemma withCarbonTrade_tau {I J T K S : ℕ} (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) : (withCarbonTrade u a' b' t' p').tau = t' := by rfl
@[simp, grind =] lemma withCarbonTrade_phi {I J T K S : ℕ} (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) : (withCarbonTrade u a' b' t' p').phi = p' := by rfl
@[simp, grind =] lemma withCarbonTrade_theta1 {I J T K S : ℕ} (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) : (withCarbonTrade u a' b' t' p').theta1 = u.theta1 := by rfl
@[simp, grind =] lemma withCarbonTrade_theta2 {I J T K S : ℕ} (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) : (withCarbonTrade u a' b' t' p').theta2 = u.theta2 := by rfl

/-- Anchored carbon-trading update replacing `(alpha, beta, tau, phi)` on `st.base`. -/
def withCarbonTradeAnchored {I J T K S : ℕ} (st : AnchoredDecisionState I J T K S)
    (alpha' beta' tau' phi' : Fin T → ℝ) : AnchoredDecisionState I J T K S :=
  { st with base := withCarbonTrade st.base alpha' beta' tau' phi' }

lemma withCarbonTradeAnchored_def {I J T K S : ℕ} (st : AnchoredDecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) :
    withCarbonTradeAnchored st a' b' t' p' =
      { st with base := withCarbonTrade st.base a' b' t' p' } := by rfl
@[simp, grind =] lemma withCarbonTradeAnchored_base {I J T K S : ℕ}
    (st : AnchoredDecisionState I J T K S) (a' b' t' p' : Fin T → ℝ) :
    (withCarbonTradeAnchored st a' b' t' p').base = withCarbonTrade st.base a' b' t' p' := by rfl
@[simp, grind =] lemma withCarbonTradeAnchored_Wanchor {I J T K S : ℕ}
    (st : AnchoredDecisionState I J T K S) (a' b' t' p' : Fin T → ℝ) :
    (withCarbonTradeAnchored st a' b' t' p').Wanchor = st.Wanchor := by rfl
/-- `withCarbonTrade` preserves `operationalCost`. -/
@[simp, grind =] theorem operationalCost_withCarbonTrade {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (a' b' t' p' : Fin T → ℝ)
    (s : Fin S) :
    operationalCost P (withCarbonTrade u a' b' t' p') s = operationalCost P u s := by
  simp [operationalCost_def, operationalPeriodCost_def, withCarbonTrade]
/-- `withCarbonTrade` preserves `periodEmission`. -/
@[simp, grind =] theorem periodEmission_withCarbonTrade {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (a' b' t' p' : Fin T → ℝ)
    (t : Fin T) (s : Fin S) :
    periodEmission P (withCarbonTrade u a' b' t' p') t s = periodEmission P u t s := by
  simp [periodEmission_def, withCarbonTrade]
/-- `withCarbonTrade` preserves `emissionScenario`. -/
@[simp, grind =] theorem emissionScenario_withCarbonTrade {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (a' b' t' p' : Fin T → ℝ)
    (s : Fin S) :
    emissionScenario P (withCarbonTrade u a' b' t' p') s = emissionScenario P u s := by
  simp [emissionScenario_def, withCarbonTrade]
/-- `withCarbonTrade` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_withCarbonTrade {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (a' b' t' p' : Fin T → ℝ) :
    qualitativeGreenObj P (withCarbonTrade u a' b' t' p') = qualitativeGreenObj P u := by
  simp [qualitativeGreenObj_def, withCarbonTrade]
/-- `withCarbonTrade` preserves `expectedInfeasibility`. -/
@[simp, grind =] theorem expectedInfeasibility_withCarbonTrade {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (a' b' t' p' : Fin T → ℝ) :
    expectedInfeasibility P (withCarbonTrade u a' b' t' p') = expectedInfeasibility P u := by
  simp [expectedInfeasibility_def, totalInfeasibility_def, withCarbonTrade]
/-- `withCarbonTrade` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_withCarbonTrade {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ) (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) :
    robustEmissionObj P lam2 omega (withCarbonTrade u a' b' t' p') =
      robustEmissionObj P lam2 omega u := by
  rw [robustEmissionObj_def, robustEmissionObj_def,
    funext (emissionScenario_withCarbonTrade P u a' b' t' p'),
    expectedInfeasibility_withCarbonTrade, withCarbonTrade_theta2]
/-- `withCarbonTrade` preserves `IsInventoryBalanced`. -/
theorem isInventoryBalanced_withCarbonTrade_iff {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (a' b' t' p' : Fin T → ℝ) :
    IsInventoryBalanced P (withCarbonTrade u a' b' t' p') ↔ IsInventoryBalanced P u := by
  rw [isInventoryBalanced_iff, isInventoryBalanced_iff]; rfl
/-- `withCarbonTradeAnchored` preserves `IsAnchoredTruckFeasible`. -/
theorem isAnchoredTruckFeasible_withCarbonTradeAnchored_iff {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 1) S M) (st : AnchoredDecisionState I J T (m + 1) S)
    (a' b' t' p' : Fin T → ℝ) :
    IsAnchoredTruckFeasible P (withCarbonTradeAnchored st a' b' t' p') ↔
      IsAnchoredTruckFeasible P st := by
  rw [isAnchoredTruckFeasible_iff P (withCarbonTradeAnchored st a' b' t' p'),
    isAnchoredTruckFeasible_iff P st]
  simp only [withCarbonTradeAnchored_base, withCarbonTradeAnchored_Wanchor]; rfl

/-- `costScenario` at `withCarbonTrade` differs by the carbon-trading cost difference. -/
theorem costScenario_withCarbonTrade {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (alpha' beta' tau' phi' : Fin T → ℝ) (s : Fin S) :
    costScenario P (withCarbonTrade u alpha' beta' tau' phi') s =
      costScenario P u s +
        ((-∑ t, alpha' t * tau' t + ∑ t, beta' t * phi' t) -
          (-∑ t, u.alpha t * u.tau t + ∑ t, u.beta t * u.phi t)) := by
  rw [costScenario_eq_operationalCost_add_trading, costScenario_eq_operationalCost_add_trading,
    operationalCost_withCarbonTrade, withCarbonTrade_alpha, withCarbonTrade_beta,
    withCarbonTrade_tau, withCarbonTrade_phi]; ring

/-- Under probability weights, `withCarbonTrade` preserves `IsYuLiAux` for `theta1`. -/
theorem isYuLiAux_cost_withCarbonTrade_iff {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (u : DecisionState I J T K S) (alpha' beta' tau' phi' : Fin T → ℝ) :
    IsYuLiAux P.Pr (costScenario P (withCarbonTrade u alpha' beta' tau' phi'))
        (withCarbonTrade u alpha' beta' tau' phi').theta1 ↔
      IsYuLiAux P.Pr (costScenario P u) u.theta1 := by
  rw [withCarbonTrade_theta1]
  exact isYuLiAux_costScenario_add_const_iff hPr
    (costScenario_withCarbonTrade P u alpha' beta' tau' phi') u.theta1

/-- Under probability weights, `withCarbonTrade` shifts `robustCostObj` by the exact
scenario-independent difference in carbon-trading costs. -/
theorem robustCostObj_withCarbonTrade {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) (alpha' beta' tau' phi' : Fin T → ℝ) :
    robustCostObj P lam1 omega (withCarbonTrade u alpha' beta' tau' phi') =
      robustCostObj P lam1 omega u +
        ((-∑ t, alpha' t * tau' t + ∑ t, beta' t * phi' t) -
          (-∑ t, u.alpha t * u.tau t + ∑ t, u.beta t * u.phi t)) :=
  robustCostObj_add_const hPr (costScenario_withCarbonTrade P u alpha' beta' tau' phi')
    (withCarbonTrade_theta1 u alpha' beta' tau' phi')
    (expectedInfeasibility_withCarbonTrade P u alpha' beta' tau' phi') lam1 omega

/-- Under probability weights, `withCarbonTrade` preserves `IsCoreConstraintFeasible` whenever the
updated allowances `(alpha', beta')` are nonnegative, cap-feasible, and price-detected. -/
theorem isCoreConstraintFeasible_withCarbonTrade {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {u : DecisionState I J T K S} (hCore : IsCoreConstraintFeasible P u)
    {alpha' beta' tau' phi' : Fin T → ℝ}
    (ha : ∀ t, 0 ≤ alpha' t) (hb : ∀ t, 0 ≤ beta' t)
    (hCap : IsCapFeasible P (withCarbonTrade u alpha' beta' tau' phi'))
    (hPrice : IsPriceDetected P (withCarbonTrade u alpha' beta' tau' phi')) :
    IsCoreConstraintFeasible P (withCarbonTrade u alpha' beta' tau' phi') := by
  have hn := hCore.isDecisionNonneg
  have hEm : emissionScenario P (withCarbonTrade u alpha' beta' tau' phi') =
      emissionScenario P u :=
    funext (emissionScenario_withCarbonTrade P u alpha' beta' tau' phi')
  rw [isCoreConstraintFeasible_iff]
  refine ⟨by rw [isDecisionNonneg_iff]; exact ⟨hn.x_nonneg, hn.r_nonneg, hn.b_nonneg, ha, hb,
      hn.deltaPos_nonneg, hn.deltaNeg_nonneg, hn.q_isBinary⟩,
    (isYuLiAux_cost_withCarbonTrade_iff hPr u alpha' beta' tau' phi').mpr hCore.yuLiAux_cost,
    by rw [hEm, withCarbonTrade_theta2]; exact hCore.yuLiAux_emission, hCap, hPrice,
    (isInventoryBalanced_withCarbonTrade_iff P u alpha' beta' tau' phi').mpr
      hCore.inventoryBalanced⟩

/-- Under probability weights, `withCarbonTradeAnchored` preserves `IsAnchoredSupplyChainFeasible`
whenever the updated allowances are nonnegative, cap-feasible, and price-detected. -/
theorem isAnchoredSupplyChainFeasible_withCarbonTradeAnchored {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {st : AnchoredDecisionState I J T (m + 1) S} (hFeas : IsAnchoredSupplyChainFeasible P st)
    {alpha' beta' tau' phi' : Fin T → ℝ}
    (ha : ∀ t, 0 ≤ alpha' t) (hb : ∀ t, 0 ≤ beta' t)
    (hCap : IsCapFeasible P (withCarbonTrade st.base alpha' beta' tau' phi'))
    (hPrice : IsPriceDetected P (withCarbonTrade st.base alpha' beta' tau' phi')) :
    IsAnchoredSupplyChainFeasible P (withCarbonTradeAnchored st alpha' beta' tau' phi') := by
  rw [isAnchoredSupplyChainFeasible_iff]
  exact ⟨isCoreConstraintFeasible_withCarbonTrade hPr hFeas.core ha hb hCap hPrice,
    (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P st alpha' beta' tau' phi').mpr
      hFeas.truck⟩

/-- `withCarbonTrade` preserves `IsLiteralTruckFeasible`. -/
theorem isLiteralTruckFeasible_withCarbonTrade_iff {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S)
    (a' b' t' p' : Fin T → ℝ) :
    IsLiteralTruckFeasible P (withCarbonTrade u a' b' t' p') ↔ IsLiteralTruckFeasible P u := by
  rw [isLiteralTruckFeasible_iff, isLiteralTruckFeasible_iff]; rfl

/-- Under probability weights, `withCarbonTrade` preserves `IsLiteralSupplyChainFeasible`
whenever the updated allowances `(alpha', beta')` are nonnegative, cap-feasible, and
price-detected. -/
theorem isLiteralSupplyChainFeasible_withCarbonTrade {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {u : DecisionState I J T (m + 2) S} (hFeas : IsLiteralSupplyChainFeasible P u)
    {alpha' beta' tau' phi' : Fin T → ℝ}
    (ha : ∀ t, 0 ≤ alpha' t) (hb : ∀ t, 0 ≤ beta' t)
    (hCap : IsCapFeasible P (withCarbonTrade u alpha' beta' tau' phi'))
    (hPrice : IsPriceDetected P (withCarbonTrade u alpha' beta' tau' phi')) :
    IsLiteralSupplyChainFeasible P (withCarbonTrade u alpha' beta' tau' phi') := by
  rw [isLiteralSupplyChainFeasible_iff]
  exact ⟨isCoreConstraintFeasible_withCarbonTrade hPr hFeas.core ha hb hCap hPrice,
    (isLiteralTruckFeasible_withCarbonTrade_iff P u alpha' beta' tau' phi').mpr hFeas.truck⟩

end CostShifts

/-! ### 2. Sensitivity analysis on carbon cap (Section 4.3) -/

section CapSensitivity

/-- Parameter set obtained by replacing `P.CAP` with `cap'`. -/
def withCap {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (cap' : Fin T → ℝ) :
    SupplyChainParams I J T K S M := { P with CAP := cap' }

lemma withCap_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (cap' : Fin T → ℝ) :
    withCap P cap' = { P with CAP := cap' } := by rfl

@[simp, grind =] lemma withCap_CAP {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (c' : Fin T → ℝ) : (withCap P c').CAP = c' := by rfl
@[simp, grind =] lemma withCap_Pr {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (c' : Fin T → ℝ) : (withCap P c').Pr = P.Pr := by rfl
@[simp, grind =] lemma withCap_BP {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (c' : Fin T → ℝ) : (withCap P c').BP = P.BP := by rfl
@[simp, grind =] lemma withCap_SP {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (c' : Fin T → ℝ) : (withCap P c').SP = P.SP := by rfl
@[simp, grind =] lemma withCap_Mload {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (c' : Fin T → ℝ) : (withCap P c').Mload = P.Mload := by rfl

/-- `withCap` preserves `maxBuyerPrice`. -/
@[simp, grind =] theorem maxBuyerPrice_withCap {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (t : Fin T) :
    maxBuyerPrice (withCap P c') t = maxBuyerPrice P t := by
  simp [maxBuyerPrice_def]
/-- `withCap` preserves `minSellerPrice`. -/
@[simp, grind =] theorem minSellerPrice_withCap {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (t : Fin T) :
    minSellerPrice (withCap P c') t = minSellerPrice P t := by
  simp [minSellerPrice_def]
/-- `withCap` preserves `periodEmission`. -/
@[simp, grind =] theorem periodEmission_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (u : DecisionState I J T K S)
    (t : Fin T) (s : Fin S) :
    periodEmission (withCap P c') u t s = periodEmission P u t s := by
  simp [periodEmission_def, withCap]
/-- `withCap` preserves `emissionScenario`. -/
@[simp, grind =] theorem emissionScenario_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (u : DecisionState I J T K S)
    (s : Fin S) : emissionScenario (withCap P c') u s = emissionScenario P u s := by
  simp [emissionScenario_def, withCap]
/-- `costScenario` is independent of `CAP`. -/
@[simp, grind =] theorem costScenario_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (u : DecisionState I J T K S)
    (s : Fin S) : costScenario (withCap P c') u s = costScenario P u s := by
  simp [costScenario_def, withCap]
/-- `robustCostObj` is independent of `CAP`. -/
@[simp, grind =] theorem robustCostObj_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (lam1 omega : ℝ)
    (u : DecisionState I J T K S) :
    robustCostObj (withCap P c') lam1 omega u = robustCostObj P lam1 omega u := by
  have hexi : expectedInfeasibility (withCap P c') u = expectedInfeasibility P u := by
    simp [expectedInfeasibility_def, totalInfeasibility_def, withCap]
  rw [robustCostObj_def, robustCostObj_def, withCap_Pr, funext (costScenario_withCap P c' u),
    hexi]
/-- `robustEmissionObj` is independent of `CAP`. -/
@[simp, grind =] theorem robustEmissionObj_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (lam2 omega : ℝ)
    (u : DecisionState I J T K S) :
    robustEmissionObj (withCap P c') lam2 omega u = robustEmissionObj P lam2 omega u := by
  have hexi : expectedInfeasibility (withCap P c') u = expectedInfeasibility P u := by
    simp [expectedInfeasibility_def, totalInfeasibility_def, withCap]
  rw [robustEmissionObj_def, robustEmissionObj_def, withCap_Pr,
    funext (emissionScenario_withCap P c' u), hexi]
/-- `qualitativeGreenObj` is independent of `CAP`. -/
@[simp, grind =] theorem qualitativeGreenObj_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (u : DecisionState I J T K S) :
    qualitativeGreenObj (withCap P c') u = qualitativeGreenObj P u := by
  simp [qualitativeGreenObj_def, withCap]
/-- `evalLiteralTotalObj` is independent of `CAP`. -/
@[simp, grind =] theorem evalLiteralTotalObj_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (lam1 lam2 omega z1 z2 z3 : ℝ)
    (u : DecisionState I J T K S) :
    evalLiteralTotalObj (withCap P c') lam1 lam2 omega z1 z2 z3 u =
      evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 u := by
  simp [evalLiteralTotalObj_def]
/-- `evalAbsNormTotalObj` is independent of `CAP`. -/
@[simp, grind =] theorem evalAbsNormTotalObj_withCap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (lam1 lam2 omega z1 z2 z3 : ℝ)
    (u : DecisionState I J T K S) :
    evalAbsNormTotalObj (withCap P c') lam1 lam2 omega z1 z2 z3 u =
      evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 u := by
  simp [evalAbsNormTotalObj_def]
/-- `withCap` preserves `IsPriceDetected`. -/
theorem isPriceDetected_withCap_iff {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (c' : Fin T → ℝ) (u : DecisionState I J T K S) :
    IsPriceDetected (withCap P c') u ↔ IsPriceDetected P u := by
  rw [isPriceDetected_iff, isPriceDetected_iff]; simp
/-- `withCap` preserves `IsInventoryBalanced`. -/
theorem isInventoryBalanced_withCap_iff {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (c' : Fin T → ℝ) (u : DecisionState I J T K S) :
    IsInventoryBalanced (withCap P c') u ↔ IsInventoryBalanced P u := by
  rw [isInventoryBalanced_iff, isInventoryBalanced_iff]; rfl
/-- `withCap` preserves `IsAnchoredTruckFeasible`. -/
theorem isAnchoredTruckFeasible_withCap_iff {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 1) S M) (c' : Fin T → ℝ)
    (st : AnchoredDecisionState I J T (m + 1) S) :
    IsAnchoredTruckFeasible (withCap P c') st ↔ IsAnchoredTruckFeasible P st := by
  rw [isAnchoredTruckFeasible_iff (withCap P c') st, isAnchoredTruckFeasible_iff P st]; rfl

/-- `withCap` preserves `IsLiteralTruckFeasible`. -/
theorem isLiteralTruckFeasible_withCap_iff {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 2) S M) (c' : Fin T → ℝ)
    (u : DecisionState I J T (m + 2) S) :
    IsLiteralTruckFeasible (withCap P c') u ↔ IsLiteralTruckFeasible P u := by
  rw [isLiteralTruckFeasible_iff, isLiteralTruckFeasible_iff]; rfl

/-- Relaxing the carbon cap `cap₁ ≤ cap₂` enlarges the cap-feasible set. -/
theorem isCapFeasible_withCap_mono {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {cap₁ cap₂ : Fin T → ℝ} {u : DecisionState I J T K S}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t) (hFeas : IsCapFeasible (withCap P cap₁) u) :
    IsCapFeasible (withCap P cap₂) u := by
  rw [isCapFeasible_iff] at hFeas ⊢; intro t s
  have h1 := hFeas t s; rw [periodEmission_withCap, withCap_CAP] at h1 ⊢; linarith [hCap t]

/-- Relaxing the carbon cap `cap₁ ≤ cap₂` enlarges the core feasible set. -/
theorem isCoreConstraintFeasible_withCap_mono {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {cap₁ cap₂ : Fin T → ℝ} {u : DecisionState I J T K S}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t) (hFeas : IsCoreConstraintFeasible (withCap P cap₁) u) :
    IsCoreConstraintFeasible (withCap P cap₂) u := by
  have hPr : (withCap P cap₂).Pr = (withCap P cap₁).Pr := rfl
  have hcs : costScenario (withCap P cap₂) u = costScenario (withCap P cap₁) u := by
    funext s; simp
  have hem : emissionScenario (withCap P cap₂) u = emissionScenario (withCap P cap₁) u := by
    funext s; simp
  rw [isCoreConstraintFeasible_iff]
  exact ⟨hFeas.isDecisionNonneg,
    by rw [hPr, hcs]; exact hFeas.yuLiAux_cost,
    by rw [hPr, hem]; exact hFeas.yuLiAux_emission,
    isCapFeasible_withCap_mono hCap hFeas.capFeasible,
    (isPriceDetected_withCap_iff P cap₂ u).mpr
      ((isPriceDetected_withCap_iff P cap₁ u).mp hFeas.priceDetected),
    (isInventoryBalanced_withCap_iff P cap₂ u).mpr
      ((isInventoryBalanced_withCap_iff P cap₁ u).mp hFeas.inventoryBalanced)⟩

/-- Relaxing the carbon cap `cap₁ ≤ cap₂` enlarges the anchored supply chain feasible set. -/
theorem isAnchoredSupplyChainFeasible_withCap_mono {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {cap₁ cap₂ : Fin T → ℝ}
    {st : AnchoredDecisionState I J T (m + 1) S} (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hFeas : IsAnchoredSupplyChainFeasible (withCap P cap₁) st) :
    IsAnchoredSupplyChainFeasible (withCap P cap₂) st := by
  rw [isAnchoredSupplyChainFeasible_iff]
  exact ⟨isCoreConstraintFeasible_withCap_mono hCap hFeas.core,
    (isAnchoredTruckFeasible_withCap_iff P cap₂ st).mpr
      ((isAnchoredTruckFeasible_withCap_iff P cap₁ st).mp hFeas.truck)⟩

/-- Relaxing the carbon cap `cap₁ ≤ cap₂` enlarges the literal supply chain feasible set. -/
theorem isLiteralSupplyChainFeasible_withCap_mono {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {cap₁ cap₂ : Fin T → ℝ}
    {u : DecisionState I J T (m + 2) S} (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hFeas : IsLiteralSupplyChainFeasible (withCap P cap₁) u) :
    IsLiteralSupplyChainFeasible (withCap P cap₂) u := by
  rw [isLiteralSupplyChainFeasible_iff]
  exact ⟨isCoreConstraintFeasible_withCap_mono hCap hFeas.core,
    (isLiteralTruckFeasible_withCap_iff P cap₂ u).mpr
      ((isLiteralTruckFeasible_withCap_iff P cap₁ u).mp hFeas.truck)⟩

/-- Optimal cost antitonicity in `CAP`: tightening `cap₁ ≤ cap₂` cannot decrease the minimum
robust cost `z₁` over anchored feasible states. -/
theorem robustCostObj_opt_antitone_cap {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 omega : ℝ} {st₁ st₂ : AnchoredDecisionState I J T (m + 1) S}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn (fun st ↦ robustCostObj (withCap P cap₂) lam1 omega st.base)
      {st | IsAnchoredSupplyChainFeasible (withCap P cap₂) st} st₂)
    (hst₁ : IsAnchoredSupplyChainFeasible (withCap P cap₁) st₁) :
    robustCostObj (withCap P cap₂) lam1 omega st₂.base ≤
      robustCostObj (withCap P cap₁) lam1 omega st₁.base := by
  have hle := isMinOn_iff.mp hMin₂ st₁ (isAnchoredSupplyChainFeasible_withCap_mono hCap hst₁)
  simpa only [robustCostObj_withCap] using hle

/-- Optimal cost antitonicity in `CAP` over core feasible states. -/
theorem robustCostObj_opt_antitone_cap_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 omega : ℝ} {u₁ u₂ : DecisionState I J T K S} (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn (robustCostObj (withCap P cap₂) lam1 omega)
      {u | IsCoreConstraintFeasible (withCap P cap₂) u} u₂)
    (hu₁ : IsCoreConstraintFeasible (withCap P cap₁) u₁) :
    robustCostObj (withCap P cap₂) lam1 omega u₂ ≤
      robustCostObj (withCap P cap₁) lam1 omega u₁ := by
  have hle := isMinOn_iff.mp hMin₂ u₁ (isCoreConstraintFeasible_withCap_mono hCap hu₁)
  simpa only [robustCostObj_withCap] using hle

/-- Optimal cost antitonicity in `CAP` over literal supply-chain feasible states. -/
theorem robustCostObj_opt_antitone_cap_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 omega : ℝ} {u₁ u₂ : DecisionState I J T (m + 2) S} (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn (robustCostObj (withCap P cap₂) lam1 omega)
      {u | IsLiteralSupplyChainFeasible (withCap P cap₂) u} u₂)
    (hu₁ : IsLiteralSupplyChainFeasible (withCap P cap₁) u₁) :
    robustCostObj (withCap P cap₂) lam1 omega u₂ ≤
      robustCostObj (withCap P cap₁) lam1 omega u₁ := by
  have hle := isMinOn_iff.mp hMin₂ u₁ (isLiteralSupplyChainFeasible_withCap_mono hCap hu₁)
  simpa only [robustCostObj_withCap] using hle

/-- Optimal total normalized objective antitonicity in `CAP`: tightening `cap₁ ≤ cap₂` cannot
decrease the minimum `evalLiteralTotalObj` over anchored feasible states (with fixed Step-1
ideals `(z1Star, z2Star, z3Star)`). -/
theorem evalLiteralTotalObj_opt_antitone_cap {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {st₁ st₂ : AnchoredDecisionState I J T (m + 1) S} (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn
      (fun st ↦ evalLiteralTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star st.base)
      {st | IsAnchoredSupplyChainFeasible (withCap P cap₂) st} st₂)
    (hst₁ : IsAnchoredSupplyChainFeasible (withCap P cap₁) st₁) :
    evalLiteralTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star st₂.base ≤
      evalLiteralTotalObj (withCap P cap₁) lam1 lam2 omega z1Star z2Star z3Star st₁.base := by
  have hle := isMinOn_iff.mp hMin₂ st₁ (isAnchoredSupplyChainFeasible_withCap_mono hCap hst₁)
  simpa only [evalLiteralTotalObj_withCap] using hle

/-- Optimal `evalLiteralTotalObj` antitonicity in `CAP` over core feasible states. -/
theorem evalLiteralTotalObj_opt_antitone_cap_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 lam2 omega z1Star z2Star z3Star : ℝ} {u₁ u₂ : DecisionState I J T K S}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn
      (evalLiteralTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star)
      {u | IsCoreConstraintFeasible (withCap P cap₂) u} u₂)
    (hu₁ : IsCoreConstraintFeasible (withCap P cap₁) u₁) :
    evalLiteralTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star u₂ ≤
      evalLiteralTotalObj (withCap P cap₁) lam1 lam2 omega z1Star z2Star z3Star u₁ := by
  have hle := isMinOn_iff.mp hMin₂ u₁ (isCoreConstraintFeasible_withCap_mono hCap hu₁)
  simpa only [evalLiteralTotalObj_withCap] using hle

/-- Optimal `evalLiteralTotalObj` antitonicity in `CAP` over literal feasible states. -/
theorem evalLiteralTotalObj_opt_antitone_cap_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 lam2 omega z1Star z2Star z3Star : ℝ} {u₁ u₂ : DecisionState I J T (m + 2) S}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn
      (evalLiteralTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star)
      {u | IsLiteralSupplyChainFeasible (withCap P cap₂) u} u₂)
    (hu₁ : IsLiteralSupplyChainFeasible (withCap P cap₁) u₁) :
    evalLiteralTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star u₂ ≤
      evalLiteralTotalObj (withCap P cap₁) lam1 lam2 omega z1Star z2Star z3Star u₁ := by
  have hle := isMinOn_iff.mp hMin₂ u₁ (isLiteralSupplyChainFeasible_withCap_mono hCap hu₁)
  simpa only [evalLiteralTotalObj_withCap] using hle

/-- Sign-safe Step-2 normalized objective antitonicity in `CAP` over anchored feasible states
(with fixed Step-1 ideals `(z1Star, z2Star, z3Star)`). -/
theorem evalAbsNormTotalObj_opt_antitone_cap {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {st₁ st₂ : AnchoredDecisionState I J T (m + 1) S} (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn
      (fun st ↦ evalAbsNormTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star st.base)
      {st | IsAnchoredSupplyChainFeasible (withCap P cap₂) st} st₂)
    (hst₁ : IsAnchoredSupplyChainFeasible (withCap P cap₁) st₁) :
    evalAbsNormTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star st₂.base ≤
      evalAbsNormTotalObj (withCap P cap₁) lam1 lam2 omega z1Star z2Star z3Star st₁.base := by
  have hle := isMinOn_iff.mp hMin₂ st₁ (isAnchoredSupplyChainFeasible_withCap_mono hCap hst₁)
  simpa only [evalAbsNormTotalObj_withCap] using hle

/-- Sign-safe Step-2 normalized objective antitonicity in `CAP` over core feasible states. -/
theorem evalAbsNormTotalObj_opt_antitone_cap_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 lam2 omega z1Star z2Star z3Star : ℝ} {u₁ u₂ : DecisionState I J T K S}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn
      (evalAbsNormTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star)
      {u | IsCoreConstraintFeasible (withCap P cap₂) u} u₂)
    (hu₁ : IsCoreConstraintFeasible (withCap P cap₁) u₁) :
    evalAbsNormTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star u₂ ≤
      evalAbsNormTotalObj (withCap P cap₁) lam1 lam2 omega z1Star z2Star z3Star u₁ := by
  have hle := isMinOn_iff.mp hMin₂ u₁ (isCoreConstraintFeasible_withCap_mono hCap hu₁)
  simpa only [evalAbsNormTotalObj_withCap] using hle

/-- Sign-safe Step-2 normalized objective antitonicity in `CAP` over literal feasible states. -/
theorem evalAbsNormTotalObj_opt_antitone_cap_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {cap₁ cap₂ : Fin T → ℝ}
    {lam1 lam2 omega z1Star z2Star z3Star : ℝ} {u₁ u₂ : DecisionState I J T (m + 2) S}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t)
    (hMin₂ : IsMinOn
      (evalAbsNormTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star)
      {u | IsLiteralSupplyChainFeasible (withCap P cap₂) u} u₂)
    (hu₁ : IsLiteralSupplyChainFeasible (withCap P cap₁) u₁) :
    evalAbsNormTotalObj (withCap P cap₂) lam1 lam2 omega z1Star z2Star z3Star u₂ ≤
      evalAbsNormTotalObj (withCap P cap₁) lam1 lam2 omega z1Star z2Star z3Star u₁ := by
  have hle := isMinOn_iff.mp hMin₂ u₁ (isLiteralSupplyChainFeasible_withCap_mono hCap hu₁)
  simpa only [evalAbsNormTotalObj_withCap] using hle

/-- Necessity of holding Step-1 ideals fixed across `CAP`/regime shifts: if Step-1 utopia ideals
are recomputed per regime (`z1*(cap₂) = 10 < z1*(cap₁) = 100` while the high-cost/low-emission
option `(100, 100, 100)` stays feasible and `(10, 200, 100)` shifts to `(110, 200, 100)`), then
the re-normalized Step-2 minimum strictly decreases under the tighter cap (`0 < 1`). -/
theorem exists_shifting_utopia_nonantitone :
    let F₂ : Set (ℝ × ℝ × ℝ) := {(10, 200, 100), (100, 100, 100)}
    let F₁ : Set (ℝ × ℝ × ℝ) := {(110, 200, 100), (100, 100, 100)}
    IsMinOn (fun v ↦ literalTotalObj 100 100 100 v.1 v.2.1 v.2.2) F₁ (100, 100, 100) ∧
      IsMinOn (fun v ↦ literalTotalObj 10 100 100 v.1 v.2.1 v.2.2) F₂ (10, 200, 100) ∧
      literalTotalObj 100 100 100 100 100 100 <
        literalTotalObj 10 100 100 10 200 100 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isMinOn_iff]; rintro ⟨a, b, c⟩ (h | h) <;> cases h <;>
      simp only [literalTotalObj_def] <;> norm_num
  · rw [isMinOn_iff]; rintro ⟨a, b, c⟩ (h | h) <;> cases h <;>
      simp only [literalTotalObj_def] <;> norm_num
  · rw [literalTotalObj_def, literalTotalObj_def]; norm_num

/-- Pointwise monotonicity of `evalLiteralTotalObj` in `robustCostObj` when `0 < z1Star`. -/
theorem evalLiteralTotalObj_le_of_robustCostObj_le {I J T K S M : ℕ}
    {P₁ P₂ : SupplyChainParams I J T K S M} {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {u₁ u₂ : DecisionState I J T K S} (hz1 : 0 < z1Star)
    (hCost : robustCostObj P₂ lam1 omega u₂ ≤ robustCostObj P₁ lam1 omega u₁)
    (hEm : robustEmissionObj P₂ lam2 omega u₂ = robustEmissionObj P₁ lam2 omega u₁)
    (hGreen : qualitativeGreenObj P₂ u₂ = qualitativeGreenObj P₁ u₁) :
    evalLiteralTotalObj P₂ lam1 lam2 omega z1Star z2Star z3Star u₂ ≤
      evalLiteralTotalObj P₁ lam1 lam2 omega z1Star z2Star z3Star u₁ := by
  rw [evalLiteralTotalObj_def, evalLiteralTotalObj_def, literalTotalObj_def, literalTotalObj_def,
    hEm, hGreen]
  have hDiv := div_le_div_of_nonneg_right (sub_le_sub_right hCost z1Star) hz1.le; linarith

/-- Pointwise monotonicity of `evalAbsNormTotalObj` in `robustCostObj`. -/
theorem evalAbsNormTotalObj_le_of_robustCostObj_le {I J T K S M : ℕ}
    {P₁ P₂ : SupplyChainParams I J T K S M} {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {u₁ u₂ : DecisionState I J T K S}
    (hCost : robustCostObj P₂ lam1 omega u₂ ≤ robustCostObj P₁ lam1 omega u₁)
    (hEm : robustEmissionObj P₂ lam2 omega u₂ = robustEmissionObj P₁ lam2 omega u₁)
    (hGreen : qualitativeGreenObj P₂ u₂ = qualitativeGreenObj P₁ u₁) :
    evalAbsNormTotalObj P₂ lam1 lam2 omega z1Star z2Star z3Star u₂ ≤
      evalAbsNormTotalObj P₁ lam1 lam2 omega z1Star z2Star z3Star u₁ := by
  rw [evalAbsNormTotalObj_def, evalAbsNormTotalObj_def, absNormTotalObj_def, absNormTotalObj_def,
    hEm, hGreen]
  have hDiv := div_le_div_of_nonneg_right (sub_le_sub_right hCost z1Star) (abs_nonneg z1Star)
  linarith

/-- Worst-case period-`t` carbon emission across all scenarios (`[NeZero S]`). -/
def maxPeriodEmission {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ periodEmission P u t s)

lemma maxPeriodEmission_def {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) :
    maxPeriodEmission P u t =
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ periodEmission P u t s) := by rfl

/-- Every scenario period emission is bounded above by `maxPeriodEmission`. -/
theorem periodEmission_le_maxPeriodEmission {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) :
    periodEmission P u t s ≤ maxPeriodEmission P u t :=
  Finset.le_sup' (fun s' ↦ periodEmission P u t s') (Finset.mem_univ s)

/-- Characterization of `maxPeriodEmission P u t ≤ c` as scenario-uniform bounding. -/
theorem maxPeriodEmission_le_iff {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (t : Fin T) (c : ℝ) :
    maxPeriodEmission P u t ≤ c ↔ ∀ s, periodEmission P u t s ≤ c := by
  rw [maxPeriodEmission_def, Finset.sup'_le_iff]; simp only [Finset.mem_univ, forall_true_left]

/-- Some scenario `s` attains `maxPeriodEmission P u t`. -/
theorem exists_eq_maxPeriodEmission {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (t : Fin T) :
    ∃ s : Fin S, maxPeriodEmission P u t = periodEmission P u t s :=
  let ⟨s, _, hs⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s' ↦ periodEmission P u t s')
  ⟨s, hs⟩

/-- `withCap` preserves `maxPeriodEmission`. -/
@[simp, grind =] theorem maxPeriodEmission_withCap {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (cap' : Fin T → ℝ) (u : DecisionState I J T K S)
    (t : Fin T) : maxPeriodEmission (withCap P cap') u t = maxPeriodEmission P u t := by
  simp [maxPeriodEmission_def]
/-- `withCarbonTrade` preserves `maxPeriodEmission`. -/
@[simp, grind =] theorem maxPeriodEmission_withCarbonTrade {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S)
    (a' b' t' p' : Fin T → ℝ) (t : Fin T) :
    maxPeriodEmission P (withCarbonTrade u a' b' t' p') t = maxPeriodEmission P u t := by
  simp [maxPeriodEmission_def]

/-- Equivalence between `IsCapFeasible` and bounding `maxPeriodEmission` by `CAP - alpha + beta`.
-/
theorem isCapFeasible_iff_maxPeriodEmission {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsCapFeasible P u ↔ ∀ t, maxPeriodEmission P u t ≤ P.CAP t - u.alpha t + u.beta t := by
  rw [isCapFeasible_iff]; exact forall_congr' fun t ↦ (maxPeriodEmission_le_iff P u t _).symm

/-- Closed-form optimal sold allowance `max 0 (P.CAP t - maxPeriodEmission P u t)`. -/
def optCarbonAlpha {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) : ℝ := max 0 (P.CAP t - maxPeriodEmission P u t)
lemma optCarbonAlpha_def {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) :
    optCarbonAlpha P u t = max 0 (P.CAP t - maxPeriodEmission P u t) := by rfl
/-- Nonnegativity of `optCarbonAlpha`. -/
theorem optCarbonAlpha_nonneg {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) : 0 ≤ optCarbonAlpha P u t := le_max_left 0 _

/-- Closed-form optimal purchased allowance `max 0 (maxPeriodEmission P u t - P.CAP t)`. -/
def optCarbonBeta {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) : ℝ := max 0 (maxPeriodEmission P u t - P.CAP t)
lemma optCarbonBeta_def {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) :
    optCarbonBeta P u t = max 0 (maxPeriodEmission P u t - P.CAP t) := by rfl
/-- Nonnegativity of `optCarbonBeta`. -/
theorem optCarbonBeta_nonneg {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) : 0 ≤ optCarbonBeta P u t := le_max_left 0 _

/-- Complementarity between closed-form sold and bought allowances: `optAlpha * optBeta = 0`. -/
theorem optCarbonAlpha_mul_optCarbonBeta {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (t : Fin T) :
    optCarbonAlpha P u t * optCarbonBeta P u t = 0 := by
  rw [optCarbonAlpha_def, optCarbonBeta_def]
  rcases le_total (maxPeriodEmission P u t) (P.CAP t) with hle | hle
  · rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
  · rw [max_eq_left (sub_nonpos.mpr hle), zero_mul]

/-- Net-surplus identity: `optCarbonAlpha - optCarbonBeta = P.CAP - maxPeriodEmission`. -/
theorem optCarbonAlpha_sub_optCarbonBeta {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (t : Fin T) :
    optCarbonAlpha P u t - optCarbonBeta P u t = P.CAP t - maxPeriodEmission P u t := by
  rw [optCarbonAlpha_def, optCarbonBeta_def]
  rcases le_total (maxPeriodEmission P u t) (P.CAP t) with hle | hle
  · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle), sub_zero]
  · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle), zero_sub]; ring

/-- Decision state updating `(alpha, beta)` to `(optCarbonAlpha P u, optCarbonBeta P u)`. -/
def withOptCarbonTrade {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : DecisionState I J T K S :=
  withCarbonTrade u (optCarbonAlpha P u) (optCarbonBeta P u) u.tau u.phi
lemma withOptCarbonTrade_def {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    withOptCarbonTrade P u =
      withCarbonTrade u (optCarbonAlpha P u) (optCarbonBeta P u) u.tau u.phi := by rfl

/-- Anchored lift of `withOptCarbonTrade`. -/
def withOptCarbonTradeAnchored {I J T K S M : ℕ} [NeZero S] (P : SupplyChainParams I J T K S M)
    (st : AnchoredDecisionState I J T K S) : AnchoredDecisionState I J T K S :=
  withCarbonTradeAnchored st (optCarbonAlpha P st.base) (optCarbonBeta P st.base) st.base.tau
    st.base.phi
lemma withOptCarbonTradeAnchored_def {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (st : AnchoredDecisionState I J T K S) :
    withOptCarbonTradeAnchored P st = { st with base := withOptCarbonTrade P st.base } := by rfl
@[simp, grind =] lemma withOptCarbonTradeAnchored_base {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (st : AnchoredDecisionState I J T K S) :
    (withOptCarbonTradeAnchored P st).base = withOptCarbonTrade P st.base := by rfl
@[simp, grind =] lemma withOptCarbonTradeAnchored_Wanchor {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (st : AnchoredDecisionState I J T K S) :
    (withOptCarbonTradeAnchored P st).Wanchor = st.Wanchor := by rfl
@[simp, grind =] lemma withOptCarbonTrade_alpha {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withOptCarbonTrade P u).alpha = optCarbonAlpha P u := by rfl
@[simp, grind =] lemma withOptCarbonTrade_beta {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withOptCarbonTrade P u).beta = optCarbonBeta P u := by rfl
@[simp, grind =] lemma withOptCarbonTrade_tau {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withOptCarbonTrade P u).tau = u.tau := by rfl
@[simp, grind =] lemma withOptCarbonTrade_phi {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withOptCarbonTrade P u).phi = u.phi := by rfl
/-- `withOptCarbonTrade` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_withOptCarbonTrade {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega (withOptCarbonTrade P u) = robustEmissionObj P lam2 omega u := by
  rw [withOptCarbonTrade_def, robustEmissionObj_withCarbonTrade]
/-- `withOptCarbonTrade` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_withOptCarbonTrade {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    qualitativeGreenObj P (withOptCarbonTrade P u) = qualitativeGreenObj P u := by
  rw [withOptCarbonTrade_def, qualitativeGreenObj_withCarbonTrade]

/-- `withOptCarbonTrade` always satisfies `IsCapFeasible`. -/
theorem isCapFeasible_withOptCarbonTrade {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsCapFeasible P (withOptCarbonTrade P u) := by
  rw [isCapFeasible_iff_maxPeriodEmission]; intro t
  rw [withOptCarbonTrade_def, maxPeriodEmission_withCarbonTrade, withCarbonTrade_alpha,
    withCarbonTrade_beta]
  linarith [optCarbonAlpha_sub_optCarbonBeta P u t]

/-- Under `[NeZero S]`, `[NeZero M]`, and probability weights, `withOptCarbonTrade P` preserves
`IsCoreConstraintFeasible P`. -/
theorem isCoreConstraintFeasible_withOptCarbonTrade {I J T K S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {u : DecisionState I J T K S} (hCore : IsCoreConstraintFeasible P u) :
    IsCoreConstraintFeasible P (withOptCarbonTrade P u) := by
  refine isCoreConstraintFeasible_withCarbonTrade hPr hCore
    (optCarbonAlpha_nonneg P u) (optCarbonBeta_nonneg P u)
    (isCapFeasible_withOptCarbonTrade P u) ?_
  rw [isPriceDetected_iff]
  exact (isPriceDetected_iff P u).mp hCore.priceDetected

/-- Under `[NeZero S]`, `[NeZero M]`, and probability weights, `withOptCarbonTradeAnchored P`
preserves `IsAnchoredSupplyChainFeasible P`. -/
theorem isAnchoredSupplyChainFeasible_withOptCarbonTradeAnchored {I J T m S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T (m + 1) S M}
    (hPr : Optimization.IsProbWeights P.Pr) {st : AnchoredDecisionState I J T (m + 1) S}
    (hFeas : IsAnchoredSupplyChainFeasible P st) :
    IsAnchoredSupplyChainFeasible P (withOptCarbonTradeAnchored P st) := by
  rw [isAnchoredSupplyChainFeasible_iff]
  exact ⟨isCoreConstraintFeasible_withOptCarbonTrade hPr hFeas.core,
    (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P st _ _ _ _).mpr hFeas.truck⟩

private lemma isAnchoredSupplyChainFeasible_withOptCarbonTradeAnchored_withCap
    {I J T m S M : ℕ} [NeZero S] [NeZero M] {P : SupplyChainParams I J T (m + 1) S M}
    (hPr : Optimization.IsProbWeights P.Pr) (cap₁ cap₂ : Fin T → ℝ)
    {st : AnchoredDecisionState I J T (m + 1) S}
    (hFeas : IsAnchoredSupplyChainFeasible (withCap P cap₁) st) :
    IsAnchoredSupplyChainFeasible (withCap P cap₂)
      (withOptCarbonTradeAnchored (withCap P cap₂) st) := by
  have hPr₂ : Optimization.IsProbWeights (withCap P cap₂).Pr := withCap_Pr P cap₂ ▸ hPr
  have hn := hFeas.core.isDecisionNonneg
  have hEm : emissionScenario (withCap P cap₂)
        (withOptCarbonTradeAnchored (withCap P cap₂) st).base =
      emissionScenario (withCap P cap₁) st.base := by
    funext s
    rw [withOptCarbonTradeAnchored_base, withOptCarbonTrade_def, emissionScenario_withCarbonTrade,
      emissionScenario_withCap, emissionScenario_withCap]
  have hTh2 : (withOptCarbonTradeAnchored (withCap P cap₂) st).base.theta2 =
      st.base.theta2 := by rfl
  rw [isAnchoredSupplyChainFeasible_iff, isCoreConstraintFeasible_iff]
  refine ⟨⟨by rw [isDecisionNonneg_iff]; exact ⟨hn.x_nonneg, hn.r_nonneg, hn.b_nonneg,
        optCarbonAlpha_nonneg _ _, optCarbonBeta_nonneg _ _,
        hn.deltaPos_nonneg, hn.deltaNeg_nonneg, hn.q_isBinary⟩,
      (by
        have hcs : costScenario (withCap P cap₂) st.base = costScenario (withCap P cap₁) st.base :=
          funext fun s ↦ by simp
        rw [withOptCarbonTradeAnchored_base, withOptCarbonTrade_def,
          isYuLiAux_cost_withCarbonTrade_iff hPr₂ st.base, hcs]
        exact hFeas.core.yuLiAux_cost),
      by rw [hEm, hTh2]; exact hFeas.core.yuLiAux_emission,
      isCapFeasible_withOptCarbonTrade (withCap P cap₂) st.base,
      (isPriceDetected_withCap_iff P cap₂ _).mpr
        (by
          rw [isPriceDetected_iff, withOptCarbonTradeAnchored_base, withOptCarbonTrade_tau,
            withOptCarbonTrade_phi]
          exact (isPriceDetected_iff P st.base).mp
            ((isPriceDetected_withCap_iff P cap₁ st.base).mp hFeas.core.priceDetected)),
      (isInventoryBalanced_withCarbonTrade_iff (withCap P cap₂) st.base _ _ _ _).mpr
        ((isInventoryBalanced_withCap_iff P cap₂ st.base).mpr
          ((isInventoryBalanced_withCap_iff P cap₁ st.base).mp hFeas.core.inventoryBalanced))⟩,
    (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff (withCap P cap₂) st _ _ _ _).mpr
      ((isAnchoredTruckFeasible_withCap_iff P cap₂ st).mpr
        ((isAnchoredTruckFeasible_withCap_iff P cap₁ st).mp hFeas.truck))⟩

/-- Under `[NeZero S]`, `[NeZero M]`, and probability weights, `withOptCarbonTrade P` preserves
`IsLiteralSupplyChainFeasible P`. -/
theorem isLiteralSupplyChainFeasible_withOptCarbonTrade {I J T m S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T (m + 2) S M}
    (hPr : Optimization.IsProbWeights P.Pr) {u : DecisionState I J T (m + 2) S}
    (hFeas : IsLiteralSupplyChainFeasible P u) :
    IsLiteralSupplyChainFeasible P (withOptCarbonTrade P u) := by
  rw [isLiteralSupplyChainFeasible_iff]
  exact ⟨isCoreConstraintFeasible_withOptCarbonTrade hPr hFeas.core,
    (isLiteralTruckFeasible_withCarbonTrade_iff P u _ _ _ _).mpr hFeas.truck⟩

private lemma isCoreConstraintFeasible_withOptCarbonTrade_withCap
    {I J T K S M : ℕ} [NeZero S] [NeZero M] {P : SupplyChainParams I J T K S M}
    (hPr : Optimization.IsProbWeights P.Pr) (cap₁ cap₂ : Fin T → ℝ)
    {u : DecisionState I J T K S} (hCore : IsCoreConstraintFeasible (withCap P cap₁) u) :
    IsCoreConstraintFeasible (withCap P cap₂) (withOptCarbonTrade (withCap P cap₂) u) := by
  have hPr₂ : Optimization.IsProbWeights (withCap P cap₂).Pr := withCap_Pr P cap₂ ▸ hPr
  have hn := hCore.isDecisionNonneg
  have hEm : emissionScenario (withCap P cap₂) (withOptCarbonTrade (withCap P cap₂) u) =
      emissionScenario (withCap P cap₁) u := by
    funext s
    rw [withOptCarbonTrade_def, emissionScenario_withCarbonTrade, emissionScenario_withCap,
      emissionScenario_withCap]
  have hTh2 : (withOptCarbonTrade (withCap P cap₂) u).theta2 = u.theta2 := by rfl
  rw [isCoreConstraintFeasible_iff]
  exact ⟨by rw [isDecisionNonneg_iff]; exact ⟨hn.x_nonneg, hn.r_nonneg, hn.b_nonneg,
        optCarbonAlpha_nonneg _ _, optCarbonBeta_nonneg _ _,
        hn.deltaPos_nonneg, hn.deltaNeg_nonneg, hn.q_isBinary⟩,
    (by
      have hcs : costScenario (withCap P cap₂) u = costScenario (withCap P cap₁) u :=
        funext fun s ↦ by simp
      rw [withOptCarbonTrade_def, isYuLiAux_cost_withCarbonTrade_iff hPr₂ u, hcs]
      exact hCore.yuLiAux_cost),
    by rw [hEm, hTh2]; exact hCore.yuLiAux_emission,
    isCapFeasible_withOptCarbonTrade (withCap P cap₂) u,
    (isPriceDetected_withCap_iff P cap₂ _).mpr
      (by
        rw [isPriceDetected_iff, withOptCarbonTrade_tau, withOptCarbonTrade_phi]
        exact (isPriceDetected_iff P u).mp
          ((isPriceDetected_withCap_iff P cap₁ u).mp hCore.priceDetected)),
    (isInventoryBalanced_withCarbonTrade_iff (withCap P cap₂) u _ _ _ _).mpr
      ((isInventoryBalanced_withCap_iff P cap₂ u).mpr
        ((isInventoryBalanced_withCap_iff P cap₁ u).mp hCore.inventoryBalanced))⟩

private lemma isLiteralSupplyChainFeasible_withOptCarbonTrade_withCap
    {I J T m S M : ℕ} [NeZero S] [NeZero M] {P : SupplyChainParams I J T (m + 2) S M}
    (hPr : Optimization.IsProbWeights P.Pr) (cap₁ cap₂ : Fin T → ℝ)
    {u : DecisionState I J T (m + 2) S} (hFeas : IsLiteralSupplyChainFeasible (withCap P cap₁) u) :
    IsLiteralSupplyChainFeasible (withCap P cap₂) (withOptCarbonTrade (withCap P cap₂) u) := by
  rw [isLiteralSupplyChainFeasible_iff]
  exact ⟨isCoreConstraintFeasible_withOptCarbonTrade_withCap hPr cap₁ cap₂ hFeas.core,
    (isLiteralTruckFeasible_withCarbonTrade_iff (withCap P cap₂) u _ _ _ _).mpr
      ((isLiteralTruckFeasible_withCap_iff P cap₂ u).mpr
        ((isLiteralTruckFeasible_withCap_iff P cap₁ u).mp hFeas.truck))⟩

/-- Closed-form period-`t` carbon-trading cost under `u.tau t ≤ u.phi t`:
`-optCarbonAlpha P u t * u.tau t + optCarbonBeta P u t * u.phi t` equals the maximum of
`u.tau t * (maxPeriodEmission P u t - P.CAP t)` and
`u.phi t * (maxPeriodEmission P u t - P.CAP t)`. -/
theorem periodTradingCost_optCarbonTrade {I J T K S M : ℕ} [NeZero S]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S} {t : Fin T}
    (hPrice : u.tau t ≤ u.phi t) :
    -optCarbonAlpha P u t * u.tau t + optCarbonBeta P u t * u.phi t =
      max (u.tau t * (maxPeriodEmission P u t - P.CAP t))
        (u.phi t * (maxPeriodEmission P u t - P.CAP t)) := by
  rw [optCarbonAlpha_def, optCarbonBeta_def]
  rcases le_total (maxPeriodEmission P u t) (P.CAP t) with hle | hle
  · have hNeg := sub_nonpos.mpr hle
    rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left hNeg, zero_mul, add_zero,
      max_eq_left (mul_le_mul_of_nonpos_right hPrice hNeg)]; ring
  · have hPos := sub_nonneg.mpr hle
    rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right hPos, neg_zero, zero_mul, zero_add,
      max_eq_right (mul_le_mul_of_nonneg_right hPrice hPos)]; ring

private lemma periodTradingCost_optCarbonTrade_le {I J T K S M : ℕ} [NeZero S]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S} {t : Fin T}
    (hTau : 0 ≤ u.tau t) (hNoArb : u.tau t ≤ u.phi t)
    (ha : 0 ≤ u.alpha t) (hb : 0 ≤ u.beta t)
    (hCap : maxPeriodEmission P u t ≤ P.CAP t - u.alpha t + u.beta t) :
    -optCarbonAlpha P u t * u.tau t + optCarbonBeta P u t * u.phi t ≤
      -u.alpha t * u.tau t + u.beta t * u.phi t := by
  rw [periodTradingCost_optCarbonTrade hNoArb, max_le_iff]
  have hPhi := hTau.trans hNoArb
  have hDiff : maxPeriodEmission P u t - P.CAP t ≤ u.beta t - u.alpha t := by linarith
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hDiff hTau
    have h2 := mul_nonneg hb (sub_nonneg.mpr hNoArb); linarith
  · have h1 := mul_le_mul_of_nonneg_left hDiff hPhi
    have h2 := mul_nonneg ha (sub_nonneg.mpr hNoArb); linarith

/-- Under nonnegative buyer bids, no-arbitrage (`maxBuyerPrice ≤ minSellerPrice`), and probability
weights, `withOptCarbonTrade P u` never increases `robustCostObj` on core-feasible `u`. -/
theorem robustCostObj_withOptCarbonTrade_le {I J T K S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hBP : ∀ t, 0 ≤ maxBuyerPrice P t)
    (hNoArb : ∀ t, maxBuyerPrice P t ≤ minSellerPrice P t)
    (lam1 omega : ℝ) {u : DecisionState I J T K S} (hCore : IsCoreConstraintFeasible P u) :
    robustCostObj P lam1 omega (withOptCarbonTrade P u) ≤ robustCostObj P lam1 omega u := by
  rw [withOptCarbonTrade_def, robustCostObj_withCarbonTrade hPr]
  have hP := (isPriceDetected_iff P u).mp hCore.priceDetected
  have hPeriod : ∀ t, -optCarbonAlpha P u t * u.tau t + optCarbonBeta P u t * u.phi t ≤
      -u.alpha t * u.tau t + u.beta t * u.phi t := fun t ↦
    periodTradingCost_optCarbonTrade_le (hP.1 t ▸ hBP t)
      (hP.1 t ▸ hP.2 t ▸ hNoArb t)
      (hCore.isDecisionNonneg.alpha_nonneg t) (hCore.isDecisionNonneg.beta_nonneg t)
      ((isCapFeasible_iff_maxPeriodEmission P u).mp hCore.capFeasible t)
  have hSum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hPeriod t
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul] at hSum
  linarith

/-- Under any cap shift `cap₁ t = cap₂ t - Δ t`, `optCarbonAlpha - optCarbonBeta` decreases by
exact `Δ t`. -/
theorem optCarbonAlpha_sub_optCarbonBeta_capShift {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (cap₁ cap₂ : Fin T → ℝ)
    (u : DecisionState I J T K S) (t : Fin T) :
    (optCarbonAlpha (withCap P cap₁) u t - optCarbonBeta (withCap P cap₁) u t) -
        (optCarbonAlpha (withCap P cap₂) u t - optCarbonBeta (withCap P cap₂) u t) =
      cap₁ t - cap₂ t := by
  rw [optCarbonAlpha_sub_optCarbonBeta, optCarbonAlpha_sub_optCarbonBeta, withCap_CAP,
    withCap_CAP, maxPeriodEmission_withCap, maxPeriodEmission_withCap]; ring

/-- Reducing the cap `cap₁ ≤ cap₂` decreases `optCarbonAlpha` (less allowance sold). -/
theorem optCarbonAlpha_mono_cap {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) {cap₁ cap₂ : Fin T → ℝ}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t) (u : DecisionState I J T K S) (t : Fin T) :
    optCarbonAlpha (withCap P cap₁) u t ≤ optCarbonAlpha (withCap P cap₂) u t := by
  rw [optCarbonAlpha_def, optCarbonAlpha_def, withCap_CAP, withCap_CAP,
    maxPeriodEmission_withCap, maxPeriodEmission_withCap]
  exact max_le_max_left 0 (sub_le_sub_right (hCap t) _)

/-- Reducing the cap `cap₁ ≤ cap₂` increases `optCarbonBeta` (more allowance bought). -/
theorem optCarbonBeta_antitone_cap {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) {cap₁ cap₂ : Fin T → ℝ}
    (hCap : ∀ t, cap₁ t ≤ cap₂ t) (u : DecisionState I J T K S) (t : Fin T) :
    optCarbonBeta (withCap P cap₂) u t ≤ optCarbonBeta (withCap P cap₁) u t := by
  rw [optCarbonBeta_def, optCarbonBeta_def, withCap_CAP, withCap_CAP,
    maxPeriodEmission_withCap, maxPeriodEmission_withCap]
  exact max_le_max_left 0 (sub_le_sub_left (hCap t) _)

private lemma robustCostObj_withOptCarbonTrade_capShift_of_periodEq {I J T K S M : ℕ} [NeZero S]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (cap₁ cap₂ : Fin T → ℝ) (lam1 omega : ℝ) (u : DecisionState I J T K S)
    (shift : Fin T → ℝ)
    (hTerm : ∀ t,
      (-optCarbonAlpha (withCap P cap₁) u t * u.tau t +
          optCarbonBeta (withCap P cap₁) u t * u.phi t) -
        (-optCarbonAlpha (withCap P cap₂) u t * u.tau t +
          optCarbonBeta (withCap P cap₂) u t * u.phi t) =
        shift t) :
    robustCostObj (withCap P cap₁) lam1 omega (withOptCarbonTrade (withCap P cap₁) u) =
      robustCostObj (withCap P cap₂) lam1 omega (withOptCarbonTrade (withCap P cap₂) u) +
        ∑ t, shift t := by
  have hU₁ : robustCostObj (withCap P cap₁) lam1 omega (withOptCarbonTrade (withCap P cap₁) u) =
      robustCostObj P lam1 omega u +
        ((-∑ t, optCarbonAlpha (withCap P cap₁) u t * u.tau t +
            ∑ t, optCarbonBeta (withCap P cap₁) u t * u.phi t) -
          (-∑ t, u.alpha t * u.tau t + ∑ t, u.beta t * u.phi t)) := by
    rw [robustCostObj_withCap, withOptCarbonTrade_def,
      robustCostObj_withCarbonTrade (withCap_Pr P cap₁ ▸ hPr)]
  have hU₂ : robustCostObj (withCap P cap₂) lam1 omega (withOptCarbonTrade (withCap P cap₂) u) =
      robustCostObj P lam1 omega u +
        ((-∑ t, optCarbonAlpha (withCap P cap₂) u t * u.tau t +
            ∑ t, optCarbonBeta (withCap P cap₂) u t * u.phi t) -
          (-∑ t, u.alpha t * u.tau t + ∑ t, u.beta t * u.phi t)) := by
    rw [robustCostObj_withCap, withOptCarbonTrade_def,
      robustCostObj_withCarbonTrade (withCap_Pr P cap₂ ▸ hPr)]
  have hTrade :
      (-∑ t, optCarbonAlpha (withCap P cap₁) u t * u.tau t +
          ∑ t, optCarbonBeta (withCap P cap₁) u t * u.phi t) -
        (-∑ t, optCarbonAlpha (withCap P cap₂) u t * u.tau t +
          ∑ t, optCarbonBeta (withCap P cap₂) u t * u.phi t) =
        ∑ t, shift t := by
    have hSum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin T)) = Finset.univ)
      fun t _ ↦ hTerm t
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      neg_mul] at hSum
    exact hSum
  linarith

/-- Under uniform carbon clearing prices (`maxBuyerPrice = minSellerPrice`), replacing `cap₂` by
`cap₁` shifts `robustCostObj` of `withOptCarbonTrade` by
`∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t)`. -/
theorem robustCostObj_withOptCarbonTrade_capShift_uniformPrice {I J T K S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T K S M}
    (hPr : Optimization.IsProbWeights P.Pr)
    (hUnif : ∀ t, maxBuyerPrice P t = minSellerPrice P t)
    (cap₁ cap₂ : Fin T → ℝ) (lam1 omega : ℝ) {u : DecisionState I J T K S}
    (hPrice : IsPriceDetected P u) :
    robustCostObj (withCap P cap₁) lam1 omega (withOptCarbonTrade (withCap P cap₁) u) =
      robustCostObj (withCap P cap₂) lam1 omega (withOptCarbonTrade (withCap P cap₂) u) +
        ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) := by
  refine robustCostObj_withOptCarbonTrade_capShift_of_periodEq hPr cap₁ cap₂ lam1 omega u _
    fun t ↦ ?_
  have hP := (isPriceDetected_iff P u).mp hPrice
  rw [hP.1 t, (hP.2 t).trans (hUnif t).symm]
  have hSub := optCarbonAlpha_sub_optCarbonBeta_capShift P cap₁ cap₂ u t
  linear_combination -maxBuyerPrice P t * hSub

/-- On any surplus-regime state (`maxPeriodEmission ≤ cap₁` and `maxPeriodEmission ≤ cap₂`),
replacing `cap₂` by `cap₁` shifts `robustCostObj` of `withOptCarbonTrade` by
`∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t)`. -/
theorem robustCostObj_withOptCarbonTrade_capShift_surplus {I J T K S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T K S M}
    (hPr : Optimization.IsProbWeights P.Pr) (cap₁ cap₂ : Fin T → ℝ) (lam1 omega : ℝ)
    {u : DecisionState I J T K S} (hPrice : IsPriceDetected P u)
    (hSur₁ : ∀ t, maxPeriodEmission P u t ≤ cap₁ t)
    (hSur₂ : ∀ t, maxPeriodEmission P u t ≤ cap₂ t) :
    robustCostObj (withCap P cap₁) lam1 omega (withOptCarbonTrade (withCap P cap₁) u) =
      robustCostObj (withCap P cap₂) lam1 omega (withOptCarbonTrade (withCap P cap₂) u) +
        ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) := by
  refine robustCostObj_withOptCarbonTrade_capShift_of_periodEq hPr cap₁ cap₂ lam1 omega u _
    fun t ↦ ?_
  have hP := (isPriceDetected_iff P u).mp hPrice
  simp only [optCarbonAlpha_def, optCarbonBeta_def, withCap_CAP, maxPeriodEmission_withCap,
    max_eq_right (sub_nonneg.mpr (hSur₁ t)), max_eq_right (sub_nonneg.mpr (hSur₂ t)),
    max_eq_left (sub_nonpos.mpr (hSur₁ t)), max_eq_left (sub_nonpos.mpr (hSur₂ t)),
    hP.1 t]
  ring

/-- On any deficit-regime state (`cap₁ ≤ maxPeriodEmission` and `cap₂ ≤ maxPeriodEmission`),
replacing `cap₂` by `cap₁` shifts `robustCostObj` of `withOptCarbonTrade` by
`∑ t, minSellerPrice P t * (cap₂ t - cap₁ t)`. -/
theorem robustCostObj_withOptCarbonTrade_capShift_deficit {I J T K S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T K S M}
    (hPr : Optimization.IsProbWeights P.Pr) (cap₁ cap₂ : Fin T → ℝ) (lam1 omega : ℝ)
    {u : DecisionState I J T K S} (hPrice : IsPriceDetected P u)
    (hDef₁ : ∀ t, cap₁ t ≤ maxPeriodEmission P u t)
    (hDef₂ : ∀ t, cap₂ t ≤ maxPeriodEmission P u t) :
    robustCostObj (withCap P cap₁) lam1 omega (withOptCarbonTrade (withCap P cap₁) u) =
      robustCostObj (withCap P cap₂) lam1 omega (withOptCarbonTrade (withCap P cap₂) u) +
        ∑ t, minSellerPrice P t * (cap₂ t - cap₁ t) := by
  refine robustCostObj_withOptCarbonTrade_capShift_of_periodEq hPr cap₁ cap₂ lam1 omega u _
    fun t ↦ ?_
  have hP := (isPriceDetected_iff P u).mp hPrice
  simp only [optCarbonAlpha_def, optCarbonBeta_def, withCap_CAP, maxPeriodEmission_withCap,
    max_eq_left (sub_nonpos.mpr (hDef₁ t)), max_eq_left (sub_nonpos.mpr (hDef₂ t)),
    max_eq_right (sub_nonneg.mpr (hDef₁ t)), max_eq_right (sub_nonneg.mpr (hDef₂ t)),
    hP.2 t]
  ring

private lemma coasean_capShift_uniformPrice_invariance_aux {α : Type*} {I J T K S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T K S M}
    (hPr : Optimization.IsProbWeights P.Pr) (hBP : ∀ t, 0 ≤ maxBuyerPrice P t)
    (hUnif : ∀ t, maxBuyerPrice P t = minSellerPrice P t) (cap₁ cap₂ : Fin T → ℝ)
    (lam1 lam2 omega : ℝ) (F : (Fin T → ℝ) → Set α) (proj : α → DecisionState I J T K S)
    (withOpt : (Fin T → ℝ) → α → α)
    (hProj : ∀ c a, proj (withOpt c a) = withOptCarbonTrade (withCap P c) (proj a))
    (hCore : ∀ c a, a ∈ F c → IsCoreConstraintFeasible (withCap P c) (proj a))
    (hWithOpt : ∀ c₁ c₂ a, a ∈ F c₁ → withOpt c₂ a ∈ F c₂)
    {aStar : α} (haStar : aStar ∈ F cap₂)
    (hMin : IsMinOn (fun a ↦ robustCostObj (withCap P cap₂) lam1 omega (proj a)) (F cap₂) aStar) :
    let aStar' := withOpt cap₁ aStar
    aStar' ∈ F cap₁ ∧
      IsMinOn (fun a ↦ robustCostObj (withCap P cap₁) lam1 omega (proj a)) (F cap₁) aStar' ∧
      robustCostObj (withCap P cap₁) lam1 omega (proj aStar') =
        robustCostObj (withCap P cap₂) lam1 omega (proj aStar) +
          ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) ∧
      robustEmissionObj (withCap P cap₁) lam2 omega (proj aStar') =
        robustEmissionObj (withCap P cap₂) lam2 omega (proj aStar) ∧
      qualitativeGreenObj (withCap P cap₁) (proj aStar') =
        qualitativeGreenObj (withCap P cap₂) (proj aStar) := by
  intro aStar'
  have hPr₁ : Optimization.IsProbWeights (withCap P cap₁).Pr := withCap_Pr P cap₁ ▸ hPr
  have hPr₂ : Optimization.IsProbWeights (withCap P cap₂).Pr := withCap_Pr P cap₂ ▸ hPr
  have hBP₁ : ∀ t, 0 ≤ maxBuyerPrice (withCap P cap₁) t :=
    fun t ↦ by rw [maxBuyerPrice_withCap]; exact hBP t
  have hBP₂ : ∀ t, 0 ≤ maxBuyerPrice (withCap P cap₂) t :=
    fun t ↦ by rw [maxBuyerPrice_withCap]; exact hBP t
  have hNoArb₁ : ∀ t, maxBuyerPrice (withCap P cap₁) t ≤ minSellerPrice (withCap P cap₁) t :=
    fun t ↦ by rw [maxBuyerPrice_withCap, minSellerPrice_withCap]; exact (hUnif t).le
  have hNoArb₂ : ∀ t, maxBuyerPrice (withCap P cap₂) t ≤ minSellerPrice (withCap P cap₂) t :=
    fun t ↦ by rw [maxBuyerPrice_withCap, minSellerPrice_withCap]; exact (hUnif t).le
  have hStar2Ge : robustCostObj (withCap P cap₂) lam1 omega (proj aStar) ≤
      robustCostObj (withCap P cap₂) lam1 omega
        (withOptCarbonTrade (withCap P cap₂) (proj aStar)) := by
    have h2a := isMinOn_iff.mp hMin (withOpt cap₂ aStar) (hWithOpt cap₂ cap₂ aStar haStar)
    rwa [hProj cap₂ aStar] at h2a
  have hStarCore := hCore cap₂ aStar haStar
  have hStar2Eq : robustCostObj (withCap P cap₂) lam1 omega
        (withOptCarbonTrade (withCap P cap₂) (proj aStar)) =
      robustCostObj (withCap P cap₂) lam1 omega (proj aStar) := le_antisymm
    (robustCostObj_withOptCarbonTrade_le hPr₂ hBP₂ hNoArb₂ lam1 omega hStarCore) hStar2Ge
  have hShiftStar : robustCostObj (withCap P cap₁) lam1 omega (proj aStar') =
      robustCostObj (withCap P cap₂) lam1 omega (proj aStar) +
        ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) := by
    have hEq := robustCostObj_withOptCarbonTrade_capShift_uniformPrice hPr hUnif cap₁ cap₂
      lam1 omega ((isPriceDetected_withCap_iff P cap₂ (proj aStar)).mp hStarCore.priceDetected)
    dsimp only [aStar']; rw [hProj cap₁ aStar, hEq, hStar2Eq]
  refine ⟨hWithOpt cap₂ cap₁ aStar haStar, ?_, hShiftStar, ?_, ?_⟩
  · rw [isMinOn_iff]; intro a₁ ha₁
    have hCore₁ := hCore cap₁ a₁ ha₁
    have h1 := robustCostObj_withOptCarbonTrade_le hPr₁ hBP₁ hNoArb₁ lam1 omega hCore₁
    have hShift₁ := robustCostObj_withOptCarbonTrade_capShift_uniformPrice hPr hUnif cap₁ cap₂
      lam1 omega ((isPriceDetected_withCap_iff P cap₁ (proj a₁)).mp hCore₁.priceDetected)
    have h2 : robustCostObj (withCap P cap₂) lam1 omega (proj aStar) ≤
        robustCostObj (withCap P cap₂) lam1 omega
          (withOptCarbonTrade (withCap P cap₂) (proj a₁)) := by
      have h2a := isMinOn_iff.mp hMin (withOpt cap₂ a₁) (hWithOpt cap₁ cap₂ a₁ ha₁)
      rwa [hProj cap₂ a₁] at h2a
    calc robustCostObj (withCap P cap₁) lam1 omega (proj aStar')
        = robustCostObj (withCap P cap₂) lam1 omega (proj aStar) +
            ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) := hShiftStar
      _ ≤ robustCostObj (withCap P cap₂) lam1 omega
            (withOptCarbonTrade (withCap P cap₂) (proj a₁)) +
            ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) := add_le_add h2 le_rfl
      _ = robustCostObj (withCap P cap₁) lam1 omega
            (withOptCarbonTrade (withCap P cap₁) (proj a₁)) := hShift₁.symm
      _ ≤ robustCostObj (withCap P cap₁) lam1 omega (proj a₁) := h1
  · dsimp only [aStar']
    rw [hProj cap₁ aStar, robustEmissionObj_withOptCarbonTrade,
      robustEmissionObj_withCap, robustEmissionObj_withCap]
  · dsimp only [aStar']
    rw [hProj cap₁ aStar, qualitativeGreenObj_withOptCarbonTrade,
      qualitativeGreenObj_withCap, qualitativeGreenObj_withCap]

/-- Coasean cap-shift invariance under uniform carbon clearing prices (`maxBuyerPrice =
minSellerPrice` and `0 ≤ maxBuyerPrice`): any cost-minimizer `stStar` under `cap₂` transfers via
`withOptCarbonTradeAnchored` to a cost-minimizer under `cap₁` with identical operational
decisions, emissions (`robustEmissionObj`), and green score (`qualitativeGreenObj`). -/
theorem coasean_capShift_uniformPrice_invariance {I J T m S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hBP : ∀ t, 0 ≤ maxBuyerPrice P t) (hUnif : ∀ t, maxBuyerPrice P t = minSellerPrice P t)
    (cap₁ cap₂ : Fin T → ℝ) (lam1 lam2 omega : ℝ)
    {stStar : AnchoredDecisionState I J T (m + 1) S}
    (hstStar : IsAnchoredSupplyChainFeasible (withCap P cap₂) stStar)
    (hMin : IsMinOn (fun st ↦ robustCostObj (withCap P cap₂) lam1 omega st.base)
      {st | IsAnchoredSupplyChainFeasible (withCap P cap₂) st} stStar) :
    let stStar' := withOptCarbonTradeAnchored (withCap P cap₁) stStar
    IsAnchoredSupplyChainFeasible (withCap P cap₁) stStar' ∧
      IsMinOn (fun st ↦ robustCostObj (withCap P cap₁) lam1 omega st.base)
        {st | IsAnchoredSupplyChainFeasible (withCap P cap₁) st} stStar' ∧
      robustCostObj (withCap P cap₁) lam1 omega stStar'.base =
        robustCostObj (withCap P cap₂) lam1 omega stStar.base +
          ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) ∧
      robustEmissionObj (withCap P cap₁) lam2 omega stStar'.base =
        robustEmissionObj (withCap P cap₂) lam2 omega stStar.base ∧
      qualitativeGreenObj (withCap P cap₁) stStar'.base =
        qualitativeGreenObj (withCap P cap₂) stStar.base :=
  coasean_capShift_uniformPrice_invariance_aux hPr hBP hUnif cap₁ cap₂ lam1 lam2 omega
    (fun c ↦ {st | IsAnchoredSupplyChainFeasible (withCap P c) st}) AnchoredDecisionState.base
    (fun c st ↦ withOptCarbonTradeAnchored (withCap P c) st) (fun _ _ ↦ rfl)
    (fun _ _ h ↦ h.core)
    (fun c₁ c₂ _ h ↦ isAnchoredSupplyChainFeasible_withOptCarbonTradeAnchored_withCap hPr c₁ c₂ h)
    hstStar hMin

/-- Coasean cap-shift invariance over core feasible states (`IsCoreConstraintFeasible`). -/
theorem coasean_capShift_uniformPrice_invariance_core {I J T K S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hBP : ∀ t, 0 ≤ maxBuyerPrice P t) (hUnif : ∀ t, maxBuyerPrice P t = minSellerPrice P t)
    (cap₁ cap₂ : Fin T → ℝ) (lam1 lam2 omega : ℝ) {uStar : DecisionState I J T K S}
    (huStar : IsCoreConstraintFeasible (withCap P cap₂) uStar)
    (hMin : IsMinOn (robustCostObj (withCap P cap₂) lam1 omega)
      {u | IsCoreConstraintFeasible (withCap P cap₂) u} uStar) :
    let uStar' := withOptCarbonTrade (withCap P cap₁) uStar
    IsCoreConstraintFeasible (withCap P cap₁) uStar' ∧
      IsMinOn (robustCostObj (withCap P cap₁) lam1 omega)
        {u | IsCoreConstraintFeasible (withCap P cap₁) u} uStar' ∧
      robustCostObj (withCap P cap₁) lam1 omega uStar' =
        robustCostObj (withCap P cap₂) lam1 omega uStar +
          ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) ∧
      robustEmissionObj (withCap P cap₁) lam2 omega uStar' =
        robustEmissionObj (withCap P cap₂) lam2 omega uStar ∧
      qualitativeGreenObj (withCap P cap₁) uStar' =
        qualitativeGreenObj (withCap P cap₂) uStar :=
  coasean_capShift_uniformPrice_invariance_aux hPr hBP hUnif cap₁ cap₂ lam1 lam2 omega
    (fun c ↦ {u | IsCoreConstraintFeasible (withCap P c) u}) id
    (fun c u ↦ withOptCarbonTrade (withCap P c) u) (fun _ _ ↦ rfl) (fun _ _ h ↦ h)
    (fun c₁ c₂ _ h ↦ isCoreConstraintFeasible_withOptCarbonTrade_withCap hPr c₁ c₂ h)
    huStar hMin

/-- Coasean cap-shift invariance over literal supply-chain feasible states
(`IsLiteralSupplyChainFeasible`). -/
theorem coasean_capShift_uniformPrice_invariance_literal {I J T m S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hBP : ∀ t, 0 ≤ maxBuyerPrice P t) (hUnif : ∀ t, maxBuyerPrice P t = minSellerPrice P t)
    (cap₁ cap₂ : Fin T → ℝ) (lam1 lam2 omega : ℝ) {uStar : DecisionState I J T (m + 2) S}
    (huStar : IsLiteralSupplyChainFeasible (withCap P cap₂) uStar)
    (hMin : IsMinOn (robustCostObj (withCap P cap₂) lam1 omega)
      {u | IsLiteralSupplyChainFeasible (withCap P cap₂) u} uStar) :
    let uStar' := withOptCarbonTrade (withCap P cap₁) uStar
    IsLiteralSupplyChainFeasible (withCap P cap₁) uStar' ∧
      IsMinOn (robustCostObj (withCap P cap₁) lam1 omega)
        {u | IsLiteralSupplyChainFeasible (withCap P cap₁) u} uStar' ∧
      robustCostObj (withCap P cap₁) lam1 omega uStar' =
        robustCostObj (withCap P cap₂) lam1 omega uStar +
          ∑ t, maxBuyerPrice P t * (cap₂ t - cap₁ t) ∧
      robustEmissionObj (withCap P cap₁) lam2 omega uStar' =
        robustEmissionObj (withCap P cap₂) lam2 omega uStar ∧
      qualitativeGreenObj (withCap P cap₁) uStar' =
        qualitativeGreenObj (withCap P cap₂) uStar :=
  coasean_capShift_uniformPrice_invariance_aux hPr hBP hUnif cap₁ cap₂ lam1 lam2 omega
    (fun c ↦ {u | IsLiteralSupplyChainFeasible (withCap P c) u}) id
    (fun c u ↦ withOptCarbonTrade (withCap P c) u) (fun _ _ ↦ rfl) (fun _ _ h ↦ h.core)
    (fun c₁ c₂ _ h ↦ isLiteralSupplyChainFeasible_withOptCarbonTrade_withCap hPr c₁ c₂ h)
    huStar hMin


private lemma coasean_capShift_isMinOn_of_shift {α : Type*} {I J T K S M : ℕ} [NeZero S]
    (P : SupplyChainParams I J T K S M) (cap₁ cap₂ : Fin T → ℝ) (lam1 lam2 omega C : ℝ)
    {F : Set α} (proj : α → DecisionState I J T K S) (aStar : α) (haStar : aStar ∈ F)
    (hShift : ∀ a ∈ F,
      robustCostObj (withCap P cap₁) lam1 omega (withOptCarbonTrade (withCap P cap₁) (proj a)) =
        robustCostObj (withCap P cap₂) lam1 omega (withOptCarbonTrade (withCap P cap₂) (proj a)) +
          C) :
    (IsMinOn (fun a ↦ robustCostObj (withCap P cap₁) lam1 omega
        (withOptCarbonTrade (withCap P cap₁) (proj a))) F aStar ↔
      IsMinOn (fun a ↦ robustCostObj (withCap P cap₂) lam1 omega
        (withOptCarbonTrade (withCap P cap₂) (proj a))) F aStar) ∧
      robustEmissionObj (withCap P cap₁) lam2 omega
          (withOptCarbonTrade (withCap P cap₁) (proj aStar)) =
        robustEmissionObj (withCap P cap₂) lam2 omega
          (withOptCarbonTrade (withCap P cap₂) (proj aStar)) ∧
      qualitativeGreenObj (withCap P cap₁) (withOptCarbonTrade (withCap P cap₁) (proj aStar)) =
        qualitativeGreenObj (withCap P cap₂)
          (withOptCarbonTrade (withCap P cap₂) (proj aStar)) := by
  refine ⟨⟨fun hMin ↦ ?_, fun hMin ↦ ?_⟩, ?_, ?_⟩
  · rw [isMinOn_iff]; intro a ha; have h1 := isMinOn_iff.mp hMin a ha
    rw [hShift aStar haStar, hShift a ha] at h1; linarith
  · rw [isMinOn_iff]; intro a ha; have h1 := isMinOn_iff.mp hMin a ha
    rw [hShift aStar haStar, hShift a ha]; linarith
  · rw [robustEmissionObj_withOptCarbonTrade, robustEmissionObj_withOptCarbonTrade,
      robustEmissionObj_withCap, robustEmissionObj_withCap]
  · rw [qualitativeGreenObj_withOptCarbonTrade, qualitativeGreenObj_withOptCarbonTrade,
      qualitativeGreenObj_withCap, qualitativeGreenObj_withCap]

/-- Coasean cap-shift invariance on any set `F` of price-detected states in the surplus regime. -/
theorem coasean_capShift_surplus_invariance {α : Type*} {I J T K S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T K S M}
    (hPr : Optimization.IsProbWeights P.Pr) (cap₁ cap₂ : Fin T → ℝ) (lam1 lam2 omega : ℝ)
    {F : Set α} (proj : α → DecisionState I J T K S)
    (hPrice : ∀ a ∈ F, IsPriceDetected P (proj a))
    (hSur₁ : ∀ a ∈ F, ∀ t, maxPeriodEmission P (proj a) t ≤ cap₁ t)
    (hSur₂ : ∀ a ∈ F, ∀ t, maxPeriodEmission P (proj a) t ≤ cap₂ t)
    (aStar : α) (haStar : aStar ∈ F) :
    (IsMinOn (fun a ↦ robustCostObj (withCap P cap₁) lam1 omega
        (withOptCarbonTrade (withCap P cap₁) (proj a))) F aStar ↔
      IsMinOn (fun a ↦ robustCostObj (withCap P cap₂) lam1 omega
        (withOptCarbonTrade (withCap P cap₂) (proj a))) F aStar) ∧
      robustEmissionObj (withCap P cap₁) lam2 omega
          (withOptCarbonTrade (withCap P cap₁) (proj aStar)) =
        robustEmissionObj (withCap P cap₂) lam2 omega
          (withOptCarbonTrade (withCap P cap₂) (proj aStar)) ∧
      qualitativeGreenObj (withCap P cap₁) (withOptCarbonTrade (withCap P cap₁) (proj aStar)) =
        qualitativeGreenObj (withCap P cap₂) (withOptCarbonTrade (withCap P cap₂) (proj aStar)) :=
  coasean_capShift_isMinOn_of_shift P cap₁ cap₂ lam1 lam2 omega _ proj aStar haStar fun a ha ↦
    robustCostObj_withOptCarbonTrade_capShift_surplus hPr cap₁ cap₂ lam1 omega
      (hPrice a ha) (hSur₁ a ha) (hSur₂ a ha)

/-- Coasean cap-shift invariance on any set `F` of price-detected states in the deficit regime. -/
theorem coasean_capShift_deficit_invariance {α : Type*} {I J T K S M : ℕ}
    [NeZero S] [NeZero M] {P : SupplyChainParams I J T K S M}
    (hPr : Optimization.IsProbWeights P.Pr) (cap₁ cap₂ : Fin T → ℝ) (lam1 lam2 omega : ℝ)
    {F : Set α} (proj : α → DecisionState I J T K S)
    (hPrice : ∀ a ∈ F, IsPriceDetected P (proj a))
    (hDef₁ : ∀ a ∈ F, ∀ t, cap₁ t ≤ maxPeriodEmission P (proj a) t)
    (hDef₂ : ∀ a ∈ F, ∀ t, cap₂ t ≤ maxPeriodEmission P (proj a) t)
    (aStar : α) (haStar : aStar ∈ F) :
    (IsMinOn (fun a ↦ robustCostObj (withCap P cap₁) lam1 omega
        (withOptCarbonTrade (withCap P cap₁) (proj a))) F aStar ↔
      IsMinOn (fun a ↦ robustCostObj (withCap P cap₂) lam1 omega
        (withOptCarbonTrade (withCap P cap₂) (proj a))) F aStar) ∧
      robustEmissionObj (withCap P cap₁) lam2 omega
          (withOptCarbonTrade (withCap P cap₁) (proj aStar)) =
        robustEmissionObj (withCap P cap₂) lam2 omega
          (withOptCarbonTrade (withCap P cap₂) (proj aStar)) ∧
      qualitativeGreenObj (withCap P cap₁) (withOptCarbonTrade (withCap P cap₁) (proj aStar)) =
        qualitativeGreenObj (withCap P cap₂) (withOptCarbonTrade (withCap P cap₂) (proj aStar)) :=
  coasean_capShift_isMinOn_of_shift P cap₁ cap₂ lam1 lam2 omega _ proj aStar haStar fun a ha ↦
    robustCostObj_withOptCarbonTrade_capShift_deficit hPr cap₁ cap₂ lam1 omega
      (hPrice a ha) (hDef₁ a ha) (hDef₂ a ha)

end CapSensitivity

end Papers.arxiv_2208_02926
