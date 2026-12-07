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

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2208_02926.RobustOptimization
public import Papers.arxiv_2208_02926.TruckInflation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Robust Closed-Loop Supply Chain Model, Solution Procedure, and Sensitivity Analysis

Formalization under standard Lean axioms of the linearized robust multi-objective closed-loop
supply chain model, two-step normalized deviation solution procedure, Pareto efficiency via
scalarization, comparative statics in `ω`, `λ₁`, and `λ₂`, and joint intended-domain
`4 × 5 × 4 × 3 × 3 × 3` feasibility witness from Mirzaee, Samarghandi, and Willoughby
(`arXiv:2208.02926`):

1. **Robust objectives, full feasibility, and optimal Yu–Li auxiliary variables**: `robustCostObj`
   and `robustEmissionObj` bridged to `linSolRobust` and `generalRobustObj`; core, literal, and
   anchored supply chain feasibility (`IsCoreConstraintFeasible`, `IsLiteralSupplyChainFeasible`,
   `IsAnchoredSupplyChainFeasible`); and `withYuLiTheta` preserving primal variables and
   feasibility while attaining exact `absSolRobust` bounds.
2. **Two-step multi-objective solution procedure and Pareto efficiency**: `triObjVec := ![z₁, z₂,
   -z₃]`, literal and absolute-value normalized objectives (`literalTotalObj`, `absNormTotalObj`,
   `evalLiteralTotalObj`, `evalAbsNormTotalObj`), positive-weight `Multiobjective.weightedObj`
   identities, Step-2 Pareto efficiency (`isEfficient_of_isMinOn_evalLiteralTotalObj`,
   `isEfficient_of_isMinOn_evalAbsNormTotalObj`), and a negative-ideal sign-reversal witness.
3. **Sensitivity analysis on `ω`, `λ₁`, and `λ₂`**: comparative statics in `ω` and `λ₁, λ₂`,
   expected-value bounds, and exact affine scaling in `λ₂` (`robustEmissionObj_sub_lam2`,
   `evalLiteralTotalObj_sub_lam2`).
4. **Joint non-vacuity on `4 × 5 × 4 × 3 × 3 × 3`**: explicit state `table23FullAnchoredState`
   extending `table3AnchoredState`, proving `table23_full_model_nonvacuous` and positive activity.

## Main declarations

- **Robust model**: `robustCostObj`, `robustCostObj_eq_linSolRobust`,
  `robustCostObj_eq_generalRobustObj`, `robustEmissionObj`, `robustEmissionObj_eq_linSolRobust`,
  `robustEmissionObj_eq_generalRobustObj`, `IsCoreConstraintFeasible`,
  `IsLiteralSupplyChainFeasible`, `IsAnchoredSupplyChainFeasible`, `withYuLiTheta`,
  `robustCostObj_withYuLiTheta`, `robustEmissionObj_withYuLiTheta`,
  `robustCostObj_withYuLiTheta_le`, `robustEmissionObj_withYuLiTheta_le`.
- **Two-step procedure & Pareto efficiency**: `triObjVec`, `literalTotalObj`, `absNormTotalObj`,
  `evalLiteralTotalObj`, `evalAbsNormTotalObj`, `literalTotalObj_eq_absNormTotalObj_of_pos`,
  `literalTotalObj_nonneg_of_pos`, `literalTotalObj_eq_zero_iff_of_pos`, `absNormTotalObj_nonneg`,
  `absNormTotalObj_eq_zero_iff`, `evalLiteralTotalObj_eq_weightedObj_sub_one`,
  `evalAbsNormTotalObj_eq_weightedObj_add`, `isEfficient_of_isMinOn_evalLiteralTotalObj`,
  `isEfficient_of_isMinOn_evalAbsNormTotalObj`.
- **Sensitivity analysis**: `robustCostObj_opt_mono_omega`, `robustEmissionObj_opt_mono_omega`,
  `expectedInfeasibility_antitone_omega_cost`, `expectedInfeasibility_antitone_omega_emission`,
  `linSolRobust_cost_mono_omega`, `linSolRobust_emission_mono_omega`,
  `scenarioMean_cost_le_robustCostObj`, `scenarioMean_emission_le_robustEmissionObj`,
  `robustCostObj_opt_mono_lam1`, `robustEmissionObj_opt_mono_lam2`,
  `linDeviation_cost_antitone_lam1`, `linDeviation_emission_antitone_lam2`,
  `robustEmissionObj_sub_lam2`, `evalLiteralTotalObj_sub_lam2`.
- **Benchmark non-vacuity**: `table23FullAnchoredState`, `table23_full_model_nonvacuous`.

## Source correspondence

Corresponds to `main.tex` Sections 3.2, 3.3, 4.1, and 4.2:
- Robust objectives and Yu–Li auxiliary constraints: Eqs. (18)–(22) (`main.tex:423-434`).
- Two-step normalized deviation procedure: Section 3.3 and Eq. (43) (`main.tex:471-478`).
- Sensitivity on `ω` and `λ₁, λ₂`: Section 4.1 (`main.tex:720-733`), Section 4.2
  (`main.tex:737-748`), and Table 4 (`main.tex:752-775`).
- Numerical example data and allocation witness: Table 2 (`main.tex:482-637`) and Table 3
  (`main.tex:642-714`).

## Formalization Notes

Recorded separately in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02926

/-! ### 1. Robust objectives, full supply chain feasibility, and Yu–Li optimality -/

section RobustModel

/-- Linearized robust cost objective combining expected scenario cost, `lam1`-weighted linearized
deviation, and `omega`-weighted expected infeasibility. -/
def robustCostObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (lam1 omega : ℝ)
    (u : DecisionState I J T K S) : ℝ :=
  ∑ s, P.Pr s * costScenario P u s +
    lam1 * ∑ s, P.Pr s * ((costScenario P u s - ∑ s', P.Pr s' * costScenario P u s') +
      2 * u.theta1 s) +
    omega * expectedInfeasibility P u

/-- Definitional equality for `robustCostObj`. -/
lemma robustCostObj_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (lam1 omega : ℝ)
    (u : DecisionState I J T K S) :
    robustCostObj P lam1 omega u =
      ∑ s, P.Pr s * costScenario P u s +
        lam1 * ∑ s, P.Pr s * ((costScenario P u s - ∑ s', P.Pr s' * costScenario P u s') +
          2 * u.theta1 s) +
        omega * expectedInfeasibility P u := by rfl

/-- Bridge expressing `robustCostObj` in terms of `linSolRobust` and `expectedInfeasibility`. -/
theorem robustCostObj_eq_linSolRobust {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    robustCostObj P lam1 omega u =
      linSolRobust P.Pr lam1 (costScenario P u) u.theta1 + omega * expectedInfeasibility P u := by
  rw [robustCostObj_def, linSolRobust_def, linDeviation_def]

/-- Bridge expressing `robustCostObj` as `generalRobustObj`. -/
theorem robustCostObj_eq_generalRobustObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    robustCostObj P lam1 omega u =
      generalRobustObj P.Pr lam1 omega (costScenario P u) u.theta1 (totalInfeasibility u) := by
  rw [robustCostObj_eq_linSolRobust, generalRobustObj_def, expectedInfeasibility_def]

/-- Decomposition of `robustCostObj` into scenario mean, linearized deviation, and penalty. -/
lemma robustCostObj_eq_mean_add {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    robustCostObj P lam1 omega u =
      scenarioMean P.Pr (costScenario P u) +
        lam1 * linDeviation P.Pr (costScenario P u) u.theta1 +
        omega * expectedInfeasibility P u := by
  rw [robustCostObj_eq_linSolRobust, linSolRobust_eq_scenarioMean]

/-- Linearized robust emission objective combining expected scenario emission, `lam2`-weighted
linearized deviation, and `omega`-weighted expected infeasibility. -/
def robustEmissionObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ)
    (u : DecisionState I J T K S) : ℝ :=
  ∑ s, P.Pr s * emissionScenario P u s +
    lam2 * ∑ s, P.Pr s * ((emissionScenario P u s - ∑ s', P.Pr s' * emissionScenario P u s') +
      2 * u.theta2 s) +
    omega * expectedInfeasibility P u

/-- Definitional equality for `robustEmissionObj`. -/
lemma robustEmissionObj_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega u =
      ∑ s, P.Pr s * emissionScenario P u s +
        lam2 * ∑ s, P.Pr s *
          ((emissionScenario P u s - ∑ s', P.Pr s' * emissionScenario P u s') + 2 * u.theta2 s) +
        omega * expectedInfeasibility P u := by rfl

/-- Bridge expressing `robustEmissionObj` in terms of `linSolRobust` and
`expectedInfeasibility`. -/
theorem robustEmissionObj_eq_linSolRobust {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega u =
      linSolRobust P.Pr lam2 (emissionScenario P u) u.theta2 +
        omega * expectedInfeasibility P u := by
  rw [robustEmissionObj_def, linSolRobust_def, linDeviation_def]

/-- Bridge expressing `robustEmissionObj` as `generalRobustObj`. -/
theorem robustEmissionObj_eq_generalRobustObj {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega u =
      generalRobustObj P.Pr lam2 omega (emissionScenario P u) u.theta2
        (totalInfeasibility u) := by
  rw [robustEmissionObj_eq_linSolRobust, generalRobustObj_def, expectedInfeasibility_def]

/-- Decomposition of `robustEmissionObj` into scenario mean, linearized deviation, and penalty. -/
lemma robustEmissionObj_eq_mean_add {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega u =
      scenarioMean P.Pr (emissionScenario P u) +
        lam2 * linDeviation P.Pr (emissionScenario P u) u.theta2 +
        omega * expectedInfeasibility P u := by
  rw [robustEmissionObj_eq_linSolRobust, linSolRobust_eq_scenarioMean]

/-- Core supply-chain feasibility bundling nonnegativity/binarity, both Yu–Li auxiliary
constraints, cap-and-trade bounds, carbon-market price detection, and inventory balance. -/
def IsCoreConstraintFeasible {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) : Prop :=
  IsDecisionNonneg u ∧ IsYuLiAux P.Pr (costScenario P u) u.theta1 ∧
    IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧ IsCapFeasible P u ∧
    IsPriceDetected P u ∧ IsInventoryBalanced P u

/-- Definitional equality for `IsCoreConstraintFeasible`. -/
lemma isCoreConstraintFeasible_def {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsCoreConstraintFeasible P u =
      (IsDecisionNonneg u ∧ IsYuLiAux P.Pr (costScenario P u) u.theta1 ∧
        IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧ IsCapFeasible P u ∧
        IsPriceDetected P u ∧ IsInventoryBalanced P u) := by rfl

/-- Logical characterization of `IsCoreConstraintFeasible`. -/
@[grind =]
lemma isCoreConstraintFeasible_iff {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsCoreConstraintFeasible P u ↔
      IsDecisionNonneg u ∧ IsYuLiAux P.Pr (costScenario P u) u.theta1 ∧
        IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧ IsCapFeasible P u ∧
        IsPriceDetected P u ∧ IsInventoryBalanced P u := Iff.rfl

/-- Decision nonnegativity and integrality extracted from `IsCoreConstraintFeasible`. -/
theorem IsCoreConstraintFeasible.isDecisionNonneg {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsCoreConstraintFeasible P u) : IsDecisionNonneg u := h.1

/-- Cost Yu–Li auxiliary feasibility extracted from `IsCoreConstraintFeasible`. -/
theorem IsCoreConstraintFeasible.yuLiAux_cost {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsCoreConstraintFeasible P u) : IsYuLiAux P.Pr (costScenario P u) u.theta1 := h.2.1

/-- Emission Yu–Li auxiliary feasibility extracted from `IsCoreConstraintFeasible`. -/
theorem IsCoreConstraintFeasible.yuLiAux_emission {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsCoreConstraintFeasible P u) :
    IsYuLiAux P.Pr (emissionScenario P u) u.theta2 := h.2.2.1

/-- Cap-and-trade constraint feasibility extracted from `IsCoreConstraintFeasible`. -/
theorem IsCoreConstraintFeasible.capFeasible {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsCoreConstraintFeasible P u) : IsCapFeasible P u := h.2.2.2.1

/-- Carbon-market price detection extracted from `IsCoreConstraintFeasible`. -/
theorem IsCoreConstraintFeasible.priceDetected {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsCoreConstraintFeasible P u) : IsPriceDetected P u := h.2.2.2.2.1

/-- Inventory-balance constraint extracted from `IsCoreConstraintFeasible`. -/
theorem IsCoreConstraintFeasible.inventoryBalanced {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsCoreConstraintFeasible P u) : IsInventoryBalanced P u := h.2.2.2.2.2

/-- Full supply-chain feasibility under the literal truck-category formulation (`K = m + 2`). -/
def IsLiteralSupplyChainFeasible {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) : Prop :=
  IsCoreConstraintFeasible P u ∧ IsLiteralTruckFeasible P u

/-- Definitional equality for `IsLiteralSupplyChainFeasible`. -/
lemma isLiteralSupplyChainFeasible_def {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) :
    IsLiteralSupplyChainFeasible P u =
      (IsCoreConstraintFeasible P u ∧ IsLiteralTruckFeasible P u) := by rfl

/-- Logical characterization of `IsLiteralSupplyChainFeasible`. -/
@[grind =]
lemma isLiteralSupplyChainFeasible_iff {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) :
    IsLiteralSupplyChainFeasible P u ↔
      IsCoreConstraintFeasible P u ∧ IsLiteralTruckFeasible P u := Iff.rfl

/-- Core constraint feasibility extracted from `IsLiteralSupplyChainFeasible`. -/
theorem IsLiteralSupplyChainFeasible.core {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {u : DecisionState I J T (m + 2) S}
    (h : IsLiteralSupplyChainFeasible P u) : IsCoreConstraintFeasible P u := h.1

/-- Literal truck-dispatch feasibility extracted from `IsLiteralSupplyChainFeasible`. -/
theorem IsLiteralSupplyChainFeasible.truck {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {u : DecisionState I J T (m + 2) S}
    (h : IsLiteralSupplyChainFeasible P u) : IsLiteralTruckFeasible P u := h.2

/-- Under literal truck feasibility, every supplier-period total order is at least `2 * M0` when
all truck breakpoints satisfy `M0 ≤ P.Mload k`. -/
theorem IsLiteralSupplyChainFeasible.two_mul_le_order {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {u : DecisionState I J T (m + 2) S}
    (h : IsLiteralSupplyChainFeasible P u) {M0 : ℝ} (hM0 : ∀ k, M0 ≤ P.Mload k)
    (j : Fin J) (t : Fin T) : 2 * M0 ≤ ∑ i, u.x i j t :=
  h.truck.two_mul_le hM0 j t

/-- Full supply-chain feasibility under the repaired zero-anchored SOS2 truck-dispatch
formulation (`K = m + 1`). -/
def IsAnchoredSupplyChainFeasible {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) : Prop :=
  IsCoreConstraintFeasible P st.base ∧ IsAnchoredTruckFeasible P st

/-- Definitional equality for `IsAnchoredSupplyChainFeasible`. -/
lemma isAnchoredSupplyChainFeasible_def {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M) (st : AnchoredDecisionState I J T (m + 1) S) :
    IsAnchoredSupplyChainFeasible P st =
      (IsCoreConstraintFeasible P st.base ∧ IsAnchoredTruckFeasible P st) := by rfl

/-- Logical characterization of `IsAnchoredSupplyChainFeasible`. -/
@[grind =]
lemma isAnchoredSupplyChainFeasible_iff {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M) (st : AnchoredDecisionState I J T (m + 1) S) :
    IsAnchoredSupplyChainFeasible P st ↔
      IsCoreConstraintFeasible P st.base ∧ IsAnchoredTruckFeasible P st := by
  rw [isAnchoredSupplyChainFeasible_def P st]

/-- Core constraint feasibility extracted from `IsAnchoredSupplyChainFeasible`. -/
theorem IsAnchoredSupplyChainFeasible.core {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {st : AnchoredDecisionState I J T (m + 1) S}
    (h : IsAnchoredSupplyChainFeasible P st) : IsCoreConstraintFeasible P st.base := h.1

/-- Anchored truck-dispatch feasibility extracted from `IsAnchoredSupplyChainFeasible`. -/
theorem IsAnchoredSupplyChainFeasible.truck {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {st : AnchoredDecisionState I J T (m + 1) S}
    (h : IsAnchoredSupplyChainFeasible P st) : IsAnchoredTruckFeasible P st := h.2

/-- Replacement of `(theta1, theta2)` in `u` by optimal downside shortfalls `yuLiOptTheta`. -/
def withYuLiTheta {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : DecisionState I J T K S :=
  { u with
    theta1 := yuLiOptTheta P.Pr (costScenario P u)
    theta2 := yuLiOptTheta P.Pr (emissionScenario P u) }

/-- Definitional equality for `withYuLiTheta`. -/
lemma withYuLiTheta_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    withYuLiTheta P u =
      { u with
        theta1 := yuLiOptTheta P.Pr (costScenario P u)
        theta2 := yuLiOptTheta P.Pr (emissionScenario P u) } := by rfl

/-- `withYuLiTheta` preserves `x`. -/
@[simp, grind =] lemma withYuLiTheta_x {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).x = u.x := by rfl

/-- `withYuLiTheta` preserves `r`. -/
@[simp, grind =] lemma withYuLiTheta_r {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).r = u.r := by rfl

/-- `withYuLiTheta` preserves `b`. -/
@[simp, grind =] lemma withYuLiTheta_b {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).b = u.b := by rfl

/-- `withYuLiTheta` preserves `alpha`. -/
@[simp, grind =] lemma withYuLiTheta_alpha {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).alpha = u.alpha := by rfl

/-- `withYuLiTheta` preserves `beta`. -/
@[simp, grind =] lemma withYuLiTheta_beta {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).beta = u.beta := by rfl

/-- `withYuLiTheta` preserves `tau`. -/
@[simp, grind =] lemma withYuLiTheta_tau {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).tau = u.tau := by rfl

/-- `withYuLiTheta` preserves `phi`. -/
@[simp, grind =] lemma withYuLiTheta_phi {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).phi = u.phi := by rfl

/-- `withYuLiTheta` preserves `q`. -/
@[simp, grind =] lemma withYuLiTheta_q {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).q = u.q := by rfl

/-- `withYuLiTheta` preserves `W`. -/
@[simp, grind =] lemma withYuLiTheta_W {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).W = u.W := by rfl

/-- `withYuLiTheta` preserves `deltaPos`. -/
@[simp, grind =] lemma withYuLiTheta_deltaPos {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).deltaPos = u.deltaPos := by rfl

/-- `withYuLiTheta` preserves `deltaNeg`. -/
@[simp, grind =] lemma withYuLiTheta_deltaNeg {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : (withYuLiTheta P u).deltaNeg = u.deltaNeg := by rfl

/-- `withYuLiTheta` sets `theta1` to `yuLiOptTheta P.Pr (costScenario P u)`. -/
@[simp, grind =] lemma withYuLiTheta_theta1 {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    (withYuLiTheta P u).theta1 = yuLiOptTheta P.Pr (costScenario P u) := by rfl

/-- `withYuLiTheta` sets `theta2` to `yuLiOptTheta P.Pr (emissionScenario P u)`. -/
@[simp, grind =] lemma withYuLiTheta_theta2 {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    (withYuLiTheta P u).theta2 = yuLiOptTheta P.Pr (emissionScenario P u) := by rfl

/-- `withYuLiTheta` preserves `costScenario`. -/
@[simp, grind =] theorem costScenario_withYuLiTheta {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (s : Fin S) :
    costScenario P (withYuLiTheta P u) s = costScenario P u s := by
  simp [costScenario_def]

/-- `withYuLiTheta` preserves `periodEmission`. -/
@[simp, grind =] theorem periodEmission_withYuLiTheta {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) :
    periodEmission P (withYuLiTheta P u) t s = periodEmission P u t s := by
  simp [periodEmission_def]

/-- `withYuLiTheta` preserves `emissionScenario`. -/
@[simp, grind =] theorem emissionScenario_withYuLiTheta {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (s : Fin S) :
    emissionScenario P (withYuLiTheta P u) s = emissionScenario P u s := by
  simp [emissionScenario_def]

/-- `withYuLiTheta` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_withYuLiTheta {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    qualitativeGreenObj P (withYuLiTheta P u) = qualitativeGreenObj P u := by
  simp [qualitativeGreenObj_def]

/-- `withYuLiTheta` preserves `totalInfeasibility`. -/
@[simp, grind =] theorem totalInfeasibility_withYuLiTheta {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (s : Fin S) :
    totalInfeasibility (withYuLiTheta P u) s = totalInfeasibility u s := by
  simp [totalInfeasibility_def]

/-- `withYuLiTheta` preserves `expectedInfeasibility`. -/
@[simp, grind =] theorem expectedInfeasibility_withYuLiTheta {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    expectedInfeasibility P (withYuLiTheta P u) = expectedInfeasibility P u := by
  simp [expectedInfeasibility_def]

/-- `withYuLiTheta` is idempotent. -/
@[simp, grind =] theorem withYuLiTheta_idempotent {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    withYuLiTheta P (withYuLiTheta P u) = withYuLiTheta P u := by
  ext <;> simp [funext (costScenario_withYuLiTheta P u),
    funext (emissionScenario_withYuLiTheta P u)]

/-- `withYuLiTheta` preserves `IsDecisionNonneg`. -/
theorem isDecisionNonneg_withYuLiTheta_iff {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsDecisionNonneg (withYuLiTheta P u) ↔ IsDecisionNonneg u := by
  rw [isDecisionNonneg_iff, isDecisionNonneg_iff]; rfl

/-- `withYuLiTheta` preserves `IsCapFeasible`. -/
theorem isCapFeasible_withYuLiTheta_iff {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsCapFeasible P (withYuLiTheta P u) ↔ IsCapFeasible P u := by
  rw [isCapFeasible_iff, isCapFeasible_iff]; simp

/-- `withYuLiTheta` preserves `IsPriceDetected`. -/
theorem isPriceDetected_withYuLiTheta_iff {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsPriceDetected P (withYuLiTheta P u) ↔ IsPriceDetected P u := by
  rw [isPriceDetected_iff, isPriceDetected_iff]; rfl

/-- `withYuLiTheta` preserves `IsInventoryBalanced`. -/
theorem isInventoryBalanced_withYuLiTheta_iff {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsInventoryBalanced P (withYuLiTheta P u) ↔ IsInventoryBalanced P u := by
  rw [isInventoryBalanced_iff, isInventoryBalanced_iff]; rfl

/-- `withYuLiTheta` preserves `IsLiteralTruckFeasible`. -/
theorem isLiteralTruckFeasible_withYuLiTheta_iff {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) :
    IsLiteralTruckFeasible P (withYuLiTheta P u) ↔ IsLiteralTruckFeasible P u := by
  rw [isLiteralTruckFeasible_iff, isLiteralTruckFeasible_iff]; rfl

/-- Replacing `st.base` with `withYuLiTheta P st.base` preserves `IsAnchoredTruckFeasible`. -/
theorem isAnchoredTruckFeasible_withYuLiTheta_iff {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 1) S M) (st : AnchoredDecisionState I J T (m + 1) S) :
    IsAnchoredTruckFeasible P { st with base := withYuLiTheta P st.base } ↔
      IsAnchoredTruckFeasible P st := by
  rw [isAnchoredTruckFeasible_iff, isAnchoredTruckFeasible_iff]; rfl

/-- Core feasibility of `withYuLiTheta P u` reduces to the primal core constraints. -/
theorem isCoreConstraintFeasible_withYuLiTheta_iff {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsCoreConstraintFeasible P (withYuLiTheta P u) ↔
      IsDecisionNonneg u ∧ IsCapFeasible P u ∧ IsPriceDetected P u ∧ IsInventoryBalanced P u := by
  rw [isCoreConstraintFeasible_iff, isDecisionNonneg_withYuLiTheta_iff,
    isCapFeasible_withYuLiTheta_iff, isPriceDetected_withYuLiTheta_iff,
    isInventoryBalanced_withYuLiTheta_iff]
  have h1 : IsYuLiAux P.Pr (costScenario P (withYuLiTheta P u)) (withYuLiTheta P u).theta1 := by
    rw [funext (costScenario_withYuLiTheta P u), withYuLiTheta_theta1]
    exact isYuLiAux_yuLiOptTheta P.Pr (costScenario P u)
  have h2 : IsYuLiAux P.Pr (emissionScenario P (withYuLiTheta P u))
      (withYuLiTheta P u).theta2 := by
    rw [funext (emissionScenario_withYuLiTheta P u), withYuLiTheta_theta2]
    exact isYuLiAux_yuLiOptTheta P.Pr (emissionScenario P u)
  tauto

/-- `withYuLiTheta` preserves `IsCoreConstraintFeasible`. -/
theorem isCoreConstraintFeasible_withYuLiTheta {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsCoreConstraintFeasible P u) : IsCoreConstraintFeasible P (withYuLiTheta P u) :=
  (isCoreConstraintFeasible_withYuLiTheta_iff P u).mpr
    ⟨h.isDecisionNonneg, h.capFeasible, h.priceDetected, h.inventoryBalanced⟩

/-- `withYuLiTheta` preserves `IsLiteralSupplyChainFeasible`. -/
theorem isLiteralSupplyChainFeasible_withYuLiTheta {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {u : DecisionState I J T (m + 2) S}
    (h : IsLiteralSupplyChainFeasible P u) :
    IsLiteralSupplyChainFeasible P (withYuLiTheta P u) :=
  ⟨isCoreConstraintFeasible_withYuLiTheta h.core,
    (isLiteralTruckFeasible_withYuLiTheta_iff P u).mpr h.truck⟩

/-- Updating `st.base` via `withYuLiTheta` preserves `IsAnchoredSupplyChainFeasible`. -/
theorem isAnchoredSupplyChainFeasible_withYuLiTheta {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {st : AnchoredDecisionState I J T (m + 1) S}
    (h : IsAnchoredSupplyChainFeasible P st) :
    IsAnchoredSupplyChainFeasible P { st with base := withYuLiTheta P st.base } :=
  ⟨isCoreConstraintFeasible_withYuLiTheta h.core,
    (isAnchoredTruckFeasible_withYuLiTheta_iff P st).mpr h.truck⟩

/-- At `withYuLiTheta P u`, `robustCostObj` achieves exact `absSolRobust` equality. -/
theorem robustCostObj_withYuLiTheta {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    robustCostObj P lam1 omega (withYuLiTheta P u) =
      absSolRobust P.Pr lam1 (costScenario P u) + omega * expectedInfeasibility P u := by
  rw [robustCostObj_eq_linSolRobust, expectedInfeasibility_withYuLiTheta, withYuLiTheta_theta1]
  have hcost : costScenario P (withYuLiTheta P u) = costScenario P u :=
    funext (costScenario_withYuLiTheta P u)
  rw [hcost, linSolRobust_yuLiOptTheta]

/-- At `withYuLiTheta P u`, `robustEmissionObj` achieves exact `absSolRobust` equality. -/
theorem robustEmissionObj_withYuLiTheta {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega (withYuLiTheta P u) =
      absSolRobust P.Pr lam2 (emissionScenario P u) + omega * expectedInfeasibility P u := by
  rw [robustEmissionObj_eq_linSolRobust, expectedInfeasibility_withYuLiTheta, withYuLiTheta_theta2]
  have hem : emissionScenario P (withYuLiTheta P u) = emissionScenario P u :=
    funext (emissionScenario_withYuLiTheta P u)
  rw [hem, linSolRobust_yuLiOptTheta]

/-- `withYuLiTheta` improves or preserves `robustCostObj` for any Yu–Li feasible state. -/
theorem robustCostObj_withYuLiTheta_le {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam1 omega : ℝ} {u : DecisionState I J T K S} (hPr : ∀ s, 0 ≤ P.Pr s)
    (hLam1 : 0 ≤ lam1) (hAux : IsYuLiAux P.Pr (costScenario P u) u.theta1) :
    robustCostObj P lam1 omega (withYuLiTheta P u) ≤ robustCostObj P lam1 omega u := by
  rw [robustCostObj_withYuLiTheta, robustCostObj_eq_linSolRobust]
  exact add_le_add (absSolRobust_le_linSolRobust hPr hLam1 hAux) le_rfl

/-- `withYuLiTheta` improves or preserves `robustEmissionObj` for any Yu–Li feasible state. -/
theorem robustEmissionObj_withYuLiTheta_le {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam2 omega : ℝ} {u : DecisionState I J T K S}
    (hPr : ∀ s, 0 ≤ P.Pr s) (hLam2 : 0 ≤ lam2)
    (hAux : IsYuLiAux P.Pr (emissionScenario P u) u.theta2) :
    robustEmissionObj P lam2 omega (withYuLiTheta P u) ≤ robustEmissionObj P lam2 omega u := by
  rw [robustEmissionObj_withYuLiTheta, robustEmissionObj_eq_linSolRobust]
  exact add_le_add (absSolRobust_le_linSolRobust hPr hLam2 hAux) le_rfl

end RobustModel

/-! ### 2. Two-step multi-objective solution procedure and Pareto efficiency -/

section MultiobjectiveProcedure

/-- Tri-criterion minimization objective vector `![z₁, z₂, -z₃]` on `Fin 3 → ℝ`. -/
def triObjVec {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ)
    (u : DecisionState I J T K S) : Fin 3 → ℝ :=
  ![robustCostObj P lam1 omega u, robustEmissionObj P lam2 omega u, -qualitativeGreenObj P u]

/-- Definitional equality for `triObjVec`. -/
lemma triObjVec_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ)
    (u : DecisionState I J T K S) :
    triObjVec P lam1 lam2 omega u = ![robustCostObj P lam1 omega u,
      robustEmissionObj P lam2 omega u, -qualitativeGreenObj P u] := by rfl

/-- Coordinate `0` of `triObjVec` is `robustCostObj`. -/
@[simp, grind =] lemma triObjVec_zero {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    triObjVec P lam1 lam2 omega u 0 = robustCostObj P lam1 omega u := by rfl

/-- Coordinate `1` of `triObjVec` is `robustEmissionObj`. -/
@[simp, grind =] lemma triObjVec_one {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    triObjVec P lam1 lam2 omega u 1 = robustEmissionObj P lam2 omega u := by rfl

/-- Coordinate `2` of `triObjVec` is `-qualitativeGreenObj`. -/
@[simp, grind =] lemma triObjVec_two {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    triObjVec P lam1 lam2 omega u 2 = -qualitativeGreenObj P u := by rfl

/-- `withYuLiTheta` componentwise improves or preserves `triObjVec` under Yu–Li feasibility. -/
theorem triObjVec_withYuLiTheta_le {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam1 lam2 omega : ℝ} {u : DecisionState I J T K S} (hPr : ∀ s, 0 ≤ P.Pr s)
    (hLam1 : 0 ≤ lam1) (hLam2 : 0 ≤ lam2)
    (hAux1 : IsYuLiAux P.Pr (costScenario P u) u.theta1)
    (hAux2 : IsYuLiAux P.Pr (emissionScenario P u) u.theta2) :
    triObjVec P lam1 lam2 omega (withYuLiTheta P u) ≤ triObjVec P lam1 lam2 omega u := by
  intro i
  fin_cases i
  · exact robustCostObj_withYuLiTheta_le hPr hLam1 hAux1
  · exact robustEmissionObj_withYuLiTheta_le hPr hLam2 hAux2
  · simp [qualitativeGreenObj_withYuLiTheta]

/-- Literal Step-2 normalized total deviation objective. -/
noncomputable def literalTotalObj (z1Star z2Star z3Star z1 z2 z3 : ℝ) : ℝ :=
  (z1 - z1Star) / z1Star + (z2 - z2Star) / z2Star + (z3Star - z3) / z3Star

/-- Definitional equality for `literalTotalObj`. -/
lemma literalTotalObj_def (z1Star z2Star z3Star z1 z2 z3 : ℝ) :
    literalTotalObj z1Star z2Star z3Star z1 z2 z3 =
      (z1 - z1Star) / z1Star + (z2 - z2Star) / z2Star + (z3Star - z3) / z3Star := by rfl

/-- Sign-safe Step-2 normalized total deviation objective dividing by `|z_k^*|`. -/
noncomputable def absNormTotalObj (z1Star z2Star z3Star z1 z2 z3 : ℝ) : ℝ :=
  (z1 - z1Star) / |z1Star| + (z2 - z2Star) / |z2Star| + (z3Star - z3) / |z3Star|

/-- Definitional equality for `absNormTotalObj`. -/
lemma absNormTotalObj_def (z1Star z2Star z3Star z1 z2 z3 : ℝ) :
    absNormTotalObj z1Star z2Star z3Star z1 z2 z3 =
      (z1 - z1Star) / |z1Star| + (z2 - z2Star) / |z2Star| + (z3Star - z3) / |z3Star| := by rfl

/-- Evaluation of `literalTotalObj` on a supply chain decision state `u`. -/
noncomputable def evalLiteralTotalObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega z1Star z2Star z3Star : ℝ) (u : DecisionState I J T K S) : ℝ :=
  literalTotalObj z1Star z2Star z3Star (robustCostObj P lam1 omega u)
    (robustEmissionObj P lam2 omega u) (qualitativeGreenObj P u)

/-- Definitional equality for `evalLiteralTotalObj`. -/
lemma evalLiteralTotalObj_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega z1Star z2Star z3Star : ℝ) (u : DecisionState I J T K S) :
    evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star u =
      literalTotalObj z1Star z2Star z3Star (robustCostObj P lam1 omega u)
        (robustEmissionObj P lam2 omega u) (qualitativeGreenObj P u) := by rfl

/-- Evaluation of `absNormTotalObj` on a supply chain decision state `u`. -/
noncomputable def evalAbsNormTotalObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega z1Star z2Star z3Star : ℝ) (u : DecisionState I J T K S) : ℝ :=
  absNormTotalObj z1Star z2Star z3Star (robustCostObj P lam1 omega u)
    (robustEmissionObj P lam2 omega u) (qualitativeGreenObj P u)

/-- Definitional equality for `evalAbsNormTotalObj`. -/
lemma evalAbsNormTotalObj_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega z1Star z2Star z3Star : ℝ) (u : DecisionState I J T K S) :
    evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star u =
      absNormTotalObj z1Star z2Star z3Star (robustCostObj P lam1 omega u)
        (robustEmissionObj P lam2 omega u) (qualitativeGreenObj P u) := by rfl

/-- For strictly positive ideal values, `literalTotalObj` equals `absNormTotalObj`. -/
theorem literalTotalObj_eq_absNormTotalObj_of_pos {z1Star z2Star z3Star : ℝ}
    (hz1 : 0 < z1Star) (hz2 : 0 < z2Star) (hz3 : 0 < z3Star) (z1 z2 z3 : ℝ) :
    literalTotalObj z1Star z2Star z3Star z1 z2 z3 =
      absNormTotalObj z1Star z2Star z3Star z1 z2 z3 := by
  rw [literalTotalObj_def, absNormTotalObj_def, abs_of_pos hz1, abs_of_pos hz2, abs_of_pos hz3]

/-- Coincidence of `evalLiteralTotalObj` and `evalAbsNormTotalObj` for positive ideals. -/
theorem evalLiteralTotalObj_eq_evalAbsNormTotalObj_of_pos {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ) {z1Star z2Star z3Star : ℝ}
    (hz1 : 0 < z1Star) (hz2 : 0 < z2Star) (hz3 : 0 < z3Star) (u : DecisionState I J T K S) :
    evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star u =
      evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star u :=
  literalTotalObj_eq_absNormTotalObj_of_pos hz1 hz2 hz3 _ _ _

/-- Under `z1Star ≤ z1`, `z2Star ≤ z2`, `z3 ≤ z3Star`, `absNormTotalObj` is nonnegative. -/
theorem absNormTotalObj_nonneg {z1Star z2Star z3Star z1 z2 z3 : ℝ}
    (h1 : z1Star ≤ z1) (h2 : z2Star ≤ z2) (h3 : z3 ≤ z3Star) :
    0 ≤ absNormTotalObj z1Star z2Star z3Star z1 z2 z3 := by
  rw [absNormTotalObj_def]
  have ha : 0 ≤ (z1 - z1Star) / |z1Star| := div_nonneg (sub_nonneg.mpr h1) (abs_nonneg _)
  have hb : 0 ≤ (z2 - z2Star) / |z2Star| := div_nonneg (sub_nonneg.mpr h2) (abs_nonneg _)
  have hc : 0 ≤ (z3Star - z3) / |z3Star| := div_nonneg (sub_nonneg.mpr h3) (abs_nonneg _)
  linarith

/-- Under positive ideal values and Step-1 optimality bounds, `literalTotalObj` is nonnegative. -/
theorem literalTotalObj_nonneg_of_pos {z1Star z2Star z3Star z1 z2 z3 : ℝ}
    (hz1 : 0 < z1Star) (hz2 : 0 < z2Star) (hz3 : 0 < z3Star)
    (h1 : z1Star ≤ z1) (h2 : z2Star ≤ z2) (h3 : z3 ≤ z3Star) :
    0 ≤ literalTotalObj z1Star z2Star z3Star z1 z2 z3 := by
  rw [literalTotalObj_eq_absNormTotalObj_of_pos hz1 hz2 hz3]
  exact absNormTotalObj_nonneg h1 h2 h3

/-- For any nonzero ideals satisfying the Step-1 optimality bounds, `absNormTotalObj` vanishes if
and only if every objective attains its ideal value. -/
theorem absNormTotalObj_eq_zero_iff {z1Star z2Star z3Star z1 z2 z3 : ℝ}
    (hz1 : z1Star ≠ 0) (hz2 : z2Star ≠ 0) (hz3 : z3Star ≠ 0)
    (h1 : z1Star ≤ z1) (h2 : z2Star ≤ z2) (h3 : z3 ≤ z3Star) :
    absNormTotalObj z1Star z2Star z3Star z1 z2 z3 = 0 ↔
      z1 = z1Star ∧ z2 = z2Star ∧ z3 = z3Star := by
  rw [absNormTotalObj_def]
  have ha : 0 ≤ (z1 - z1Star) / |z1Star| := div_nonneg (sub_nonneg.mpr h1) (abs_nonneg _)
  have hb : 0 ≤ (z2 - z2Star) / |z2Star| := div_nonneg (sub_nonneg.mpr h2) (abs_nonneg _)
  have hc : 0 ≤ (z3Star - z3) / |z3Star| := div_nonneg (sub_nonneg.mpr h3) (abs_nonneg _)
  constructor
  · intro hzero
    have ha0 : (z1 - z1Star) / |z1Star| = 0 := by linarith
    have hb0 : (z2 - z2Star) / |z2Star| = 0 := by linarith
    have hc0 : (z3Star - z3) / |z3Star| = 0 := by linarith
    rw [div_eq_zero_iff, sub_eq_zero] at ha0 hb0 hc0
    exact ⟨ha0.resolve_right (abs_ne_zero.mpr hz1), hb0.resolve_right (abs_ne_zero.mpr hz2),
      (hc0.resolve_right (abs_ne_zero.mpr hz3)).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-- For positive ideals satisfying the Step-1 optimality bounds, `literalTotalObj` vanishes if and
only if every objective attains its ideal value. -/
theorem literalTotalObj_eq_zero_iff_of_pos {z1Star z2Star z3Star z1 z2 z3 : ℝ}
    (hz1 : 0 < z1Star) (hz2 : 0 < z2Star) (hz3 : 0 < z3Star)
    (h1 : z1Star ≤ z1) (h2 : z2Star ≤ z2) (h3 : z3 ≤ z3Star) :
    literalTotalObj z1Star z2Star z3Star z1 z2 z3 = 0 ↔
      z1 = z1Star ∧ z2 = z2Star ∧ z3 = z3Star := by
  rw [literalTotalObj_eq_absNormTotalObj_of_pos hz1 hz2 hz3]
  exact absNormTotalObj_eq_zero_iff hz1.ne' hz2.ne' hz3.ne' h1 h2 h3

/-- Weighted-sum scalarization identity for `evalLiteralTotalObj` when ideal values are nonzero.
-/
theorem evalLiteralTotalObj_eq_weightedObj_sub_one {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ) {z1Star z2Star z3Star : ℝ}
    (hz1 : z1Star ≠ 0) (hz2 : z2Star ≠ 0) (hz3 : z3Star ≠ 0) (u : DecisionState I J T K S) :
    evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star u =
      Multiobjective.weightedObj ![1 / z1Star, 1 / z2Star, 1 / z3Star]
        (triObjVec P lam1 lam2 omega) u - 1 := by
  rw [evalLiteralTotalObj_def, literalTotalObj_def, Multiobjective.weightedObj_apply,
    Fin.sum_univ_three]
  simp only [triObjVec_zero, triObjVec_one, triObjVec_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp; ring

/-- Weighted-sum scalarization identity for `evalAbsNormTotalObj`. -/
theorem evalAbsNormTotalObj_eq_weightedObj_add {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 lam2 omega z1Star z2Star z3Star : ℝ)
    (u : DecisionState I J T K S) :
    evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star u =
      Multiobjective.weightedObj ![1 / |z1Star|, 1 / |z2Star|, 1 / |z3Star|]
        (triObjVec P lam1 lam2 omega) u +
        (-z1Star / |z1Star| - z2Star / |z2Star| + z3Star / |z3Star|) := by
  rw [evalAbsNormTotalObj_def, absNormTotalObj_def, Multiobjective.weightedObj_apply,
    Fin.sum_univ_three]
  simp only [triObjVec_zero, triObjVec_one, triObjVec_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Equivalence between minimizing `evalLiteralTotalObj` and minimizing `weightedObj`. -/
theorem isMinOn_evalLiteralTotalObj_iff_isMinOn_weightedObj {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {F : Set α} (proj : α → DecisionState I J T K S) {xStar : α}
    (hz1 : z1Star ≠ 0) (hz2 : z2Star ≠ 0) (hz3 : z3Star ≠ 0) :
    IsMinOn (fun x ↦ evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star (proj x)) F xStar ↔
      IsMinOn (Multiobjective.weightedObj ![1 / z1Star, 1 / z2Star, 1 / z3Star]
        (fun x ↦ triObjVec P lam1 lam2 omega (proj x))) F xStar := by
  refine forall₂_congr fun x _ ↦ ?_
  have hL := evalLiteralTotalObj_eq_weightedObj_sub_one P lam1 lam2 omega hz1 hz2 hz3 (proj xStar)
  have hR := evalLiteralTotalObj_eq_weightedObj_sub_one P lam1 lam2 omega hz1 hz2 hz3 (proj x)
  change evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star (proj xStar) ≤
      evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star (proj x) ↔
    Multiobjective.weightedObj ![1 / z1Star, 1 / z2Star, 1 / z3Star]
        (triObjVec P lam1 lam2 omega) (proj xStar) ≤
      Multiobjective.weightedObj ![1 / z1Star, 1 / z2Star, 1 / z3Star]
        (triObjVec P lam1 lam2 omega) (proj x)
  rw [hL, hR]
  exact sub_le_sub_iff_right 1

/-- Equivalence between minimizing `evalAbsNormTotalObj` and minimizing `weightedObj`. -/
theorem isMinOn_evalAbsNormTotalObj_iff_isMinOn_weightedObj {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {F : Set α} (proj : α → DecisionState I J T K S) {xStar : α} :
    IsMinOn (fun x ↦ evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star (proj x)) F xStar ↔
      IsMinOn (Multiobjective.weightedObj ![1 / |z1Star|, 1 / |z2Star|, 1 / |z3Star|]
        (fun x ↦ triObjVec P lam1 lam2 omega (proj x))) F xStar := by
  refine forall₂_congr fun x _ ↦ ?_
  have hL := evalAbsNormTotalObj_eq_weightedObj_add P lam1 lam2 omega z1Star z2Star z3Star
    (proj xStar)
  have hR := evalAbsNormTotalObj_eq_weightedObj_add P lam1 lam2 omega z1Star z2Star z3Star (proj x)
  change evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star (proj xStar) ≤
      evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star (proj x) ↔
    Multiobjective.weightedObj ![1 / |z1Star|, 1 / |z2Star|, 1 / |z3Star|]
        (triObjVec P lam1 lam2 omega) (proj xStar) ≤
      Multiobjective.weightedObj ![1 / |z1Star|, 1 / |z2Star|, 1 / |z3Star|]
        (triObjVec P lam1 lam2 omega) (proj x)
  rw [hL, hR]
  exact add_le_add_iff_right _

/-- Step-2 Pareto efficiency theorem for `evalLiteralTotalObj` when `z1Star, z2Star, z3Star > 0`.
-/
theorem isEfficient_of_isMinOn_evalLiteralTotalObj {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {F : Set α} (proj : α → DecisionState I J T K S) {xStar : α}
    (hxStar : xStar ∈ F) (hz1 : 0 < z1Star) (hz2 : 0 < z2Star) (hz3 : 0 < z3Star)
    (hmin : IsMinOn (fun x ↦ evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star
      (proj x)) F xStar) :
    Multiobjective.IsEfficient F (fun x ↦ triObjVec P lam1 lam2 omega (proj x)) xStar := by
  have hw : ∀ i : Fin 3, 0 < ![1 / z1Star, 1 / z2Star, 1 / z3Star] i := fun i ↦ by
    fin_cases i <;> exact div_pos one_pos (by assumption)
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar hw
    ((isMinOn_evalLiteralTotalObj_iff_isMinOn_weightedObj proj hz1.ne' hz2.ne' hz3.ne').mp hmin)

/-- Step-2 Pareto efficiency theorem for `evalAbsNormTotalObj` for any nonzero ideal values. -/
theorem isEfficient_of_isMinOn_evalAbsNormTotalObj {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 lam2 omega z1Star z2Star z3Star : ℝ}
    {F : Set α} (proj : α → DecisionState I J T K S) {xStar : α}
    (hxStar : xStar ∈ F) (hz1 : z1Star ≠ 0) (hz2 : z2Star ≠ 0) (hz3 : z3Star ≠ 0)
    (hmin : IsMinOn (fun x ↦ evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star
      (proj x)) F xStar) :
    Multiobjective.IsEfficient F (fun x ↦ triObjVec P lam1 lam2 omega (proj x)) xStar := by
  have hw : ∀ i : Fin 3, 0 < ![1 / |z1Star|, 1 / |z2Star|, 1 / |z3Star|] i := fun i ↦ by
    fin_cases i <;> exact div_pos one_pos (abs_pos.mpr (by assumption))
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar hw
    ((isMinOn_evalAbsNormTotalObj_iff_isMinOn_weightedObj proj).mp hmin)

/-- Negative ideal witness (`z1Star = -10`): `literalTotalObj` prefers the dominated vector
`(-5, 10, 10)` over `(-10, 10, 10)`, whereas `absNormTotalObj` retains the efficient point. -/
theorem exists_literalTotalObj_neg_ideal_sign_reversal :
    literalTotalObj (-10) 10 10 (-5) 10 10 < literalTotalObj (-10) 10 10 (-10) 10 10 ∧
      absNormTotalObj (-10) 10 10 (-10) 10 10 < absNormTotalObj (-10) 10 10 (-5) 10 10 := by
  rw [literalTotalObj_def, literalTotalObj_def, absNormTotalObj_def, absNormTotalObj_def]
  norm_num

end MultiobjectiveProcedure

/-! ### 3. Sensitivity analysis on `ω`, `λ₁`, and `λ₂` -/

section SensitivityAnalysis

private theorem robustCostObj_add_split {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    robustCostObj P lam1 omega u =
      (scenarioMean P.Pr (costScenario P u) + omega * expectedInfeasibility P u) +
        lam1 * linDeviation P.Pr (costScenario P u) u.theta1 := by
  rw [robustCostObj_eq_mean_add]; ring

private theorem robustEmissionObj_add_split {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega u =
      (scenarioMean P.Pr (emissionScenario P u) + omega * expectedInfeasibility P u) +
        lam2 * linDeviation P.Pr (emissionScenario P u) u.theta2 := by
  rw [robustEmissionObj_eq_mean_add]; ring

/-- Pointwise monotonicity of `robustCostObj` in `omega` for nonnegative expected infeasibility.
-/
theorem robustCostObj_mono_omega {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam1 omega₁ omega₂ : ℝ} {u : DecisionState I J T K S}
    (hInf : 0 ≤ expectedInfeasibility P u) (hOmega : omega₁ ≤ omega₂) :
    robustCostObj P lam1 omega₁ u ≤ robustCostObj P lam1 omega₂ u := by
  rw [robustCostObj_eq_linSolRobust, robustCostObj_eq_linSolRobust]
  linarith [mul_le_mul_of_nonneg_right hOmega hInf]

/-- Pointwise monotonicity of `robustEmissionObj` in `omega` for nonnegative expected
infeasibility. -/
theorem robustEmissionObj_mono_omega {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam2 omega₁ omega₂ : ℝ} {u : DecisionState I J T K S}
    (hInf : 0 ≤ expectedInfeasibility P u) (hOmega : omega₁ ≤ omega₂) :
    robustEmissionObj P lam2 omega₁ u ≤ robustEmissionObj P lam2 omega₂ u := by
  rw [robustEmissionObj_eq_linSolRobust, robustEmissionObj_eq_linSolRobust]
  linarith [mul_le_mul_of_nonneg_right hOmega hInf]

/-- Pointwise monotonicity of `evalLiteralTotalObj` in `omega` for positive ideals and
nonnegative expected infeasibility. -/
theorem evalLiteralTotalObj_mono_omega {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam1 lam2 omega₁ omega₂ z1Star z2Star z3Star : ℝ} {u : DecisionState I J T K S}
    (hz1 : 0 < z1Star) (hz2 : 0 < z2Star) (hInf : 0 ≤ expectedInfeasibility P u)
    (hOmega : omega₁ ≤ omega₂) :
    evalLiteralTotalObj P lam1 lam2 omega₁ z1Star z2Star z3Star u ≤
      evalLiteralTotalObj P lam1 lam2 omega₂ z1Star z2Star z3Star u := by
  rw [evalLiteralTotalObj_def, evalLiteralTotalObj_def, literalTotalObj_def, literalTotalObj_def]
  have hC := div_le_div_of_nonneg_right
    (sub_le_sub_right (robustCostObj_mono_omega (lam1 := lam1) hInf hOmega) z1Star) hz1.le
  have hE := div_le_div_of_nonneg_right
    (sub_le_sub_right (robustEmissionObj_mono_omega (lam2 := lam2) hInf hOmega) z2Star) hz2.le
  linarith

/-- Pointwise monotonicity of `evalAbsNormTotalObj` in `omega` for nonnegative expected
infeasibility. -/
theorem evalAbsNormTotalObj_mono_omega {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam1 lam2 omega₁ omega₂ z1Star z2Star z3Star : ℝ} {u : DecisionState I J T K S}
    (hInf : 0 ≤ expectedInfeasibility P u) (hOmega : omega₁ ≤ omega₂) :
    evalAbsNormTotalObj P lam1 lam2 omega₁ z1Star z2Star z3Star u ≤
      evalAbsNormTotalObj P lam1 lam2 omega₂ z1Star z2Star z3Star u := by
  rw [evalAbsNormTotalObj_def, evalAbsNormTotalObj_def, absNormTotalObj_def, absNormTotalObj_def]
  have hC := div_le_div_of_nonneg_right
    (sub_le_sub_right (robustCostObj_mono_omega (lam1 := lam1) hInf hOmega) z1Star)
    (abs_nonneg z1Star)
  have hE := div_le_div_of_nonneg_right
    (sub_le_sub_right (robustEmissionObj_mono_omega (lam2 := lam2) hInf hOmega) z2Star)
    (abs_nonneg z2Star)
  linarith

/-- Optimal robust cost is nondecreasing in the infeasibility penalty `omega`. -/
theorem robustCostObj_opt_mono_omega {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 omega₁ omega₂ : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustCostObj P lam1 omega₁ (proj x)) F x₁)
    (hx₂ : x₂ ∈ F) (hPr : Optimization.IsProbWeights P.Pr)
    (hNonneg₂ : IsDecisionNonneg (proj x₂)) (hOmega : omega₁ ≤ omega₂) :
    robustCostObj P lam1 omega₁ (proj x₁) ≤ robustCostObj P lam1 omega₂ (proj x₂) := by
  simp only [robustCostObj_eq_linSolRobust] at hMin₁ ⊢
  exact penalized_opt_mono
    (f := fun x ↦ linSolRobust P.Pr lam1 (costScenario P (proj x)) (proj x).theta1)
    (g := fun x ↦ expectedInfeasibility P (proj x)) hMin₁ hx₂
    (expectedInfeasibility_nonneg_of_isDecisionNonneg hPr hNonneg₂) hOmega

/-- Optimal robust emission is nondecreasing in the infeasibility penalty `omega`. -/
theorem robustEmissionObj_opt_mono_omega {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam2 omega₁ omega₂ : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustEmissionObj P lam2 omega₁ (proj x)) F x₁)
    (hx₂ : x₂ ∈ F) (hPr : Optimization.IsProbWeights P.Pr)
    (hNonneg₂ : IsDecisionNonneg (proj x₂)) (hOmega : omega₁ ≤ omega₂) :
    robustEmissionObj P lam2 omega₁ (proj x₁) ≤ robustEmissionObj P lam2 omega₂ (proj x₂) := by
  simp only [robustEmissionObj_eq_linSolRobust] at hMin₁ ⊢
  exact penalized_opt_mono
    (f := fun x ↦ linSolRobust P.Pr lam2 (emissionScenario P (proj x)) (proj x).theta2)
    (g := fun x ↦ expectedInfeasibility P (proj x)) hMin₁ hx₂
    (expectedInfeasibility_nonneg_of_isDecisionNonneg hPr hNonneg₂) hOmega

/-- Strictly increasing `omega₁ < omega₂` makes expected infeasibility antitone across
`robustCostObj` minimizers. -/
theorem expectedInfeasibility_antitone_omega_cost {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 omega₁ omega₂ : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustCostObj P lam1 omega₁ (proj x)) F x₁) (hx₁ : x₁ ∈ F)
    (hMin₂ : IsMinOn (fun x ↦ robustCostObj P lam1 omega₂ (proj x)) F x₂) (hx₂ : x₂ ∈ F)
    (hOmega : omega₁ < omega₂) :
    expectedInfeasibility P (proj x₂) ≤ expectedInfeasibility P (proj x₁) := by
  simp only [robustCostObj_eq_linSolRobust] at hMin₁ hMin₂
  exact penalized_penalty_antitone
    (f := fun x ↦ linSolRobust P.Pr lam1 (costScenario P (proj x)) (proj x).theta1)
    (g := fun x ↦ expectedInfeasibility P (proj x)) hMin₁ hx₁ hMin₂ hx₂ hOmega

/-- Strictly increasing `omega₁ < omega₂` makes expected infeasibility antitone across
`robustEmissionObj` minimizers. -/
theorem expectedInfeasibility_antitone_omega_emission {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam2 omega₁ omega₂ : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustEmissionObj P lam2 omega₁ (proj x)) F x₁) (hx₁ : x₁ ∈ F)
    (hMin₂ : IsMinOn (fun x ↦ robustEmissionObj P lam2 omega₂ (proj x)) F x₂) (hx₂ : x₂ ∈ F)
    (hOmega : omega₁ < omega₂) :
    expectedInfeasibility P (proj x₂) ≤ expectedInfeasibility P (proj x₁) := by
  simp only [robustEmissionObj_eq_linSolRobust] at hMin₁ hMin₂
  exact penalized_penalty_antitone
    (f := fun x ↦ linSolRobust P.Pr lam2 (emissionScenario P (proj x)) (proj x).theta2)
    (g := fun x ↦ expectedInfeasibility P (proj x)) hMin₁ hx₁ hMin₂ hx₂ hOmega

/-- Under `0 ≤ omega₁ < omega₂`, `linSolRobust` for cost is nondecreasing across minimizers. -/
theorem linSolRobust_cost_mono_omega {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 omega₁ omega₂ : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustCostObj P lam1 omega₁ (proj x)) F x₁) (hx₁ : x₁ ∈ F)
    (hMin₂ : IsMinOn (fun x ↦ robustCostObj P lam1 omega₂ (proj x)) F x₂) (hx₂ : x₂ ∈ F)
    (hOmega : omega₁ < omega₂) (hOmega₁ : 0 ≤ omega₁) :
    linSolRobust P.Pr lam1 (costScenario P (proj x₁)) (proj x₁).theta1 ≤
      linSolRobust P.Pr lam1 (costScenario P (proj x₂)) (proj x₂).theta1 := by
  simp only [robustCostObj_eq_linSolRobust] at hMin₁ hMin₂
  exact penalized_base_mono
    (f := fun x ↦ linSolRobust P.Pr lam1 (costScenario P (proj x)) (proj x).theta1)
    (g := fun x ↦ expectedInfeasibility P (proj x)) hMin₁ hx₁ hMin₂ hx₂ hOmega hOmega₁

/-- Under `0 ≤ omega₁ < omega₂`, `linSolRobust` for emission is nondecreasing across minimizers.
-/
theorem linSolRobust_emission_mono_omega {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam2 omega₁ omega₂ : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustEmissionObj P lam2 omega₁ (proj x)) F x₁) (hx₁ : x₁ ∈ F)
    (hMin₂ : IsMinOn (fun x ↦ robustEmissionObj P lam2 omega₂ (proj x)) F x₂) (hx₂ : x₂ ∈ F)
    (hOmega : omega₁ < omega₂) (hOmega₁ : 0 ≤ omega₁) :
    linSolRobust P.Pr lam2 (emissionScenario P (proj x₁)) (proj x₁).theta2 ≤
      linSolRobust P.Pr lam2 (emissionScenario P (proj x₂)) (proj x₂).theta2 := by
  simp only [robustEmissionObj_eq_linSolRobust] at hMin₁ hMin₂
  exact penalized_base_mono
    (f := fun x ↦ linSolRobust P.Pr lam2 (emissionScenario P (proj x)) (proj x).theta2)
    (g := fun x ↦ expectedInfeasibility P (proj x)) hMin₁ hx₁ hMin₂ hx₂ hOmega hOmega₁

/-- For core-feasible states and nonnegative `P.Pr`, `lam1`, `omega`, expected scenario cost is at
most `robustCostObj`. -/
theorem scenarioMean_cost_le_robustCostObj {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {lam1 omega : ℝ} {u : DecisionState I J T K S}
    (hPr : ∀ s, 0 ≤ P.Pr s) (hLam1 : 0 ≤ lam1) (hOmega : 0 ≤ omega)
    (hCore : IsCoreConstraintFeasible P u) :
    scenarioMean P.Pr (costScenario P u) ≤ robustCostObj P lam1 omega u := by
  rw [robustCostObj_eq_mean_add]
  have hDev := linDeviation_nonneg hPr hCore.yuLiAux_cost
  have hInf := expectedInfeasibility_nonneg hPr hCore.isDecisionNonneg.deltaPos_nonneg
    hCore.isDecisionNonneg.deltaNeg_nonneg
  linarith [mul_nonneg hLam1 hDev, mul_nonneg hOmega hInf]

/-- For core-feasible states and nonnegative `P.Pr`, `lam2`, `omega`, expected scenario emission
is at most `robustEmissionObj`. -/
theorem scenarioMean_emission_le_robustEmissionObj {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {lam2 omega : ℝ} {u : DecisionState I J T K S}
    (hPr : ∀ s, 0 ≤ P.Pr s) (hLam2 : 0 ≤ lam2) (hOmega : 0 ≤ omega)
    (hCore : IsCoreConstraintFeasible P u) :
    scenarioMean P.Pr (emissionScenario P u) ≤ robustEmissionObj P lam2 omega u := by
  rw [robustEmissionObj_eq_mean_add]
  have hDev := linDeviation_nonneg hPr hCore.yuLiAux_emission
  have hInf := expectedInfeasibility_nonneg hPr hCore.isDecisionNonneg.deltaPos_nonneg
    hCore.isDecisionNonneg.deltaNeg_nonneg
  linarith [mul_nonneg hLam2 hDev, mul_nonneg hOmega hInf]

/-- Pointwise monotonicity of `robustCostObj` in `lam1`. -/
theorem robustCostObj_mono_lam1 {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam1 lam1' omega : ℝ} {u : DecisionState I J T K S} (hPr : ∀ s, 0 ≤ P.Pr s)
    (hAux : IsYuLiAux P.Pr (costScenario P u) u.theta1) (hLam : lam1 ≤ lam1') :
    robustCostObj P lam1 omega u ≤ robustCostObj P lam1' omega u := by
  rw [robustCostObj_add_split, robustCostObj_add_split]
  linarith [mul_le_mul_of_nonneg_right hLam (linDeviation_nonneg hPr hAux)]

/-- Pointwise monotonicity of `robustEmissionObj` in `lam2`. -/
theorem robustEmissionObj_mono_lam2 {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {lam2 lam2' omega : ℝ} {u : DecisionState I J T K S} (hPr : ∀ s, 0 ≤ P.Pr s)
    (hAux : IsYuLiAux P.Pr (emissionScenario P u) u.theta2) (hLam : lam2 ≤ lam2') :
    robustEmissionObj P lam2 omega u ≤ robustEmissionObj P lam2' omega u := by
  rw [robustEmissionObj_add_split, robustEmissionObj_add_split]
  linarith [mul_le_mul_of_nonneg_right hLam (linDeviation_nonneg hPr hAux)]

/-- Optimal robust cost is nondecreasing in `lam1`. -/
theorem robustCostObj_opt_mono_lam1 {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 lam1' omega : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustCostObj P lam1 omega (proj x)) F x₁)
    (hx₂ : x₂ ∈ F) (hPr : ∀ s, 0 ≤ P.Pr s)
    (hAux₂ : IsYuLiAux P.Pr (costScenario P (proj x₂)) (proj x₂).theta1)
    (hLam : lam1 ≤ lam1') :
    robustCostObj P lam1 omega (proj x₁) ≤ robustCostObj P lam1' omega (proj x₂) := by
  simp only [robustCostObj_add_split] at hMin₁ ⊢
  exact penalized_opt_mono
    (f := fun x ↦ scenarioMean P.Pr (costScenario P (proj x)) +
      omega * expectedInfeasibility P (proj x))
    (g := fun x ↦ linDeviation P.Pr (costScenario P (proj x)) (proj x).theta1)
    hMin₁ hx₂ (linDeviation_nonneg hPr hAux₂) hLam

/-- Optimal robust emission is nondecreasing in `lam2`. -/
theorem robustEmissionObj_opt_mono_lam2 {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam2 lam2' omega : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustEmissionObj P lam2 omega (proj x)) F x₁)
    (hx₂ : x₂ ∈ F) (hPr : ∀ s, 0 ≤ P.Pr s)
    (hAux₂ : IsYuLiAux P.Pr (emissionScenario P (proj x₂)) (proj x₂).theta2)
    (hLam : lam2 ≤ lam2') :
    robustEmissionObj P lam2 omega (proj x₁) ≤ robustEmissionObj P lam2' omega (proj x₂) := by
  simp only [robustEmissionObj_add_split] at hMin₁ ⊢
  exact penalized_opt_mono
    (f := fun x ↦ scenarioMean P.Pr (emissionScenario P (proj x)) +
      omega * expectedInfeasibility P (proj x))
    (g := fun x ↦ linDeviation P.Pr (emissionScenario P (proj x)) (proj x).theta2)
    hMin₁ hx₂ (linDeviation_nonneg hPr hAux₂) hLam

/-- Strictly increasing `lam1 < lam1'` makes linearized cost deviation antitone across minimizers.
-/
theorem linDeviation_cost_antitone_lam1 {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam1 lam1' omega : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustCostObj P lam1 omega (proj x)) F x₁) (hx₁ : x₁ ∈ F)
    (hMin₂ : IsMinOn (fun x ↦ robustCostObj P lam1' omega (proj x)) F x₂) (hx₂ : x₂ ∈ F)
    (hLam : lam1 < lam1') :
    linDeviation P.Pr (costScenario P (proj x₂)) (proj x₂).theta1 ≤
      linDeviation P.Pr (costScenario P (proj x₁)) (proj x₁).theta1 := by
  simp only [robustCostObj_add_split] at hMin₁ hMin₂
  exact penalized_penalty_antitone
    (f := fun x ↦ scenarioMean P.Pr (costScenario P (proj x)) +
      omega * expectedInfeasibility P (proj x))
    (g := fun x ↦ linDeviation P.Pr (costScenario P (proj x)) (proj x).theta1)
    hMin₁ hx₁ hMin₂ hx₂ hLam

/-- Strictly increasing `lam2 < lam2'` makes linearized emission deviation antitone across
minimizers. -/
theorem linDeviation_emission_antitone_lam2 {α : Type*} {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {lam2 lam2' omega : ℝ} {F : Set α}
    (proj : α → DecisionState I J T K S) {x₁ x₂ : α}
    (hMin₁ : IsMinOn (fun x ↦ robustEmissionObj P lam2 omega (proj x)) F x₁) (hx₁ : x₁ ∈ F)
    (hMin₂ : IsMinOn (fun x ↦ robustEmissionObj P lam2' omega (proj x)) F x₂) (hx₂ : x₂ ∈ F)
    (hLam : lam2 < lam2') :
    linDeviation P.Pr (emissionScenario P (proj x₂)) (proj x₂).theta2 ≤
      linDeviation P.Pr (emissionScenario P (proj x₁)) (proj x₁).theta2 := by
  simp only [robustEmissionObj_add_split] at hMin₁ hMin₂
  exact penalized_penalty_antitone
    (f := fun x ↦ scenarioMean P.Pr (emissionScenario P (proj x)) +
      omega * expectedInfeasibility P (proj x))
    (g := fun x ↦ linDeviation P.Pr (emissionScenario P (proj x)) (proj x).theta2)
    hMin₁ hx₁ hMin₂ hx₂ hLam

/-- Exact affine difference law for `robustCostObj` under changes in `lam1`. -/
theorem robustCostObj_sub_lam1 {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam1' omega : ℝ) (u : DecisionState I J T K S) :
    robustCostObj P lam1' omega u - robustCostObj P lam1 omega u =
      (lam1' - lam1) * linDeviation P.Pr (costScenario P u) u.theta1 := by
  rw [robustCostObj_add_split, robustCostObj_add_split]; ring

/-- Exact affine difference law for `robustEmissionObj` under changes in `lam2`. -/
theorem robustEmissionObj_sub_lam2 {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam2 lam2' omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2' omega u - robustEmissionObj P lam2 omega u =
      (lam2' - lam2) * linDeviation P.Pr (emissionScenario P u) u.theta2 := by
  rw [robustEmissionObj_add_split, robustEmissionObj_add_split]; ring

/-- Exact affine scaling law for `evalLiteralTotalObj` under changes in `lam2`. -/
theorem evalLiteralTotalObj_sub_lam2 {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 lam2' omega z1Star z2Star z3Star : ℝ) (u : DecisionState I J T K S) :
    evalLiteralTotalObj P lam1 lam2' omega z1Star z2Star z3Star u -
        evalLiteralTotalObj P lam1 lam2 omega z1Star z2Star z3Star u =
      (lam2' - lam2) * linDeviation P.Pr (emissionScenario P u) u.theta2 / z2Star := by
  rw [evalLiteralTotalObj_def, evalLiteralTotalObj_def, literalTotalObj_def, literalTotalObj_def]
  have hClean :
      ((robustCostObj P lam1 omega u - z1Star) / z1Star +
          (robustEmissionObj P lam2' omega u - z2Star) / z2Star +
          (z3Star - qualitativeGreenObj P u) / z3Star) -
        ((robustCostObj P lam1 omega u - z1Star) / z1Star +
          (robustEmissionObj P lam2 omega u - z2Star) / z2Star +
          (z3Star - qualitativeGreenObj P u) / z3Star) =
        (robustEmissionObj P lam2' omega u - robustEmissionObj P lam2 omega u) / z2Star := by ring
  rw [hClean, robustEmissionObj_sub_lam2]

/-- Exact affine scaling law for `evalAbsNormTotalObj` under changes in `lam2`. -/
theorem evalAbsNormTotalObj_sub_lam2 {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 lam2' omega z1Star z2Star z3Star : ℝ) (u : DecisionState I J T K S) :
    evalAbsNormTotalObj P lam1 lam2' omega z1Star z2Star z3Star u -
        evalAbsNormTotalObj P lam1 lam2 omega z1Star z2Star z3Star u =
      (lam2' - lam2) * linDeviation P.Pr (emissionScenario P u) u.theta2 / |z2Star| := by
  rw [evalAbsNormTotalObj_def, evalAbsNormTotalObj_def, absNormTotalObj_def, absNormTotalObj_def]
  have hClean :
      ((robustCostObj P lam1 omega u - z1Star) / |z1Star| +
          (robustEmissionObj P lam2' omega u - z2Star) / |z2Star| +
          (z3Star - qualitativeGreenObj P u) / |z3Star|) -
        ((robustCostObj P lam1 omega u - z1Star) / |z1Star| +
          (robustEmissionObj P lam2 omega u - z2Star) / |z2Star| +
          (z3Star - qualitativeGreenObj P u) / |z3Star|) =
        (robustEmissionObj P lam2' omega u - robustEmissionObj P lam2 omega u) / |z2Star| := by
    ring
  rw [hClean, robustEmissionObj_sub_lam2]

end SensitivityAnalysis

/-! ### 4. Joint intended-domain non-vacuity on `4 × 5 × 4 × 3 × 3 × 3` -/

section JointNonVacuity

/-- Strict buyer–seller carbon-price separation `maxBuyerPrice < minSellerPrice` in every period
for `table2Params`. -/
theorem table2Params_maxBuyerPrice_lt_minSellerPrice (t : Fin 4) :
    maxBuyerPrice table2Params t < minSellerPrice table2Params t := by
  refine maxBuyerPrice_lt_minSellerPrice_of_forall_lt fun m₁ m₂ ↦ ?_
  rw [table2Params_BP, table2Params_SP]
  fin_cases m₁ <;> fin_cases m₂ <;> norm_num

/-- Explicit `4 × 5 × 4 × 3 × 3` anchored decision state extending `table3AnchoredState` with
tight directional inventory slacks, excess-emission coverage `beta`, detected market prices, and
optimal Yu–Li auxiliary variables. -/
noncomputable def table23FullAnchoredState : AnchoredDecisionState 4 5 4 3 3 :=
  let b0 := table3AnchoredState.base
  let d := fun s i t ↦ inventoryDiscrepancy table2Params b0 s i t
  let bPrimal : DecisionState 4 5 4 3 3 :=
    { b0 with
      alpha := 0
      beta := fun t ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ max 0 (periodEmission table2Params b0 t s - table2Params.CAP t))
      tau := maxBuyerPrice table2Params
      phi := minSellerPrice table2Params
      deltaPos := fun s i j t ↦ if j = 0 then max (d s i t) 0 else 0
      deltaNeg := fun s i j t ↦ if j = 0 then max (-d s i t) 0 else 0 }
  { base := withYuLiTheta table2Params bPrimal
    Wanchor := table3AnchoredState.Wanchor }

@[simp, grind =] lemma table23FullAnchoredState_base_x :
    table23FullAnchoredState.base.x = table3Orders := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_r :
    table23FullAnchoredState.base.r = 0 := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_b :
    table23FullAnchoredState.base.b = 0 := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_alpha :
    table23FullAnchoredState.base.alpha = 0 := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_beta (t : Fin 4) :
    table23FullAnchoredState.base.beta t = Finset.univ.sup' Finset.univ_nonempty
      (fun s ↦ max 0 (periodEmission table2Params table3AnchoredState.base t s -
        table2Params.CAP t)) := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_tau :
    table23FullAnchoredState.base.tau = maxBuyerPrice table2Params := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_phi :
    table23FullAnchoredState.base.phi = minSellerPrice table2Params := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_q (j : Fin 5) (t : Fin 4) :
    table23FullAnchoredState.base.q j t = (table3Slot (∑ i, table3Orders i j t)).2 := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_W :
    table23FullAnchoredState.base.W = 0 := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_deltaPos
    (s : Fin 3) (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table23FullAnchoredState.base.deltaPos s i j t =
      if j = 0 then max (inventoryDiscrepancy table2Params table3AnchoredState.base s i t) 0
      else 0 := by
  unfold table23FullAnchoredState; simp
@[simp, grind =] lemma table23FullAnchoredState_base_deltaNeg
    (s : Fin 3) (i : Fin 4) (j : Fin 5) (t : Fin 4) :
    table23FullAnchoredState.base.deltaNeg s i j t =
      if j = 0 then max (-inventoryDiscrepancy table2Params table3AnchoredState.base s i t) 0
      else 0 := by
  unfold table23FullAnchoredState; simp
lemma table23FullAnchoredState_base_theta1 :
    table23FullAnchoredState.base.theta1 =
      yuLiOptTheta table2Params.Pr (costScenario table2Params table23FullAnchoredState.base) := by
  unfold table23FullAnchoredState; dsimp only
  rw [withYuLiTheta_theta1, funext (costScenario_withYuLiTheta table2Params _)]
lemma table23FullAnchoredState_base_theta2 :
    table23FullAnchoredState.base.theta2 =
      yuLiOptTheta table2Params.Pr
        (emissionScenario table2Params table23FullAnchoredState.base) := by
  unfold table23FullAnchoredState; dsimp only
  rw [withYuLiTheta_theta2, funext (emissionScenario_withYuLiTheta table2Params _)]
@[simp, grind =] lemma table23FullAnchoredState_Wanchor (j : Fin 5) (t : Fin 4) :
    table23FullAnchoredState.Wanchor j t = (table3Slot (∑ i, table3Orders i j t)).1 := by
  unfold table23FullAnchoredState; simp

/-- Joint non-vacuity of the full anchored robust closed-loop supply chain model on the
`4 × 5 × 4 × 3 × 3 × 3` numerical benchmark (`table2Params` and `table3Orders`). -/
theorem table23_full_model_nonvacuous :
    table23FullAnchoredState.base.x = table3Orders ∧
      Optimization.IsProbWeights table2Params.Pr ∧
      IsCostInflated table2Params ∧
      (∀ t, maxBuyerPrice table2Params t < minSellerPrice table2Params t) ∧
      IsAnchoredSupplyChainFeasible table2Params table23FullAnchoredState := by
  have hx : table23FullAnchoredState.base.x = table3Orders := table23FullAnchoredState_base_x
  have htruck : IsAnchoredTruckFeasible table2Params table23FullAnchoredState := by
    rw [isAnchoredTruckFeasible_iff]
    refine ⟨fun j t ↦ ?_, fun j t ↦ ?_⟩
    · rw [table23FullAnchoredState_base_x, table23FullAnchoredState_Wanchor]
      exact (table3Slot_spec (table3Orders_load_mem_Icc j t).1
        (table3Orders_load_mem_Icc j t).2).2
    · rw [table23FullAnchoredState_Wanchor, table23FullAnchoredState_base_q]
      exact (table3Slot_spec (table3Orders_load_mem_Icc j t).1
        (table3Orders_load_mem_Icc j t).2).1
  have htruckUnfold := (isAnchoredTruckFeasible_iff table2Params table23FullAnchoredState).mp htruck
  have hnonneg : IsDecisionNonneg table23FullAnchoredState.base := by
    rw [isDecisionNonneg_iff]
    refine ⟨fun i j t ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun t ↦ ?_,
      fun s i j t ↦ ?_, fun s i j t ↦ ?_,
      fun j t k n ↦ ((isAnchoredTruckSlot_iff _ _).mp (htruckUnfold.2 j t)).2.1 k n⟩
    · rw [table23FullAnchoredState_base_x]; exact table3Orders_nonneg i j t
    · rw [table23FullAnchoredState_base_r]; exact le_rfl
    · rw [table23FullAnchoredState_base_b]; exact le_rfl
    · rw [table23FullAnchoredState_base_alpha]; exact le_rfl
    · rw [table23FullAnchoredState_base_beta]
      exact le_trans (le_max_left 0 _) (Finset.le_sup' (fun s ↦ max 0
        (periodEmission table2Params table3AnchoredState.base t s - table2Params.CAP t))
        (Finset.mem_univ (0 : Fin 3)))
    · rw [table23FullAnchoredState_base_deltaPos]
      split_ifs <;> [exact le_max_right _ _; exact le_rfl]
    · rw [table23FullAnchoredState_base_deltaNeg]
      split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have hyu1 : IsYuLiAux table2Params.Pr
      (costScenario table2Params table23FullAnchoredState.base)
      table23FullAnchoredState.base.theta1 := by
    rw [table23FullAnchoredState_base_theta1]
    exact isYuLiAux_yuLiOptTheta _ _
  have hyu2 : IsYuLiAux table2Params.Pr
      (emissionScenario table2Params table23FullAnchoredState.base)
      table23FullAnchoredState.base.theta2 := by
    rw [table23FullAnchoredState_base_theta2]
    exact isYuLiAux_yuLiOptTheta _ _
  have hcap : IsCapFeasible table2Params table23FullAnchoredState.base := by
    rw [isCapFeasible_iff]; intro t s
    have hpe : periodEmission table2Params table23FullAnchoredState.base t s =
        periodEmission table2Params table3AnchoredState.base t s := by
      simp [periodEmission_def]
    have ha : table23FullAnchoredState.base.alpha t = 0 := by simp
    have hle : periodEmission table2Params table3AnchoredState.base t s - table2Params.CAP t ≤
        table23FullAnchoredState.base.beta t := by
      rw [table23FullAnchoredState_base_beta]
      exact le_trans (le_max_right 0 _) (Finset.le_sup' (fun s' ↦ max 0
        (periodEmission table2Params table3AnchoredState.base t s' - table2Params.CAP t))
        (Finset.mem_univ s))
    rw [hpe, ha]; linarith
  have hprice : IsPriceDetected table2Params table23FullAnchoredState.base := by
    simp [isPriceDetected_iff]
  have hbal : IsInventoryBalanced table2Params table23FullAnchoredState.base := by
    rw [isInventoryBalanced_iff_discrepancy]; intro i t s
    have hdisc : inventoryDiscrepancy table2Params table23FullAnchoredState.base s i t =
        inventoryDiscrepancy table2Params table3AnchoredState.base s i t := by
      simp [inventoryDiscrepancy_def]
    have hsumPos : ∑ j : Fin 5, table23FullAnchoredState.base.deltaPos s i j t =
        max (inventoryDiscrepancy table2Params table3AnchoredState.base s i t) 0 := by
      simp [Finset.sum_ite_eq']
    have hsumNeg : ∑ j : Fin 5, table23FullAnchoredState.base.deltaNeg s i j t =
        max (-inventoryDiscrepancy table2Params table3AnchoredState.base s i t) 0 := by
      simp [Finset.sum_ite_eq']
    rw [hdisc, hsumPos, hsumNeg]
    rcases le_total 0 (inventoryDiscrepancy table2Params table3AnchoredState.base s i t) with
      hge | hle
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), sub_zero]
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
  exact ⟨hx, isProbWeights_table2Params_Pr, isCostInflated_table2Params,
    table2Params_maxBuyerPrice_lt_minSellerPrice,
    ⟨⟨hnonneg, hyu1, hyu2, hcap, hprice, hbal⟩, htruck⟩⟩

/-- Concrete nontriviality and Yu–Li optimality on `table23FullAnchoredState`. -/
theorem table23FullAnchoredState_activity_and_yuLi_exact :
    table23FullAnchoredState.base.x 0 0 1 = 2617 ∧
      0 < qualitativeGreenObj table2Params table23FullAnchoredState.base ∧
      robustCostObj table2Params 15 50 table23FullAnchoredState.base =
        absSolRobust table2Params.Pr 15
          (costScenario table2Params table23FullAnchoredState.base) +
        50 * expectedInfeasibility table2Params table23FullAnchoredState.base := by
  have hx001 : table23FullAnchoredState.base.x 0 0 1 = 2617 := by
    simp [table23FullAnchoredState_base_x, table3Orders_def]
  have hgreen : 0 < qualitativeGreenObj table2Params table23FullAnchoredState.base := by
    rw [qualitativeGreenObj_eq_sum_add]
    have hterm_nonneg : ∀ (i : Fin 4) (j : Fin 5) (t : Fin 4),
        0 ≤ (table2Params.EM i j t + table2Params.GP i j t +
          table2Params.RE i j t + table2Params.PT i j t) *
          table23FullAnchoredState.base.x i j t := by
      intro i j t
      rw [table2Params_EM, table2Params_GP, table2Params_RE, table2Params_PT]
      have hxnn : 0 ≤ table23FullAnchoredState.base.x i j t := by
        rw [table23FullAnchoredState_base_x]; exact table3Orders_nonneg i j t
      have hcoef : (3 + (j : ℝ)) + (4 + (j : ℝ)) + (8 - (j : ℝ)) + (9 - (j : ℝ)) = 24 := by ring
      rw [hcoef]; positivity
    have h001_pos : 0 < (table2Params.EM 0 0 1 + table2Params.GP 0 0 1 +
        table2Params.RE 0 0 1 + table2Params.PT 0 0 1) *
        table23FullAnchoredState.base.x 0 0 1 := by
      rw [table2Params_EM, table2Params_GP, table2Params_RE, table2Params_PT, hx001]
      norm_num
    refine lt_of_lt_of_le h001_pos ?_
    refine le_trans (Finset.single_le_sum (fun t _ ↦ hterm_nonneg 0 0 t) (Finset.mem_univ 1)) ?_
    refine le_trans (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun t _ ↦
      hterm_nonneg 0 j t) (Finset.mem_univ 0)) ?_
    exact Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun t _ ↦ hterm_nonneg i j t) (Finset.mem_univ 0)
  have hyu : robustCostObj table2Params 15 50 table23FullAnchoredState.base =
      absSolRobust table2Params.Pr 15
        (costScenario table2Params table23FullAnchoredState.base) +
      50 * expectedInfeasibility table2Params table23FullAnchoredState.base := by
    rw [robustCostObj_eq_linSolRobust, table23FullAnchoredState_base_theta1,
      linSolRobust_yuLiOptTheta]
  exact ⟨hx001, hgreen, hyu⟩

end JointNonVacuity

end Papers.arxiv_2208_02926
