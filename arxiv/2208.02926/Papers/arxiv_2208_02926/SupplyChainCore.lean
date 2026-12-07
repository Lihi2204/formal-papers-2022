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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.PiecewiseLinear.SymmetricEpigraph
public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Closed-Loop Green Supply Chain Model, Objectives, and Balance Constraints

Formalization under standard Lean axioms of the multi-product, multi-supplier, multi-period,
multi-vehicle, multi-echelon closed-loop green supply chain model under cap-and-trade regulation,
carbon-market price detection, and inventory balance from Mirzaee, Samarghandi, and Willoughby
(`arXiv:2208.02926`). Truck-category breakpoint dispatch, compound cost inflation, and benchmark
tables appear in `Papers/arxiv_2208_02926/TruckInflation.lean`.

## Main declarations

- **Parameter and decision structures**: `SupplyChainParams`, `DecisionState`,
  `AnchoredDecisionState`, `IsDecisionNonneg`.
- **Scenario objectives and infeasibility**: `operationalPeriodCost`, `operationalCost`,
  `costScenario`, `costScenario_eq_operationalCost_add_trading`, `swappedCostScenario`,
  `periodEmission`, `emissionScenario`, `sum_periodEmission_eq_emissionScenario`,
  `qualitativeGreenObj`, `totalInfeasibility`, `expectedInfeasibility`,
  `expectedInfeasibility_nonneg`, `expectedInfeasibility_nonneg_of_isDecisionNonneg`.
- **Cap-and-trade and carbon market prices**: `IsCapFeasible`, `IsSwappedCapFeasible`,
  `swapCarbonRoles`, `isSwappedCapFeasible_swapCarbonRoles_iff`,
  `isCapFeasible_swapCarbonRoles_iff`, `costScenario_swapCarbonRoles`,
  `swappedCostScenario_swapCarbonRoles`, `maxBuyerPrice`, `minSellerPrice`, `IsPriceDetected`,
  `le_maxBuyerPrice`, `maxBuyerPrice_le_iff`, `minSellerPrice_le`, `le_minSellerPrice_iff`,
  `exists_eq_maxBuyerPrice`, `exists_eq_minSellerPrice`,
  `maxBuyerPrice_lt_minSellerPrice_of_forall_lt`, `maxBuyerPrice_le_minSellerPrice_of_forall_le`.
- **Closed-loop inventory balance and directional slack**: `prevPeriodVal`,
  `prevPeriodValInit`, `IsInventoryBalanced`, `IsInventoryBalancedWithInit`,
  `inventoryDiscrepancy`, `abs_inventoryDiscrepancy_le_sum_delta`,
  `sum_abs_inventoryDiscrepancy_le_totalInfeasibility`, `tight_slack_of_isDirectionalSplit`,
  `exists_tight_inventorySlack_of_directionalSplit`.

## Source correspondence

Corresponds to `main.tex` Section 3.2:
- Parameter and decision indexing (`Fin 2` echelons `0` = supplier, `1` = buyer): Section 3.2.
- Scenario objectives: Eq. (15) (`costScenario`), Eq. (16) (`emissionScenario`), Eq. (17)
  (`qualitativeGreenObj`).
- Constraints: Eq. (23) (`IsCapFeasible`), Eqs. (24)–(25) (`IsPriceDetected`), Eq. (26)
  (`IsInventoryBalanced`).
- Notation alignment: Eq. (17) (`main.tex:414-415`) prints `LC_{ijt}`, `ER_{ijt}`, `RE_{ijt}`,
  and `TS_{ijt}` for the qualitative green score parameters declared in Section 3.2 Parameters
  and Table 2 as `EM_{ijt}`, `GP_{ijt}`, `RE_{ijt}`, and `PT_{ijt}`; Table 2 (`main.tex:606`)
  prints `CER_{ijt}` for the supplier-independent remanufacturing emission rate `CER_{it}` used
  in Eq. (16) (`main.tex:404`); and Eq. (26) (`main.tex:443-444`) uses `r_{i,t-1}` and
  `b_{i,t-1}` at `t = 1` with unstated initial conditions `r_{i,0} = b_{i,0} = 0` (`prevPeriodVal`,
  generalized by `prevPeriodValInit` and `IsInventoryBalancedWithInit`).

## Formalization Notes

Recorded separately in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02926

/-! ### 1. Parameter and decision structures -/

section Structures

/-- Closed-loop supply chain model parameters with `I` products, `J` suppliers, `T` periods,
`K` truck categories, `S` scenarios, and `M` carbon-market price offers. Echelon `0 : Fin 2` is
the supplier and `1 : Fin 2` is the manufacturer (buyer). -/
@[ext]
structure SupplyChainParams (I J T K S M : ℕ) where
  /-- Probability of scenario `s`. -/
  Pr : Fin S → ℝ
  /-- Unit purchase cost of product `i` from supplier `j` in period `t` under scenario `s`. -/
  C : Fin S → Fin I → Fin J → Fin T → ℝ
  /-- Per-period interest rate governing compound cost inflation. -/
  ir : ℝ
  /-- Unit holding cost of product `i` in period `t`. -/
  h : Fin I → Fin T → ℝ
  /-- Unit backorder penalty cost of product `i` in period `t`. -/
  f : Fin I → Fin T → ℝ
  /-- Late-delivery days for supplier `j` in period `t` under scenario `s`. -/
  L : Fin S → Fin J → Fin T → ℝ
  /-- Daily late-delivery penalty for product `i` from supplier `j` in period `t`. -/
  G : Fin I → Fin J → Fin T → ℝ
  /-- Rejection fraction of product `i` in period `t` under scenario `s`. -/
  e : Fin S → Fin I → Fin T → ℝ
  /-- Usable-part fraction from disassembled rejected product `i` in period `t`, scenario `s`. -/
  u : Fin S → Fin I → Fin T → ℝ
  /-- Collection fraction of used product `i` in period `t` under scenario `s`. -/
  p : Fin S → Fin I → Fin T → ℝ
  /-- Reusable-part fraction from collected used product `i` in period `t`, scenario `s`. -/
  v : Fin S → Fin I → Fin T → ℝ
  /-- Unit rejection loss for product `i` from supplier `j` in period `t`. -/
  O : Fin I → Fin J → Fin T → ℝ
  /-- Carbon allowance price offered by seller `m` in period `t`. -/
  SP : Fin T → Fin M → ℝ
  /-- Carbon allowance price offered by buyer `m` in period `t`. -/
  BP : Fin T → Fin M → ℝ
  /-- Unit disassembly cost for product `i` in period `t`. -/
  DC : Fin I → Fin T → ℝ
  /-- Unit remanufacturing cost for product `i` in period `t`. -/
  RC : Fin I → Fin T → ℝ
  /-- Unit disposal cost for product `i` in period `t`. -/
  DP : Fin I → Fin T → ℝ
  /-- Transportation cost from supplier `j` in period `t` using truck `k` of echelon `n`. -/
  TC : Fin J → Fin T → Fin K → Fin 2 → ℝ
  /-- Customer demand for product `i` in period `t` under scenario `s`. -/
  DE : Fin S → Fin I → Fin T → ℝ
  /-- Distance between supplier `j` and the manufacturer. -/
  d : Fin J → ℝ
  /-- Carbon emission per km from supplier `j` in period `t` via truck `k`, echelon `n`. -/
  CET : Fin J → Fin T → Fin K → Fin 2 → ℝ
  /-- Carbon emission during production per unit of product `i` from supplier `j` in period `t`. -/
  CEP : Fin I → Fin J → Fin T → ℝ
  /-- Carbon emission during remanufacturing or recycling of product `i` in period `t`. -/
  CER : Fin I → Fin T → ℝ
  /-- Environmental management system score of supplier `j` for product `i` in period `t`. -/
  EM : Fin I → Fin J → Fin T → ℝ
  /-- Green product score of supplier `j` for product `i` in period `t`. -/
  GP : Fin I → Fin J → Fin T → ℝ
  /-- Recyclability score of product `i` purchased from supplier `j` in period `t`. -/
  RE : Fin I → Fin J → Fin T → ℝ
  /-- Product toxicity score of product `i` purchased from supplier `j` in period `t`. -/
  PT : Fin I → Fin J → Fin T → ℝ
  /-- Regulatory carbon emission cap for the manufacturer in period `t`. -/
  CAP : Fin T → ℝ
  /-- Load-capacity breakpoint for truck category `k`. -/
  Mload : Fin K → ℝ

/-- Decision variables of the robust green supplier selection and order allocation model. Echelon
`0 : Fin 2` corresponds to the supplier and `1 : Fin 2` corresponds to the manufacturer. -/
@[ext]
structure DecisionState (I J T K S : ℕ) where
  /-- Order quantity of product `i` purchased from supplier `j` in period `t`. -/
  x : Fin I → Fin J → Fin T → ℝ
  /-- Ending inventory of product `i` at the end of period `t`. -/
  r : Fin I → Fin T → ℝ
  /-- Ending backorder quantity of product `i` at the end of period `t`. -/
  b : Fin I → Fin T → ℝ
  /-- Carbon emission allowance variable `α` (labeled as allowance bought) in period `t`. -/
  alpha : Fin T → ℝ
  /-- Carbon emission allowance variable `β` (labeled as allowance sold) in period `t`. -/
  beta : Fin T → ℝ
  /-- Carbon trading price variable `τ` in period `t` (matched to `maxBuyerPrice`). -/
  tau : Fin T → ℝ
  /-- Carbon trading price variable `φ` in period `t` (matched to `minSellerPrice`). -/
  phi : Fin T → ℝ
  /-- Binary indicator for shipping from supplier `j` in period `t` via truck `k`, echelon `n`. -/
  q : Fin J → Fin T → Fin K → Fin 2 → ℝ
  /-- Continuous truck-load weight from supplier `j` in period `t` on truck `k`, echelon `n`. -/
  W : Fin J → Fin T → Fin K → Fin 2 → ℝ
  /-- Under-fulfillment deviation slack for product `i`, supplier `j`, period `t`, scenario `s`. -/
  deltaPos : Fin S → Fin I → Fin J → Fin T → ℝ
  /-- Over-fulfillment deviation slack for product `i`, supplier `j`, period `t`, scenario `s`. -/
  deltaNeg : Fin S → Fin I → Fin J → Fin T → ℝ
  /-- Yu–Li linearization auxiliary variable for the cost objective in scenario `s`. -/
  theta1 : Fin S → ℝ
  /-- Yu–Li linearization auxiliary variable for the emission objective in scenario `s`. -/
  theta2 : Fin S → ℝ

/-- Augmented decision state carrying the `K + 1` SOS2 breakpoint weights `Wanchor` alongside a
`DecisionState` over `K` truck categories. -/
@[ext]
structure AnchoredDecisionState (I J T K S : ℕ) where
  /-- Underlying supply chain decision state over `K` truck categories. -/
  base : DecisionState I J T K S
  /-- Breakpoint convex-combination weights over `K + 1` zero-anchored load breakpoints. -/
  Wanchor : Fin J → Fin T → Fin (K + 1) → Fin 2 → ℝ

/-- Nonnegativity of continuous flow, inventory, backorder, allowance, and deviation variables
together with integrality of binary truck-selection variables `q`. -/
def IsDecisionNonneg {I J T K S : ℕ} (u : DecisionState I J T K S) : Prop :=
  (∀ i j t, 0 ≤ u.x i j t) ∧
  (∀ i t, 0 ≤ u.r i t) ∧
  (∀ i t, 0 ≤ u.b i t) ∧
  (∀ t, 0 ≤ u.alpha t) ∧
  (∀ t, 0 ≤ u.beta t) ∧
  (∀ s i j t, 0 ≤ u.deltaPos s i j t) ∧
  (∀ s i j t, 0 ≤ u.deltaNeg s i j t) ∧
  (∀ j t k n, Optimization.IsBinary (u.q j t k n))

lemma isDecisionNonneg_def {I J T K S : ℕ} (u : DecisionState I J T K S) :
    IsDecisionNonneg u =
      ((∀ i j t, 0 ≤ u.x i j t) ∧ (∀ i t, 0 ≤ u.r i t) ∧ (∀ i t, 0 ≤ u.b i t) ∧
        (∀ t, 0 ≤ u.alpha t) ∧ (∀ t, 0 ≤ u.beta t) ∧
        (∀ s i j t, 0 ≤ u.deltaPos s i j t) ∧ (∀ s i j t, 0 ≤ u.deltaNeg s i j t) ∧
        (∀ j t k n, Optimization.IsBinary (u.q j t k n))) := by rfl

@[grind =]
lemma isDecisionNonneg_iff {I J T K S : ℕ} (u : DecisionState I J T K S) :
    IsDecisionNonneg u ↔
      (∀ i j t, 0 ≤ u.x i j t) ∧ (∀ i t, 0 ≤ u.r i t) ∧ (∀ i t, 0 ≤ u.b i t) ∧
        (∀ t, 0 ≤ u.alpha t) ∧ (∀ t, 0 ≤ u.beta t) ∧
        (∀ s i j t, 0 ≤ u.deltaPos s i j t) ∧ (∀ s i j t, 0 ≤ u.deltaNeg s i j t) ∧
        (∀ j t k n, Optimization.IsBinary (u.q j t k n)) := Iff.rfl

lemma IsDecisionNonneg.x_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (i : Fin I) (j : Fin J) (t : Fin T) : 0 ≤ u.x i j t := hu.1 i j t

lemma IsDecisionNonneg.r_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (i : Fin I) (t : Fin T) : 0 ≤ u.r i t := hu.2.1 i t

lemma IsDecisionNonneg.b_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (i : Fin I) (t : Fin T) : 0 ≤ u.b i t := hu.2.2.1 i t

lemma IsDecisionNonneg.alpha_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (t : Fin T) : 0 ≤ u.alpha t := hu.2.2.2.1 t

lemma IsDecisionNonneg.beta_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (t : Fin T) : 0 ≤ u.beta t := hu.2.2.2.2.1 t

lemma IsDecisionNonneg.deltaPos_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (s : Fin S) (i : Fin I) (j : Fin J) (t : Fin T) :
    0 ≤ u.deltaPos s i j t := hu.2.2.2.2.2.1 s i j t

lemma IsDecisionNonneg.deltaNeg_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (s : Fin S) (i : Fin I) (j : Fin J) (t : Fin T) :
    0 ≤ u.deltaNeg s i j t := hu.2.2.2.2.2.2.1 s i j t

lemma IsDecisionNonneg.q_isBinary {I J T K S : ℕ} {u : DecisionState I J T K S}
    (hu : IsDecisionNonneg u) (j : Fin J) (t : Fin T) (k : Fin K) (n : Fin 2) :
    Optimization.IsBinary (u.q j t k n) := hu.2.2.2.2.2.2.2 j t k n

end Structures

/-! ### 2. Scenario objectives and infeasibility -/

section Objectives

/-- Period-`t` operational cost under scenario `s`, summing the twelve non-trading cost terms:
delivery delay penalties, rejection losses, purchasing, holding, backordering, disassembly of
rejected and collected products, remanufacturing, disposal, and truck transportation. -/
def operationalPeriodCost {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) : ℝ :=
  (∑ j, P.L s j t * ∑ i, P.G i j t * u.x i j t) +
  (∑ i, P.e s i t * ∑ j, P.O i j t * u.x i j t) +
  (∑ i, ∑ j, u.x i j t * P.C s i j t) + (∑ i, u.r i t * P.h i t) + (∑ i, u.b i t * P.f i t) +
  (∑ i, P.e s i t * ∑ j, u.x i j t * P.DC i t) +
  (∑ i, P.p s i t * ∑ j, u.x i j t * P.DC i t) +
  (∑ i, P.e s i t * P.u s i t * P.RC i t * ∑ j, u.x i j t) +
  (∑ i, P.p s i t * P.v s i t * P.RC i t * ∑ j, u.x i j t) +
  (∑ i, P.e s i t * (1 - P.u s i t) * P.DP i t * ∑ j, u.x i j t) +
  (∑ i, P.p s i t * (1 - P.v s i t) * P.DP i t * ∑ j, u.x i j t) +
  (∑ j, ∑ k, ∑ n, P.TC j t k n * u.q j t k n)

lemma operationalPeriodCost_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) :
    operationalPeriodCost P u t s =
      (∑ j, P.L s j t * ∑ i, P.G i j t * u.x i j t) +
      (∑ i, P.e s i t * ∑ j, P.O i j t * u.x i j t) +
      (∑ i, ∑ j, u.x i j t * P.C s i j t) + (∑ i, u.r i t * P.h i t) +
      (∑ i, u.b i t * P.f i t) + (∑ i, P.e s i t * ∑ j, u.x i j t * P.DC i t) +
      (∑ i, P.p s i t * ∑ j, u.x i j t * P.DC i t) +
      (∑ i, P.e s i t * P.u s i t * P.RC i t * ∑ j, u.x i j t) +
      (∑ i, P.p s i t * P.v s i t * P.RC i t * ∑ j, u.x i j t) +
      (∑ i, P.e s i t * (1 - P.u s i t) * P.DP i t * ∑ j, u.x i j t) +
      (∑ i, P.p s i t * (1 - P.v s i t) * P.DP i t * ∑ j, u.x i j t) +
      (∑ j, ∑ k, ∑ n, P.TC j t k n * u.q j t k n) := by rfl

/-- Total operational cost across all planning periods under scenario `s`. -/
def operationalCost {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) : ℝ :=
  ∑ t, operationalPeriodCost P u t s

lemma operationalCost_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) :
    operationalCost P u s = ∑ t, operationalPeriodCost P u t s := by rfl

/-- First scenario objective (total cost including carbon trading) written in exact fourteen-term
summation order. -/
def costScenario {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) : ℝ :=
  (∑ j, ∑ t, P.L s j t * ∑ i, P.G i j t * u.x i j t) +
  (∑ i, ∑ t, P.e s i t * ∑ j, P.O i j t * u.x i j t) +
  (∑ i, ∑ j, ∑ t, u.x i j t * P.C s i j t) +
  (∑ i, ∑ t, u.r i t * P.h i t) + (∑ i, ∑ t, u.b i t * P.f i t) +
  (∑ i, ∑ t, P.e s i t * ∑ j, u.x i j t * P.DC i t) +
  (∑ i, ∑ t, P.p s i t * ∑ j, u.x i j t * P.DC i t) +
  (∑ i, ∑ t, P.e s i t * P.u s i t * P.RC i t * ∑ j, u.x i j t) +
  (∑ i, ∑ t, P.p s i t * P.v s i t * P.RC i t * ∑ j, u.x i j t) +
  (∑ i, ∑ t, P.e s i t * (1 - P.u s i t) * P.DP i t * ∑ j, u.x i j t) +
  (∑ i, ∑ t, P.p s i t * (1 - P.v s i t) * P.DP i t * ∑ j, u.x i j t) +
  (∑ j, ∑ t, ∑ k, ∑ n, P.TC j t k n * u.q j t k n) -
  (∑ t, u.alpha t * u.tau t) + (∑ t, u.beta t * u.phi t)

lemma costScenario_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) :
    costScenario P u s =
      (∑ j, ∑ t, P.L s j t * ∑ i, P.G i j t * u.x i j t) +
      (∑ i, ∑ t, P.e s i t * ∑ j, P.O i j t * u.x i j t) +
      (∑ i, ∑ j, ∑ t, u.x i j t * P.C s i j t) +
      (∑ i, ∑ t, u.r i t * P.h i t) + (∑ i, ∑ t, u.b i t * P.f i t) +
      (∑ i, ∑ t, P.e s i t * ∑ j, u.x i j t * P.DC i t) +
      (∑ i, ∑ t, P.p s i t * ∑ j, u.x i j t * P.DC i t) +
      (∑ i, ∑ t, P.e s i t * P.u s i t * P.RC i t * ∑ j, u.x i j t) +
      (∑ i, ∑ t, P.p s i t * P.v s i t * P.RC i t * ∑ j, u.x i j t) +
      (∑ i, ∑ t, P.e s i t * (1 - P.u s i t) * P.DP i t * ∑ j, u.x i j t) +
      (∑ i, ∑ t, P.p s i t * (1 - P.v s i t) * P.DP i t * ∑ j, u.x i j t) +
      (∑ j, ∑ t, ∑ k, ∑ n, P.TC j t k n * u.q j t k n) -
      (∑ t, u.alpha t * u.tau t) + (∑ t, u.beta t * u.phi t) := by rfl

private lemma operationalCost_eq_twelve_terms {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (s : Fin S) :
    operationalCost P u s =
      (∑ j, ∑ t, P.L s j t * ∑ i, P.G i j t * u.x i j t) +
      (∑ i, ∑ t, P.e s i t * ∑ j, P.O i j t * u.x i j t) +
      (∑ i, ∑ j, ∑ t, u.x i j t * P.C s i j t) +
      (∑ i, ∑ t, u.r i t * P.h i t) +
      (∑ i, ∑ t, u.b i t * P.f i t) +
      (∑ i, ∑ t, P.e s i t * ∑ j, u.x i j t * P.DC i t) +
      (∑ i, ∑ t, P.p s i t * ∑ j, u.x i j t * P.DC i t) +
      (∑ i, ∑ t, P.e s i t * P.u s i t * P.RC i t * ∑ j, u.x i j t) +
      (∑ i, ∑ t, P.p s i t * P.v s i t * P.RC i t * ∑ j, u.x i j t) +
      (∑ i, ∑ t, P.e s i t * (1 - P.u s i t) * P.DP i t * ∑ j, u.x i j t) +
      (∑ i, ∑ t, P.p s i t * (1 - P.v s i t) * P.DP i t * ∑ j, u.x i j t) +
      (∑ j, ∑ t, ∑ k, ∑ n, P.TC j t k n * u.q j t k n) := by
  rw [operationalCost_def]
  simp only [operationalPeriodCost_def, Finset.sum_add_distrib]
  have h3 : (∑ t : Fin T, ∑ i : Fin I, ∑ j : Fin J, u.x i j t * P.C s i j t) =
      ∑ i, ∑ j, ∑ t, u.x i j t * P.C s i j t := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm (f := fun t j ↦ P.L s j t * ∑ i, P.G i j t * u.x i j t),
    Finset.sum_comm (f := fun t i ↦ P.e s i t * ∑ j, P.O i j t * u.x i j t), h3,
    Finset.sum_comm (f := fun t i ↦ u.r i t * P.h i t),
    Finset.sum_comm (f := fun t i ↦ u.b i t * P.f i t),
    Finset.sum_comm (f := fun t i ↦ P.e s i t * ∑ j, u.x i j t * P.DC i t),
    Finset.sum_comm (f := fun t i ↦ P.p s i t * ∑ j, u.x i j t * P.DC i t),
    Finset.sum_comm (f := fun t i ↦ P.e s i t * P.u s i t * P.RC i t * ∑ j, u.x i j t),
    Finset.sum_comm (f := fun t i ↦ P.p s i t * P.v s i t * P.RC i t * ∑ j, u.x i j t),
    Finset.sum_comm (f := fun t i ↦ P.e s i t * (1 - P.u s i t) * P.DP i t * ∑ j, u.x i j t),
    Finset.sum_comm (f := fun t i ↦ P.p s i t * (1 - P.v s i t) * P.DP i t * ∑ j, u.x i j t),
    Finset.sum_comm (f := fun t j ↦ ∑ k, ∑ n, P.TC j t k n * u.q j t k n)]

/-- Decomposition of the first scenario objective `costScenario` into operational cost plus
carbon-trading cost. -/
theorem costScenario_eq_operationalCost_add_trading {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (s : Fin S) :
    costScenario P u s =
      operationalCost P u s - ∑ t, u.alpha t * u.tau t + ∑ t, u.beta t * u.phi t := by
  rw [costScenario_def, operationalCost_eq_twelve_terms]

/-- Standard-nomenclature scenario cost where `alpha` is purchased carbon allowance (increasing
total cost at price `tau`) and `beta` is sold carbon allowance (decreasing total cost at price
`phi`). -/
def swappedCostScenario {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) : ℝ :=
  operationalCost P u s + ∑ t, u.alpha t * u.tau t - ∑ t, u.beta t * u.phi t

lemma swappedCostScenario_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) :
    swappedCostScenario P u s =
      operationalCost P u s + ∑ t, u.alpha t * u.tau t - ∑ t, u.beta t * u.phi t := by rfl

/-- Period-`t` carbon emission of the manufacturer under scenario `s` (`1 : Fin 2` is the
manufacturer truck echelon). -/
def periodEmission {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) : ℝ :=
  ∑ j, P.d j * ∑ k, P.CET j t k 1 * u.q j t k 1 +
    ∑ i, ∑ j, u.x i j t * P.CEP i j t +
    ∑ i, (P.e s i t * P.u s i t + P.p s i t * P.v s i t) * P.CER i t * ∑ j, u.x i j t

lemma periodEmission_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) :
    periodEmission P u t s =
      ∑ j, P.d j * ∑ k, P.CET j t k 1 * u.q j t k 1 +
        ∑ i, ∑ j, u.x i j t * P.CEP i j t +
        ∑ i, (P.e s i t * P.u s i t + P.p s i t * P.v s i t) * P.CER i t * ∑ j, u.x i j t := by rfl

/-- Second scenario objective (total carbon emissions across all periods under scenario `s`). -/
def emissionScenario {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) : ℝ :=
  (∑ j, P.d j * ∑ k, ∑ t, P.CET j t k 1 * u.q j t k 1) +
    (∑ i, ∑ j, ∑ t, u.x i j t * P.CEP i j t) +
    (∑ i, ∑ t, (P.e s i t * P.u s i t + P.p s i t * P.v s i t) * P.CER i t * ∑ j, u.x i j t)

lemma emissionScenario_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) :
    emissionScenario P u s =
      (∑ j, P.d j * ∑ k, ∑ t, P.CET j t k 1 * u.q j t k 1) +
        (∑ i, ∑ j, ∑ t, u.x i j t * P.CEP i j t) +
        (∑ i, ∑ t,
          (P.e s i t * P.u s i t + P.p s i t * P.v s i t) * P.CER i t * ∑ j, u.x i j t) := by
  rfl

/-- Summing `periodEmission` across all periods recovers `emissionScenario`. -/
theorem sum_periodEmission_eq_emissionScenario {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (s : Fin S) :
    ∑ t, periodEmission P u t s = emissionScenario P u s := by
  rw [emissionScenario_def]
  simp only [periodEmission_def, Finset.sum_add_distrib]
  have h1 : (∑ t : Fin T, ∑ j : Fin J, P.d j * ∑ k : Fin K, P.CET j t k 1 * u.q j t k 1) =
      ∑ j, P.d j * ∑ k, ∑ t, P.CET j t k 1 * u.q j t k 1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : (∑ t : Fin T, ∑ i : Fin I, ∑ j : Fin J, u.x i j t * P.CEP i j t) =
      ∑ i, ∑ j, ∑ t, u.x i j t * P.CEP i j t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have h3 : (∑ t : Fin T, ∑ i : Fin I,
      (P.e s i t * P.u s i t + P.p s i t * P.v s i t) * P.CER i t * ∑ j, u.x i j t) =
      ∑ i, ∑ t, (P.e s i t * P.u s i t + P.p s i t * P.v s i t) * P.CER i t * ∑ j, u.x i j t :=
    Finset.sum_comm
  rw [h1, h2, h3]

/-- Third objective: qualitative green score combining environmental management system (`EM`),
green product (`GP`), recyclability (`RE`), and product toxicity (`PT`) scores weighted by order
quantities (printed as `LC`, `ER`, `RE`, and `TS` in the manuscript's third-objective display). -/
def qualitativeGreenObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : ℝ :=
  (∑ i, ∑ j, ∑ t, P.EM i j t * u.x i j t) +
  (∑ i, ∑ j, ∑ t, P.GP i j t * u.x i j t) +
  (∑ i, ∑ j, ∑ t, P.RE i j t * u.x i j t) +
  (∑ i, ∑ j, ∑ t, P.PT i j t * u.x i j t)

lemma qualitativeGreenObj_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    qualitativeGreenObj P u =
      (∑ i, ∑ j, ∑ t, P.EM i j t * u.x i j t) +
      (∑ i, ∑ j, ∑ t, P.GP i j t * u.x i j t) +
      (∑ i, ∑ j, ∑ t, P.RE i j t * u.x i j t) +
      (∑ i, ∑ j, ∑ t, P.PT i j t * u.x i j t) := by rfl

lemma qualitativeGreenObj_eq_sum_add {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    qualitativeGreenObj P u =
      ∑ i, ∑ j, ∑ t, (P.EM i j t + P.GP i j t + P.RE i j t + P.PT i j t) * u.x i j t := by
  rw [qualitativeGreenObj_def]
  simp only [← Finset.sum_add_distrib, ← add_mul]

/-- Total demand-balance infeasibility (`deltaNeg + deltaPos`) in scenario `s`. -/
def totalInfeasibility {I J T K S : ℕ} (u : DecisionState I J T K S) (s : Fin S) : ℝ :=
  ∑ i, ∑ j, ∑ t, (u.deltaNeg s i j t + u.deltaPos s i j t)

lemma totalInfeasibility_def {I J T K S : ℕ} (u : DecisionState I J T K S) (s : Fin S) :
    totalInfeasibility u s = ∑ i, ∑ j, ∑ t, (u.deltaNeg s i j t + u.deltaPos s i j t) := by rfl

lemma totalInfeasibility_nonneg {I J T K S : ℕ} {u : DecisionState I J T K S} {s : Fin S}
    (hPos : ∀ i j t, 0 ≤ u.deltaPos s i j t) (hNeg : ∀ i j t, 0 ≤ u.deltaNeg s i j t) :
    0 ≤ totalInfeasibility u s := by
  rw [totalInfeasibility_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
  exact add_nonneg (hNeg i j t) (hPos i j t)

/-- Probability-weighted expected infeasibility across all scenarios. -/
def expectedInfeasibility {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : ℝ :=
  ∑ s, P.Pr s * totalInfeasibility u s

lemma expectedInfeasibility_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    expectedInfeasibility P u = ∑ s, P.Pr s * totalInfeasibility u s := by rfl

lemma expectedInfeasibility_eq_recourseObjective {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    expectedInfeasibility P u =
      Optimization.recourseObjective P.Pr (fun s (_ : Unit) ↦ totalInfeasibility u s) () := by rfl

/-- Nonnegativity of `expectedInfeasibility` when scenario probabilities and both infeasibility
slack families are nonnegative. -/
theorem expectedInfeasibility_nonneg {I J T K S M : ℕ} {P : SupplyChainParams I J T K S M}
    {u : DecisionState I J T K S} (hPr : ∀ s, 0 ≤ P.Pr s)
    (hPos : ∀ s i j t, 0 ≤ u.deltaPos s i j t) (hNeg : ∀ s i j t, 0 ≤ u.deltaNeg s i j t) :
    0 ≤ expectedInfeasibility P u := by
  rw [expectedInfeasibility_def]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hPr s) (totalInfeasibility_nonneg (hPos s) (hNeg s))

/-- Nonnegativity of `expectedInfeasibility` under probability weights and `IsDecisionNonneg`. -/
theorem expectedInfeasibility_nonneg_of_isDecisionNonneg {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (hPr : Optimization.IsProbWeights P.Pr) (hu : IsDecisionNonneg u) :
    0 ≤ expectedInfeasibility P u :=
  expectedInfeasibility_nonneg hPr.nonneg hu.deltaPos_nonneg hu.deltaNeg_nonneg

end Objectives

/-! ### 3. Cap-and-trade feasibility, carbon-market price detection, and inventory balance -/

section CapAndTradeAndPrices

/-- Literal cap-and-trade emission constraint: period emissions are bounded by `CAP - alpha + beta`.
-/
def IsCapFeasible {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : Prop :=
  ∀ t s, periodEmission P u t s ≤ P.CAP t - u.alpha t + u.beta t

lemma isCapFeasible_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsCapFeasible P u = ∀ t s, periodEmission P u t s ≤ P.CAP t - u.alpha t + u.beta t := by rfl

@[grind =]
lemma isCapFeasible_iff {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsCapFeasible P u ↔ ∀ t s, periodEmission P u t s ≤ P.CAP t - u.alpha t + u.beta t := Iff.rfl

/-- Standard-nomenclature cap-and-trade constraint where `alpha` is purchased allowance (raising
the effective cap) and `beta` is sold allowance (lowering the effective cap). -/
def IsSwappedCapFeasible {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : Prop :=
  ∀ t s, periodEmission P u t s ≤ P.CAP t + u.alpha t - u.beta t

lemma isSwappedCapFeasible_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsSwappedCapFeasible P u = ∀ t s, periodEmission P u t s ≤ P.CAP t + u.alpha t - u.beta t := by
  rfl

@[grind =]
lemma isSwappedCapFeasible_iff {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsSwappedCapFeasible P u ↔ ∀ t s, periodEmission P u t s ≤ P.CAP t + u.alpha t - u.beta t :=
  Iff.rfl

/-- Involutive equivalence on decision states exchanging the carbon allowance quantities
`alpha ↔ beta` and prices `tau ↔ phi`. -/
def swapCarbonRoles {I J T K S : ℕ} : DecisionState I J T K S ≃ DecisionState I J T K S where
  toFun u := { u with alpha := u.beta, beta := u.alpha, tau := u.phi, phi := u.tau }
  invFun u := { u with alpha := u.beta, beta := u.alpha, tau := u.phi, phi := u.tau }
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl

@[simp, grind =]
lemma swapCarbonRoles_alpha {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).alpha = u.beta := by rfl

@[simp, grind =]
lemma swapCarbonRoles_beta {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).beta = u.alpha := by rfl

@[simp, grind =]
lemma swapCarbonRoles_tau {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).tau = u.phi := by rfl

@[simp, grind =]
lemma swapCarbonRoles_phi {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).phi = u.tau := by rfl

@[simp, grind =] lemma swapCarbonRoles_x {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).x = u.x := by rfl

@[simp, grind =] lemma swapCarbonRoles_r {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).r = u.r := by rfl

@[simp, grind =] lemma swapCarbonRoles_b {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).b = u.b := by rfl

@[simp, grind =] lemma swapCarbonRoles_q {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).q = u.q := by rfl

@[simp, grind =] lemma swapCarbonRoles_W {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).W = u.W := by rfl

@[simp, grind =] lemma swapCarbonRoles_deltaPos {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).deltaPos = u.deltaPos := by rfl

@[simp, grind =] lemma swapCarbonRoles_deltaNeg {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).deltaNeg = u.deltaNeg := by rfl

@[simp, grind =] lemma swapCarbonRoles_theta1 {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).theta1 = u.theta1 := by rfl

@[simp, grind =] lemma swapCarbonRoles_theta2 {I J T K S : ℕ} (u : DecisionState I J T K S) :
    (swapCarbonRoles u).theta2 = u.theta2 := by rfl

@[simp, grind =] lemma swapCarbonRoles_swapCarbonRoles {I J T K S : ℕ}
    (u : DecisionState I J T K S) : swapCarbonRoles (swapCarbonRoles u) = u :=
  swapCarbonRoles.left_inv u

lemma swapCarbonRoles_involutive {I J T K S : ℕ} :
    Function.Involutive (swapCarbonRoles (I := I) (J := J) (T := T) (K := K) (S := S)) :=
  swapCarbonRoles.left_inv

lemma periodEmission_swapCarbonRoles {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) :
    periodEmission P (swapCarbonRoles u) t s = periodEmission P u t s := by rfl

lemma emissionScenario_swapCarbonRoles {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) :
    emissionScenario P (swapCarbonRoles u) s = emissionScenario P u s := by rfl

lemma operationalPeriodCost_swapCarbonRoles {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (t : Fin T) (s : Fin S) :
    operationalPeriodCost P (swapCarbonRoles u) t s = operationalPeriodCost P u t s := by rfl

lemma operationalCost_swapCarbonRoles {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) :
    operationalCost P (swapCarbonRoles u) s = operationalCost P u s := by rfl

lemma qualitativeGreenObj_swapCarbonRoles {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    qualitativeGreenObj P (swapCarbonRoles u) = qualitativeGreenObj P u := by rfl

lemma totalInfeasibility_swapCarbonRoles {I J T K S : ℕ} (u : DecisionState I J T K S)
    (s : Fin S) :
    totalInfeasibility (swapCarbonRoles u) s = totalInfeasibility u s := by rfl

lemma isDecisionNonneg_swapCarbonRoles_iff {I J T K S : ℕ} (u : DecisionState I J T K S) :
    IsDecisionNonneg (swapCarbonRoles u) ↔ IsDecisionNonneg u := by
  simp only [isDecisionNonneg_iff, swapCarbonRoles_x, swapCarbonRoles_r, swapCarbonRoles_b,
    swapCarbonRoles_alpha, swapCarbonRoles_beta, swapCarbonRoles_deltaPos,
    swapCarbonRoles_deltaNeg, swapCarbonRoles_q]
  tauto

/-- `IsSwappedCapFeasible` on `swapCarbonRoles u` is equivalent to `IsCapFeasible` on `u`. -/
theorem isSwappedCapFeasible_swapCarbonRoles_iff {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsSwappedCapFeasible P (swapCarbonRoles u) ↔ IsCapFeasible P u := by
  simp only [isSwappedCapFeasible_iff, isCapFeasible_iff, periodEmission_swapCarbonRoles,
    swapCarbonRoles_alpha, swapCarbonRoles_beta]
  exact forall₂_congr fun t s ↦ by constructor <;> intro h <;> linarith

/-- `IsCapFeasible` on `swapCarbonRoles u` is equivalent to `IsSwappedCapFeasible` on `u`. -/
theorem isCapFeasible_swapCarbonRoles_iff {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsCapFeasible P (swapCarbonRoles u) ↔ IsSwappedCapFeasible P u := by
  rw [← isSwappedCapFeasible_swapCarbonRoles_iff P (swapCarbonRoles u),
    swapCarbonRoles_swapCarbonRoles]

/-- Exchanging `(alpha, tau)` and `(beta, phi)` transforms `costScenario` into
`swappedCostScenario`, preserving total cost under the opposite trading convention. -/
theorem costScenario_swapCarbonRoles {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) :
    costScenario P (swapCarbonRoles u) s = swappedCostScenario P u s := by
  rw [costScenario_eq_operationalCost_add_trading, operationalCost_swapCarbonRoles,
    swapCarbonRoles_alpha, swapCarbonRoles_tau, swapCarbonRoles_beta, swapCarbonRoles_phi,
    swappedCostScenario_def]
  ring

/-- Exchanging carbon roles maps `swappedCostScenario` back to `costScenario`. -/
theorem swappedCostScenario_swapCarbonRoles {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) (s : Fin S) :
    swappedCostScenario P (swapCarbonRoles u) s = costScenario P u s := by
  rw [← costScenario_swapCarbonRoles P (swapCarbonRoles u) s, swapCarbonRoles_swapCarbonRoles]

/-- Maximum buyer offer price in period `t` across all carbon-market participants. -/
def maxBuyerPrice {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (P.BP t)

lemma maxBuyerPrice_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) :
    maxBuyerPrice P t = Finset.univ.sup' Finset.univ_nonempty (P.BP t) := by rfl

/-- Minimum seller offer price in period `t` across all carbon-market participants. -/
def minSellerPrice {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (P.SP t)

lemma minSellerPrice_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) :
    minSellerPrice P t = Finset.univ.inf' Finset.univ_nonempty (P.SP t) := by rfl

/-- Carbon-market price detection predicate: `tau t = maxBuyerPrice P t` and
`phi t = minSellerPrice P t` for every period `t`. -/
def IsPriceDetected {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : Prop :=
  (∀ t, u.tau t = maxBuyerPrice P t) ∧ (∀ t, u.phi t = minSellerPrice P t)

lemma isPriceDetected_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsPriceDetected P u =
      ((∀ t, u.tau t = maxBuyerPrice P t) ∧ (∀ t, u.phi t = minSellerPrice P t)) := by rfl

@[grind =]
lemma isPriceDetected_iff {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsPriceDetected P u ↔
      (∀ t, u.tau t = maxBuyerPrice P t) ∧ (∀ t, u.phi t = minSellerPrice P t) := Iff.rfl

/-- Every buyer offer price `P.BP t m` is bounded above by `maxBuyerPrice P t`. -/
theorem le_maxBuyerPrice {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) (m : Fin M) :
    P.BP t m ≤ maxBuyerPrice P t :=
  Finset.le_sup' (P.BP t) (Finset.mem_univ m)

/-- `maxBuyerPrice P t ≤ c` holds if and only if every buyer offer price is at most `c`. -/
theorem maxBuyerPrice_le_iff {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) (c : ℝ) :
    maxBuyerPrice P t ≤ c ↔ ∀ m, P.BP t m ≤ c := by
  rw [maxBuyerPrice_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- `minSellerPrice P t` bounds every seller offer price `P.SP t m` from below. -/
theorem minSellerPrice_le {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) (m : Fin M) :
    minSellerPrice P t ≤ P.SP t m :=
  Finset.inf'_le (P.SP t) (Finset.mem_univ m)

/-- `c ≤ minSellerPrice P t` holds if and only if `c` is at most every seller offer price. -/
theorem le_minSellerPrice_iff {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) (c : ℝ) :
    c ≤ minSellerPrice P t ↔ ∀ m, c ≤ P.SP t m := by
  rw [minSellerPrice_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Some buyer participant `m` attains `maxBuyerPrice P t`. -/
theorem exists_eq_maxBuyerPrice {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (t : Fin T) :
    ∃ m : Fin M, maxBuyerPrice P t = P.BP t m := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (P.BP t)
  exact ⟨m, hm⟩

/-- Some seller participant `m` attains `minSellerPrice P t`. -/
theorem exists_eq_minSellerPrice {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (t : Fin T) :
    ∃ m : Fin M, minSellerPrice P t = P.SP t m := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (P.SP t)
  exact ⟨m, hm⟩

/-- Strict separation `maxBuyerPrice P t < minSellerPrice P t` from strict buyer-seller gap. -/
theorem maxBuyerPrice_lt_minSellerPrice_of_forall_lt {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {t : Fin T}
    (hlt : ∀ m₁ m₂ : Fin M, P.BP t m₁ < P.SP t m₂) :
    maxBuyerPrice P t < minSellerPrice P t := by
  obtain ⟨m₁, hm₁⟩ := exists_eq_maxBuyerPrice P t
  obtain ⟨m₂, hm₂⟩ := exists_eq_minSellerPrice P t
  rw [hm₁, hm₂]
  exact hlt m₁ m₂

/-- Weak separation `maxBuyerPrice P t ≤ minSellerPrice P t` from weak buyer-seller gap. -/
theorem maxBuyerPrice_le_minSellerPrice_of_forall_le {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {t : Fin T}
    (hle : ∀ m₁ m₂ : Fin M, P.BP t m₁ ≤ P.SP t m₂) :
    maxBuyerPrice P t ≤ minSellerPrice P t := by
  obtain ⟨m₁, hm₁⟩ := exists_eq_maxBuyerPrice P t
  obtain ⟨m₂, hm₂⟩ := exists_eq_minSellerPrice P t
  rw [hm₁, hm₂]
  exact hle m₁ m₂

end CapAndTradeAndPrices

section InventoryBalance

/-- Previous-period lookup `v i (t - 1)` for `t > 0`, defaulting to zero initial stock or
backorder at period `t = 0`. -/
def prevPeriodVal {I T : ℕ} (v : Fin I → Fin T → ℝ) (i : Fin I) (t : Fin T) : ℝ :=
  if h : (t : ℕ) = 0 then 0 else v i ⟨(t : ℕ) - 1, by omega⟩

lemma prevPeriodVal_def {I T : ℕ} (v : Fin I → Fin T → ℝ) (i : Fin I) (t : Fin T) :
    prevPeriodVal v i t = if h : (t : ℕ) = 0 then 0 else v i ⟨(t : ℕ) - 1, by omega⟩ := by rfl

@[simp, grind =]
lemma prevPeriodVal_zero {I T : ℕ} [NeZero T] (v : Fin I → Fin T → ℝ) (i : Fin I) :
    prevPeriodVal v i 0 = 0 := by
  rw [prevPeriodVal_def]
  simp

lemma prevPeriodVal_of_pos {I T : ℕ} (v : Fin I → Fin T → ℝ) (i : Fin I) {t : Fin T}
    (ht : 0 < (t : ℕ)) :
    prevPeriodVal v i t = v i ⟨(t : ℕ) - 1, by omega⟩ := by
  rw [prevPeriodVal_def]
  simp [Nat.ne_of_gt ht]

/-- Closed-loop material and inventory balance equation for every product, period, and scenario. -/
def IsInventoryBalanced {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : Prop :=
  ∀ i t s,
    P.u s i t * P.e s i t * (∑ j, u.x i j t) + P.v s i t * P.p s i t * (∑ j, u.x i j t) +
      (∑ j, u.x i j t) + u.b i t + prevPeriodVal u.r i t + (∑ j, u.deltaNeg s i j t) =
    P.DE s i t + u.r i t + prevPeriodVal u.b i t + (∑ j, u.deltaPos s i j t)

lemma isInventoryBalanced_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsInventoryBalanced P u =
      ∀ i t s, P.u s i t * P.e s i t * (∑ j, u.x i j t) +
        P.v s i t * P.p s i t * (∑ j, u.x i j t) + (∑ j, u.x i j t) + u.b i t +
        prevPeriodVal u.r i t + (∑ j, u.deltaNeg s i j t) =
        P.DE s i t + u.r i t + prevPeriodVal u.b i t + (∑ j, u.deltaPos s i j t) := by rfl

@[grind =] lemma isInventoryBalanced_iff {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsInventoryBalanced P u ↔
      ∀ i t s, P.u s i t * P.e s i t * (∑ j, u.x i j t) +
        P.v s i t * P.p s i t * (∑ j, u.x i j t) + (∑ j, u.x i j t) + u.b i t +
        prevPeriodVal u.r i t + (∑ j, u.deltaNeg s i j t) =
        P.DE s i t + u.r i t + prevPeriodVal u.b i t + (∑ j, u.deltaPos s i j t) := Iff.rfl

/-- Previous-period lookup `v i (t - 1)` for `t > 0`, returning explicit initial value `v₀ i` at
period `t = 0`. -/
def prevPeriodValInit {I T : ℕ} (v₀ : Fin I → ℝ) (v : Fin I → Fin T → ℝ) (i : Fin I)
    (t : Fin T) : ℝ :=
  if _h : (t : ℕ) = 0 then v₀ i else v i ⟨(t : ℕ) - 1, by omega⟩

lemma prevPeriodValInit_def {I T : ℕ} (v₀ : Fin I → ℝ) (v : Fin I → Fin T → ℝ) (i : Fin I)
    (t : Fin T) :
    prevPeriodValInit v₀ v i t =
      if _h : (t : ℕ) = 0 then v₀ i else v i ⟨(t : ℕ) - 1, by omega⟩ := by rfl

@[simp, grind =]
lemma prevPeriodValInit_zero_init {I T : ℕ} (v : Fin I → Fin T → ℝ) (i : Fin I) (t : Fin T) :
    prevPeriodValInit 0 v i t = prevPeriodVal v i t := by
  rw [prevPeriodValInit_def, prevPeriodVal_def]
  rfl

/-- General closed-loop inventory balance equation (Eq. (26)) with explicit initial inventory
`r₀` and initial backorder `b₀` at period `t = 0`. -/
def IsInventoryBalancedWithInit {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (r₀ b₀ : Fin I → ℝ) (u : DecisionState I J T K S) : Prop :=
  ∀ i t s,
    P.u s i t * P.e s i t * (∑ j, u.x i j t) + P.v s i t * P.p s i t * (∑ j, u.x i j t) +
      (∑ j, u.x i j t) + u.b i t + prevPeriodValInit r₀ u.r i t + (∑ j, u.deltaNeg s i j t) =
    P.DE s i t + u.r i t + prevPeriodValInit b₀ u.b i t + (∑ j, u.deltaPos s i j t)

lemma isInventoryBalancedWithInit_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (r₀ b₀ : Fin I → ℝ) (u : DecisionState I J T K S) :
    IsInventoryBalancedWithInit P r₀ b₀ u =
      ∀ i t s, P.u s i t * P.e s i t * (∑ j, u.x i j t) +
        P.v s i t * P.p s i t * (∑ j, u.x i j t) + (∑ j, u.x i j t) + u.b i t +
        prevPeriodValInit r₀ u.r i t + (∑ j, u.deltaNeg s i j t) =
        P.DE s i t + u.r i t + prevPeriodValInit b₀ u.b i t + (∑ j, u.deltaPos s i j t) := by rfl

@[simp, grind =]
lemma isInventoryBalancedWithInit_zero_iff {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsInventoryBalancedWithInit P 0 0 u ↔ IsInventoryBalanced P u := by
  simp only [IsInventoryBalancedWithInit, IsInventoryBalanced, prevPeriodValInit_zero_init]

/-- Net slack-free inventory discrepancy (`LHS - RHS`) before adding the under-fulfillment and
over-fulfillment deviation slacks. -/
def inventoryDiscrepancy {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) (i : Fin I) (t : Fin T) : ℝ :=
  (P.u s i t * P.e s i t * (∑ j, u.x i j t) + P.v s i t * P.p s i t * (∑ j, u.x i j t) +
    (∑ j, u.x i j t) + u.b i t + prevPeriodVal u.r i t) -
  (P.DE s i t + u.r i t + prevPeriodVal u.b i t)

lemma inventoryDiscrepancy_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) (s : Fin S) (i : Fin I) (t : Fin T) :
    inventoryDiscrepancy P u s i t =
      (P.u s i t * P.e s i t * (∑ j, u.x i j t) + P.v s i t * P.p s i t * (∑ j, u.x i j t) +
        (∑ j, u.x i j t) + u.b i t + prevPeriodVal u.r i t) -
      (P.DE s i t + u.r i t + prevPeriodVal u.b i t) := by rfl

lemma isInventoryBalanced_iff_discrepancy {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsInventoryBalanced P u ↔
      ∀ i t s,
        inventoryDiscrepancy P u s i t =
          (∑ j, u.deltaPos s i j t) - (∑ j, u.deltaNeg s i j t) := by
  simp only [isInventoryBalanced_iff, inventoryDiscrepancy_def]
  exact forall₃_congr fun i t s ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any balanced nonnegative slack assignment satisfies `|inventoryDiscrepancy| ≤ ∑ j, (δ⁻ + δ⁺)`.
-/
theorem abs_inventoryDiscrepancy_le_sum_delta {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (hbal : IsInventoryBalanced P u)
    (hPos : ∀ s i j t, 0 ≤ u.deltaPos s i j t)
    (hNeg : ∀ s i j t, 0 ≤ u.deltaNeg s i j t)
    (s : Fin S) (i : Fin I) (t : Fin T) :
    |inventoryDiscrepancy P u s i t| ≤ ∑ j, (u.deltaNeg s i j t + u.deltaPos s i j t) := by
  have hdisc : inventoryDiscrepancy P u s i t =
      (∑ j, u.deltaPos s i j t) - (∑ j, u.deltaNeg s i j t) :=
    (isInventoryBalanced_iff_discrepancy P u).mp hbal i t s
  have hp : 0 ≤ ∑ j, u.deltaPos s i j t := Finset.sum_nonneg fun j _ ↦ hPos s i j t
  have hn : 0 ≤ ∑ j, u.deltaNeg s i j t := Finset.sum_nonneg fun j _ ↦ hNeg s i j t
  rw [hdisc, Finset.sum_add_distrib]
  rcases le_total (∑ j, u.deltaNeg s i j t) (∑ j, u.deltaPos s i j t) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith

/-- Total absolute inventory discrepancy is bounded by `totalInfeasibility u s`. -/
theorem sum_abs_inventoryDiscrepancy_le_totalInfeasibility {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (hbal : IsInventoryBalanced P u)
    (hPos : ∀ s i j t, 0 ≤ u.deltaPos s i j t)
    (hNeg : ∀ s i j t, 0 ≤ u.deltaNeg s i j t)
    (s : Fin S) :
    ∑ i, ∑ t, |inventoryDiscrepancy P u s i t| ≤ totalInfeasibility u s := by
  rw [totalInfeasibility_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun t _ ↦ abs_inventoryDiscrepancy_le_sum_delta hbal hPos hNeg s i t

/-- If the aggregated supplier slacks `(∑ j δ⁺, ∑ j δ⁻)` form a Big-$M$ directional split of
`inventoryDiscrepancy`, then `IsInventoryBalanced` holds and the slack sum attains the tight
`L¹` bound `|inventoryDiscrepancy|` at every `(s, i, t)`. -/
theorem tight_slack_of_isDirectionalSplit {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (Mbound : Fin S → Fin I → Fin T → ℝ) (dir : Fin S → Fin I → Fin T → ℝ)
    (hsplit : ∀ s i t,
      Optimization.IsDirectionalSplit (Mbound s i t) (inventoryDiscrepancy P u s i t)
        (∑ j, u.deltaPos s i j t) (∑ j, u.deltaNeg s i j t) (dir s i t)) :
    IsInventoryBalanced P u ∧
      (∀ s i t, ∑ j, (u.deltaNeg s i j t + u.deltaPos s i j t) =
        |inventoryDiscrepancy P u s i t|) ∧
      (∀ s, totalInfeasibility u s = ∑ i, ∑ t, |inventoryDiscrepancy P u s i t|) := by
  have hbal : IsInventoryBalanced P u :=
    (isInventoryBalanced_iff_discrepancy P u).mpr fun i t s ↦ (hsplit s i t).2.1
  have hrow : ∀ s i t,
      ∑ j, (u.deltaNeg s i j t + u.deltaPos s i j t) = |inventoryDiscrepancy P u s i t| := by
    intro s i t
    rw [Finset.sum_add_distrib, add_comm]
    exact (hsplit s i t).add_eq_abs
  refine ⟨hbal, hrow, fun s ↦ ?_⟩
  rw [totalInfeasibility_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ hrow s i t

/-- Canonical tight slack reassignment concentrated on supplier `0 : Fin J` via
`Optimization.IsDirectionalSplit`, matching `x, r, b, alpha, beta, tau, phi, q, W, theta1, theta2`
and achieving exact `|inventoryDiscrepancy|` infeasibility in every period and scenario. -/
theorem exists_tight_inventorySlack_of_directionalSplit {I J T K S M : ℕ} [NeZero J]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    ∃ u' : DecisionState I J T K S,
      u'.x = u.x ∧ u'.r = u.r ∧ u'.b = u.b ∧
      u'.alpha = u.alpha ∧ u'.beta = u.beta ∧ u'.tau = u.tau ∧ u'.phi = u.phi ∧
      u'.q = u.q ∧ u'.W = u.W ∧ u'.theta1 = u.theta1 ∧ u'.theta2 = u.theta2 ∧
      (∀ s i j t, 0 ≤ u'.deltaPos s i j t) ∧
      (∀ s i j t, 0 ≤ u'.deltaNeg s i j t) ∧
      IsInventoryBalanced P u' ∧
      (∀ s i t, ∃ dir : ℝ,
        Optimization.IsDirectionalSplit |inventoryDiscrepancy P u s i t|
          (inventoryDiscrepancy P u s i t)
          (u'.deltaPos s i 0 t) (u'.deltaNeg s i 0 t) dir) ∧
      (∀ s i t, ∑ j, (u'.deltaNeg s i j t + u'.deltaPos s i j t) =
        |inventoryDiscrepancy P u s i t|) ∧
      (∀ s, totalInfeasibility u' s = ∑ i, ∑ t, |inventoryDiscrepancy P u s i t|) := by
  classical
  let d : Fin S → Fin I → Fin T → ℝ := fun s i t ↦ inventoryDiscrepancy P u s i t
  let u' : DecisionState I J T K S :=
    { u with
      deltaPos := fun s i j t ↦ if j = 0 then max (d s i t) 0 else 0
      deltaNeg := fun s i j t ↦ if j = 0 then max (-d s i t) 0 else 0 }
  have hdisc : ∀ s i t, inventoryDiscrepancy P u' s i t = d s i t := fun _ _ _ ↦ rfl
  have hsumPos : ∀ s i t, (∑ j, u'.deltaPos s i j t) = max (d s i t) 0 := fun s i t ↦ by
    simp [u', Finset.sum_ite_eq']
  have hsumNeg : ∀ s i t, (∑ j, u'.deltaNeg s i j t) = max (-d s i t) 0 := fun s i t ↦ by
    simp [u', Finset.sum_ite_eq']
  have hsplit0 : ∀ s i t,
      Optimization.IsDirectionalSplit |d s i t| (d s i t)
        (u'.deltaPos s i 0 t) (u'.deltaNeg s i 0 t) (if 0 ≤ d s i t then 1 else 0) := by
    intro s i t
    rw [Optimization.isDirectionalSplit_iff]
    refine ⟨Optimization.isBinary_ite (0 ≤ d s i t), ?_, by simp [u'], ?_, by simp [u'], ?_⟩
    · simp only [u', ↓reduceIte]
      rcases le_total 0 (d s i t) with hge | hle
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), sub_zero]
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
    · simp only [u', ↓reduceIte]
      split_ifs with hge
      · rw [mul_one, max_eq_left hge, abs_of_nonneg hge]
      · push Not at hge; rw [mul_zero, max_eq_right hge.le]
    · simp only [u', ↓reduceIte]
      split_ifs with hge
      · rw [sub_self, mul_zero, max_eq_right (neg_nonpos.mpr hge)]
      · push Not at hge; rw [sub_zero, mul_one, max_eq_left (neg_nonneg.mpr hge.le), abs_of_neg hge]
  have hsplitSum : ∀ s i t,
      Optimization.IsDirectionalSplit |d s i t| (inventoryDiscrepancy P u' s i t)
        (∑ j, u'.deltaPos s i j t) (∑ j, u'.deltaNeg s i j t)
        (if 0 ≤ d s i t then 1 else 0) := fun s i t ↦ by
    rw [hdisc, hsumPos, hsumNeg]; simpa [u'] using hsplit0 s i t
  obtain ⟨hbal, hrow, htot⟩ := tight_slack_of_isDirectionalSplit (fun s i t ↦ |d s i t|)
    (fun s i t ↦ if 0 ≤ d s i t then 1 else 0) hsplitSum
  refine ⟨u', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun s i j t ↦ by dsimp [u']; split_ifs <;> [exact le_max_right _ _; exact le_rfl],
    fun s i j t ↦ by dsimp [u']; split_ifs <;> [exact le_max_right _ _; exact le_rfl],
    hbal, fun s i t ↦ ⟨if 0 ≤ d s i t then 1 else 0, hsplit0 s i t⟩, hrow, htot⟩

end InventoryBalance

end Papers.arxiv_2208_02926
