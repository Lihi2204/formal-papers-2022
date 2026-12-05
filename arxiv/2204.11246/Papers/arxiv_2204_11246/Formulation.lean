module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junesoo Shin, Yannick Werner, Jalal
   Kazempour, "Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility
   to Power Systems?", arXiv:2204.11246 (v1), https://arxiv.org/abs/2204.11246v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated Power and Natural Gas Formulation: Unidirectional and Bidirectional Flow Models

Formalization under standard Lean axioms of the exact co-optimization models, network structures,
Weymouth physics, intertemporal linepack dynamics, Big-$M$ bidirectional flow splitting, and nodal
conservation laws for an integrated electricity and natural gas network. Compiled-source
discrepancy theorems and concrete two-node counterexamples are formalized in
`Papers.arxiv_2204_11246.FormulationDiscrepancies`.

## Main declarations

- **Compact co-optimization program**: `CompactProgram`, `compactObjective`, `IsCompactFeasible`,
  `sInf_compactObjective_le_of_embed`, `sInf_compactFeasibleValues_le_of_embed`.
- **DC lossless power network**: `PowerNetwork`, `PowerSchedule`, `powerCost`, `IsPowerFeasible`,
  `convex_isPowerFeasible`, `powerFlow_antisymm`, `sum_bus_power_balance`.
- **Gas network and schedules**: `GasNetwork`, `underlyingGraph`, `IsOneWayOrientation`,
  `IntegratedNetwork`, `gasSupplyCost`, `totalOperationalCost`, `UnidirectionalGasSchedule`,
  `BidirectionalGasSchedule`.
- **Gas physics, linepack, Big-$M$ flow splitting, and nodal balances**:
  `IsSupplyPressureBounded`, `IsLiteralCompressorBounded`, `IsActiveCompressorBounded`,
  `IsCommonGasFeasible`, `weymouthFlow`, `IsWeymouthUni`, `IsLiteralWeymouthUni`, `IsWeymouthBi`,
  `IsLiteralWeymouthBi`, `weymouth_signed_sq_iff`, `weymouthFlow_pos_iff`,
  `weymouthFlow_neg_iff`, `weymouthFlow_eq_zero_iff`, `weymouthFlow_swap`, `prevLinepack`,
  `IsFlowUni`, `IsLinepackUni`, `linepackUni_telescope`, `IsFlowSplitBi`,
  `flowSplitBi_mul_eq_zero`, `flowSplitBi_qPos_eq_max`, `flowSplitBi_qNeg_eq_max`,
  `flowSplitBi_abs_eq_add`, `IsLinepackBi`, `linepackBi_telescope`, `IsLiteralGasBalanceUni`,
  `IsLiteralGasBalanceBi`, `netPipelineOutflowUni`, `IsGasBalanceUni`, `netPipelineOutflowBi`,
  `IsGasBalanceBi`, `sum_node_gasBalanceUni`, `sum_node_gasBalanceBi`, `uniCompactProgram`,
  `UnidirectionalGasSchedule.toBidirectional`, `toBidirectional_feasible`.

## Source correspondence

Corresponds to `2-Model.tex` and
`6-Appendix.tex` (Appendices A and B):
- Compact general co-optimization program: `\label{Section 2}`,
  `\label{compact1}`--`\label{compact6}`.
- Objective and DC lossless power network: `\label{Appendix:obj}`, `\label{LP:p1}`--`\label{LP:p7}`.
- Common gas network bounds: `\label{Common gas system constraints}`, `\label{g1}`--`\label{g3}`.
- Unidirectional gas flow, linepack, and balance: `\label{Unidirectional gas flow contraints}`,
  `\label{LP_gas_bal}`.
- Bidirectional gas flow, Big-$M$ splitting, linepack, and balance:
  `\label{Bidirectional gas flow contraints}`,
  `\label{MILP:q1}`--`\label{MILP:q7}`, `\label{MILP_gas_bal}`.

## Formalization Notes

Both literal source constraints (`IsLiteralGasBalanceUni`, `IsLiteralGasBalanceBi`,
`IsLiteralCompressorBounded`) and physically repaired constraints (`IsGasBalanceUni`,
`IsGasBalanceBi`, `IsActiveCompressorBounded`) are defined here; see
`Papers.arxiv_2204_11246.FormulationDiscrepancies` for the formal discrepancy theorems and
two-node counterexamples on `arXiv:2204.11246v1`.
-/

@[expose] public section

namespace Papers.arxiv_2204_11246

/-! ### 1. Compact Co-Optimization Program -/

/-- Abstract compact co-optimization program coupling a power decision vector in `X` and a gas
decision vector in `Y` via separable costs, sector constraints, and additive linking equations. -/
@[ext]
structure CompactProgram (X Y I_p E_p I_g E_g M : Type*) where
  /-- Power-sector operational cost functional. -/
  costPower : X → ℝ
  /-- Natural-gas-sector operational cost functional. -/
  costGas : Y → ℝ
  /-- Power-sector inequality constraint residuals (`≤ 0`). -/
  gPower : I_p → X → ℝ
  /-- Power-sector equality constraint residuals (`= 0`). -/
  hPower : E_p → X → ℝ
  /-- Natural-gas-sector inequality constraint residuals (`≤ 0`). -/
  gGas : I_g → Y → ℝ
  /-- Natural-gas-sector equality constraint residuals (`= 0`). -/
  hGas : E_g → Y → ℝ
  /-- Power-side contribution to the additive power-gas linking equations. -/
  ePower : M → X → ℝ
  /-- Gas-side contribution to the additive power-gas linking equations. -/
  fGas : M → Y → ℝ

section CompactSection
variable {X Y I_p E_p I_g E_g M : Type*} (P : CompactProgram X Y I_p E_p I_g E_g M)

/-- Total operational objective of a `CompactProgram` at `(x, y)`. -/
def compactObjective (x : X) (y : Y) : ℝ := P.costPower x + P.costGas y

lemma compactObjective_def (x : X) (y : Y) : compactObjective P x y = P.costPower x + P.costGas y :=
  rfl

@[simp, grind =]
lemma compactObjective_apply (x : X) (y : Y) :
    compactObjective P x y = P.costPower x + P.costGas y := rfl

/-- Joint feasibility of `(x, y)` for a `CompactProgram`: power inequalities and equalities,
gas inequalities and equalities, and additive power-gas linking equations. -/
def IsCompactFeasible (x : X) (y : Y) : Prop :=
  (∀ a : I_p, P.gPower a x ≤ 0) ∧ (∀ b : E_p, P.hPower b x = 0) ∧
    (∀ c : I_g, P.gGas c y ≤ 0) ∧ (∀ d : E_g, P.hGas d y = 0) ∧
    (∀ m : M, P.ePower m x + P.fGas m y = 0)

lemma isCompactFeasible_def (x : X) (y : Y) : IsCompactFeasible P x y =
    ((∀ a, P.gPower a x ≤ 0) ∧ (∀ b, P.hPower b x = 0) ∧ (∀ c, P.gGas c y ≤ 0) ∧
      (∀ d, P.hGas d y = 0) ∧ (∀ m, P.ePower m x + P.fGas m y = 0)) := rfl

@[simp, grind =]
lemma isCompactFeasible_iff (x : X) (y : Y) : IsCompactFeasible P x y ↔
    (∀ a, P.gPower a x ≤ 0) ∧ (∀ b, P.hPower b x = 0) ∧ (∀ c, P.gGas c y ≤ 0) ∧
      (∀ d, P.hGas d y = 0) ∧ (∀ m, P.ePower m x + P.fGas m y = 0) := Iff.rfl

/-- Objective-value set of feasible pairs for a `CompactProgram`. -/
def compactFeasibleValues : Set ℝ :=
  {v : ℝ | ∃ (x : X) (y : Y), IsCompactFeasible P x y ∧ compactObjective P x y = v}

lemma compactFeasibleValues_def : compactFeasibleValues P =
    {v : ℝ | ∃ (x : X) (y : Y), IsCompactFeasible P x y ∧ compactObjective P x y = v} := rfl

@[simp, grind =]
lemma mem_compactFeasibleValues_iff (v : ℝ) : v ∈ compactFeasibleValues P ↔
    ∃ (x : X) (y : Y), IsCompactFeasible P x y ∧ compactObjective P x y = v := Iff.rfl
end CompactSection

/-- Relaxation comparison for `CompactProgram`: a cost-preserving feasibility embedding `(x, y) ↦
(x, embed y)` into a bounded-below program `P₂` yields `sInf (compactFeasibleValues P₂) ≤
compactObjective P₁ x y` and nonemptiness of `compactFeasibleValues P₂`. -/
theorem sInf_compactObjective_le_of_embed
    {X Y₁ Y₂ I_p₁ E_p₁ I_g₁ E_g₁ M₁ I_p₂ E_p₂ I_g₂ E_g₂ M₂ : Type*}
    (P₁ : CompactProgram X Y₁ I_p₁ E_p₁ I_g₁ E_g₁ M₁)
    (P₂ : CompactProgram X Y₂ I_p₂ E_p₂ I_g₂ E_g₂ M₂) (embed : Y₁ → Y₂)
    (hFeas : ∀ x y, IsCompactFeasible P₁ x y → IsCompactFeasible P₂ x (embed y))
    (hCostPower : ∀ x, P₂.costPower x = P₁.costPower x)
    (hCostGas : ∀ y, P₂.costGas (embed y) = P₁.costGas y)
    (hBdd : BddBelow (compactFeasibleValues P₂)) {x : X} {y : Y₁} (hxy : IsCompactFeasible P₁ x y) :
    (compactFeasibleValues P₂).Nonempty ∧
      sInf (compactFeasibleValues P₂) ≤ compactObjective P₁ x y :=
  have hMem : compactObjective P₁ x y ∈ compactFeasibleValues P₂ :=
    ⟨x, embed y, hFeas x y hxy, by simp [hCostPower x, hCostGas y]⟩
  ⟨⟨compactObjective P₁ x y, hMem⟩, csInf_le hBdd hMem⟩

/-- Infimum monotonicity between two `CompactProgram` instances related by a cost-preserving
feasibility embedding `(x, y) ↦ (x, embed y)`. -/
theorem sInf_compactFeasibleValues_le_of_embed
    {X Y₁ Y₂ I_p₁ E_p₁ I_g₁ E_g₁ M₁ I_p₂ E_p₂ I_g₂ E_g₂ M₂ : Type*}
    (P₁ : CompactProgram X Y₁ I_p₁ E_p₁ I_g₁ E_g₁ M₁)
    (P₂ : CompactProgram X Y₂ I_p₂ E_p₂ I_g₂ E_g₂ M₂) (embed : Y₁ → Y₂)
    (hFeas : ∀ x y, IsCompactFeasible P₁ x y → IsCompactFeasible P₂ x (embed y))
    (hCostPower : ∀ x, P₂.costPower x = P₁.costPower x)
    (hCostGas : ∀ y, P₂.costGas (embed y) = P₁.costGas y)
    (hNonempty : (compactFeasibleValues P₁).Nonempty)
    (hBdd : BddBelow (compactFeasibleValues P₂)) :
    sInf (compactFeasibleValues P₂) ≤ sInf (compactFeasibleValues P₁) :=
  le_csInf hNonempty fun _ ⟨_, _, hxy, hEq⟩ ↦
    hEq ▸ (sInf_compactObjective_le_of_embed P₁ P₂ embed hFeas hCostPower hCostGas hBdd hxy).2

/-! ### 2. DC Lossless Power Network and Schedule -/

/-- Parameters and topology of a multi-period DC lossless electricity network over horizon `T`. -/
@[ext]
structure PowerNetwork (Bus Gen Wind ELoad : Type*) (T : ℕ) where
  /-- Subset of non-gas-fired power generators priced directly in the power objective. -/
  nonGFPP : Finset Gen
  /-- Directed transmission lines `(n, r)` of the electricity network. -/
  lines : Finset (Bus × Bus)
  /-- Generators connected to bus `n`. -/
  gensAtBus : Bus → Finset Gen
  /-- Wind farms connected to bus `n`. -/
  windsAtBus : Bus → Finset Wind
  /-- Electricity loads located at bus `n`. -/
  eLoadsAtBus : Bus → Finset ELoad
  /-- Predicate identifying reference (slack) buses with zero voltage angle. -/
  isRefBus : Bus → Prop
  /-- Marginal production cost of non-GFPP generator `i`. -/
  costGen : Gen → ℝ
  /-- Upper generation capacity of generator `i`. -/
  pMax : Gen → ℝ
  /-- Forecast available wind power for wind farm `j` at period `t`. -/
  windForecast : Wind → Fin T → ℝ
  /-- Series susceptance of transmission line `(n, r)`. -/
  susceptance : Bus × Bus → ℝ
  /-- Thermal flow capacity of transmission line `(n, r)`. -/
  lineCap : Bus × Bus → ℝ
  /-- Inelastic electricity demand of load `l` at period `t`. -/
  elecDemand : ELoad → Fin T → ℝ

/-- Multi-period dispatch, voltage-angle, and branch-flow schedule for a DC power network. -/
@[ext]
structure PowerSchedule (Bus Gen Wind : Type*) (T : ℕ) where
  /-- Power dispatch of generator `i` at period `t`. -/
  p : Gen → Fin T → ℝ
  /-- Dispatched wind generation of wind farm `j` at period `t`. -/
  w : Wind → Fin T → ℝ
  /-- Nodal voltage phase angle at bus `n` and period `t`. -/
  theta : Bus → Fin T → ℝ
  /-- Active power flow on directed transmission line `e` at period `t`. -/
  f : Bus × Bus → Fin T → ℝ

namespace PowerSchedule
section VectorSpace
variable {Bus Gen Wind : Type*} {T : ℕ} (a b : PowerSchedule Bus Gen Wind T) (c : ℝ)

instance : Zero (PowerSchedule Bus Gen Wind T) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (PowerSchedule Bus Gen Wind T) :=
  ⟨fun a b ↦ ⟨a.p + b.p, a.w + b.w, a.theta + b.theta, a.f + b.f⟩⟩
instance : Neg (PowerSchedule Bus Gen Wind T) := ⟨fun a ↦ ⟨-a.p, -a.w, -a.theta, -a.f⟩⟩
instance : Sub (PowerSchedule Bus Gen Wind T) :=
  ⟨fun a b ↦ ⟨a.p - b.p, a.w - b.w, a.theta - b.theta, a.f - b.f⟩⟩
instance : SMul ℕ (PowerSchedule Bus Gen Wind T) :=
  ⟨fun n a ↦ ⟨n • a.p, n • a.w, n • a.theta, n • a.f⟩⟩
instance : SMul ℤ (PowerSchedule Bus Gen Wind T) :=
  ⟨fun n a ↦ ⟨n • a.p, n • a.w, n • a.theta, n • a.f⟩⟩
instance : SMul ℝ (PowerSchedule Bus Gen Wind T) :=
  ⟨fun c a ↦ ⟨c • a.p, c • a.w, c • a.theta, c • a.f⟩⟩
@[simp, grind =] lemma add_p : (a + b).p = a.p + b.p := rfl
@[simp, grind =] lemma add_w : (a + b).w = a.w + b.w := rfl
@[simp, grind =] lemma add_theta : (a + b).theta = a.theta + b.theta := rfl
@[simp, grind =] lemma add_f : (a + b).f = a.f + b.f := rfl
@[simp, grind =] lemma smul_p : (c • a).p = c • a.p := rfl
@[simp, grind =] lemma smul_w : (c • a).w = c • a.w := rfl
@[simp, grind =] lemma smul_theta : (c • a).theta = c • a.theta := rfl
@[simp, grind =] lemma smul_f : (c • a).f = c • a.f := rfl

lemma toProd_injective : Function.Injective
    (fun s : PowerSchedule Bus Gen Wind T ↦ (s.p, s.w, s.theta, s.f)) :=
  fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> simp [h]

instance : AddCommGroup (PowerSchedule Bus Gen Wind T) :=
  toProd_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (PowerSchedule Bus Gen Wind T) :=
  toProd_injective.module ℝ ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
end VectorSpace
end PowerSchedule

section PowerSection
variable {Bus Gen Wind ELoad : Type*} {T : ℕ}

/-- Total production cost of non-GFPP power generators over the planning horizon `T`. -/
def powerCost (net : PowerNetwork Bus Gen Wind ELoad T) (s : PowerSchedule Bus Gen Wind T) : ℝ :=
  ∑ t : Fin T, ∑ i ∈ net.nonGFPP, net.costGen i * s.p i t
lemma powerCost_def (net : PowerNetwork Bus Gen Wind ELoad T) (s : PowerSchedule Bus Gen Wind T) :
    powerCost net s = ∑ t : Fin T, ∑ i ∈ net.nonGFPP, net.costGen i * s.p i t := rfl
@[simp, grind =] lemma powerCost_apply (net : PowerNetwork Bus Gen Wind ELoad T)
    (s : PowerSchedule Bus Gen Wind T) :
    powerCost net s = ∑ t : Fin T, ∑ i ∈ net.nonGFPP, net.costGen i * s.p i t := rfl

/-- Feasibility of a `PowerSchedule` under the linearized lossless DC power flow equations:
generator and wind bounds, susceptance-angle flow law, thermal line limits, voltage angle bounds,
reference-bus angle pinning, and nodal power balance at every bus and time period. -/
def IsPowerFeasible [DecidableEq Bus] (net : PowerNetwork Bus Gen Wind ELoad T)
    (s : PowerSchedule Bus Gen Wind T) : Prop :=
  (∀ (i : Gen) (t : Fin T), 0 ≤ s.p i t ∧ s.p i t ≤ net.pMax i) ∧
    (∀ (j : Wind) (t : Fin T), 0 ≤ s.w j t ∧ s.w j t ≤ net.windForecast j t) ∧
    (∀ e ∈ net.lines, ∀ t : Fin T, s.f e t = net.susceptance e * (s.theta e.1 t - s.theta e.2 t)) ∧
    (∀ e ∈ net.lines, ∀ t : Fin T, -net.lineCap e ≤ s.f e t ∧ s.f e t ≤ net.lineCap e) ∧
    (∀ (n : Bus) (t : Fin T), -Real.pi ≤ s.theta n t ∧ s.theta n t ≤ Real.pi) ∧
    (∀ n : Bus, net.isRefBus n → ∀ t : Fin T, s.theta n t = 0) ∧
    (∀ (n : Bus) (t : Fin T), (∑ i ∈ net.gensAtBus n, s.p i t) +
        (∑ j ∈ net.windsAtBus n, s.w j t) - (∑ e ∈ net.lines with e.1 = n, s.f e t) =
      ∑ l ∈ net.eLoadsAtBus n, net.elecDemand l t)
lemma isPowerFeasible_def [DecidableEq Bus] (net : PowerNetwork Bus Gen Wind ELoad T)
    (s : PowerSchedule Bus Gen Wind T) : IsPowerFeasible net s =
      ((∀ i t, 0 ≤ s.p i t ∧ s.p i t ≤ net.pMax i) ∧
        (∀ j t, 0 ≤ s.w j t ∧ s.w j t ≤ net.windForecast j t) ∧
        (∀ e ∈ net.lines, ∀ t, s.f e t = net.susceptance e * (s.theta e.1 t - s.theta e.2 t)) ∧
        (∀ e ∈ net.lines, ∀ t, -net.lineCap e ≤ s.f e t ∧ s.f e t ≤ net.lineCap e) ∧
        (∀ n t, -Real.pi ≤ s.theta n t ∧ s.theta n t ≤ Real.pi) ∧
        (∀ n, net.isRefBus n → ∀ t, s.theta n t = 0) ∧
        (∀ n t, (∑ i ∈ net.gensAtBus n, s.p i t) + (∑ j ∈ net.windsAtBus n, s.w j t) -
            (∑ e ∈ net.lines with e.1 = n, s.f e t) =
          ∑ l ∈ net.eLoadsAtBus n, net.elecDemand l t)) := rfl
@[simp, grind =] lemma isPowerFeasible_iff [DecidableEq Bus]
    (net : PowerNetwork Bus Gen Wind ELoad T) (s : PowerSchedule Bus Gen Wind T) :
    IsPowerFeasible net s ↔
      (∀ i t, 0 ≤ s.p i t ∧ s.p i t ≤ net.pMax i) ∧
        (∀ j t, 0 ≤ s.w j t ∧ s.w j t ≤ net.windForecast j t) ∧
        (∀ e ∈ net.lines, ∀ t, s.f e t = net.susceptance e * (s.theta e.1 t - s.theta e.2 t)) ∧
        (∀ e ∈ net.lines, ∀ t, -net.lineCap e ≤ s.f e t ∧ s.f e t ≤ net.lineCap e) ∧
        (∀ n t, -Real.pi ≤ s.theta n t ∧ s.theta n t ≤ Real.pi) ∧
        (∀ n, net.isRefBus n → ∀ t, s.theta n t = 0) ∧
        (∀ n t, (∑ i ∈ net.gensAtBus n, s.p i t) + (∑ j ∈ net.windsAtBus n, s.w j t) -
            (∑ e ∈ net.lines with e.1 = n, s.f e t) =
          ∑ l ∈ net.eLoadsAtBus n, net.elecDemand l t) := Iff.rfl

/-- The set of DC-feasible power schedules is convex over `ℝ`. -/
theorem convex_isPowerFeasible [DecidableEq Bus] (net : PowerNetwork Bus Gen Wind ELoad T) :
    Convex ℝ {s : PowerSchedule Bus Gen Wind T | IsPowerFeasible net s} := by
  rintro s₁ ⟨hp₁, hw₁, hf₁, hcap₁, hth₁, href₁, hbal₁⟩
    s₂ ⟨hp₂, hw₂, hf₂, hcap₂, hth₂, href₂, hbal₂⟩ a b ha hb hab
  refine ⟨fun i t ↦ ?_, fun j t ↦ ?_, fun e he t ↦ ?_, fun e he t ↦ ?_, fun n t ↦ ?_,
    fun n hn t ↦ by simp [href₁ n hn t, href₂ n hn t], fun n t ↦ ?_⟩
  · obtain ⟨h10, h1m⟩ := hp₁ i t; obtain ⟨h20, h2m⟩ := hp₂ i t
    simp only [PowerSchedule.add_p, PowerSchedule.smul_p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨h10, h1m⟩ := hw₁ j t; obtain ⟨h20, h2m⟩ := hw₂ j t
    simp only [PowerSchedule.add_w, PowerSchedule.smul_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [PowerSchedule.add_f, PowerSchedule.smul_f, PowerSchedule.add_theta,
      PowerSchedule.smul_theta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁ e he t, hf₂ e he t]
    ring
  · obtain ⟨h10, h1m⟩ := hcap₁ e he t; obtain ⟨h20, h2m⟩ := hcap₂ e he t
    simp only [PowerSchedule.add_f, PowerSchedule.smul_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨h10, h1m⟩ := hth₁ n t; obtain ⟨h20, h2m⟩ := hth₂ n t
    simp only [PowerSchedule.add_theta, PowerSchedule.smul_theta, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [PowerSchedule.add_p, PowerSchedule.smul_p, PowerSchedule.add_w,
      PowerSchedule.smul_w, PowerSchedule.add_f, PowerSchedule.smul_f, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination a * hbal₁ n t + b * hbal₂ n t +
      hab * (∑ l ∈ net.eLoadsAtBus n, net.elecDemand l t)

/-- Antisymmetry of DC branch power flow along reverse-oriented line pairs with symmetric
susceptance. -/
theorem powerFlow_antisymm [DecidableEq Bus] {net : PowerNetwork Bus Gen Wind ELoad T}
    {s : PowerSchedule Bus Gen Wind T} (hs : IsPowerFeasible net s) {n r : Bus}
    (hnr : (n, r) ∈ net.lines) (hrn : (r, n) ∈ net.lines)
    (hB : net.susceptance (r, n) = net.susceptance (n, r)) (t : Fin T) :
    s.f (r, n) t = -s.f (n, r) t := by
  rw [hs.2.2.1 (r, n) hrn t, hs.2.2.1 (n, r) hnr t, hB]; ring

/-- On a finite bus set with symmetric directed line set and symmetric susceptance, the sum over
all buses of outgoing DC branch flows vanishes identically at every period `t`. -/
theorem sum_bus_outgoing_powerFlow_eq_zero [DecidableEq Bus] [Fintype Bus]
    {net : PowerNetwork Bus Gen Wind ELoad T} {s : PowerSchedule Bus Gen Wind T}
    (hs : IsPowerFeasible net s)
    (hSymm : ∀ n r : Bus, (n, r) ∈ net.lines ↔ (r, n) ∈ net.lines)
    (hB : ∀ n r : Bus, net.susceptance (r, n) = net.susceptance (n, r)) (t : Fin T) :
    ∑ n : Bus, ∑ e ∈ net.lines with e.1 = n, s.f e t = 0 := by
  have hCollapse :
      (∑ n : Bus, ∑ e ∈ net.lines with e.1 = n, s.f e t) = ∑ e ∈ net.lines, s.f e t := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext e; simp
    · intro x _ y _ hxy
      refine Finset.disjoint_left.mpr fun e hex hey ↦ ?_
      simp only [Finset.mem_filter] at hex hey; exact hxy (hex.2.symm.trans hey.2)
  rw [hCollapse]
  have hSwap : (∑ e ∈ net.lines, s.f e t) = ∑ e ∈ net.lines, -s.f e t := by
    refine Finset.sum_bij (fun e _ ↦ e.swap) (fun e he ↦ (hSymm e.1 e.2).mp he)
      (fun _ _ _ _ hEq ↦ Prod.swap_injective hEq)
      (fun e he ↦ ⟨e.swap, (hSymm e.2 e.1).mpr he, Prod.swap_swap e⟩) ?_
    rintro ⟨n, r⟩ he; exact powerFlow_antisymm hs ((hSymm n r).mp he) he (hB r n) t
  rw [Finset.sum_neg_distrib] at hSwap; linarith

/-- Global lossless power balance: summing nodal DC balance across a finite bus set with symmetric
lines and susceptances cancels all branch flows and equates total generation plus wind dispatch to
total electricity demand at every time period `t`. -/
theorem sum_bus_power_balance [DecidableEq Bus] [Fintype Bus]
    {net : PowerNetwork Bus Gen Wind ELoad T} {s : PowerSchedule Bus Gen Wind T}
    (hs : IsPowerFeasible net s)
    (hSymm : ∀ n r : Bus, (n, r) ∈ net.lines ↔ (r, n) ∈ net.lines)
    (hB : ∀ n r : Bus, net.susceptance (r, n) = net.susceptance (n, r)) (t : Fin T) :
    (∑ n : Bus, ((∑ i ∈ net.gensAtBus n, s.p i t) + (∑ j ∈ net.windsAtBus n, s.w j t))) =
      ∑ n : Bus, ∑ l ∈ net.eLoadsAtBus n, net.elecDemand l t := by
  have hSumBal : ∑ n : Bus, ((∑ i ∈ net.gensAtBus n, s.p i t) + (∑ j ∈ net.windsAtBus n, s.w j t) -
        (∑ e ∈ net.lines with e.1 = n, s.f e t)) =
      ∑ n : Bus, ∑ l ∈ net.eLoadsAtBus n, net.elecDemand l t :=
    Finset.sum_congr rfl fun n _ ↦ hs.2.2.2.2.2.2 n t
  rwa [Finset.sum_sub_distrib, sum_bus_outgoing_powerFlow_eq_zero hs hSymm hB t, sub_zero]
    at hSumBal
end PowerSection

/-! ### 3. Natural Gas Network, Underlying Graph, and Schedules -/

/-- Parameters and topology of a multi-period natural gas pipeline network over horizon `T`,
coupled to power-sector gas-fired power plants indexed by `Gen`. -/
@[ext]
structure GasNetwork (GNode GSupp GLoad Gen : Type*) (T : ℕ) where
  /-- Directed gas pipelines `(m, u)` in the natural gas network. -/
  pipelines : Finset (GNode × GNode)
  /-- Natural gas suppliers connected to node `m`. -/
  suppsAtNode : GNode → Finset GSupp
  /-- Gas-fired power plants withdrawing fuel at gas node `m`. -/
  gfppsAtNode : GNode → Finset Gen
  /-- Non-power natural gas loads located at gas node `m`. -/
  gLoadsAtNode : GNode → Finset GLoad
  /-- Unit supply cost of gas supplier `k`. -/
  costSupp : GSupp → ℝ
  /-- Maximum supply capacity of gas supplier `k`. -/
  gMax : GSupp → ℝ
  /-- Minimum allowable gas pressure at node `m`. -/
  prMin : GNode → ℝ
  /-- Maximum allowable gas pressure at node `m`. -/
  prMax : GNode → ℝ
  /-- Compressor boost ratio on pipeline `e` (`1` on passive pipelines). -/
  gamma : GNode × GNode → ℝ
  /-- Steady-state Weymouth flow constant on pipeline `e`. -/
  weymouthConst : GNode × GNode → ℝ
  /-- Average-pressure linepack proportionality constant on pipeline `e`. -/
  linepackConst : GNode × GNode → ℝ
  /-- Initial (and minimum terminal) linepack inventory on pipeline `e`. -/
  initLinepack : GNode × GNode → ℝ
  /-- Power-to-gas fuel conversion factor of gas-fired generator `i`. -/
  convFactor : Gen → ℝ
  /-- Inelastic natural gas demand of load `d` at period `t`. -/
  gasDemand : GLoad → Fin T → ℝ

/-- Undirected `SimpleGraph` underlying a finite set `Z` of directed pipelines on `GNode`,
excluding self-loops and symmetrizing edge membership. -/
def underlyingGraph {GNode : Type*} (Z : Finset (GNode × GNode)) : SimpleGraph GNode where
  Adj m u := m ≠ u ∧ ((m, u) ∈ Z ∨ (u, m) ∈ Z)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma underlyingGraph_def {GNode : Type*} (Z : Finset (GNode × GNode)) (m u : GNode) :
    (underlyingGraph Z).Adj m u = (m ≠ u ∧ ((m, u) ∈ Z ∨ (u, m) ∈ Z)) := rfl

@[simp, grind =]
lemma underlyingGraph_adj {GNode : Type*} (Z : Finset (GNode × GNode))
    (m u : GNode) : (underlyingGraph Z).Adj m u ↔ m ≠ u ∧ ((m, u) ∈ Z ∨ (u, m) ∈ Z) := Iff.rfl

/-- A pipeline set `Z` is a one-way orientation if it contains no self-loops and at most one
orientation between any pair of distinct gas nodes. -/
def IsOneWayOrientation {GNode : Type*} (Z : Finset (GNode × GNode)) : Prop :=
  (∀ e ∈ Z, e.1 ≠ e.2) ∧ ∀ m u : GNode, (m, u) ∈ Z → (u, m) ∉ Z

lemma isOneWayOrientation_def {GNode : Type*} (Z : Finset (GNode × GNode)) :
    IsOneWayOrientation Z = ((∀ e ∈ Z, e.1 ≠ e.2) ∧ ∀ m u : GNode, (m, u) ∈ Z → (u, m) ∉ Z) := rfl

@[simp, grind =]
lemma isOneWayOrientation_iff {GNode : Type*} (Z : Finset (GNode × GNode)) :
    IsOneWayOrientation Z ↔ (∀ e ∈ Z, e.1 ≠ e.2) ∧ ∀ m u : GNode, (m, u) ∈ Z → (u, m) ∉ Z := Iff.rfl

lemma IsOneWayOrientation.swap_notMem {GNode : Type*} {Z : Finset (GNode × GNode)}
    (hZ : IsOneWayOrientation Z) {e : GNode × GNode} (he : e ∈ Z) : e.swap ∉ Z := hZ.2 e.1 e.2 he

/-- Coupled electricity and natural gas networks sharing generator index type `Gen` and planning
horizon `T`. -/
@[ext]
structure IntegratedNetwork (Bus Gen Wind ELoad GNode GSupp GLoad : Type*) (T : ℕ) where
  /-- DC lossless electricity network subsystem. -/
  power : PowerNetwork Bus Gen Wind ELoad T
  /-- Natural gas pipeline network subsystem. -/
  gas : GasNetwork GNode GSupp GLoad Gen T

/-- Total gas supply cost across all gas suppliers and time periods. -/
def gasSupplyCost {GNode GSupp GLoad Gen : Type*} [Fintype GSupp] {T : ℕ}
    (net : GasNetwork GNode GSupp GLoad Gen T) (g : GSupp → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ k : GSupp, net.costSupp k * g k t

lemma gasSupplyCost_def {GNode GSupp GLoad Gen : Type*} [Fintype GSupp] {T : ℕ}
    (net : GasNetwork GNode GSupp GLoad Gen T) (g : GSupp → Fin T → ℝ) :
    gasSupplyCost net g = ∑ t : Fin T, ∑ k : GSupp, net.costSupp k * g k t := rfl

@[simp, grind =]
lemma gasSupplyCost_apply {GNode GSupp GLoad Gen : Type*} [Fintype GSupp] {T : ℕ}
    (net : GasNetwork GNode GSupp GLoad Gen T) (g : GSupp → Fin T → ℝ) :
    gasSupplyCost net g = ∑ t : Fin T, ∑ k : GSupp, net.costSupp k * g k t := rfl

/-- Total integrated operational cost combining non-GFPP electricity generation cost and natural
gas supply cost over the planning horizon `T`. -/
def totalOperationalCost {Bus Gen Wind ELoad GNode GSupp GLoad : Type*} [Fintype GSupp] {T : ℕ}
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) (g : GSupp → Fin T → ℝ) : ℝ :=
  powerCost net.power sp + gasSupplyCost net.gas g

lemma totalOperationalCost_def {Bus Gen Wind ELoad GNode GSupp GLoad : Type*}
    [Fintype GSupp] {T : ℕ} (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) (g : GSupp → Fin T → ℝ) :
    totalOperationalCost net sp g = powerCost net.power sp + gasSupplyCost net.gas g := rfl

@[simp, grind =]
lemma totalOperationalCost_apply {Bus Gen Wind ELoad GNode GSupp GLoad : Type*}
    [Fintype GSupp] {T : ℕ} (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) (g : GSupp → Fin T → ℝ) :
    totalOperationalCost net sp g = powerCost net.power sp + gasSupplyCost net.gas g := rfl

/-- Gas-sector primal variable schedule for the unidirectional gas flow model. -/
@[ext]
structure UnidirectionalGasSchedule (GNode GSupp : Type*) (T : ℕ) where
  /-- Gas supplier dispatch at supplier `k` and period `t`. -/
  g : GSupp → Fin T → ℝ
  /-- Nodal gas pressure at node `m` and period `t`. -/
  pr : GNode → Fin T → ℝ
  /-- Pipeline linepack mass on pipeline `e` at period `t`. -/
  h : GNode × GNode → Fin T → ℝ
  /-- Average pipeline gas flow rate on pipeline `e` at period `t`. -/
  q : GNode × GNode → Fin T → ℝ
  /-- Pipeline gas inflow rate at the sending end of `e` at period `t`. -/
  qIn : GNode × GNode → Fin T → ℝ
  /-- Pipeline gas outflow rate at the receiving end of `e` at period `t`. -/
  qOut : GNode × GNode → Fin T → ℝ

namespace UnidirectionalGasSchedule
section VectorSpace
variable {GNode GSupp : Type*} {T : ℕ} (a b : UnidirectionalGasSchedule GNode GSupp T) (c : ℝ)

/-- Pointwise zero unidirectional gas schedule. -/
instance : Zero (UnidirectionalGasSchedule GNode GSupp T) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Pointwise addition of unidirectional gas schedules. -/
instance : Add (UnidirectionalGasSchedule GNode GSupp T) :=
  ⟨fun a b ↦ ⟨a.g + b.g, a.pr + b.pr, a.h + b.h, a.q + b.q, a.qIn + b.qIn, a.qOut + b.qOut⟩⟩

/-- Pointwise negation of a unidirectional gas schedule. -/
instance : Neg (UnidirectionalGasSchedule GNode GSupp T) :=
  ⟨fun a ↦ ⟨-a.g, -a.pr, -a.h, -a.q, -a.qIn, -a.qOut⟩⟩

/-- Pointwise subtraction of unidirectional gas schedules. -/
instance : Sub (UnidirectionalGasSchedule GNode GSupp T) :=
  ⟨fun a b ↦ ⟨a.g - b.g, a.pr - b.pr, a.h - b.h, a.q - b.q, a.qIn - b.qIn, a.qOut - b.qOut⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on unidirectional gas schedules. -/
instance : SMul ℕ (UnidirectionalGasSchedule GNode GSupp T) :=
  ⟨fun n a ↦ ⟨n • a.g, n • a.pr, n • a.h, n • a.q, n • a.qIn, n • a.qOut⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on unidirectional gas schedules. -/
instance : SMul ℤ (UnidirectionalGasSchedule GNode GSupp T) :=
  ⟨fun n a ↦ ⟨n • a.g, n • a.pr, n • a.h, n • a.q, n • a.qIn, n • a.qOut⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on unidirectional gas schedules. -/
instance : SMul ℝ (UnidirectionalGasSchedule GNode GSupp T) :=
  ⟨fun c a ↦ ⟨c • a.g, c • a.pr, c • a.h, c • a.q, c • a.qIn, c • a.qOut⟩⟩

@[simp, grind =] lemma add_g : (a + b).g = a.g + b.g := rfl
@[simp, grind =] lemma add_pr : (a + b).pr = a.pr + b.pr := rfl
@[simp, grind =] lemma add_h : (a + b).h = a.h + b.h := rfl
@[simp, grind =] lemma add_q : (a + b).q = a.q + b.q := rfl
@[simp, grind =] lemma add_qIn : (a + b).qIn = a.qIn + b.qIn := rfl
@[simp, grind =] lemma add_qOut : (a + b).qOut = a.qOut + b.qOut := rfl
@[simp, grind =] lemma smul_g : (c • a).g = c • a.g := rfl
@[simp, grind =] lemma smul_pr : (c • a).pr = c • a.pr := rfl
@[simp, grind =] lemma smul_h : (c • a).h = c • a.h := rfl
@[simp, grind =] lemma smul_q : (c • a).q = c • a.q := rfl
@[simp, grind =] lemma smul_qIn : (c • a).qIn = c • a.qIn := rfl
@[simp, grind =] lemma smul_qOut : (c • a).qOut = c • a.qOut := rfl

lemma toProd_injective : Function.Injective
    (fun s : UnidirectionalGasSchedule GNode GSupp T ↦ (s.g, s.pr, s.h, s.q, s.qIn, s.qOut)) :=
  fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> simp [h]

/-- Pointwise additive commutative group structure on unidirectional gas schedules. -/
instance : AddCommGroup (UnidirectionalGasSchedule GNode GSupp T) :=
  toProd_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real vector-space structure on unidirectional gas schedules. -/
instance : Module ℝ (UnidirectionalGasSchedule GNode GSupp T) :=
  toProd_injective.module ℝ ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
end VectorSpace
end UnidirectionalGasSchedule

/-- Gas-sector primal variable schedule for the exact bidirectional gas flow model, including
nonnegative directional flow components `qPos, qNeg` and binary flow-direction indicators `y`.
For a one-way pipeline `(m, u) ∈ Z`, `qIn (m, u) t` and `qOut (m, u) t` store the forward in- and
outflows while `qIn (u, m) t` and `qOut (u, m) t` store the reverse in- and outflows. -/
@[ext]
structure BidirectionalGasSchedule (GNode GSupp : Type*) (T : ℕ) where
  /-- Gas supplier dispatch at supplier `k` and period `t`. -/
  g : GSupp → Fin T → ℝ
  /-- Nodal gas pressure at node `m` and period `t`. -/
  pr : GNode → Fin T → ℝ
  /-- Pipeline linepack mass on pipeline `e` at period `t`. -/
  h : GNode × GNode → Fin T → ℝ
  /-- Signed pipeline gas flow rate on pipeline `e` at period `t`. -/
  q : GNode × GNode → Fin T → ℝ
  /-- Nonnegative forward gas flow component on pipeline `e` at period `t`. -/
  qPos : GNode × GNode → Fin T → ℝ
  /-- Nonnegative reverse gas flow component on pipeline `e` at period `t`. -/
  qNeg : GNode × GNode → Fin T → ℝ
  /-- Directed gas inflow rate at `(m, u)` and period `t`. -/
  qIn : GNode × GNode → Fin T → ℝ
  /-- Directed gas outflow rate at `(m, u)` and period `t`. -/
  qOut : GNode × GNode → Fin T → ℝ
  /-- Binary flow-direction indicator (`1` forward, `0` reverse) on pipeline `e` at period `t`. -/
  y : GNode × GNode → Fin T → ℝ

section BiToUni
variable {GNode GSupp : Type*} {T : ℕ} (s : BidirectionalGasSchedule GNode GSupp T)

/-- Projection of a `BidirectionalGasSchedule` onto its underlying continuous unidirectional
fields `(g, pr, h, q, qIn, qOut)`. -/
def BidirectionalGasSchedule.toUnidirectional : UnidirectionalGasSchedule GNode GSupp T :=
  ⟨s.g, s.pr, s.h, s.q, s.qIn, s.qOut⟩
lemma BidirectionalGasSchedule.toUnidirectional_def :
    s.toUnidirectional = ⟨s.g, s.pr, s.h, s.q, s.qIn, s.qOut⟩ := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toUnidirectional_g :
    s.toUnidirectional.g = s.g := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toUnidirectional_pr :
    s.toUnidirectional.pr = s.pr := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toUnidirectional_h :
    s.toUnidirectional.h = s.h := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toUnidirectional_q :
    s.toUnidirectional.q = s.q := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toUnidirectional_qIn :
    s.toUnidirectional.qIn = s.qIn := rfl
@[simp, grind =] lemma BidirectionalGasSchedule.toUnidirectional_qOut :
    s.toUnidirectional.qOut = s.qOut := rfl
end BiToUni

/-! ### 4. Common Gas Bounds, Exact Weymouth Physics, Linepack, and Flow Splitting -/

section GasPhysicsAndLinepack
variable {GNode GSupp GLoad Gen : Type*} {T : ℕ} (net : GasNetwork GNode GSupp GLoad Gen T)

/-- Box bounds on gas supplier dispatch `g` and nodal gas pressure `pr`. -/
def IsSupplyPressureBounded (g : GSupp → Fin T → ℝ) (pr : GNode → Fin T → ℝ) : Prop :=
  (∀ (k : GSupp) (t : Fin T), 0 ≤ g k t ∧ g k t ≤ net.gMax k) ∧
    (∀ (m : GNode) (t : Fin T), net.prMin m ≤ pr m t ∧ pr m t ≤ net.prMax m)
lemma isSupplyPressureBounded_def (g : GSupp → Fin T → ℝ) (pr : GNode → Fin T → ℝ) :
    IsSupplyPressureBounded net g pr = ((∀ k t, 0 ≤ g k t ∧ g k t ≤ net.gMax k) ∧
      (∀ m t, net.prMin m ≤ pr m t ∧ pr m t ≤ net.prMax m)) := rfl
@[simp, grind =] lemma isSupplyPressureBounded_iff (g : GSupp → Fin T → ℝ)
    (pr : GNode → Fin T → ℝ) : IsSupplyPressureBounded net g pr ↔
      (∀ k t, 0 ≤ g k t ∧ g k t ≤ net.gMax k) ∧
        (∀ m t, net.prMin m ≤ pr m t ∧ pr m t ≤ net.prMax m) := Iff.rfl

/-- Literal compressor-ratio bound `pr u t ≤ Γ_{m, u} * pr m t` on all `e ∈ net.pipelines`. -/
def IsLiteralCompressorBounded (pr : GNode → Fin T → ℝ) : Prop :=
  ∀ e ∈ net.pipelines, ∀ t : Fin T, pr e.2 t ≤ net.gamma e * pr e.1 t
lemma isLiteralCompressorBounded_def (pr : GNode → Fin T → ℝ) :
    IsLiteralCompressorBounded net pr =
      (∀ e ∈ net.pipelines, ∀ t : Fin T, pr e.2 t ≤ net.gamma e * pr e.1 t) := rfl
@[simp, grind =] lemma isLiteralCompressorBounded_iff (pr : GNode → Fin T → ℝ) :
    IsLiteralCompressorBounded net pr ↔
      ∀ e ∈ net.pipelines, ∀ t : Fin T, pr e.2 t ≤ net.gamma e * pr e.1 t := Iff.rfl

/-- Active compressor-ratio bound `pr u t ≤ Γ_{m, u} * pr m t` restricted to `net.gamma e ≠ 1`. -/
def IsActiveCompressorBounded (pr : GNode → Fin T → ℝ) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e ≠ 1 → ∀ t : Fin T, pr e.2 t ≤ net.gamma e * pr e.1 t
lemma isActiveCompressorBounded_def (pr : GNode → Fin T → ℝ) :
    IsActiveCompressorBounded net pr =
      (∀ e ∈ net.pipelines, net.gamma e ≠ 1 → ∀ t : Fin T, pr e.2 t ≤ net.gamma e * pr e.1 t) := rfl
@[simp, grind =] lemma isActiveCompressorBounded_iff (pr : GNode → Fin T → ℝ) :
    IsActiveCompressorBounded net pr ↔
      ∀ e ∈ net.pipelines, net.gamma e ≠ 1 → ∀ t : Fin T, pr e.2 t ≤ net.gamma e * pr e.1 t :=
  Iff.rfl
lemma IsLiteralCompressorBounded.toActive {net : GasNetwork GNode GSupp GLoad Gen T}
    {pr : GNode → Fin T → ℝ} (h : IsLiteralCompressorBounded net pr) :
    IsActiveCompressorBounded net pr := fun e he _ t ↦ h e he t

/-- Combined literal common gas network bounds: supply/pressure box bounds and literal compressor
inequalities across all pipelines. -/
def IsCommonGasFeasible (g : GSupp → Fin T → ℝ) (pr : GNode → Fin T → ℝ) : Prop :=
  IsSupplyPressureBounded net g pr ∧ IsLiteralCompressorBounded net pr
lemma isCommonGasFeasible_def (g : GSupp → Fin T → ℝ) (pr : GNode → Fin T → ℝ) :
    IsCommonGasFeasible net g pr =
      (IsSupplyPressureBounded net g pr ∧ IsLiteralCompressorBounded net pr) := rfl
@[simp, grind =] lemma isCommonGasFeasible_iff (g : GSupp → Fin T → ℝ) (pr : GNode → Fin T → ℝ) :
    IsCommonGasFeasible net g pr ↔
      IsSupplyPressureBounded net g pr ∧ IsLiteralCompressorBounded net pr := Iff.rfl

/-- Unidirectional steady-state Weymouth equation on passive pipelines (`net.gamma e = 1`). -/
def IsWeymouthUni (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
    s.q e t ^ 2 = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)
lemma isWeymouthUni_def (s : UnidirectionalGasSchedule GNode GSupp T) : IsWeymouthUni net s =
    (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      s.q e t ^ 2 = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)) := rfl
@[simp, grind =] lemma isWeymouthUni_iff (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthUni net s ↔ ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      s.q e t ^ 2 = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2) := Iff.rfl

/-- Literal unidirectional Weymouth equation quantified over all `e ∈ net.pipelines`. -/
def IsLiteralWeymouthUni (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, ∀ t : Fin T,
    s.q e t ^ 2 = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)
lemma isLiteralWeymouthUni_def (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthUni net s = (∀ e ∈ net.pipelines, ∀ t : Fin T,
      s.q e t ^ 2 = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)) := rfl
@[simp, grind =] lemma isLiteralWeymouthUni_iff (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthUni net s ↔ ∀ e ∈ net.pipelines, ∀ t : Fin T,
      s.q e t ^ 2 = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2) := Iff.rfl

/-- Signed bidirectional Weymouth equation `q * |q| = K^2 * (pr_m^2 - pr_u^2)` on passive pipelines
(`net.gamma e = 1`). -/
def IsWeymouthBi (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
    s.q e t * |s.q e t| = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)
lemma isWeymouthBi_def (s : BidirectionalGasSchedule GNode GSupp T) : IsWeymouthBi net s =
    (∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      s.q e t * |s.q e t| = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)) := rfl
@[simp, grind =] lemma isWeymouthBi_iff (s : BidirectionalGasSchedule GNode GSupp T) :
    IsWeymouthBi net s ↔ ∀ e ∈ net.pipelines, net.gamma e = 1 → ∀ t : Fin T,
      s.q e t * |s.q e t| = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2) := Iff.rfl

/-- Literal bidirectional Weymouth equation quantified over all `e ∈ net.pipelines`. -/
def IsLiteralWeymouthBi (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ e ∈ net.pipelines, ∀ t : Fin T,
    s.q e t * |s.q e t| = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)
lemma isLiteralWeymouthBi_def (s : BidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthBi net s = (∀ e ∈ net.pipelines, ∀ t : Fin T,
      s.q e t * |s.q e t| = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2)) := rfl
@[simp, grind =] lemma isLiteralWeymouthBi_iff (s : BidirectionalGasSchedule GNode GSupp T) :
    IsLiteralWeymouthBi net s ↔ ∀ e ∈ net.pipelines, ∀ t : Fin T,
      s.q e t * |s.q e t| = net.weymouthConst e ^ 2 * (s.pr e.1 t ^ 2 - s.pr e.2 t ^ 2) := Iff.rfl

/-- Closed-form steady-state signed Weymouth gas flow determined by flow constant `K` and adjacent
nodal pressures `pr_m, pr_u`. -/
noncomputable def weymouthFlow (K pr_m pr_u : ℝ) : ℝ :=
  if pr_u ^ 2 ≤ pr_m ^ 2 then K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2)
  else -(K * Real.sqrt (pr_u ^ 2 - pr_m ^ 2))
lemma weymouthFlow_def (K pr_m pr_u : ℝ) :
    weymouthFlow K pr_m pr_u = (if pr_u ^ 2 ≤ pr_m ^ 2 then K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2)
      else -(K * Real.sqrt (pr_u ^ 2 - pr_m ^ 2))) := rfl
@[simp, grind =] lemma weymouthFlow_apply (K pr_m pr_u : ℝ) :
    weymouthFlow K pr_m pr_u = (if pr_u ^ 2 ≤ pr_m ^ 2 then K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2)
      else -(K * Real.sqrt (pr_u ^ 2 - pr_m ^ 2))) := rfl

private lemma signed_sq_strictMono : StrictMono (fun q : ℝ ↦ q * |q|) := by
  intro a b hab; dsimp only
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_pos (lt_of_le_of_lt ha hab)]; nlinarith
  · rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_neg ha, abs_of_nonneg hb]
      linarith [show a * -a < 0 by nlinarith, mul_self_nonneg b]
    · rw [abs_of_neg ha, abs_of_neg hb]; nlinarith

/-- For `0 ≤ K`, `weymouthFlow K pr_m pr_u` is the unique real solution `q` of the signed Weymouth
equation `q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2)`. -/
theorem weymouth_signed_sq_iff {K pr_m pr_u q : ℝ} (hK : 0 ≤ K) :
    q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) ↔ q = weymouthFlow K pr_m pr_u := by
  have hSol : weymouthFlow K pr_m pr_u * |weymouthFlow K pr_m pr_u| =
      K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) := by
    rw [weymouthFlow_def]; split_ifs with h
    · rw [abs_of_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))]
      calc K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2) * (K * Real.sqrt (pr_m ^ 2 - pr_u ^ 2))
          = K ^ 2 * (Real.sqrt (pr_m ^ 2 - pr_u ^ 2) ^ 2) := by ring
        _ = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) := by rw [Real.sq_sqrt (sub_nonneg.mpr h)]
    · push Not at h
      rw [abs_neg, abs_of_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))]
      calc -(K * Real.sqrt (pr_u ^ 2 - pr_m ^ 2)) * (K * Real.sqrt (pr_u ^ 2 - pr_m ^ 2))
          = -(K ^ 2 * (Real.sqrt (pr_u ^ 2 - pr_m ^ 2) ^ 2)) := by ring
        _ = -(K ^ 2 * (pr_u ^ 2 - pr_m ^ 2)) := by rw [Real.sq_sqrt (sub_nonneg.mpr h.le)]
        _ = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) := by ring
  exact ⟨fun hq ↦ signed_sq_strictMono.injective (hq.trans hSol.symm), fun hq ↦ hq ▸ hSol⟩

/-- On nonnegative flows `0 ≤ q`, the signed bidirectional Weymouth equation agrees with the
unidirectional squared Weymouth equation together with `pr_u ^ 2 ≤ pr_m ^ 2` whenever `K ≠ 0`. -/
theorem weymouth_signed_sq_nonneg_iff {K pr_m pr_u q : ℝ} (hq : 0 ≤ q) :
    q * |q| = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) ↔
      q ^ 2 = K ^ 2 * (pr_m ^ 2 - pr_u ^ 2) ∧ (K ≠ 0 → pr_u ^ 2 ≤ pr_m ^ 2) := by
  rw [abs_of_nonneg hq, ← sq]
  refine ⟨fun hEq ↦ ⟨hEq, fun hK ↦ ?_⟩, fun h ↦ h.1⟩
  linarith [nonneg_of_mul_nonneg_right (hEq ▸ sq_nonneg q) (sq_pos_of_ne_zero hK)]

/-- For `0 < K` and nonnegative pressures, `weymouthFlow K pr_m pr_u > 0` iff `pr_u < pr_m`. -/
theorem weymouthFlow_pos_iff {K pr_m pr_u : ℝ} (hK : 0 < K) (hm : 0 ≤ pr_m) (hu : 0 ≤ pr_u) :
    0 < weymouthFlow K pr_m pr_u ↔ pr_u < pr_m := by
  rw [weymouthFlow_def]; split_ifs with h
  · refine ⟨fun hPos ↦ ?_, fun hlt ↦ mul_pos hK (Real.sqrt_pos.mpr (by nlinarith))⟩
    have hDiffPos : 0 < pr_m ^ 2 - pr_u ^ 2 := Real.sqrt_pos.mp (pos_of_mul_pos_right hPos hK.le)
    nlinarith
  · push Not at h
    refine ⟨fun hPos ↦ ?_, fun hlt ↦ by nlinarith⟩
    linarith [neg_nonpos.mpr (mul_nonneg hK.le (Real.sqrt_nonneg (pr_u ^ 2 - pr_m ^ 2)))]

/-- For `0 < K` and nonnegative pressures, `weymouthFlow K pr_m pr_u < 0` iff `pr_m < pr_u`. -/
theorem weymouthFlow_neg_iff {K pr_m pr_u : ℝ} (hK : 0 < K) (hm : 0 ≤ pr_m) (hu : 0 ≤ pr_u) :
    weymouthFlow K pr_m pr_u < 0 ↔ pr_m < pr_u := by
  rw [weymouthFlow_def]; split_ifs with h
  · refine ⟨fun hNeg ↦ ?_, fun hlt ↦ by nlinarith⟩
    linarith [mul_nonneg hK.le (Real.sqrt_nonneg (pr_m ^ 2 - pr_u ^ 2))]
  · push Not at h
    exact ⟨fun _ ↦ by nlinarith,
      fun _ ↦ neg_neg_of_pos (mul_pos hK (Real.sqrt_pos.mpr (by nlinarith)))⟩

/-- For `0 < K` and nonnegative pressures, `weymouthFlow K pr_m pr_u = 0` iff `pr_m = pr_u`. -/
theorem weymouthFlow_eq_zero_iff {K pr_m pr_u : ℝ} (hK : 0 < K) (hm : 0 ≤ pr_m) (hu : 0 ≤ pr_u) :
    weymouthFlow K pr_m pr_u = 0 ↔ pr_m = pr_u := by
  refine ⟨fun hZero ↦ ?_, fun hEq ↦ by subst hEq; simp⟩
  rcases lt_trichotomy pr_m pr_u with hlt | rfl | hgt
  · linarith [(weymouthFlow_neg_iff hK hm hu).mpr hlt]
  · rfl
  · linarith [(weymouthFlow_pos_iff hK hm hu).mpr hgt]

/-- Skew-symmetry of closed-form signed Weymouth gas flow under endpoint reversal. -/
theorem weymouthFlow_swap (K pr_m pr_u : ℝ) :
    weymouthFlow K pr_u pr_m = -weymouthFlow K pr_m pr_u := by
  rw [weymouthFlow_def, weymouthFlow_def]; split_ifs with h1 h2
  · simp [le_antisymm h1 h2]
  · ring
  · ring
  · linarith

/-- Previous-period pipeline linepack mass `h_{m, u, t - 1}`, initialized at `H0 e` when
`t.1 = 0`. -/
def prevLinepack (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (t : Fin T) : ℝ :=
  if _ht : t.1 = 0 then H0 e else h e ⟨t.1 - 1, by omega⟩
lemma prevLinepack_def (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (t : Fin T) :
    prevLinepack H0 h e t = (if _ht : t.1 = 0 then H0 e else h e ⟨t.1 - 1, by omega⟩) := rfl
@[simp, grind =] lemma prevLinepack_zero (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (hT : 0 < T) : prevLinepack H0 h e ⟨0, hT⟩ = H0 e := by
  simp [prevLinepack_def]
@[simp, grind =] lemma prevLinepack_succ (H0 : GNode × GNode → ℝ) (h : GNode × GNode → Fin T → ℝ)
    (e : GNode × GNode) (k : ℕ) (hk : k + 1 < T) :
    prevLinepack H0 h e ⟨k + 1, hk⟩ = h e ⟨k, by omega⟩ := by simp [prevLinepack_def]

/-- Unidirectional pipeline flow constraints: fixed nonnegative flow direction `0 ≤ q` and
arithmetic-mean relation `q = (qIn + qOut) / 2` across all `e ∈ net.pipelines`. -/
def IsFlowUni (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, ∀ t : Fin T, 0 ≤ s.q e t) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T, s.q e t = (s.qIn e t + s.qOut e t) / 2)
lemma isFlowUni_def (s : UnidirectionalGasSchedule GNode GSupp T) : IsFlowUni net s =
    ((∀ e ∈ net.pipelines, ∀ t, 0 ≤ s.q e t) ∧
      (∀ e ∈ net.pipelines, ∀ t, s.q e t = (s.qIn e t + s.qOut e t) / 2)) := rfl
@[simp, grind =] lemma isFlowUni_iff (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsFlowUni net s ↔ (∀ e ∈ net.pipelines, ∀ t, 0 ≤ s.q e t) ∧
      (∀ e ∈ net.pipelines, ∀ t, s.q e t = (s.qIn e t + s.qOut e t) / 2) := Iff.rfl

/-- Unidirectional intertemporal pipeline linepack constraints: average-pressure proportionality,
mass-conservation recurrence initialized at `initLinepack`, and end-of-horizon non-depletion. -/
def IsLinepackUni (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, ∀ t : Fin T,
    s.h e t = net.linepackConst e * ((s.pr e.1 t + s.pr e.2 t) / 2)) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T,
      s.h e t = prevLinepack net.initLinepack s.h e t + s.qIn e t - s.qOut e t) ∧
    (∀ e ∈ net.pipelines, ∀ hT : 0 < T, net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩)
lemma isLinepackUni_def (s : UnidirectionalGasSchedule GNode GSupp T) : IsLinepackUni net s =
    ((∀ e ∈ net.pipelines, ∀ t, s.h e t = net.linepackConst e * ((s.pr e.1 t + s.pr e.2 t) / 2)) ∧
      (∀ e ∈ net.pipelines, ∀ t,
        s.h e t = prevLinepack net.initLinepack s.h e t + s.qIn e t - s.qOut e t) ∧
      (∀ e ∈ net.pipelines, ∀ hT : 0 < T, net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩)) := rfl
@[simp, grind =] lemma isLinepackUni_iff (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsLinepackUni net s ↔
      (∀ e ∈ net.pipelines, ∀ t, s.h e t = net.linepackConst e * ((s.pr e.1 t + s.pr e.2 t) / 2)) ∧
        (∀ e ∈ net.pipelines, ∀ t,
          s.h e t = prevLinepack net.initLinepack s.h e t + s.qIn e t - s.qOut e t) ∧
        (∀ e ∈ net.pipelines, ∀ hT : 0 < T, net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩) := Iff.rfl

private lemma telescope_fin_prefix (H0 : ℝ) (h d : Fin T → ℝ)
    (hRec : ∀ t : Fin T, h t = (if _ht : t.1 = 0 then H0 else h ⟨t.1 - 1, by omega⟩) + d t) :
    ∀ (k : ℕ) (hk : k < T),
      h ⟨k, hk⟩ - H0 = ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s ≤ ⟨k, hk⟩), d s := by
  intro k; induction k with
  | zero =>
    intro hk
    have h0 := hRec ⟨0, hk⟩; simp only [↓reduceDIte] at h0
    have hUniv : Finset.univ.filter (fun s : Fin T ↦ s ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def]
      omega
    rw [hUniv, Finset.sum_singleton]; linarith
  | succ k ih =>
    intro hk
    have hk' : k < T := by omega
    have hPrev := ih hk'
    have hStep := hRec ⟨k + 1, hk⟩
    have hSuccNe : (⟨k + 1, hk⟩ : Fin T).1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hSuccNe, ↓reduceDIte, Nat.add_sub_cancel] at hStep
    have hSplit : Finset.univ.filter (fun s : Fin T ↦ s ≤ ⟨k + 1, hk⟩) =
        insert (⟨k + 1, hk⟩ : Fin T) (Finset.univ.filter (fun s : Fin T ↦ s ≤ ⟨k, hk'⟩)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_def]
      omega
    have hNotMem : (⟨k + 1, hk⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T ↦ s ≤ ⟨k, hk'⟩) := by
      simp [Fin.le_def]
    rw [hSplit, Finset.sum_insert hNotMem, ← hPrev]; linarith

/-- Telescoping of unidirectional linepack dynamics up to any period `t : Fin T`. -/
theorem linepackUni_telescope {net : GasNetwork GNode GSupp GLoad Gen T}
    {s : UnidirectionalGasSchedule GNode GSupp T} {e : GNode × GNode}
    (hRec : ∀ t : Fin T,
      s.h e t = prevLinepack net.initLinepack s.h e t + s.qIn e t - s.qOut e t) (t : Fin T) :
    s.h e t - net.initLinepack e =
      ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ r ≤ t), (s.qIn e r - s.qOut e r) := by
  refine telescope_fin_prefix (net.initLinepack e) (s.h e) (fun u ↦ s.qIn e u - s.qOut e u)
    (fun u ↦ ?_) t.1 t.2
  have := hRec u; rw [prevLinepack_def] at this; linarith

/-- Full-horizon telescoping of unidirectional linepack dynamics at `⟨T - 1, hT⟩`, together with
equivalence of terminal non-depletion `initLinepack e ≤ h e ⟨T - 1, hT⟩` and cumulative inflow
dominating cumulative outflow. -/
theorem linepackUni_telescope_last {net : GasNetwork GNode GSupp GLoad Gen T}
    {s : UnidirectionalGasSchedule GNode GSupp T} {e : GNode × GNode}
    (hRec : ∀ t : Fin T,
      s.h e t = prevLinepack net.initLinepack s.h e t + s.qIn e t - s.qOut e t) (hT : 0 < T) :
    s.h e ⟨T - 1, by omega⟩ - net.initLinepack e = ∑ r : Fin T, (s.qIn e r - s.qOut e r) ∧
      (net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩ ↔
        ∑ r : Fin T, s.qOut e r ≤ ∑ r : Fin T, s.qIn e r) := by
  have hTel := linepackUni_telescope (net := net) (s := s) (e := e) hRec ⟨T - 1, by omega⟩
  have hFilterAll : Finset.univ.filter (fun r : Fin T ↦ r ≤ ⟨T - 1, by omega⟩) = Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
  rw [hFilterAll] at hTel
  have hSubSum := Finset.sum_sub_distrib (s := Finset.univ) (s.qIn e) (s.qOut e)
  exact ⟨hTel, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩

/-- Bidirectional Big-$M$ flow-splitting constraints on `net.pipelines`: decomposition
`q = qPos - qNeg`, Big-$M$ complementarity bounds via binary indicator `y`, directional average
inflow and outflow laws on `e` and `e.swap`, forward flow `0 ≤ q` on active compressor pipelines
(`gamma e ≠ 1`), and binary integrality `Optimization.IsBinary (y e t)`. -/
def IsFlowSplitBi (M : ℝ) (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, ∀ t : Fin T, s.q e t = s.qPos e t - s.qNeg e t) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T, 0 ≤ s.qPos e t ∧ s.qPos e t ≤ M * s.y e t) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T, 0 ≤ s.qNeg e t ∧ s.qNeg e t ≤ M * (1 - s.y e t)) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T, s.qPos e t = (s.qIn e t + s.qOut e t) / 2) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T, s.qNeg e t = (s.qIn e.swap t + s.qOut e.swap t) / 2) ∧
    (∀ e ∈ net.pipelines, net.gamma e ≠ 1 → ∀ t : Fin T, 0 ≤ s.q e t) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T, Optimization.IsBinary (s.y e t))
lemma isFlowSplitBi_def (M : ℝ) (s : BidirectionalGasSchedule GNode GSupp T) :
    IsFlowSplitBi net M s =
      ((∀ e ∈ net.pipelines, ∀ t, s.q e t = s.qPos e t - s.qNeg e t) ∧
        (∀ e ∈ net.pipelines, ∀ t, 0 ≤ s.qPos e t ∧ s.qPos e t ≤ M * s.y e t) ∧
        (∀ e ∈ net.pipelines, ∀ t, 0 ≤ s.qNeg e t ∧ s.qNeg e t ≤ M * (1 - s.y e t)) ∧
        (∀ e ∈ net.pipelines, ∀ t, s.qPos e t = (s.qIn e t + s.qOut e t) / 2) ∧
        (∀ e ∈ net.pipelines, ∀ t, s.qNeg e t = (s.qIn e.swap t + s.qOut e.swap t) / 2) ∧
        (∀ e ∈ net.pipelines, net.gamma e ≠ 1 → ∀ t, 0 ≤ s.q e t) ∧
        (∀ e ∈ net.pipelines, ∀ t, Optimization.IsBinary (s.y e t))) := rfl
@[simp, grind =] lemma isFlowSplitBi_iff (M : ℝ) (s : BidirectionalGasSchedule GNode GSupp T) :
    IsFlowSplitBi net M s ↔
      (∀ e ∈ net.pipelines, ∀ t, s.q e t = s.qPos e t - s.qNeg e t) ∧
        (∀ e ∈ net.pipelines, ∀ t, 0 ≤ s.qPos e t ∧ s.qPos e t ≤ M * s.y e t) ∧
        (∀ e ∈ net.pipelines, ∀ t, 0 ≤ s.qNeg e t ∧ s.qNeg e t ≤ M * (1 - s.y e t)) ∧
        (∀ e ∈ net.pipelines, ∀ t, s.qPos e t = (s.qIn e t + s.qOut e t) / 2) ∧
        (∀ e ∈ net.pipelines, ∀ t, s.qNeg e t = (s.qIn e.swap t + s.qOut e.swap t) / 2) ∧
        (∀ e ∈ net.pipelines, net.gamma e ≠ 1 → ∀ t, 0 ≤ s.q e t) ∧
        (∀ e ∈ net.pipelines, ∀ t, Optimization.IsBinary (s.y e t)) := Iff.rfl

/-- Big-$M$ complementarity: under `IsFlowSplitBi`, `qPos e t * qNeg e t = 0` for every pipeline
`e ∈ net.pipelines` and time period `t`. -/
theorem flowSplitBi_mul_eq_zero {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T}
    (hSplit : IsFlowSplitBi net M s) {e : GNode × GNode} (he : e ∈ net.pipelines) (t : Fin T) :
    s.qPos e t * s.qNeg e t = 0 := by
  obtain ⟨_, hPos, hNeg, _, _, _, hBin⟩ := hSplit
  obtain ⟨hp0, hpM⟩ := hPos e he t; obtain ⟨hn0, hnM⟩ := hNeg e he t
  rcases hBin e he t with hy0 | hy1
  · rw [hy0, mul_zero] at hpM; simp [show s.qPos e t = 0 by linarith]
  · rw [hy1, sub_self, mul_zero] at hnM; simp [show s.qNeg e t = 0 by linarith]

/-- Under `IsFlowSplitBi`, the forward component `qPos e t` equals `max (q e t) 0`. -/
theorem flowSplitBi_qPos_eq_max {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T}
    (hSplit : IsFlowSplitBi net M s) {e : GNode × GNode} (he : e ∈ net.pipelines) (t : Fin T) :
    s.qPos e t = max (s.q e t) 0 := by
  have hq := hSplit.1 e he t
  obtain ⟨hp0, _⟩ := hSplit.2.1 e he t; obtain ⟨hn0, _⟩ := hSplit.2.2.1 e he t
  rcases mul_eq_zero.mp (flowSplitBi_mul_eq_zero hSplit he t) with hpZero | hnZero
  · rw [hpZero, hq, hpZero, zero_sub, max_eq_right (by linarith)]
  · rw [hq, hnZero, sub_zero, max_eq_left hp0]

/-- Under `IsFlowSplitBi`, the reverse component `qNeg e t` equals `max (-q e t) 0`. -/
theorem flowSplitBi_qNeg_eq_max {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T}
    (hSplit : IsFlowSplitBi net M s) {e : GNode × GNode} (he : e ∈ net.pipelines) (t : Fin T) :
    s.qNeg e t = max (-s.q e t) 0 := by
  have hq := hSplit.1 e he t
  obtain ⟨hp0, _⟩ := hSplit.2.1 e he t; obtain ⟨hn0, _⟩ := hSplit.2.2.1 e he t
  rcases mul_eq_zero.mp (flowSplitBi_mul_eq_zero hSplit he t) with hpZero | hnZero
  · rw [hq, hpZero, zero_sub, neg_neg, max_eq_left hn0]
  · rw [hnZero, hq, hnZero, sub_zero, max_eq_right (by linarith)]

/-- Under `IsFlowSplitBi`, `|q e t| = qPos e t + qNeg e t` on every pipeline `e ∈ net.pipelines`. -/
theorem flowSplitBi_abs_eq_add {net : GasNetwork GNode GSupp GLoad Gen T} {M : ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T}
    (hSplit : IsFlowSplitBi net M s) {e : GNode × GNode} (he : e ∈ net.pipelines) (t : Fin T) :
    |s.q e t| = s.qPos e t + s.qNeg e t := by
  rw [flowSplitBi_qPos_eq_max hSplit he t, flowSplitBi_qNeg_eq_max hSplit he t]
  rcases le_or_gt 0 (s.q e t) with hq0 | hq0
  · rw [abs_of_nonneg hq0, max_eq_left hq0, max_eq_right (by linarith), add_zero]
  · rw [abs_of_neg hq0, max_eq_right hq0.le, max_eq_left (by linarith), zero_add]

/-- Bidirectional intertemporal pipeline linepack constraints: average-pressure proportionality,
two-way mass-conservation recurrence accounting for both `e` and `e.swap` inflows and outflows,
and end-of-horizon non-depletion. -/
def IsLinepackBi (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  (∀ e ∈ net.pipelines, ∀ t : Fin T,
    s.h e t = net.linepackConst e * ((s.pr e.1 t + s.pr e.2 t) / 2)) ∧
    (∀ e ∈ net.pipelines, ∀ t : Fin T,
      s.h e t = prevLinepack net.initLinepack s.h e t +
        s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t) ∧
    (∀ e ∈ net.pipelines, ∀ hT : 0 < T, net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩)
lemma isLinepackBi_def (s : BidirectionalGasSchedule GNode GSupp T) : IsLinepackBi net s =
    ((∀ e ∈ net.pipelines, ∀ t, s.h e t = net.linepackConst e * ((s.pr e.1 t + s.pr e.2 t) / 2)) ∧
      (∀ e ∈ net.pipelines, ∀ t, s.h e t = prevLinepack net.initLinepack s.h e t +
        s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t) ∧
      (∀ e ∈ net.pipelines, ∀ hT : 0 < T, net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩)) := rfl
@[simp, grind =] lemma isLinepackBi_iff (s : BidirectionalGasSchedule GNode GSupp T) :
    IsLinepackBi net s ↔
      (∀ e ∈ net.pipelines, ∀ t, s.h e t = net.linepackConst e * ((s.pr e.1 t + s.pr e.2 t) / 2)) ∧
        (∀ e ∈ net.pipelines, ∀ t, s.h e t = prevLinepack net.initLinepack s.h e t +
          s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t) ∧
        (∀ e ∈ net.pipelines, ∀ hT : 0 < T, net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩) := Iff.rfl

/-- Telescoping of bidirectional linepack dynamics up to any period `t : Fin T`. -/
theorem linepackBi_telescope {net : GasNetwork GNode GSupp GLoad Gen T}
    {s : BidirectionalGasSchedule GNode GSupp T} {e : GNode × GNode}
    (hRec : ∀ t : Fin T, s.h e t = prevLinepack net.initLinepack s.h e t +
      s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t) (t : Fin T) :
    s.h e t - net.initLinepack e =
      ∑ r ∈ Finset.univ.filter (fun r : Fin T ↦ r ≤ t),
        (s.qIn e r - s.qOut e r + s.qIn e.swap r - s.qOut e.swap r) := by
  refine telescope_fin_prefix (net.initLinepack e) (s.h e)
    (fun u ↦ s.qIn e u - s.qOut e u + s.qIn e.swap u - s.qOut e.swap u) (fun u ↦ ?_) t.1 t.2
  have := hRec u; rw [prevLinepack_def] at this; linarith

/-- Full-horizon telescoping of bidirectional linepack dynamics at `⟨T - 1, hT⟩`. -/
theorem linepackBi_telescope_last {net : GasNetwork GNode GSupp GLoad Gen T}
    {s : BidirectionalGasSchedule GNode GSupp T} {e : GNode × GNode}
    (hRec : ∀ t : Fin T, s.h e t = prevLinepack net.initLinepack s.h e t +
      s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t) (hT : 0 < T) :
    s.h e ⟨T - 1, by omega⟩ - net.initLinepack e =
        ∑ r : Fin T, (s.qIn e r - s.qOut e r + s.qIn e.swap r - s.qOut e.swap r) ∧
      (net.initLinepack e ≤ s.h e ⟨T - 1, by omega⟩ ↔
        0 ≤ ∑ r : Fin T, (s.qIn e r - s.qOut e r + s.qIn e.swap r - s.qOut e.swap r)) := by
  have hTel := linepackBi_telescope (net := net) (s := s) (e := e) hRec ⟨T - 1, by omega⟩
  have hFilterAll : Finset.univ.filter (fun r : Fin T ↦ r ≤ ⟨T - 1, by omega⟩) = Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
  rw [hFilterAll] at hTel
  exact ⟨hTel, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
end GasPhysicsAndLinepack

/-! ### Nodal Gas Balances, Global Mass Conservation, and Bidirectional Embedding -/

section NodalGasBalances
variable {GNode GSupp GLoad Gen : Type*} [DecidableEq GNode] {T : ℕ}
  (net : GasNetwork GNode GSupp GLoad Gen T)

/-- Literal unidirectional nodal gas balance summing `(qIn - qOut)` solely over outgoing pipelines
`e ∈ net.pipelines` with `e.1 = m`. -/
def IsLiteralGasBalanceUni (p : Gen → Fin T → ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ (m : GNode) (t : Fin T),
    (∑ k ∈ net.suppsAtNode m, s.g k t) - (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        (∑ e ∈ net.pipelines with e.1 = m, (s.qIn e t - s.qOut e t)) =
      ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t
lemma isLiteralGasBalanceUni_def (p : Gen → Fin T → ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : IsLiteralGasBalanceUni net p s =
      (∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
          (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
          (∑ e ∈ net.pipelines with e.1 = m, (s.qIn e t - s.qOut e t)) =
        ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t) := rfl
@[simp, grind =] lemma isLiteralGasBalanceUni_iff (p : Gen → Fin T → ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : IsLiteralGasBalanceUni net p s ↔
      ∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
          (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
          (∑ e ∈ net.pipelines with e.1 = m, (s.qIn e t - s.qOut e t)) =
        ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t := Iff.rfl

/-- Literal bidirectional nodal gas balance summing `(qIn e - qOut e + qIn e.swap - qOut e.swap)`
solely over pipelines `e ∈ net.pipelines` with `e.1 = m`. -/
def IsLiteralGasBalanceBi (p : Gen → Fin T → ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ (m : GNode) (t : Fin T),
    (∑ k ∈ net.suppsAtNode m, s.g k t) - (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        (∑ e ∈ net.pipelines with e.1 = m,
          (s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t)) =
      ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t
lemma isLiteralGasBalanceBi_def (p : Gen → Fin T → ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : IsLiteralGasBalanceBi net p s =
      (∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
          (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
          (∑ e ∈ net.pipelines with e.1 = m,
            (s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t)) =
        ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t) := rfl
@[simp, grind =] lemma isLiteralGasBalanceBi_iff (p : Gen → Fin T → ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : IsLiteralGasBalanceBi net p s ↔
      ∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
          (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
          (∑ e ∈ net.pipelines with e.1 = m,
            (s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t)) =
        ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t := Iff.rfl

/-- Physical unidirectional net pipeline outflow from node `m` at period `t`: total gas entering
outgoing pipelines `(m, u) ∈ Z` minus total gas exiting incoming pipelines `(v, m) ∈ Z`. -/
def netPipelineOutflowUni (Z : Finset (GNode × GNode))
    (qIn qOut : GNode × GNode → Fin T → ℝ) (m : GNode) (t : Fin T) : ℝ :=
  (∑ e ∈ Z with e.1 = m, qIn e t) - ∑ e ∈ Z with e.2 = m, qOut e t
lemma netPipelineOutflowUni_def (Z : Finset (GNode × GNode))
    (qIn qOut : GNode × GNode → Fin T → ℝ) (m : GNode) (t : Fin T) :
    netPipelineOutflowUni Z qIn qOut m t =
      (∑ e ∈ Z with e.1 = m, qIn e t) - ∑ e ∈ Z with e.2 = m, qOut e t := rfl
@[simp, grind =] lemma netPipelineOutflowUni_apply (Z : Finset (GNode × GNode))
    (qIn qOut : GNode × GNode → Fin T → ℝ) (m : GNode) (t : Fin T) :
    netPipelineOutflowUni Z qIn qOut m t =
      (∑ e ∈ Z with e.1 = m, qIn e t) - ∑ e ∈ Z with e.2 = m, qOut e t := rfl

/-- Physically repaired incidence-based unidirectional nodal gas balance. -/
def IsGasBalanceUni (p : Gen → Fin T → ℝ) (s : UnidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ (m : GNode) (t : Fin T),
    (∑ k ∈ net.suppsAtNode m, s.g k t) - (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        netPipelineOutflowUni net.pipelines s.qIn s.qOut m t =
      ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t
lemma isGasBalanceUni_def (p : Gen → Fin T → ℝ) (s : UnidirectionalGasSchedule GNode GSupp T) :
    IsGasBalanceUni net p s = (∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
        (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        netPipelineOutflowUni net.pipelines s.qIn s.qOut m t =
      ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t) := rfl
@[simp, grind =] lemma isGasBalanceUni_iff (p : Gen → Fin T → ℝ)
    (s : UnidirectionalGasSchedule GNode GSupp T) : IsGasBalanceUni net p s ↔
      ∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
          (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
          netPipelineOutflowUni net.pipelines s.qIn s.qOut m t =
        ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t := Iff.rfl

/-- Physical bidirectional net pipeline outflow from node `m` at period `t`, accounting for both
forward and reverse flows on incident pipelines `(m, u) ∈ Z` and `(v, m) ∈ Z`. -/
def netPipelineOutflowBi (Z : Finset (GNode × GNode))
    (qIn qOut : GNode × GNode → Fin T → ℝ) (m : GNode) (t : Fin T) : ℝ :=
  (∑ e ∈ Z with e.1 = m, (qIn e t - qOut e.swap t)) +
    ∑ e ∈ Z with e.2 = m, (qIn e.swap t - qOut e t)
lemma netPipelineOutflowBi_def (Z : Finset (GNode × GNode))
    (qIn qOut : GNode × GNode → Fin T → ℝ) (m : GNode) (t : Fin T) :
    netPipelineOutflowBi Z qIn qOut m t =
      (∑ e ∈ Z with e.1 = m, (qIn e t - qOut e.swap t)) +
        ∑ e ∈ Z with e.2 = m, (qIn e.swap t - qOut e t) := rfl
@[simp, grind =] lemma netPipelineOutflowBi_apply (Z : Finset (GNode × GNode))
    (qIn qOut : GNode × GNode → Fin T → ℝ) (m : GNode) (t : Fin T) :
    netPipelineOutflowBi Z qIn qOut m t =
      (∑ e ∈ Z with e.1 = m, (qIn e t - qOut e.swap t)) +
        ∑ e ∈ Z with e.2 = m, (qIn e.swap t - qOut e t) := rfl

/-- Physically repaired incidence-based bidirectional nodal gas balance. -/
def IsGasBalanceBi (p : Gen → Fin T → ℝ) (s : BidirectionalGasSchedule GNode GSupp T) : Prop :=
  ∀ (m : GNode) (t : Fin T),
    (∑ k ∈ net.suppsAtNode m, s.g k t) - (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        netPipelineOutflowBi net.pipelines s.qIn s.qOut m t =
      ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t
lemma isGasBalanceBi_def (p : Gen → Fin T → ℝ) (s : BidirectionalGasSchedule GNode GSupp T) :
    IsGasBalanceBi net p s = (∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
        (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        netPipelineOutflowBi net.pipelines s.qIn s.qOut m t =
      ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t) := rfl
@[simp, grind =] lemma isGasBalanceBi_iff (p : Gen → Fin T → ℝ)
    (s : BidirectionalGasSchedule GNode GSupp T) : IsGasBalanceBi net p s ↔
      ∀ m t, (∑ k ∈ net.suppsAtNode m, s.g k t) -
          (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
          netPipelineOutflowBi net.pipelines s.qIn s.qOut m t =
        ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t := Iff.rfl

private lemma sum_filter_proj [Fintype GNode] (Z : Finset (GNode × GNode))
    (proj : GNode × GNode → GNode) (φ : GNode × GNode → ℝ) :
    (∑ m : GNode, ∑ e ∈ Z with proj e = m, φ e) = ∑ e ∈ Z, φ e := by
  rw [← Finset.sum_biUnion]
  · congr 1; ext e; simp
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun e hex hey ↦ ?_
    simp only [Finset.mem_filter] at hex hey; exact hxy (hex.2.symm.trans hey.2)

/-- Global natural gas mass conservation for the unidirectional model: summing `IsGasBalanceUni`
across a finite node set equates net system-wide gas injection minus withdrawal to total pipeline
linepack accumulation `∑ e ∈ pipelines, (h e t - prevLinepack initLinepack h e t)`. -/
theorem sum_node_gasBalanceUni [Fintype GNode]
    {net : GasNetwork GNode GSupp GLoad Gen T} {p : Gen → Fin T → ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T}
    (hBal : IsGasBalanceUni net p s) (hLP : IsLinepackUni net s) (t : Fin T) :
    (∑ m : GNode, ((∑ k ∈ net.suppsAtNode m, s.g k t) -
        (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        (∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t))) =
      ∑ e ∈ net.pipelines, (s.h e t - prevLinepack net.initLinepack s.h e t) := by
  have hNode : ∀ m : GNode, (∑ k ∈ net.suppsAtNode m, s.g k t) -
      (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
      (∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t) =
      netPipelineOutflowUni net.pipelines s.qIn s.qOut m t := fun m ↦ by linarith [hBal m t]
  simp_rw [hNode, netPipelineOutflowUni_apply]
  rw [Finset.sum_sub_distrib, sum_filter_proj net.pipelines Prod.fst,
    sum_filter_proj net.pipelines Prod.snd, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e he ↦ by linarith [hLP.2.1 e he t]

/-- Global natural gas mass conservation for the bidirectional model: summing `IsGasBalanceBi`
across a finite node set equates net system-wide gas injection minus withdrawal to total pipeline
linepack accumulation `∑ e ∈ pipelines, (h e t - prevLinepack initLinepack h e t)`. -/
theorem sum_node_gasBalanceBi [Fintype GNode]
    {net : GasNetwork GNode GSupp GLoad Gen T} {p : Gen → Fin T → ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T}
    (hBal : IsGasBalanceBi net p s) (hLP : IsLinepackBi net s) (t : Fin T) :
    (∑ m : GNode, ((∑ k ∈ net.suppsAtNode m, s.g k t) -
        (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        (∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t))) =
      ∑ e ∈ net.pipelines, (s.h e t - prevLinepack net.initLinepack s.h e t) := by
  have hNode : ∀ m : GNode, (∑ k ∈ net.suppsAtNode m, s.g k t) -
      (∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
      (∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t) =
      netPipelineOutflowBi net.pipelines s.qIn s.qOut m t := fun m ↦ by linarith [hBal m t]
  simp_rw [hNode, netPipelineOutflowBi_apply]
  rw [Finset.sum_add_distrib, sum_filter_proj net.pipelines Prod.fst,
    sum_filter_proj net.pipelines Prod.snd, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e he ↦ by linarith [hLP.2.1 e he t]
end NodalGasBalances

/-! ### Concrete `CompactProgram` Instantiation and Unidirectional-to-Bidirectional Embedding -/

/-- Index type for DC power-sector inequality constraints in `uniCompactProgram`. -/
inductive PowerIneqIndex (Bus Gen Wind ELoad : Type*) (T : ℕ)
    (net : PowerNetwork Bus Gen Wind ELoad T) where
  /-- Nonnegativity lower bound on generator dispatch `p i t`. -/
  | pLower (i : Gen) (t : Fin T)
  /-- Capacity upper bound on generator dispatch `p i t`. -/
  | pUpper (i : Gen) (t : Fin T)
  /-- Nonnegativity lower bound on wind dispatch `w j t`. -/
  | wLower (j : Wind) (t : Fin T)
  /-- Forecast upper bound on wind dispatch `w j t`. -/
  | wUpper (j : Wind) (t : Fin T)
  /-- Reverse thermal capacity bound on line flow `f e t`. -/
  | fLower (e : {e // e ∈ net.lines}) (t : Fin T)
  /-- Forward thermal capacity bound on line flow `f e t`. -/
  | fUpper (e : {e // e ∈ net.lines}) (t : Fin T)
  /-- Lower bound `-π` on bus voltage angle `theta n t`. -/
  | thetaLower (n : Bus) (t : Fin T)
  /-- Upper bound `π` on bus voltage angle `theta n t`. -/
  | thetaUpper (n : Bus) (t : Fin T)

/-- Index type for DC power-sector equality constraints in `uniCompactProgram`. -/
inductive PowerEqIndex (Bus Gen Wind ELoad : Type*) (T : ℕ)
    (net : PowerNetwork Bus Gen Wind ELoad T) where
  /-- Linearized DC branch power-flow equation on line `e` at period `t`. -/
  | flowLaw (e : {e // e ∈ net.lines}) (t : Fin T)
  /-- Reference-bus zero voltage-angle pinning at bus `n` and period `t`. -/
  | refAngle (n : {n // net.isRefBus n}) (t : Fin T)
  /-- Nodal active power balance at bus `n` and period `t`. -/
  | nodalBal (n : Bus) (t : Fin T)

/-- Index type for unidirectional gas-sector inequality constraints in `uniCompactProgram`. -/
inductive UniGasIneqIndex (GNode GSupp GLoad Gen : Type*) (T : ℕ)
    (net : GasNetwork GNode GSupp GLoad Gen T) where
  /-- Nonnegativity lower bound on gas supplier output `g k t`. -/
  | gLower (k : GSupp) (t : Fin T)
  /-- Capacity upper bound on gas supplier output `g k t`. -/
  | gUpper (k : GSupp) (t : Fin T)
  /-- Minimum nodal pressure bound at gas node `m` and period `t`. -/
  | prLower (m : GNode) (t : Fin T)
  /-- Maximum nodal pressure bound at gas node `m` and period `t`. -/
  | prUpper (m : GNode) (t : Fin T)
  /-- Active compressor pressure-ratio bound on pipeline `e` at period `t`. -/
  | activeComp (e : {e // e ∈ net.pipelines ∧ net.gamma e ≠ 1}) (t : Fin T)
  /-- Fixed-direction nonnegativity bound `0 ≤ q e t` on pipeline `e` at period `t`. -/
  | qNonneg (e : {e // e ∈ net.pipelines}) (t : Fin T)
  /-- End-of-horizon linepack non-depletion bound on pipeline `e`. -/
  | termLinepack (e : {e // e ∈ net.pipelines}) (hT : 0 < T)

/-- Index type for unidirectional gas-sector equality constraints in `uniCompactProgram`. -/
inductive UniGasEqIndex (GNode GSupp GLoad Gen : Type*) (T : ℕ)
    (net : GasNetwork GNode GSupp GLoad Gen T) where
  /-- Steady-state passive Weymouth equation on pipeline `e` at period `t`. -/
  | weymouth (e : {e // e ∈ net.pipelines ∧ net.gamma e = 1}) (t : Fin T)
  /-- Arithmetic-mean pipeline flow relation on pipeline `e` at period `t`. -/
  | flowAvg (e : {e // e ∈ net.pipelines}) (t : Fin T)
  /-- Average-pressure pipeline linepack definition on pipeline `e` at period `t`. -/
  | lpDef (e : {e // e ∈ net.pipelines}) (t : Fin T)
  /-- Intertemporal pipeline linepack conservation equation on pipeline `e` at period `t`. -/
  | lpDyn (e : {e // e ∈ net.pipelines}) (t : Fin T)

/-- Concrete instantiation of `CompactProgram` for an `IntegratedNetwork` on
`(PowerSchedule, UnidirectionalGasSchedule)`. -/
noncomputable def uniCompactProgram {Bus Gen Wind ELoad GNode GSupp GLoad : Type*}
    [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp] {T : ℕ}
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T) :
    CompactProgram (PowerSchedule Bus Gen Wind T) (UnidirectionalGasSchedule GNode GSupp T)
      (PowerIneqIndex Bus Gen Wind ELoad T net.power)
      (PowerEqIndex Bus Gen Wind ELoad T net.power)
      (UniGasIneqIndex GNode GSupp GLoad Gen T net.gas)
      (UniGasEqIndex GNode GSupp GLoad Gen T net.gas) (GNode × Fin T) where
  costPower sp := powerCost net.power sp
  costGas sg := gasSupplyCost net.gas sg.g
  gPower idx sp := match idx with
    | .pLower i t => -sp.p i t | .pUpper i t => sp.p i t - net.power.pMax i
    | .wLower j t => -sp.w j t | .wUpper j t => sp.w j t - net.power.windForecast j t
    | .fLower e t => -net.power.lineCap e.1 - sp.f e.1 t
    | .fUpper e t => sp.f e.1 t - net.power.lineCap e.1
    | .thetaLower n t => -Real.pi - sp.theta n t | .thetaUpper n t => sp.theta n t - Real.pi
  hPower idx sp := match idx with
    | .flowLaw e t => sp.f e.1 t - net.power.susceptance e.1 * (sp.theta e.1.1 t - sp.theta e.1.2 t)
    | .refAngle n t => sp.theta n.1 t
    | .nodalBal n t =>
        (∑ i ∈ net.power.gensAtBus n, sp.p i t) + (∑ j ∈ net.power.windsAtBus n, sp.w j t) -
          (∑ e ∈ net.power.lines with e.1 = n, sp.f e t) -
          (∑ l ∈ net.power.eLoadsAtBus n, net.power.elecDemand l t)
  gGas idx sg := match idx with
    | .gLower k t => -sg.g k t | .gUpper k t => sg.g k t - net.gas.gMax k
    | .prLower m t => net.gas.prMin m - sg.pr m t | .prUpper m t => sg.pr m t - net.gas.prMax m
    | .activeComp e t => sg.pr e.1.2 t - net.gas.gamma e.1 * sg.pr e.1.1 t
    | .qNonneg e t => -sg.q e.1 t
    | .termLinepack e hT => net.gas.initLinepack e.1 - sg.h e.1 ⟨T - 1, by omega⟩
  hGas idx sg := match idx with
    | .weymouth e t =>
        sg.q e.1 t ^ 2 - net.gas.weymouthConst e.1 ^ 2 * (sg.pr e.1.1 t ^ 2 - sg.pr e.1.2 t ^ 2)
    | .flowAvg e t => sg.q e.1 t - (sg.qIn e.1 t + sg.qOut e.1 t) / 2
    | .lpDef e t =>
        sg.h e.1 t - net.gas.linepackConst e.1 * ((sg.pr e.1.1 t + sg.pr e.1.2 t) / 2)
    | .lpDyn e t =>
        sg.h e.1 t - (prevLinepack net.gas.initLinepack sg.h e.1 t + sg.qIn e.1 t - sg.qOut e.1 t)
  ePower mt sp := -∑ i ∈ net.gas.gfppsAtNode mt.1, net.gas.convFactor i * sp.p i mt.2
  fGas mt sg := (∑ k ∈ net.gas.suppsAtNode mt.1, sg.g k mt.2) -
    netPipelineOutflowUni net.gas.pipelines sg.qIn sg.qOut mt.1 mt.2 -
    (∑ d ∈ net.gas.gLoadsAtNode mt.1, net.gas.gasDemand d mt.2)

@[simp, grind =]
lemma uniCompactProgram_costPower {Bus Gen Wind ELoad GNode GSupp GLoad : Type*}
    [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp] {T : ℕ}
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) :
    (uniCompactProgram net).costPower sp = powerCost net.power sp := rfl

@[simp, grind =]
lemma uniCompactProgram_costGas {Bus Gen Wind ELoad GNode GSupp GLoad : Type*}
    [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp] {T : ℕ}
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sg : UnidirectionalGasSchedule GNode GSupp T) :
    (uniCompactProgram net).costGas sg = gasSupplyCost net.gas sg.g := rfl

lemma compactObjective_uniCompactProgram
    {Bus Gen Wind ELoad GNode GSupp GLoad : Type*} [DecidableEq Bus] [DecidableEq GNode]
    [Fintype GSupp] {T : ℕ} (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) :
    compactObjective (uniCompactProgram net) sp sg = totalOperationalCost net sp sg.g := rfl

/-- Exact equivalence between `IsCompactFeasible (uniCompactProgram net) sp sg` and the coupled
unidirectional power-and-gas constraints. -/
theorem isCompactFeasible_uniCompactProgram_iff {Bus Gen Wind ELoad GNode GSupp GLoad : Type*}
    [DecidableEq Bus] [DecidableEq GNode] [Fintype GSupp] {T : ℕ}
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) (sg : UnidirectionalGasSchedule GNode GSupp T) :
    IsCompactFeasible (uniCompactProgram net) sp sg ↔
      IsPowerFeasible net.power sp ∧ IsSupplyPressureBounded net.gas sg.g sg.pr ∧
        IsActiveCompressorBounded net.gas sg.pr ∧ IsWeymouthUni net.gas sg ∧
        IsFlowUni net.gas sg ∧ IsLinepackUni net.gas sg ∧ IsGasBalanceUni net.gas sp.p sg := by
  constructor
  · rintro ⟨hgP, hhP, hgG, hhG, hLink⟩
    dsimp only [uniCompactProgram] at hgP hhP hgG hhG hLink
    refine ⟨⟨fun i t ↦ ⟨by linarith [hgP (.pLower i t)], by linarith [hgP (.pUpper i t)]⟩,
        fun j t ↦ ⟨by linarith [hgP (.wLower j t)], by linarith [hgP (.wUpper j t)]⟩,
        fun e he t ↦ by linarith [hhP (.flowLaw ⟨e, he⟩ t)],
        fun e he t ↦ ⟨by linarith [hgP (.fLower ⟨e, he⟩ t)], by linarith [hgP (.fUpper ⟨e, he⟩ t)]⟩,
        fun n t ↦ ⟨by linarith [hgP (.thetaLower n t)], by linarith [hgP (.thetaUpper n t)]⟩,
        fun n hn t ↦ hhP (.refAngle ⟨n, hn⟩ t), fun n t ↦ by linarith [hhP (.nodalBal n t)]⟩,
      ⟨fun k t ↦ ⟨by linarith [hgG (.gLower k t)], by linarith [hgG (.gUpper k t)]⟩,
        fun m t ↦ ⟨by linarith [hgG (.prLower m t)], by linarith [hgG (.prUpper m t)]⟩⟩,
      fun e he hGam t ↦ by linarith [hgG (.activeComp ⟨e, he, hGam⟩ t)],
      fun e he hGam t ↦ by linarith [hhG (.weymouth ⟨e, he, hGam⟩ t)],
      ⟨fun e he t ↦ by linarith [hgG (.qNonneg ⟨e, he⟩ t)],
        fun e he t ↦ by linarith [hhG (.flowAvg ⟨e, he⟩ t)]⟩,
      ⟨fun e he t ↦ by linarith [hhG (.lpDef ⟨e, he⟩ t)],
        fun e he t ↦ by linarith [hhG (.lpDyn ⟨e, he⟩ t)],
        fun e he hT ↦ by linarith [hgG (.termLinepack ⟨e, he⟩ hT)]⟩,
      fun m t ↦ by linarith [hLink (m, t)]⟩
  · rintro ⟨⟨hp, hw, hf, hcap, hth, href, hbalP⟩, ⟨hgB, hprB⟩, hComp, hWey, ⟨hq0, hqAvg⟩,
      ⟨hlp1, hlp2, hlp4⟩, hbalG⟩
    dsimp only [uniCompactProgram]
    refine ⟨?_, ?_, ?_, ?_, fun ⟨m, t⟩ ↦ by linarith [hbalG m t]⟩
    · rintro (⟨i, t⟩ | ⟨i, t⟩ | ⟨j, t⟩ | ⟨j, t⟩ | ⟨⟨e, he⟩, t⟩ | ⟨⟨e, he⟩, t⟩ | ⟨n, t⟩ | ⟨n, t⟩)
      all_goals first
        | linarith [(hp i t).1] | linarith [(hp i t).2]
        | linarith [(hw j t).1] | linarith [(hw j t).2]
        | linarith [(hcap e he t).1] | linarith [(hcap e he t).2]
        | linarith [(hth n t).1] | linarith [(hth n t).2]
    · rintro (⟨⟨e, he⟩, t⟩ | ⟨⟨n, hn⟩, t⟩ | ⟨n, t⟩)
      · linarith [hf e he t]
      · exact href n hn t
      · linarith [hbalP n t]
    · rintro (⟨k, t⟩ | ⟨k, t⟩ | ⟨m, t⟩ | ⟨m, t⟩ | ⟨⟨e, he, hGam⟩, t⟩ | ⟨⟨e, he⟩, t⟩ |
        ⟨⟨e, he⟩, hT⟩)
      all_goals first
        | linarith [(hgB k t).1] | linarith [(hgB k t).2]
        | linarith [(hprB m t).1] | linarith [(hprB m t).2]
        | linarith [hComp e he hGam t] | linarith [hq0 e he t] | linarith [hlp4 e he hT]
    · rintro (⟨⟨e, he, hGam⟩, t⟩ | ⟨⟨e, he⟩, t⟩ | ⟨⟨e, he⟩, t⟩ | ⟨⟨e, he⟩, t⟩)
      all_goals first
        | linarith [hWey e he hGam t] | linarith [hqAvg e he t]
        | linarith [hlp1 e he t] | linarith [hlp2 e he t]

section UniToBi
variable {GNode GSupp : Type*} [DecidableEq GNode] {T : ℕ}
  (Z : Finset (GNode × GNode)) (s : UnidirectionalGasSchedule GNode GSupp T)

/-- Canonical embedding of a `UnidirectionalGasSchedule` into `BidirectionalGasSchedule` over a
pipeline set `Z`: sets `y = 1`, `qPos = q`, `qNeg = 0`, preserves `qIn` and `qOut` on `Z`, and
zeros reverse-direction `qIn` and `qOut` outside `Z`. -/
def UnidirectionalGasSchedule.toBidirectional : BidirectionalGasSchedule GNode GSupp T :=
  ⟨s.g, s.pr, s.h, s.q, s.q, 0, fun e t ↦ if e ∈ Z then s.qIn e t else 0,
    fun e t ↦ if e ∈ Z then s.qOut e t else 0, fun _ _ ↦ 1⟩
lemma UnidirectionalGasSchedule.toBidirectional_def :
    s.toBidirectional Z = ⟨s.g, s.pr, s.h, s.q, s.q, 0, fun e t ↦ if e ∈ Z then s.qIn e t else 0,
      fun e t ↦ if e ∈ Z then s.qOut e t else 0, fun _ _ ↦ 1⟩ := rfl
@[simp, grind =] lemma UnidirectionalGasSchedule.toBidirectional_g :
    (s.toBidirectional Z).g = s.g := rfl
@[simp, grind =] lemma UnidirectionalGasSchedule.toBidirectional_pr :
    (s.toBidirectional Z).pr = s.pr := rfl
@[simp, grind =] lemma UnidirectionalGasSchedule.toBidirectional_h :
    (s.toBidirectional Z).h = s.h := rfl
@[simp, grind =] lemma UnidirectionalGasSchedule.toBidirectional_q :
    (s.toBidirectional Z).q = s.q := rfl
@[simp, grind =] lemma UnidirectionalGasSchedule.toBidirectional_qPos :
    (s.toBidirectional Z).qPos = s.q := rfl
@[simp, grind =] lemma UnidirectionalGasSchedule.toBidirectional_qNeg :
    (s.toBidirectional Z).qNeg = 0 := rfl
@[simp, grind =] lemma UnidirectionalGasSchedule.toBidirectional_y (e : GNode × GNode) (t : Fin T) :
    (s.toBidirectional Z).y e t = 1 := rfl
end UniToBi

/-- Under `IsOneWayOrientation net.gas.pipelines` and Big-$M$ dominance `s.q e t ≤ M`, every
feasible unidirectional gas schedule embeds via `toBidirectional` into a feasible bidirectional
schedule with identical operational cost and identical linepack trajectory. -/
theorem toBidirectional_feasible {Bus Gen Wind ELoad GNode GSupp GLoad : Type*}
    [DecidableEq GNode] [Fintype GSupp] {T : ℕ}
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) (s : UnidirectionalGasSchedule GNode GSupp T) (M : ℝ)
    (hOneWay : IsOneWayOrientation net.gas.pipelines)
    (hqM : ∀ e ∈ net.gas.pipelines, ∀ t : Fin T, s.q e t ≤ M)
    (hSP : IsSupplyPressureBounded net.gas s.g s.pr)
    (hComp : IsActiveCompressorBounded net.gas s.pr) (hWey : IsWeymouthUni net.gas s)
    (hFlow : IsFlowUni net.gas s) (hLP : IsLinepackUni net.gas s)
    (hBal : IsGasBalanceUni net.gas sp.p s) :
    let sb := s.toBidirectional net.gas.pipelines
    totalOperationalCost net sp sb.g = totalOperationalCost net sp s.g ∧ sb.h = s.h ∧
      IsSupplyPressureBounded net.gas sb.g sb.pr ∧ IsActiveCompressorBounded net.gas sb.pr ∧
      IsWeymouthBi net.gas sb ∧ IsFlowSplitBi net.gas M sb ∧
      IsLinepackBi net.gas sb ∧ IsGasBalanceBi net.gas sp.p sb := by
  dsimp only
  refine ⟨rfl, rfl, hSP, hComp, ?_, ?_, ?_, ?_⟩
  · intro e he hGam t
    simp only [UnidirectionalGasSchedule.toBidirectional_q,
      UnidirectionalGasSchedule.toBidirectional_pr, abs_of_nonneg (hFlow.1 e he t), ← sq]
    exact hWey e he hGam t
  · refine ⟨fun e _ t ↦ by simp, fun e he t ↦ by simp [hFlow.1 e he t, hqM e he t],
      fun e _ t ↦ by simp, fun e he t ↦ by simp [UnidirectionalGasSchedule.toBidirectional, he,
        hFlow.2 e he t], fun e he t ↦ ?_, fun e he _ t ↦ hFlow.1 e he t,
      fun _ _ _ ↦ Optimization.isBinary_one⟩
    simp [UnidirectionalGasSchedule.toBidirectional, hOneWay.swap_notMem he]
  · refine ⟨hLP.1, fun e he t ↦ ?_, hLP.2.2⟩
    simp [UnidirectionalGasSchedule.toBidirectional, he, hOneWay.swap_notMem he, hLP.2.1 e he t]
  · intro m t
    have hOutEq : netPipelineOutflowBi net.gas.pipelines (s.toBidirectional net.gas.pipelines).qIn
          (s.toBidirectional net.gas.pipelines).qOut m t =
        netPipelineOutflowUni net.gas.pipelines s.qIn s.qOut m t := by
      simp only [netPipelineOutflowBi_apply, netPipelineOutflowUni_apply]
      have h1 : (∑ e ∈ net.gas.pipelines with e.1 = m,
            ((s.toBidirectional net.gas.pipelines).qIn e t -
              (s.toBidirectional net.gas.pipelines).qOut e.swap t)) =
          ∑ e ∈ net.gas.pipelines with e.1 = m, s.qIn e t :=
        Finset.sum_congr rfl fun e he ↦ by
          have heZ := (Finset.mem_filter.mp he).1
          simp [UnidirectionalGasSchedule.toBidirectional, heZ, hOneWay.swap_notMem heZ]
      have h2 : (∑ e ∈ net.gas.pipelines with e.2 = m,
            ((s.toBidirectional net.gas.pipelines).qIn e.swap t -
              (s.toBidirectional net.gas.pipelines).qOut e t)) =
          -∑ e ∈ net.gas.pipelines with e.2 = m, s.qOut e t := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heZ := (Finset.mem_filter.mp he).1
        simp [UnidirectionalGasSchedule.toBidirectional, heZ, hOneWay.swap_notMem heZ]
      rw [h1, h2, sub_eq_add_neg]
    rw [UnidirectionalGasSchedule.toBidirectional_g, hOutEq]; exact hBal m t

end Papers.arxiv_2204_11246
