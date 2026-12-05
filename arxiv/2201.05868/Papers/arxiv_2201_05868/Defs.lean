module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Bill-of-Materials Network and Tensorized Inventory Simulation Definitions

This module defines the Bill-of-Materials (BOM) network carriers, componentwise replenishment and
proportional-allocation operators, Algorithm 1 (`alg:simulation`), and Appendix inventory-position
accounting quantities from Tan Wang and L. Jeff Hong, *Large-Scale Inventory Optimization: A
Recurrent-Neural-Networks-Inspired Simulation Approach* (`arXiv:2201.05868v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2201_05868.upstreamItems`, `downstreamItems`, `IsRawMaterial`,
  `IsProductionItem`: BOM item categories and component neighborhoods.
* `Papers.arxiv_2201_05868.bomEdgeSet`, `bomEdgeCount`, `bomDensity`, `bomAvgInDegree`,
  `BomWalk`, `bomLayerCount`: directed BOM network sparsity metrics and layer count.
* `Papers.arxiv_2201_05868.baseStockOrderMap`, `iterOrderVec`, `fillRateScalar`, `fillRateVec`,
  `minUpstreamFillRate`, `prodQtyVec`: single-period ordering, proportional fill-rate allocation,
  and production operators.
* `Papers.arxiv_2201_05868.PeriodVariables`, `tensorizedSimStep`, `tensorizedSimRun`,
  `cumulativeCost`: Algorithm 1 (`alg:simulation`) tensorized multi-period inventory simulation.
* `Papers.arxiv_2201_05868.NonCrossingLeadTimes`, `onOrderQty`, `internalBacklog`,
  `inventoryPositionAccounting`: Appendix Equations (`eq.OO`), (`eq.Btiin`), and (`eq.IPti-def`).

## Source correspondence

* Section 2.1 (`subsec:simu-approach`), Equations (`eq.IPti-recursive`), (`eq.Iti-start`),
  (`eq.Btiout`), (`eq.Mti`), (`eq.Otib`), (`eq.Iti-end`), (`eq:optprob`): `main.tex:174-268`.
* Section 4.1–4.2 (`subsec:bom-net`, `subsec:model-imple`), Equation (`eqn:sparsity`),
  Algorithm 1 (`alg:simulation`): `main.tex:352-422`.
* Appendix (`eq.IPti-def`, `eq.OO`, `eq.Btiin`): `main.tex:1013-1046`.

## Formalization Notes

* Equation (`eq.Mti`, `main.tex:230`) writes $a_{i,j} \ne 0$ whereas Algorithm 1
  (`main.tex:413`), Section 5.1.1 (`main.tex:461`), Algorithm 2 (`main.tex:489`), and
  Algorithm 3 (`main.tex:553`) write $a_{j,i} \ne 0$ for upstream components of item $i$;
  both `prodQtyVec` ($a_{j,i} \ne 0$) and `prodQtyVecDownstreamLiteral` ($a_{i,j} \ne 0$)
  are provided.
-/

public section

namespace Papers.arxiv_2201_05868

open Matrix BigOperators

/-! ### Section 4.1: Bill-of-Materials (BOM) Matrix, Item Categories, Sparsity, and Layers -/

/-- Upstream components $j$ required to assemble one unit of item $i$, characterized by
$A_{j,i} \ne 0$ where $A_{j,i}$ is the number of units of $j$ needed per unit of $i$. -/
noncomputable def upstreamItems {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j ↦ A j i ≠ 0)

@[simp]
theorem mem_upstreamItems_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    j ∈ upstreamItems A i ↔ A j i ≠ 0 := by
  classical
  change j ∈ Finset.univ.filter (fun k ↦ A k i ≠ 0) ↔ A j i ≠ 0
  simp

/-- Immediate downstream items $j$ that directly consume component $i$, characterized by
$A_{i,j} \ne 0$. -/
noncomputable def downstreamItems {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j ↦ A i j ≠ 0)

@[simp]
theorem mem_downstreamItems_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    j ∈ downstreamItems A i ↔ A i j ≠ 0 := by
  classical
  change j ∈ Finset.univ.filter (fun k ↦ A i k ≠ 0) ↔ A i j ≠ 0
  simp

/-- An item $i$ is a raw material (procurement item) if no upstream component in the BOM is
required to produce it ($\forall j,\, A_{j,i} = 0$). -/
def IsRawMaterial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Prop :=
  ∀ j : Fin n, A j i = 0

@[simp]
theorem isRawMaterial_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    IsRawMaterial A i ↔ ∀ j : Fin n, A j i = 0 := by
  rfl

/-- An item $i$ is a production item (sub-assembly or final product) if at least one upstream
component has $A_{j,i} \ne 0$. -/
def IsProductionItem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Prop :=
  ∃ j : Fin n, A j i ≠ 0

@[simp]
theorem isProductionItem_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    IsProductionItem A i ↔ ∃ j : Fin n, A j i ≠ 0 := by
  rfl

@[simp]
theorem upstreamItems_nonempty_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (upstreamItems A i).Nonempty ↔ IsProductionItem A i := by
  simp [Finset.Nonempty]

/-- Directed off-diagonal arcs $(i, j)$ with $i \ne j$ and positive BOM requirement
$0 < A_{i,j}$. -/
noncomputable def bomEdgeSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun e ↦ e.1 ≠ e.2 ∧ 0 < A e.1 e.2)

@[simp]
theorem mem_bomEdgeSet_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n) :
    e ∈ bomEdgeSet A ↔ e.1 ≠ e.2 ∧ 0 < A e.1 e.2 := by
  classical
  change e ∈ Finset.univ.filter (fun x ↦ x.1 ≠ x.2 ∧ 0 < A x.1 x.2) ↔ _
  simp

/-- Total number of directed edges $m$ in the BOM network. -/
noncomputable def bomEdgeCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (bomEdgeSet A).card

theorem bomEdgeCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bomEdgeCount A = (bomEdgeSet A).card := by
  rfl

/-- Directed network density $\rho = m / (n (n - 1))$ for $n \ge 2$ (and $0$ when $n \le 1$). -/
noncomputable def bomDensity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if n ≤ 1 then 0 else (bomEdgeCount A : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))

theorem bomDensity_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bomDensity A = if n ≤ 1 then 0 else (bomEdgeCount A : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rfl

@[simp]
theorem bomDensity_of_two_le {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    bomDensity A = (bomEdgeCount A : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  change (if n ≤ 1 then 0 else _) = _
  split_ifs with h
  · omega
  · rfl

/-- Average in-degree $\langle k \rangle = m / n$ of the BOM network (and $0$ when $n = 0$). -/
noncomputable def bomAvgInDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if n = 0 then 0 else (bomEdgeCount A : ℝ) / (n : ℝ)

theorem bomAvgInDegree_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bomAvgInDegree A = if n = 0 then 0 else (bomEdgeCount A : ℝ) / (n : ℝ) := by
  rfl

@[simp]
theorem bomAvgInDegree_of_pos {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    bomAvgInDegree A = (bomEdgeCount A : ℝ) / (n : ℝ) := by
  change (if n = 0 then 0 else _) = _
  split_ifs with h
  · omega
  · rfl

/-- A directed walk of length $r$ from item $i$ to item $j$ along positive-weight arcs of $A$. -/
inductive BomWalk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → Fin n → Type
  | nil (i : Fin n) : BomWalk A 0 i i
  | cons {r : ℕ} {i k j : Fin n} (h : 0 < A i k) (w : BomWalk A r k j) :
      BomWalk A (r + 1) i j

/-- Number of BOM layers $n_l = \sup \{ r \in \mathbb{N} \mid \exists i, j,\, (A^r)_{i,j} > 0 \}
+ 1$. For any nilpotent BOM matrix $A$ (acyclic production network), the set of positive-entry
exponents is finite and bounded above by $n - 1$. -/
noncomputable def bomLayerCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sSup {r : ℕ | ∃ i j : Fin n, 0 < (A ^ r) i j} + 1

theorem bomLayerCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bomLayerCount A = sSup {r : ℕ | ∃ i j : Fin n, 0 < (A ^ r) i j} + 1 := by
  rfl

/-! ### Section 2.1 & Section 4.2: Single-Period Ordering, Fill-Rate, and Production Maps -/

/-- Effective outside demand with $D_0^{\mathrm{out}} = 0$ at period $0$. -/
def effDemand {n : ℕ} (dOut : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  if t = 0 then 0 else dOut t

@[simp]
theorem effDemand_zero {n : ℕ} (dOut : ℕ → Fin n → ℝ) :
    effDemand dOut 0 = 0 := by
  rfl

@[simp]
theorem effDemand_of_pos {n : ℕ} (dOut : ℕ → Fin n → ℝ) {t : ℕ} (ht : 0 < t) :
    effDemand dOut t = dOut t := by
  change (if t = 0 then 0 else dOut t) = dOut t
  split_ifs with h
  · omega
  · rfl

/-- Internal demand vector $D_t^{\mathrm{in}} = O_t A^{\mathsf{T}}$ with $i$-th component
$\sum_j A_{i,j} O_{t,j}$. -/
def internalDemandVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ord : Fin n → ℝ) : Fin n → ℝ :=
  ord ᵥ* Aᵀ

@[simp]
theorem internalDemandVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ord : Fin n → ℝ)
    (i : Fin n) :
    internalDemandVec A ord i = (ord ᵥ* Aᵀ) i := by
  rfl

/-- One-step base-stock replenishment order operator
$O \mapsto -\min(0, IP - D^{\mathrm{out}} - O A^{\mathsf{T}} - S)$. -/
def baseStockOrderMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ip dOut s ord : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ -min 0 (ip i - dOut i - (ord ᵥ* Aᵀ) i - s i)

@[simp]
theorem baseStockOrderMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s ord : Fin n → ℝ) (i : Fin n) :
    baseStockOrderMap A ip dOut s ord i = -min 0 (ip i - dOut i - (ord ᵥ* Aᵀ) i - s i) := by
  rfl

/-- Initial replenishment order step $O_t^{(0)} = -\min(0, IP_t - D_t^{\mathrm{out}} - S)$
prior to propagating internal downstream orders. -/
def initialOrderVec {n : ℕ} (ip dOut s : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -min 0 (ip i - dOut i - s i)

@[simp]
theorem initialOrderVec_apply {n : ℕ} (ip dOut s : Fin n → ℝ) (i : Fin n) :
    initialOrderVec ip dOut s i = -min 0 (ip i - dOut i - s i) := by
  rfl

/-- Iterated replenishment order vector after $k$ inner-loop updates of Algorithm 1. -/
def iterOrderVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ip dOut s : Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  (baseStockOrderMap A ip dOut s)^[k] (initialOrderVec ip dOut s)

@[simp]
theorem iterOrderVec_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ip dOut s : Fin n → ℝ) :
    iterOrderVec A ip dOut s 0 = initialOrderVec ip dOut s := by
  rfl

@[simp]
theorem iterOrderVec_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ip dOut s : Fin n → ℝ)
    (k : ℕ) :
    iterOrderVec A ip dOut s (k + 1) =
      baseStockOrderMap A ip dOut s (iterOrderVec A ip dOut s k) := by
  exact Function.iterate_succ_apply' (baseStockOrderMap A ip dOut s) k (initialOrderVec ip dOut s)

/-- Proportional allocation fill rate $\min(\mathrm{avail} / \mathrm{need}, 1)$ for positive
total downstream component demand `0 < need`, and $1$ when `need ≤ 0` (guarding division by
zero when no downstream production order requires the item). -/
noncomputable def fillRateScalar (avail need : ℝ) : ℝ :=
  if need ≤ 0 then 1 else min (avail / need) 1

theorem fillRateScalar_def (avail need : ℝ) :
    fillRateScalar avail need = if need ≤ 0 then 1 else min (avail / need) 1 := by
  rfl

@[simp]
theorem fillRateScalar_of_pos (avail : ℝ) {need : ℝ} (h : 0 < need) :
    fillRateScalar avail need = min (avail / need) 1 := by
  change (if need ≤ 0 then 1 else min (avail / need) 1) = min (avail / need) 1
  split_ifs with hle
  · linarith
  · rfl

@[simp]
theorem fillRateScalar_of_nonpos (avail : ℝ) {need : ℝ} (h : need ≤ 0) :
    fillRateScalar avail need = 1 := by
  change (if need ≤ 0 then 1 else min (avail / need) 1) = 1
  simp [h]

/-- Element-wise fill rate vector $r_t = \min(I_t^0 / I_t^{\mathrm{need}}, 1)$. -/
noncomputable def fillRateVec {n : ℕ} (i0 iNeed : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fillRateScalar (i0 i) (iNeed i)

@[simp]
theorem fillRateVec_apply {n : ℕ} (i0 iNeed : Fin n → ℝ) (i : Fin n) :
    fillRateVec i0 iNeed i = fillRateScalar (i0 i) (iNeed i) := by
  rfl

/-- Bottleneck upstream component fill rate $k_{t,i} = \min_{j : A_{j,i} \ne 0} r_{t,j}$ for a
production item $i$, and $0$ for raw materials. -/
noncomputable def minUpstreamFillRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (i : Fin n) : ℝ := by
  classical
  exact if h : (upstreamItems A i).Nonempty then (upstreamItems A i).inf' h r else 0

theorem minUpstreamFillRate_of_nonempty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    {i : Fin n} (h : (upstreamItems A i).Nonempty) :
    minUpstreamFillRate A r i = (upstreamItems A i).inf' h r := by
  classical
  change (if h' : (upstreamItems A i).Nonempty then (upstreamItems A i).inf' h' r else 0) = _
  simp [h]

theorem minUpstreamFillRate_of_isRawMaterial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) {i : Fin n} (h : IsRawMaterial A i) :
    minUpstreamFillRate A r i = 0 := by
  classical
  have hemp : ¬ (upstreamItems A i).Nonempty := by
    rw [upstreamItems_nonempty_iff, isProductionItem_iff]
    push Not
    exact h
  change (if h' : (upstreamItems A i).Nonempty then (upstreamItems A i).inf' h' r else 0) = 0
  simp [hemp]

/-- Production quantity vector $M_t$ from Algorithm 1 (`line-simu:Mti`): for each production
item $i$, $M_{t,i} = (\min_{j : A_{j,i} \ne 0} r_{t,j}) (O_{t,i} + O_{t-1,i}^b)$, and $0$ for
raw materials. -/
noncomputable def prodQtyVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r ord obPrev : Fin n → ℝ) :
    Fin n → ℝ := by
  classical
  exact fun i ↦
    if (upstreamItems A i).Nonempty then
      minUpstreamFillRate A r i * (ord i + obPrev i)
    else 0

theorem prodQtyVec_of_isProductionItem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r ord obPrev : Fin n → ℝ) {i : Fin n} (h : IsProductionItem A i) :
    prodQtyVec A r ord obPrev i = minUpstreamFillRate A r i * (ord i + obPrev i) := by
  classical
  have hne : (upstreamItems A i).Nonempty := (upstreamItems_nonempty_iff A i).mpr h
  change (if (upstreamItems A i).Nonempty then _ else 0) = _
  simp [hne]

theorem prodQtyVec_of_isRawMaterial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r ord obPrev : Fin n → ℝ) {i : Fin n} (h : IsRawMaterial A i) :
    prodQtyVec A r ord obPrev i = 0 := by
  classical
  have hemp : ¬ (upstreamItems A i).Nonempty := by
    rw [upstreamItems_nonempty_iff, isProductionItem_iff]
    push Not
    exact h
  change (if (upstreamItems A i).Nonempty then _ else 0) = 0
  simp [hemp]

/-- Literal downstream-indexed production formula from Equation (`eq.Mti`, `main.tex:230`),
using $A_{i,j} \ne 0$ instead of $A_{j,i} \ne 0$, retained solely to exhibit the transposed-index
counterexample in `ErrataCounterexamples`. -/
noncomputable def prodQtyVecDownstreamLiteral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r ord obPrev : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact if h : (downstreamItems A i).Nonempty then
    ((downstreamItems A i).inf' h r) * (ord i + obPrev i)
  else 0

theorem prodQtyVecDownstreamLiteral_of_nonempty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r ord obPrev : Fin n → ℝ) {i : Fin n} (h : (downstreamItems A i).Nonempty) :
    prodQtyVecDownstreamLiteral A r ord obPrev i =
      ((downstreamItems A i).inf' h r) * (ord i + obPrev i) := by
  classical
  change (if h' : (downstreamItems A i).Nonempty then _ else 0) = _
  simp [h]

/-! ### Algorithm 1 (`alg:simulation`): Tensorized Multi-Period Inventory Simulation -/

/-- Period-level inventory, order, production, pipeline arrival, and cost variables of the
tensorized simulation algorithm (`alg:simulation`). -/
@[ext]
structure PeriodVariables (n : ℕ) where
  /-- Inventory position $IP_t$ at the start of period $t$. -/
  ip : Fin n → ℝ
  /-- Ending on-hand inventory $I_t$ of period $t$. -/
  inv : Fin n → ℝ
  /-- Replenishment order vector $O_t$ placed in period $t$. -/
  ord : Fin n → ℝ
  /-- Beginning-of-period post-outside-demand on-hand inventory $I_t^0$. -/
  i0 : Fin n → ℝ
  /-- Backlogged outside demand $B_t^{\mathrm{out}}$ at the end of period $t$. -/
  bOut : Fin n → ℝ
  /-- Component needed inventory $I_t^{\mathrm{need}} = (O_t + O_{t-1}^b) A^{\mathsf{T}}$. -/
  iNeed : Fin n → ℝ
  /-- Pre-truncation net inventory $I_t^{\mathrm{temp}} = I_{t-1} + P_t - B_{t-1}^{\mathrm{out}}
  - D_t^{\mathrm{out}}$. -/
  iTemp : Fin n → ℝ
  /-- Component fill rate vector $r_t$. -/
  fill : Fin n → ℝ
  /-- Started production quantity vector $M_t$. -/
  prod : Fin n → ℝ
  /-- Backlogged production order vector $O_t^b$. -/
  ordBacklog : Fin n → ℝ
  /-- Scheduled pipeline arrivals $P_{\tau, i}$ indexed by arrival period $\tau$. -/
  arrivals : ℕ → Fin n → ℝ
  /-- Single-period holding plus stockout penalty cost $C_t$. -/
  periodCost : ℝ
  /-- Cumulative cost $C_t^{\mathrm{sum}} = \sum_{u=1}^t C_u$. -/
  cumCost : ℝ

/-- Initial period-$0$ simulation variables (`alg:simulation` Initialization). -/
def initPeriodVariables {n : ℕ} (iInit : Fin n → ℝ) : PeriodVariables n where
  ip := iInit
  inv := iInit
  ord := 0
  i0 := 0
  bOut := 0
  iNeed := 0
  iTemp := 0
  fill := 0
  prod := 0
  ordBacklog := 0
  arrivals := 0
  periodCost := 0
  cumCost := 0

@[simp] theorem initPeriodVariables_ip {n : ℕ} (iInit : Fin n → ℝ) :
    (initPeriodVariables iInit).ip = iInit := by rfl

@[simp] theorem initPeriodVariables_inv {n : ℕ} (iInit : Fin n → ℝ) :
    (initPeriodVariables iInit).inv = iInit := by rfl

@[simp] theorem initPeriodVariables_ord {n : ℕ} (iInit : Fin n → ℝ) :
    (initPeriodVariables iInit).ord = 0 := by rfl

@[simp] theorem initPeriodVariables_bOut {n : ℕ} (iInit : Fin n → ℝ) :
    (initPeriodVariables iInit).bOut = 0 := by rfl

@[simp] theorem initPeriodVariables_ordBacklog {n : ℕ} (iInit : Fin n → ℝ) :
    (initPeriodVariables iInit).ordBacklog = 0 := by rfl

@[simp] theorem initPeriodVariables_arrivals {n : ℕ} (iInit : Fin n → ℝ) :
    (initPeriodVariables iInit).arrivals = 0 := by rfl

@[simp] theorem initPeriodVariables_cumCost {n : ℕ} (iInit : Fin n → ℝ) :
    (initPeriodVariables iInit).cumCost = 0 := by rfl

/-- Shipped quantity leaving procurement or production start in period $t$: $O_{t,i}$ for raw
materials and $M_{t,i}$ for production items. -/
noncomputable def shippedQtyVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ord prod : Fin n → ℝ) :
    Fin n → ℝ := by
  classical
  exact fun i ↦ if (upstreamItems A i).Nonempty then prod i else ord i

theorem shippedQtyVec_of_isProductionItem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ord prod : Fin n → ℝ) {i : Fin n} (h : IsProductionItem A i) :
    shippedQtyVec A ord prod i = prod i := by
  classical
  have hne : (upstreamItems A i).Nonempty := (upstreamItems_nonempty_iff A i).mpr h
  change (if (upstreamItems A i).Nonempty then prod i else ord i) = prod i
  simp [hne]

theorem shippedQtyVec_of_isRawMaterial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ord prod : Fin n → ℝ) {i : Fin n} (h : IsRawMaterial A i) :
    shippedQtyVec A ord prod i = ord i := by
  classical
  have hemp : ¬ (upstreamItems A i).Nonempty := by
    rw [upstreamItems_nonempty_iff, isProductionItem_iff]
    push Not
    exact h
  change (if (upstreamItems A i).Nonempty then prod i else ord i) = ord i
  simp [hemp]

/-- Single period $t \ge 1$ transition of Algorithm 1 (`alg:simulation`) with `numInner`
inner replenishment iterations (`bomLayerCount A - 1`). Pipeline arrivals accumulate additively
at period `t + leadTime t i` so random lead times conserve total on-order quantities (and agree
identically with overwrite assignment whenever arrival periods do not collide). -/
noncomputable def tensorizedSimStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) (prev : PeriodVariables n) : PeriodVariables n :=
  let ip_t := prev.ip + prev.ord - (prev.ord ᵥ* Aᵀ) - effDemand dOut (t - 1)
  let o_t := iterOrderVec A ip_t (dOut t) s.ofLp numInner
  let p_t := prev.arrivals t
  let iTemp_t := prev.inv + p_t - prev.bOut - dOut t
  let i0_t := fun i ↦ max 0 (iTemp_t i)
  let bOut_t := fun i ↦ -min 0 (iTemp_t i)
  let iNeed_t := (o_t + prev.ordBacklog) ᵥ* Aᵀ
  let r_t := fillRateVec i0_t iNeed_t
  let m_t := prodQtyVec A r_t o_t prev.ordBacklog
  let ship_t := shippedQtyVec A o_t m_t
  let nextArr := fun τ i ↦
    prev.arrivals τ i + if τ = t + leadTime t i then ship_t i else 0
  let ob_t := o_t + prev.ordBacklog - m_t
  let inv_t := i0_t - (m_t ᵥ* Aᵀ)
  let c_t := ∑ i : Fin n, (h i * inv_t i + p i * bOut_t i)
  { ip := ip_t
    inv := inv_t
    ord := o_t
    i0 := i0_t
    bOut := bOut_t
    iNeed := iNeed_t
    iTemp := iTemp_t
    fill := r_t
    prod := m_t
    ordBacklog := ob_t
    arrivals := nextArr
    periodCost := c_t
    cumCost := prev.cumCost + c_t }

theorem tensorizedSimStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) (prev : PeriodVariables n) :
    tensorizedSimStep A numInner dOut leadTime h p s t prev =
      let ip_t := prev.ip + prev.ord - (prev.ord ᵥ* Aᵀ) - effDemand dOut (t - 1)
      let o_t := iterOrderVec A ip_t (dOut t) s.ofLp numInner
      let p_t := prev.arrivals t
      let iTemp_t := prev.inv + p_t - prev.bOut - dOut t
      let i0_t := fun i ↦ max 0 (iTemp_t i)
      let bOut_t := fun i ↦ -min 0 (iTemp_t i)
      let iNeed_t := (o_t + prev.ordBacklog) ᵥ* Aᵀ
      let r_t := fillRateVec i0_t iNeed_t
      let m_t := prodQtyVec A r_t o_t prev.ordBacklog
      let ship_t := shippedQtyVec A o_t m_t
      let nextArr := fun τ i ↦
        prev.arrivals τ i + if τ = t + leadTime t i then ship_t i else 0
      let ob_t := o_t + prev.ordBacklog - m_t
      let inv_t := i0_t - (m_t ᵥ* Aᵀ)
      let c_t := ∑ i : Fin n, (h i * inv_t i + p i * bOut_t i)
      { ip := ip_t, inv := inv_t, ord := o_t, i0 := i0_t, bOut := bOut_t,
        iNeed := iNeed_t, iTemp := iTemp_t, fill := r_t, prod := m_t,
        ordBacklog := ob_t, arrivals := nextArr, periodCost := c_t,
        cumCost := prev.cumCost + c_t } := by
  rfl

/-- Full period-$t$ trajectory (`t = 0, 1, ..., T`) of Algorithm 1 (`alg:simulation`), using
`bomLayerCount A - 1` inner replenishment iterations. -/
noncomputable def tensorizedSimRun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℕ → PeriodVariables n
  | 0 => initPeriodVariables iInit
  | t + 1 =>
      tensorizedSimStep A (bomLayerCount A - 1) dOut leadTime h p s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t)

@[simp]
theorem tensorizedSimRun_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    tensorizedSimRun A iInit dOut leadTime h p s 0 = initPeriodVariables iInit := by
  rfl

@[simp]
theorem tensorizedSimRun_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    tensorizedSimRun A iInit dOut leadTime h p s (t + 1) =
      tensorizedSimStep A (bomLayerCount A - 1) dOut leadTime h p s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t) := by
  rfl

/-- Sample-path cumulative cost $C_T^{\mathrm{sum}}(S) = \sum_{t=1}^T C_t(S)$ over $T$ periods. -/
noncomputable def cumulativeCost {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (tensorizedSimRun A iInit dOut leadTime h p s T).cumCost

theorem cumulativeCost_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) :
    cumulativeCost A iInit dOut leadTime h p T s =
      (tensorizedSimRun A iInit dOut leadTime h p s T).cumCost := by
  rfl

/-! ### Appendix Accounting Quantities (`eq.IPti-def`, `eq.OO`, `eq.Btiin`) -/

/-- Non-crossing arrival condition on lead times: distinct order periods $u_1 \ne u_2$ for item
$i$ do not arrive in the same period $u_1 + l_{u_1, i} = u_2 + l_{u_2, i}$. Holds automatically
for deterministic time-invariant lead times. -/
def NonCrossingLeadTimes {n : ℕ} (T : ℕ) (leadTime : ℕ → Fin n → ℕ) : Prop :=
  ∀ (i : Fin n) {u₁ u₂ : ℕ}, 1 ≤ u₁ → u₁ ≤ T → 1 ≤ u₂ → u₂ ≤ T →
    u₁ + leadTime u₁ i = u₂ + leadTime u₂ i → u₁ = u₂

theorem nonCrossingLeadTimes_iff {n : ℕ} (T : ℕ) (leadTime : ℕ → Fin n → ℕ) :
    NonCrossingLeadTimes T leadTime ↔
      ∀ (i : Fin n) {u₁ u₂ : ℕ}, 1 ≤ u₁ → u₁ ≤ T → 1 ≤ u₂ → u₂ ≤ T →
        u₁ + leadTime u₁ i = u₂ + leadTime u₂ i → u₁ = u₂ := by
  rfl

/-- Appendix Equation (`eq.OO`): on-order quantity $OO_{t,i} = \sum_{u=1}^{t-1} (O_{u,i} -
P_{u,i})$ at the beginning of period $t \ge 1$. -/
def onOrderQty {n : ℕ} (ord arr : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) : ℝ :=
  ∑ u ∈ Finset.Ico 1 t, (ord u i - arr u i)

@[simp]
theorem onOrderQty_apply {n : ℕ} (ord arr : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    onOrderQty ord arr t i = ∑ u ∈ Finset.Ico 1 t, (ord u i - arr u i) := by
  rfl

/-- Appendix Equation (`eq.Btiin`): backlogged internal demand
$B_{t,i}^{\mathrm{in}} = \sum_j A_{i,j} O_{t,j}^b$. -/
def internalBacklog {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ordBacklog : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j : Fin n, A i j * ordBacklog j

@[simp]
theorem internalBacklog_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ordBacklog : Fin n → ℝ)
    (i : Fin n) :
    internalBacklog A ordBacklog i = ∑ j : Fin n, A i j * ordBacklog j := by
  rfl

/-- Appendix Equation (`eq.IPti-def`): accounting definition of inventory position
$IP_{t,i} = I_{t-1,i} + OO_{t,i} - (B_{t-1,i}^{\mathrm{out}} + B_{t-1,i}^{\mathrm{in}})$. -/
def inventoryPositionAccounting {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (inv bOut ordBacklog ord arr : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) : ℝ :=
  inv (t - 1) i + onOrderQty ord arr t i -
    (bOut (t - 1) i + internalBacklog A (ordBacklog (t - 1)) i)

@[simp]
theorem inventoryPositionAccounting_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (inv bOut ordBacklog ord arr : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    inventoryPositionAccounting A inv bOut ordBacklog ord arr t i =
      inv (t - 1) i + onOrderQty ord arr t i -
        (bOut (t - 1) i + internalBacklog A (ordBacklog (t - 1)) i) := by
  rfl

end Papers.arxiv_2201_05868
