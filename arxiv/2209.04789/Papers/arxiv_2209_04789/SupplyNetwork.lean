module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose I. Caiza, Ian Walter, Jitesh H.
   Panchal, Junjie Qin, Philip E. Pare, "Optimal Ordering Policies for Multi-Echelon Supply
   Networks", arXiv:2209.04789 (v1), https://arxiv.org/abs/2209.04789. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Multi-Echelon Supply Network Model, Inventory Dynamics, and Demand Propagation

This module formalizes the multi-echelon supply network model, the 3-firm
notation example, and the simulation dynamics and 15-firm Kodak supply
chain network of Caiza, Walter,
Panchal, Qin, and Paré (`arXiv:2209.04789v1`) on `Digraph V`, `ProbabilityTheory.iIndepFun`, and
Lebesgue-induced probability measures:

1. **Supply network structure (`SupplyNetwork`)**: directed acyclic material-flow graph
   $\mathcal{G} = (\mathcal{V}, \mathcal{E})$, echelon indices $l_i \in \{1, \dots, L\}$ strictly
   decreasing along downstream arcs with distributors ($l_i = 1$) characterized as sinks,
   nonnegative bills of materials $B_i$ supported on upstream suppliers $\mathcal{N}_i^+$,
   inventory capacity bounds $[x^L_{ir}, x^U_{ir}]$, and unit production, shortage, and holding
   costs $(c_i, s_i, h_i) > 0$.
2. **Inventory dynamics and demand propagation**: ideal on-hand stock
   $y_{ir}^k = x_{ir}^k + N_i^k B_{ir}$, realized on-hand stock
   $\tilde{y}_{ir}^k = x_{ir}^k + \tilde{u}_{ir}^k$, ideal inventory update
   `\eqref{eq:init_inv_dynamics}`, nonnegative realized inventory update `\eqref{eq:inv_dynamics}`,
   supplier demand aggregation `\eqref{eq:Udef}`, floor production policy `floorProductionPolicy`,
   value-chain cost constraints `\eqref{eq:cost_constraint}` and `\eqref{eq:shortage_constraint}`,
   and independent bounded distributor demand processes `IsDistributorDemandProcess`.
3. **Concrete network witnesses**: the 3-node, 2-echelon notation network `notationExampleNetwork`
   from Figure 1 and the 15-node, 8-echelon Kodak network
   `kodakSupplyNetwork` from Figure 2 (`\label{fig:simulation_network}`, TikZ diagram source
   `tikz_figures/kodak_graph.tex`), together with distributor characterizations, monotone value
   costs, and an i.i.d. atomless uniform distributor demand process witness across both firms and
   time stages.

## Main declarations

* `Papers.arxiv_2209_04789.SupplyNetwork`,
  `Papers.arxiv_2209_04789.SupplyNetwork.isAcyclic`,
  `Papers.arxiv_2209_04789.SupplyNetwork.distributors`,
  `Papers.arxiv_2209_04789.SupplyNetwork.suppliers`,
  `Papers.arxiv_2209_04789.SupplyNetwork.inNeighbors`,
  `Papers.arxiv_2209_04789.SupplyNetwork.outNeighbors`.
* `Papers.arxiv_2209_04789.SupplyNetwork.onHandStock`,
  `Papers.arxiv_2209_04789.SupplyNetwork.realizedOnHandStock`,
  `Papers.arxiv_2209_04789.SupplyNetwork.idealInventoryStep`,
  `Papers.arxiv_2209_04789.SupplyNetwork.realizedInventoryStep`,
  `Papers.arxiv_2209_04789.SupplyNetwork.supplierDemand`,
  `Papers.arxiv_2209_04789.SupplyNetwork.floorProductionPolicy`,
  `Papers.arxiv_2209_04789.SupplyNetwork.HasMonotoneValueCosts`,
  `Papers.arxiv_2209_04789.SupplyNetwork.IsDistributorDemandProcess`.
* `Papers.arxiv_2209_04789.notationExampleNetwork`,
  `Papers.arxiv_2209_04789.kodakSupplyNetwork`,
  `Papers.arxiv_2209_04789.kodakSupplyNetwork_distributors`,
  `Papers.arxiv_2209_04789.kodakSupplyNetwork_hasMonotoneValueCosts`,
  `Papers.arxiv_2209_04789.exists_not_hasMonotoneValueCosts`,
  `Papers.arxiv_2209_04789.exists_kodakDistributorDemandProcess`.

## Source correspondence

* `\label{sec:model}` and `\label{fig:notation_fig}` (`main.tex` lines 237–563):
  `SupplyNetwork`, `SupplyNetwork.distributors`, `SupplyNetwork.suppliers`,
  `SupplyNetwork.onHandStock`, `SupplyNetwork.idealInventoryStep` (`\eqref{eq:init_inv_dynamics}`),
  `SupplyNetwork.supplierDemand` (`\eqref{eq:Udef}`), `SupplyNetwork.IsDistributorDemandProcess`,
  `notationExampleNetwork`.
* `\label{sec:simulations}` and `\label{fig:simulation_network}` (`main.tex` lines 765–865, figure
  source `tikz_figures/kodak_graph.tex`): `SupplyNetwork.realizedOnHandStock`,
  `SupplyNetwork.realizedInventoryStep` (`\eqref{eq:inv_dynamics}`),
  `SupplyNetwork.HasMonotoneValueCosts` (`\eqref{eq:cost_constraint}`,
  `\eqref{eq:shortage_constraint}`), `SupplyNetwork.floorProductionPolicy`, `kodakSupplyNetwork`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_04789

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Multi-Echelon Supply Network Structure -/

/-- A multi-echelon supply network on firm/product index type `V`, where each firm `i` produces a
distinct good `z_i`, directed edges `graph.Adj u v` represent material flow from upstream
supplier `u` to downstream firm `v`, echelons strictly decrease downstream from `numEchelons` down
to distributors at echelon `1` (the sinks of `graph`), and each firm carries a bill of materials
`bom i`, inventory bounds `[invLower i r, invUpper i r]`, and positive unit costs `(c_i, s_i, h_i)`.
-/
@[ext]
structure SupplyNetwork (V : Type*) where
  /-- Directed material-flow graph `G = (V, E)`: arc `(u, v)` flows from supplier `u` to `v`. -/
  graph : Digraph V
  /-- Total number of echelons `L ≥ 1`. -/
  numEchelons : ℕ
  /-- Positivity of the echelon count `L`. -/
  numEchelons_pos : 0 < numEchelons
  /-- Echelon assignment `l_i ∈ {1, ..., L}` (`1` is most downstream). -/
  echelon : V → ℕ
  /-- Every firm lies at echelon at least `1`. -/
  echelon_ge_one : ∀ v, 1 ≤ echelon v
  /-- Every firm lies at echelon at most `numEchelons`. -/
  echelon_le : ∀ v, echelon v ≤ numEchelons
  /-- Material flows strictly downstream: every edge decreases echelon index. -/
  echelon_strictMono_rev : ∀ {u v}, graph.Adj u v → echelon v < echelon u
  /-- Distributors (`echelon v = 1`) are precisely the sink nodes with no out-neighbors. -/
  distributor_iff_isSink : ∀ v, echelon v = 1 ↔ graph.IsSink v
  /-- Bill of materials `B_{ir}`: units of good `z_r` required per unit of good `z_i`. -/
  bom : V → V → ℝ
  /-- Bills of materials are nonnegative. -/
  bom_nonneg : ∀ i r, 0 ≤ bom i r
  /-- Only connected upstream suppliers appear with positive entries in `B_i`. -/
  bom_support : ∀ {i r}, 0 < bom i r → graph.Adj r i
  /-- Policy lower inventory bound `x^L_{ir}`. -/
  invLower : V → V → ℝ
  /-- Policy upper inventory bound `x^U_{ir}`. -/
  invUpper : V → V → ℝ
  /-- Lower inventory bounds do not exceed upper inventory bounds. -/
  invBounds_le : ∀ i r, invLower i r ≤ invUpper i r
  /-- Per-unit production cost `c_i > 0`. -/
  prodCost : V → ℝ
  /-- Per-unit shortage penalty `s_i > 0`. -/
  shortagePenalty : V → ℝ
  /-- Per-unit holding cost `h_i > 0`. -/
  holdingCost : V → ℝ
  /-- Strict positivity of production cost `c_i`. -/
  prodCost_pos : ∀ i, 0 < prodCost i
  /-- Strict positivity of shortage penalty `s_i`. -/
  shortagePenalty_pos : ∀ i, 0 < shortagePenalty i
  /-- Strict positivity of holding cost `h_i`. -/
  holdingCost_pos : ∀ i, 0 < holdingCost i

namespace SupplyNetwork

section BasicAPI

variable {V : Type*} (net : SupplyNetwork V)

/-- Every supply network graph is acyclic because directed arcs strictly decrease the echelon
index. -/
theorem isAcyclic : net.graph.IsAcyclic := by
  intro v hv
  have hlt : ∀ {a b : V}, Relation.TransGen net.graph.Adj a b → net.echelon b < net.echelon a := by
    intro a b hab
    induction hab with
    | single hadj => exact net.echelon_strictMono_rev hadj
    | tail _ hadj ih => exact (net.echelon_strictMono_rev hadj).trans ih
  exact Nat.lt_irrefl (net.echelon v) (hlt hv)

/-- No firm requires its own output good as a bill-of-materials input: `B_{ii} = 0`. -/
@[simp, grind =]
theorem bom_self (i : V) : net.bom i i = 0 := by
  refine le_antisymm ?_ (net.bom_nonneg i i)
  by_contra hlt
  push Not at hlt
  exact net.isAcyclic i (Relation.TransGen.single (net.bom_support hlt))

/-- The set of distributor firms (`l_v = 1`). -/
def distributors : Set V := {v | net.echelon v = 1}

/-- Definitional unfolding of `SupplyNetwork.distributors`. -/
lemma distributors_def : net.distributors = {v | net.echelon v = 1} := by rfl

/-- Membership characterization for `SupplyNetwork.distributors`. -/
@[simp, grind =]
theorem mem_distributors_iff {v : V} : v ∈ net.distributors ↔ net.echelon v = 1 := by rfl

/-- Distributors coincide with the sink vertices of the supply graph. -/
theorem distributors_eq_isSink : net.distributors = {v | net.graph.IsSink v} := by
  ext v
  exact net.distributor_iff_isSink v

/-- The set of supplier firms (`l_v > 1`). -/
def suppliers : Set V := {v | 1 < net.echelon v}

/-- Definitional unfolding of `SupplyNetwork.suppliers`. -/
lemma suppliers_def : net.suppliers = {v | 1 < net.echelon v} := by rfl

/-- Membership characterization for `SupplyNetwork.suppliers`. -/
@[simp, grind =]
theorem mem_suppliers_iff {v : V} : v ∈ net.suppliers ↔ 1 < net.echelon v := by rfl

/-- Distributors and suppliers are disjoint. -/
theorem disjoint_distributors_suppliers : Disjoint net.distributors net.suppliers := by
  rw [Set.disjoint_left]
  intro v hv1 hv2
  simp only [mem_distributors_iff] at hv1
  simp only [mem_suppliers_iff] at hv2
  omega

/-- Every firm is either a distributor or a supplier. -/
theorem distributors_union_suppliers : net.distributors ∪ net.suppliers = Set.univ := by
  ext v
  simp only [Set.mem_union, mem_distributors_iff, mem_suppliers_iff, Set.mem_univ, iff_true]
  have hv := net.echelon_ge_one v
  omega

/-- Upstream in-neighbors `N_v^+` supplying inputs to firm `v`. -/
def inNeighbors (v : V) : Set V := net.graph.inNeighborSet v

/-- Definitional unfolding of `SupplyNetwork.inNeighbors`. -/
lemma inNeighbors_def (v : V) : net.inNeighbors v = net.graph.inNeighborSet v := by rfl

/-- Membership characterization for `SupplyNetwork.inNeighbors`. -/
@[simp, grind =]
theorem mem_inNeighbors_iff {u v : V} : u ∈ net.inNeighbors v ↔ net.graph.Adj u v := by rfl

/-- Downstream out-neighbors `N_v^-` receiving outputs from firm `v`. -/
def outNeighbors (v : V) : Set V := net.graph.outNeighborSet v

/-- Definitional unfolding of `SupplyNetwork.outNeighbors`. -/
lemma outNeighbors_def (v : V) : net.outNeighbors v = net.graph.outNeighborSet v := by rfl

/-- Membership characterization for `SupplyNetwork.outNeighbors`. -/
@[simp, grind =]
theorem mem_outNeighbors_iff {v w : V} : w ∈ net.outNeighbors v ↔ net.graph.Adj v w := by rfl

/-- Every distributor has an empty set of downstream out-neighbors. -/
theorem outNeighbors_eq_empty_of_mem_distributors {v : V} (hv : v ∈ net.distributors) :
    net.outNeighbors v = ∅ := by
  rw [outNeighbors_def, ← Digraph.isSink_iff_outNeighborSet_eq_empty]
  exact (net.distributor_iff_isSink v).1 hv

end BasicAPI

/-! ### 2. Inventory Dynamics, Demand Propagation, and Cost Structure -/

section Dynamics

variable {V : Type*} (net : SupplyNetwork V)

/-- On-hand stock `y_{ir}^k = x_{ir}^k + N_i^k B_{ir}` after placing production request `N_i^k`.
-/
def onHandStock (x : V → V → ℝ) (N : V → ℝ) (i r : V) : ℝ :=
  x i r + N i * net.bom i r

/-- Definitional formula for `SupplyNetwork.onHandStock`. -/
lemma onHandStock_def (x : V → V → ℝ) (N : V → ℝ) (i r : V) :
    net.onHandStock x N i r = x i r + N i * net.bom i r := by rfl

/-- At a firm's own output good (`r = i`), `onHandStock` equals the starting inventory `x i i`
since `B_{ii} = 0`. -/
@[simp, grind =]
theorem onHandStock_self (x : V → V → ℝ) (N : V → ℝ) (i : V) :
    net.onHandStock x N i i = x i i := by
  simp [onHandStock]

/-- Realized post-delivery stock `\tilde{y}_{ir}^k = x_{ir}^k + \tilde{u}_{ir}^k` when actual
upstream shipments `\tilde{u}_{ir}^k` may differ from requested quantities `N_i^k B_{ir}`. -/
def realizedOnHandStock (x tildeU : V → V → ℝ) (i r : V) : ℝ :=
  x i r + tildeU i r

/-- Definitional formula for `SupplyNetwork.realizedOnHandStock`. -/
lemma realizedOnHandStock_def (x tildeU : V → V → ℝ) (i r : V) :
    realizedOnHandStock x tildeU i r = x i r + tildeU i r := by rfl

/-- Evaluation of `SupplyNetwork.realizedOnHandStock`. -/
@[simp, grind =]
theorem realizedOnHandStock_apply (x tildeU : V → V → ℝ) (i r : V) :
    realizedOnHandStock x tildeU i r = x i r + tildeU i r := by rfl

/-- When actual shipments match ordered inputs (`tildeU i r = N i * B_{ir}`), `realizedOnHandStock`
reduces to `onHandStock`. -/
theorem realizedOnHandStock_eq_onHandStock {x tildeU : V → V → ℝ} {N : V → ℝ} {i r : V}
    (hship : tildeU i r = N i * net.bom i r) :
    realizedOnHandStock x tildeU i r = net.onHandStock x N i r := by
  rw [realizedOnHandStock_def, onHandStock_def, hship]

/-- Ideal one-step inventory update under production policy `prod` and demand `ω`: updates output
stock `r = i` by `x i i + N i - ω i` and input stocks `r ≠ i` by subtracting consumed inputs. -/
noncomputable def idealInventoryStep (x : V → V → ℝ) (N : V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) (i r : V) : ℝ := by
  classical
  exact if r = i then x i i + N i - ω i
    else net.onHandStock x N i r - prod (net.onHandStock x N i) * net.bom i r

/-- Definitional formula for `SupplyNetwork.idealInventoryStep`. -/
lemma idealInventoryStep_def (x : V → V → ℝ) (N : V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) (i r : V) :
    net.idealInventoryStep x N prod ω i r =
      (by
        classical
        exact if r = i then x i i + N i - ω i
          else net.onHandStock x N i r - prod (net.onHandStock x N i) * net.bom i r) := by rfl

/-- Evaluation of `idealInventoryStep` on firm `i`'s output good `r = i`. -/
@[simp, grind =]
theorem idealInventoryStep_self (x : V → V → ℝ) (N : V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) (i : V) :
    net.idealInventoryStep x N prod ω i i = x i i + N i - ω i := by
  classical simp [idealInventoryStep]

/-- Evaluation of `idealInventoryStep` on an input good `r ≠ i`. -/
@[simp, grind =]
theorem idealInventoryStep_of_ne (x : V → V → ℝ) (N : V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) {i r : V} (hri : r ≠ i) :
    net.idealInventoryStep x N prod ω i r =
      net.onHandStock x N i r - prod (net.onHandStock x N i) * net.bom i r := by
  classical simp [idealInventoryStep, hri]

/-- Under ideal delivery, if actual production `prod (onHandStock x N i)` matches requested output
`N i`, every input good inventory `x i r` (`r ≠ i`) remains invariant. -/
theorem idealInventoryStep_input_eq_of_prod_eq {x : V → V → ℝ} {N : V → ℝ}
    {prod : (V → ℝ) → ℝ} {ω : V → ℝ} {i r : V} (hri : r ≠ i)
    (hprod : prod (net.onHandStock x N i) = N i) :
    net.idealInventoryStep x N prod ω i r = x i r := by
  rw [net.idealInventoryStep_of_ne x N prod ω hri, hprod, net.onHandStock_def]
  ring

/-- Nonnegative realized one-step inventory update with lost excess demand and realized
post-delivery input stocks `tildeY`. -/
noncomputable def realizedInventoryStep (x tildeY : V → V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) (i r : V) : ℝ := by
  classical
  exact if r = i then max 0 (x i i + prod (tildeY i) - ω i)
    else tildeY i r - prod (tildeY i) * net.bom i r

/-- Definitional formula for `SupplyNetwork.realizedInventoryStep`. -/
lemma realizedInventoryStep_def (x tildeY : V → V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) (i r : V) :
    net.realizedInventoryStep x tildeY prod ω i r =
      (by
        classical
        exact if r = i then max 0 (x i i + prod (tildeY i) - ω i)
          else tildeY i r - prod (tildeY i) * net.bom i r) := by rfl

/-- Evaluation of `realizedInventoryStep` on firm `i`'s output good `r = i`. -/
@[simp, grind =]
theorem realizedInventoryStep_self (x tildeY : V → V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) (i : V) :
    net.realizedInventoryStep x tildeY prod ω i i = max 0 (x i i + prod (tildeY i) - ω i) := by
  classical simp [realizedInventoryStep]

/-- Evaluation of `realizedInventoryStep` on an input good `r ≠ i`. -/
@[simp, grind =]
theorem realizedInventoryStep_of_ne (x tildeY : V → V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) {i r : V} (hri : r ≠ i) :
    net.realizedInventoryStep x tildeY prod ω i r = tildeY i r - prod (tildeY i) * net.bom i r := by
  classical simp [realizedInventoryStep, hri]

/-- Under `realizedInventoryStep`, the next output inventory level is always nonnegative. -/
theorem realizedInventoryStep_output_nonneg (x tildeY : V → V → ℝ) (prod : (V → ℝ) → ℝ)
    (ω : V → ℝ) (i : V) :
    0 ≤ net.realizedInventoryStep x tildeY prod ω i i := by
  rw [net.realizedInventoryStep_self]
  exact le_max_left 0 _

/-- Endogenous supplier demand $\omega_i^k = \sum_{j \in \mathcal{N}_i^-} N_j^k B_{ji}$ aggregated
over downstream out-neighbors. -/
noncomputable def supplierDemand [Fintype V] (N : V → ℝ) (i : V) : ℝ := by
  classical exact ∑ j ∈ Finset.univ.filter (fun j ↦ net.graph.Adj i j), N j * net.bom j i

/-- Definitional formula for `SupplyNetwork.supplierDemand`. -/
lemma supplierDemand_def [Fintype V] (N : V → ℝ) (i : V) :
    net.supplierDemand N i =
      (by
        classical
        exact ∑ j ∈ Finset.univ.filter (fun j ↦ net.graph.Adj i j), N j * net.bom j i) := by rfl

/-- For any distributor firm (`v ∈ net.distributors`), the endogenous downstream order sum
`supplierDemand` vanishes. -/
theorem supplierDemand_eq_zero_of_mem_distributors [Fintype V] (N : V → ℝ) {v : V}
    (hv : v ∈ net.distributors) :
    net.supplierDemand N v = 0 := by
  classical
  rw [supplierDemand_def]
  have hsink : net.graph.IsSink v := (net.distributor_iff_isSink v).1 hv
  have hempty : Finset.univ.filter (fun j ↦ net.graph.Adj v j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    exact hsink j
  rw [hempty, Finset.sum_empty]

/-- Whole-unit floor production policy `min_{r : B_{ir} > 0} ⌊tildeY_r / B_{ir}⌋`, returning `0`
for raw-material firms with no positive bill-of-materials entries (`B_i = 0`). -/
noncomputable def floorProductionPolicy [Fintype V] (tildeY : V → ℝ) (i : V) : ℝ := by
  classical
  let inputs := Finset.univ.filter (fun r ↦ 0 < net.bom i r)
  exact if h : inputs.Nonempty then
    ((inputs.inf' h (fun r ↦ ⌊tildeY r / net.bom i r⌋) : ℤ) : ℝ)
  else 0

/-- Definitional formula for `SupplyNetwork.floorProductionPolicy`. -/
lemma floorProductionPolicy_def [Fintype V] (tildeY : V → ℝ) (i : V) :
    net.floorProductionPolicy tildeY i =
      (by
        classical
        let inputs := Finset.univ.filter (fun r ↦ 0 < net.bom i r)
        exact if h : inputs.Nonempty then
          ((inputs.inf' h (fun r ↦ ⌊tildeY r / net.bom i r⌋) : ℤ) : ℝ)
        else 0) := by rfl

/-- Under `floorProductionPolicy`, the consumed quantity `floorProductionPolicy * B_{ir}` never
exceeds the available input stock `tildeY r`. -/
theorem floorProductionPolicy_mul_le [Fintype V] {tildeY : V → ℝ} {i r : V}
    (hpos : 0 < net.bom i r) :
    net.floorProductionPolicy tildeY i * net.bom i r ≤ tildeY r := by
  classical
  rw [floorProductionPolicy_def]
  have hmem : r ∈ Finset.univ.filter (fun r' ↦ 0 < net.bom i r') :=
    Finset.mem_filter.2 ⟨Finset.mem_univ r, hpos⟩
  have hne : (Finset.univ.filter (fun r' ↦ 0 < net.bom i r')).Nonempty := ⟨r, hmem⟩
  dsimp only
  rw [dite_eq_left hne]
  have hle_int :
      (Finset.univ.filter (fun r' ↦ 0 < net.bom i r')).inf' hne
        (fun r' ↦ ⌊tildeY r' / net.bom i r'⌋) ≤ ⌊tildeY r / net.bom i r⌋ :=
    Finset.inf'_le (fun r' ↦ ⌊tildeY r' / net.bom i r'⌋) hmem
  have hle_real :
      (((Finset.univ.filter (fun r' ↦ 0 < net.bom i r')).inf' hne
        (fun r' ↦ ⌊tildeY r' / net.bom i r'⌋) : ℤ) : ℝ) ≤ tildeY r / net.bom i r :=
    (Int.cast_le.2 hle_int).trans (Int.floor_le _)
  exact (le_div_iff₀ hpos).1 hle_real

/-- Consequently, when input stocks `tildeY i r` are nonnegative, `realizedInventoryStep` under
`floorProductionPolicy` preserves nonnegativity of all input inventories `r ≠ i`. -/
theorem realizedInventoryStep_input_nonneg_of_floorProductionPolicy [Fintype V]
    {x tildeY : V → V → ℝ} {ω : V → ℝ} {i r : V} (hri : r ≠ i)
    (htildeY : 0 ≤ tildeY i r) :
    0 ≤ net.realizedInventoryStep x tildeY (net.floorProductionPolicy · i) ω i r := by
  rw [net.realizedInventoryStep_of_ne x tildeY _ ω hri]
  rcases eq_or_lt_of_le (net.bom_nonneg i r) with hzero | hpos
  · simp [← hzero, htildeY]
  · exact sub_nonneg.2 (net.floorProductionPolicy_mul_le hpos)

/-- Monotone value-chain cost conditions: for every firm `i`, `∑_{j ∈ N_i^+} s_j ≤ c_i ≤ s_i` and
`s_j ≤ s_i` for all upstream suppliers `j ∈ N_i^+`. -/
def HasMonotoneValueCosts [Fintype V] : Prop :=
  (∀ i : V,
    (by classical exact ∑ j ∈ Finset.univ.filter (fun j ↦ net.graph.Adj j i),
      net.shortagePenalty j) ≤ net.prodCost i ∧
      net.prodCost i ≤ net.shortagePenalty i) ∧
  (∀ i j : V, net.graph.Adj j i → net.shortagePenalty j ≤ net.shortagePenalty i)

/-- Characterization of `SupplyNetwork.HasMonotoneValueCosts`. -/
@[simp, grind =]
theorem hasMonotoneValueCosts_iff [Fintype V] :
    net.HasMonotoneValueCosts ↔
      (∀ i : V,
        (by classical exact ∑ j ∈ Finset.univ.filter (fun j ↦ net.graph.Adj j i),
          net.shortagePenalty j) ≤ net.prodCost i ∧
          net.prodCost i ≤ net.shortagePenalty i) ∧
      (∀ i j : V, net.graph.Adj j i → net.shortagePenalty j ≤ net.shortagePenalty i) := by
  rfl

/-- Independent bounded exogenous demand process on the distributor nodes of a supply network: at
each stage `k`, the distributor demands `{ω i k | i ∈ net.distributors}` are mutually independent
random variables with almost-sure support inside `[d i k, D i k]` (`0 ≤ d i k ≤ D i k`). -/
def IsDistributorDemandProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω : V → ℕ → Ω → ℝ) (d D : V → ℕ → ℝ) : Prop :=
  (∀ k : ℕ, iIndepFun (fun (i : net.distributors) (z : Ω) ↦ ω i.1 k z) P) ∧
  (∀ i ∈ net.distributors, ∀ k : ℕ,
    Measurable (ω i k) ∧ 0 ≤ d i k ∧ d i k ≤ D i k ∧ ∀ᵐ z ∂P, ω i k z ∈ Set.Icc (d i k) (D i k))

/-- Characterization of `SupplyNetwork.IsDistributorDemandProcess`. -/
@[simp, grind =]
theorem isDistributorDemandProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : V → ℕ → Ω → ℝ} {d D : V → ℕ → ℝ} :
    net.IsDistributorDemandProcess P ω d D ↔
      (∀ k : ℕ, iIndepFun (fun (i : net.distributors) (z : Ω) ↦ ω i.1 k z) P) ∧
      (∀ i ∈ net.distributors, ∀ k : ℕ,
        Measurable (ω i k) ∧ 0 ≤ d i k ∧ d i k ≤ D i k ∧
          ∀ᵐ z ∂P, ω i k z ∈ Set.Icc (d i k) (D i k)) := by
  rfl

end Dynamics

end SupplyNetwork

/-! ### 3. Concrete Network Witnesses (`fig:notation_fig` and `kodak_graph.tex`) -/

section ConcreteNetworks

/-- Concrete 3-firm, 2-echelon supply network where `0, 1 : Fin 3` are upstream suppliers
(`v_1, v_2` at echelon `2` with `B_1 = B_2 = [0, 0, 0]^T`) and `2 : Fin 3` is the distributor
(`v_3` at echelon `1` with `B_3 = [2, 1, 0]^T`). -/
def notationExampleNetwork : SupplyNetwork (Fin 3) where
  graph := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩
  numEchelons := 2
  numEchelons_pos := by decide
  echelon := ![2, 2, 1]
  echelon_ge_one := fun v ↦ by fin_cases v <;> decide
  echelon_le := fun v ↦ by fin_cases v <;> decide
  echelon_strictMono_rev := fun {u v} h ↦ by
    rcases h with ⟨rfl | rfl, rfl⟩ <;> decide
  distributor_iff_isSink := fun v ↦ by
    fin_cases v <;> simp [Digraph.isSink_iff]
  bom := fun i r ↦
    if i = 2 ∧ r = 0 then 2
    else if i = 2 ∧ r = 1 then 1
    else 0
  bom_nonneg := fun i r ↦ by split_ifs <;> norm_num
  bom_support := fun {i r} h ↦ by
    by_cases h0 : i = 2 ∧ r = 0
    · exact ⟨Or.inl h0.2, h0.1⟩
    · by_cases h1 : i = 2 ∧ r = 1
      · exact ⟨Or.inr h1.2, h1.1⟩
      · simp [h0, h1] at h
  invLower := fun _ _ ↦ 0
  invUpper := fun _ _ ↦ 20
  invBounds_le := fun _ _ ↦ by norm_num
  prodCost := ![1, 1, 3]
  shortagePenalty := ![2, 2, 5]
  holdingCost := fun _ ↦ 1
  prodCost_pos := fun v ↦ by fin_cases v <;> norm_num
  shortagePenalty_pos := fun v ↦ by fin_cases v <;> norm_num
  holdingCost_pos := fun _ ↦ zero_lt_one

/-- In `notationExampleNetwork`, firm `2` (`v_3`) is the unique distributor, and the supplier
demands seen by `v_1` and `v_2` are `2 * N 2` and `N 2`. -/
theorem notationExampleNetwork_distributors_and_demand (N : Fin 3 → ℝ) :
    notationExampleNetwork.distributors = ({2} : Set (Fin 3)) ∧
    notationExampleNetwork.supplierDemand N 0 = 2 * N 2 ∧
    notationExampleNetwork.supplierDemand N 1 = N 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    fin_cases v <;> simp [notationExampleNetwork]
  · classical
    rw [SupplyNetwork.supplierDemand_def, Finset.sum_eq_single 2]
    · simp only [notationExampleNetwork]
      norm_num
      ring
    · intro j _ hj2
      fin_cases j <;> simp_all [notationExampleNetwork]
    · intro h2
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ 2, by simp [notationExampleNetwork]⟩) h2
  · classical
    rw [SupplyNetwork.supplierDemand_def, Finset.sum_eq_single 2]
    · simp only [notationExampleNetwork]
      norm_num
    · intro j _ hj2
      fin_cases j <;> simp_all [notationExampleNetwork]
    · intro h2
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ 2, by simp [notationExampleNetwork]⟩) h2

/-- Directed adjacency matrix for the 15-node Kodak digital camera supply chain network, where
index `k : Fin 15` represents firm `v_{k+1}`. -/
def kodakAdj : Fin 15 → Fin 15 → Bool
  | 0, 1 => true
  | 1, 2 => true
  | 2, 4 => true
  | 3, 4 => true
  | 4, 6 => true
  | 5, 10 => true
  | 6, 10 => true
  | 7, 10 => true
  | 8, 10 => true
  | 10, 13 => true
  | 5, 11 => true
  | 6, 11 => true
  | 7, 11 => true
  | 8, 11 => true
  | 9, 11 => true
  | 11, 12 => true
  | 12, 14 => true
  | _, _ => false

/-- Echelon numbers `l_i ∈ {1, ..., 8}` for the 15-node Kodak supply chain network. -/
def kodakEchelonVec : Fin 15 → ℕ :=
  ![8, 7, 6, 6, 5, 4, 4, 4, 4, 4, 2, 3, 2, 1, 1]

/-- Shortage penalties `s_i > 0` for the 15-node Kodak supply chain (integer numerator). -/
def kodakShortageNat : Fin 15 → ℕ :=
  ![1, 2, 3, 1, 5, 1, 6, 1, 1, 1, 10, 11, 12, 11, 13]

/-- Production costs `c_i > 0` for the 15-node Kodak supply chain (integer numerator). -/
def kodakProdCostNat : Fin 15 → ℕ :=
  ![1, 1, 2, 1, 4, 1, 5, 1, 1, 1, 9, 10, 11, 10, 12]

/-- Shortage penalties `s_i > 0` for the 15-node Kodak supply chain witness. -/
def kodakShortageVec (v : Fin 15) : ℝ := (kodakShortageNat v : ℝ)

/-- Production costs `c_i > 0` for the 15-node Kodak supply chain witness. -/
def kodakProdCostVec (v : Fin 15) : ℝ := (kodakProdCostNat v : ℝ)

/-- Concrete 15-firm, 8-echelon supply chain network based on the Kodak digital camera supply
chain, where vertex `k : Fin 15` represents `v_{k+1}`. -/
def kodakSupplyNetwork : SupplyNetwork (Fin 15) where
  graph := ⟨fun u v ↦ kodakAdj u v = true⟩
  numEchelons := 8
  numEchelons_pos := by decide
  echelon := kodakEchelonVec
  echelon_ge_one := fun v ↦
    (by decide : ∀ x : Fin 15, 1 ≤ kodakEchelonVec x) v
  echelon_le := fun v ↦
    (by decide : ∀ x : Fin 15, kodakEchelonVec x ≤ 8) v
  echelon_strictMono_rev := fun {u v} h ↦
    (by decide : ∀ a b : Fin 15, kodakAdj a b = true → kodakEchelonVec b < kodakEchelonVec a) u v h
  distributor_iff_isSink := fun v ↦
    (by decide : ∀ x : Fin 15, kodakEchelonVec x = 1 ↔ ∀ w : Fin 15, kodakAdj x w ≠ true) v
  bom := fun i r ↦ if kodakAdj r i = true then 1 else 0
  bom_nonneg := fun i r ↦ by split_ifs <;> norm_num
  bom_support := fun {i r} h ↦ by
    by_contra hnot
    change (if kodakAdj r i = true then (1 : ℝ) else 0) > 0 at h
    rw [ite_eq_right hnot] at h
    exact lt_irrefl 0 h
  invLower := fun _ _ ↦ 0
  invUpper := fun _ _ ↦ 100
  invBounds_le := fun _ _ ↦ by norm_num
  prodCost := kodakProdCostVec
  shortagePenalty := kodakShortageVec
  holdingCost := fun _ ↦ 1
  prodCost_pos := fun v ↦ by
    change (0 : ℝ) < (kodakProdCostNat v : ℝ)
    exact_mod_cast (by decide : ∀ x : Fin 15, 0 < kodakProdCostNat x) v
  shortagePenalty_pos := fun v ↦ by
    change (0 : ℝ) < (kodakShortageNat v : ℝ)
    exact_mod_cast (by decide : ∀ x : Fin 15, 0 < kodakShortageNat x) v
  holdingCost_pos := fun _ ↦ zero_lt_one

/-- The distributors of `kodakSupplyNetwork` are precisely vertices `13` (`v_{14}`) and `14`
(`v_{15}`). -/
theorem kodakSupplyNetwork_distributors :
    kodakSupplyNetwork.distributors = ({13, 14} : Set (Fin 15)) := by
  ext v
  simp only [SupplyNetwork.mem_distributors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  dsimp only [kodakSupplyNetwork]
  exact (by decide : ∀ x : Fin 15, kodakEchelonVec x = 1 ↔ x = 13 ∨ x = 14) v

/-- The 15-node Kodak supply network satisfies `HasMonotoneValueCosts`. -/
theorem kodakSupplyNetwork_hasMonotoneValueCosts : kodakSupplyNetwork.HasMonotoneValueCosts := by
  classical
  rw [SupplyNetwork.hasMonotoneValueCosts_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hfilt : Finset.univ.filter (fun j ↦ kodakSupplyNetwork.graph.Adj j i) =
        @Finset.filter (Fin 15) (fun j ↦ kodakAdj j i = true)
          (fun j ↦ inferInstance) Finset.univ := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [kodakSupplyNetwork]
    rw [hfilt]
    dsimp only [kodakSupplyNetwork, kodakShortageVec, kodakProdCostVec]
    have hnat :
        (∑ j ∈ @Finset.filter (Fin 15) (fun j ↦ kodakAdj j i = true)
            (fun j ↦ inferInstance) Finset.univ, kodakShortageNat j) ≤
          kodakProdCostNat i ∧ kodakProdCostNat i ≤ kodakShortageNat i :=
      (by decide : ∀ x : Fin 15,
        (∑ j ∈ @Finset.filter (Fin 15) (fun j ↦ kodakAdj j x = true)
            (fun j ↦ inferInstance) Finset.univ, kodakShortageNat j) ≤
          kodakProdCostNat x ∧ kodakProdCostNat x ≤ kodakShortageNat x) i
    exact ⟨by exact_mod_cast hnat.1, by exact_mod_cast hnat.2⟩
  · dsimp only [kodakSupplyNetwork, kodakShortageVec] at hij ⊢
    have hnat : kodakShortageNat j ≤ kodakShortageNat i :=
      (by decide : ∀ a b : Fin 15, kodakAdj b a = true →
        kodakShortageNat b ≤ kodakShortageNat a) i j hij
    exact_mod_cast hnat

/-- Non-tautology witness: downstream costs can violate `HasMonotoneValueCosts` when a firm's
shortage penalty is strictly less than an upstream supplier's shortage penalty. -/
theorem exists_not_hasMonotoneValueCosts :
    ∃ net : SupplyNetwork (Fin 2), ¬ net.HasMonotoneValueCosts := by
  let net : SupplyNetwork (Fin 2) :=
    { graph := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
      numEchelons := 2
      numEchelons_pos := by decide
      echelon := ![2, 1]
      echelon_ge_one := fun v ↦ by fin_cases v <;> decide
      echelon_le := fun v ↦ by fin_cases v <;> decide
      echelon_strictMono_rev := fun {u v} h ↦ by rcases h with ⟨rfl, rfl⟩; decide
      distributor_iff_isSink := fun v ↦ by
        fin_cases v
        · simp [Digraph.isSink_iff]
        · simp [Digraph.isSink_iff]
      bom := fun i r ↦ if r = 0 ∧ i = 1 then 1 else 0
      bom_nonneg := fun i r ↦ by split_ifs <;> norm_num
      bom_support := fun {i r} h ↦ by
        by_contra hnot
        rw [ite_eq_right hnot] at h
        exact lt_irrefl 0 h
      invLower := fun _ _ ↦ 0
      invUpper := fun _ _ ↦ 10
      invBounds_le := fun _ _ ↦ by norm_num
      prodCost := fun _ ↦ 1
      shortagePenalty := ![5, 1]
      holdingCost := fun _ ↦ 1
      prodCost_pos := fun _ ↦ zero_lt_one
      shortagePenalty_pos := fun v ↦ by fin_cases v <;> norm_num
      holdingCost_pos := fun _ ↦ zero_lt_one }
  refine ⟨net, fun h ↦ ?_⟩
  have h1 := ((SupplyNetwork.hasMonotoneValueCosts_iff net).1 h).2 1 0 ⟨rfl, rfl⟩
  norm_num [net] at h1

private lemma exists_kodakDistributorDemandProcess_aux (unif02 : Measure ℝ)
    [IsProbabilityMeasure unif02] [NullSingletonClass unif02]
    (hunif : ∀ᵐ x ∂unif02, x ∈ Set.Icc (0 : ℝ) 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ω : Fin 15 → ℕ → Ω → ℝ) (d D : Fin 15 → ℕ → ℝ),
      kodakSupplyNetwork.IsDistributorDemandProcess P ω d D ∧
      (∀ i : Fin 15, iIndepFun (ω i) P ∧ ∀ k : ℕ, Measurable (ω i k)) ∧
      (∀ i ∈ kodakSupplyNetwork.distributors, ∀ k : ℕ,
        d i k = 0 ∧ D i k = 2 ∧ NullSingletonClass (P.map (ω i k))) := by
  let Ω := Fin 15 × ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : Fin 15 × ℕ ↦ unif02)
  let ω : Fin 15 → ℕ → Ω → ℝ := fun i k z ↦ z (i, k)
  let d : Fin 15 → ℕ → ℝ := fun _ _ ↦ 0
  let D : Fin 15 → ℕ → ℝ := fun _ _ ↦ 2
  have hind_all : iIndepFun (fun (p : Fin 15 × ℕ) (z : Ω) ↦ z p) P :=
    iIndepFun_infinitePi (P := fun _ : Fin 15 × ℕ ↦ unif02) (fun _ ↦ measurable_id)
  refine ⟨Ω, inferInstance, P, inferInstance, ω, d, D, ?_, fun i ↦ ⟨?_, fun k ↦ ?_⟩,
    fun i _ k ↦ ⟨rfl, rfl, ?_⟩⟩
  · rw [SupplyNetwork.isDistributorDemandProcess_iff]
    refine ⟨fun k ↦ ?_, fun i _ k ↦ ?_⟩
    · have hg1 : Function.Injective (fun i : kodakSupplyNetwork.distributors ↦ (i.1, k)) :=
        fun a b h ↦ Subtype.ext (Prod.mk.inj h).1
      exact hind_all.precomp hg1
    · refine ⟨measurable_pi_apply (i, k), le_rfl, by norm_num, ?_⟩
      exact (measurePreserving_eval_infinitePi (μ := fun _ : Fin 15 × ℕ ↦ unif02)
        (i, k)).quasiMeasurePreserving.ae hunif
  · have hg2 : Function.Injective (fun k : ℕ ↦ (i, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
    exact hind_all.precomp hg2
  · exact measurable_pi_apply (i, k)
  · rw [show ω i k = fun z : Ω ↦ z (i, k) from rfl,
      Measure.infinitePi_map_eval (μ := fun _ : Fin 15 × ℕ ↦ unif02) (i, k)]
    infer_instance

/-- Concrete i.i.d. atomless uniform distributor demand witness on `kodakSupplyNetwork`, showing
`IsDistributorDemandProcess` is jointly inhabited with `[IsProbabilityMeasure P]`, temporal
stage-wise independence `iIndepFun (ω i) P`, and atomless uniform marginals on `[0, 2]`. -/
theorem exists_kodakDistributorDemandProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ω : Fin 15 → ℕ → Ω → ℝ) (d D : Fin 15 → ℕ → ℝ),
      kodakSupplyNetwork.IsDistributorDemandProcess P ω d D ∧
      (∀ i : Fin 15, iIndepFun (ω i) P ∧ ∀ k : ℕ, Measurable (ω i k)) ∧
      (∀ i ∈ kodakSupplyNetwork.distributors, ∀ k : ℕ,
        d i k = 0 ∧ D i k = 2 ∧ NullSingletonClass (P.map (ω i k))) := by
  let unif02 : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 2)
  have hvol_ne0 : volume (Set.Icc (0 : ℝ) 2) ≠ 0 := by simp
  have hvol_netop : volume (Set.Icc (0 : ℝ) 2) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure unif02 :=
    MeasureTheory.pdf.IsUniform.isProbabilityMeasure hvol_ne0 hvol_netop
      MeasureTheory.pdf.IsUniform.cond
  have hnoatoms : NullSingletonClass unif02 := by
    refine ⟨fun x ↦ ?_⟩
    simp only [unif02, ProbabilityTheory.cond_apply measurableSet_Icc, mul_eq_zero]
    right
    exact measure_mono_null Set.inter_subset_right (measure_singleton x)
  have hunif : ∀ᵐ x ∂unif02, x ∈ Set.Icc (0 : ℝ) 2 := by
    rw [ae_iff]
    change unif02 ((Set.Icc (0 : ℝ) 2)ᶜ) = 0
    simp [unif02, ProbabilityTheory.cond_apply, measurableSet_Icc]
  exact @exists_kodakDistributorDemandProcess_aux unif02 hprob hnoatoms hunif

end ConcreteNetworks

end Papers.arxiv_2209_04789
