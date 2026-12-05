module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongkuk Jeong, Gianpiero Canessa, Erik
   Flores-García, Tarun Kumar Agrawal, Magnus Wiktorsson, "An optimization model with stochastic
   variables for flexible production logistics planning", arXiv:2203.17033,
   https://arxiv.org/abs/2203.17033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Scheduling.Sequencing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Deterministic Modified PDPTW Model (`DM(d)`)

Formalization of the deterministic modified Pickup and Delivery Problem with Time Windows (`DM(d)`)
from Section 4.1 (`Modified PDPTW`, lines 140–168 of `main.tex`,
`arXiv:2203.17033v1`) by Jeong, Canessa, Flores-García, Agrawal, and Wiktorsson.

Given `n` pickup–delivery task pairs and a finite vehicle fleet `K`, the node set
`V = {0, 1, ..., 2n + 1}` is represented by `Fin (2 * n + 2)` with source `0`, terminal `2n + 1`,
pickup nodes `P = {1, ..., n}`, delivery nodes `D = {n + 1, ..., 2n}`, and service nodes
`N = P ∪ D`. Each arc `(u, v)` carries deterministic travel-and-service duration `d u v` and each
node `u` carries a service time window `[a u, b u]`.

## Main declarations

- **Node indexing and network equivalence**: `Papers.arxiv_2203_17033.sourceIdx`,
  `Papers.arxiv_2203_17033.terminalIdx`, `Papers.arxiv_2203_17033.pickupIdx`,
  `Papers.arxiv_2203_17033.deliveryIdx`, `Papers.arxiv_2203_17033.pickupNodes`,
  `Papers.arxiv_2203_17033.deliveryNodes`, `Papers.arxiv_2203_17033.serviceNodes`,
  `Papers.arxiv_2203_17033.pickupService`, `Papers.arxiv_2203_17033.deliveryService`,
  `Papers.arxiv_2203_17033.nodeToAug`, `Papers.arxiv_2203_17033.augToNode`.
- **Feasibility and optimality predicates**:
  `Papers.arxiv_2203_17033.IsDMRoutingFeasible`,
  `Papers.arxiv_2203_17033.HasValidDepotArcs`,
  `Papers.arxiv_2203_17033.IsDMTimingFeasibleForVehicle`,
  `Papers.arxiv_2203_17033.IsDMTimingFeasible`,
  `Papers.arxiv_2203_17033.IsDMFeasible`, `Papers.arxiv_2203_17033.dmOptVal`,
  `Papers.arxiv_2203_17033.IsDMOptimal`.
- **Routing structure, flow transport, and chain equivalence**:
  `Papers.arxiv_2203_17033.IsDMRoutingFeasible.existsUnique_vehicle_pickup`,
  `Papers.arxiv_2203_17033.IsDMRoutingFeasible.isPureArcFlow_transport`,
  `Papers.arxiv_2203_17033.IsDMFeasible.exists_vehicle_chains`,
  `Papers.arxiv_2203_17033.chainFlow`,
  `Papers.arxiv_2203_17033.hasValidDepotArcs_chainFlow`,
  `Papers.arxiv_2203_17033.isDMRoutingFeasible_chainFlow`,
  `Papers.arxiv_2203_17033.isDMFeasible_chainFlow`.
- **Attainment, Bellman–Ford earliest timing, monotonicity, and witnesses**:
  `Papers.arxiv_2203_17033.exists_isDMOptimal_of_nonempty`,
  `Papers.arxiv_2203_17033.vehicleEdgeWeight`,
  `Papers.arxiv_2203_17033.diffStep`,
  `Papers.arxiv_2203_17033.canonicalVehicleTiming`,
  `Papers.arxiv_2203_17033.isDMTimingFeasibleForVehicle_canonicalVehicleTiming_iff`,
  `Papers.arxiv_2203_17033.isDMTimingFeasible_canonicalVehicleTiming_iff`,
  `Papers.arxiv_2203_17033.IsDMFeasible.mono_M`,
  `Papers.arxiv_2203_17033.IsDMFeasible.antitone_d`,
  `Papers.arxiv_2203_17033.exists_nontrivial_dm_two_vehicle_witness`.

## Source correspondence

Corresponds to Section 4.1 (`Modified PDPTW`) of `main.tex`
(`arXiv:2203.17033v1`, lines 140–168):

- Eq. (1): `dmOptVal`, `IsDMOptimal`, `exists_isDMOptimal_of_nonempty`.
- Eqs. (2)–(6), (10): `IsDMRoutingFeasible`, `HasValidDepotArcs`,
  `IsDMRoutingFeasible.existsUnique_vehicle_pickup`,
  `IsDMRoutingFeasible.isPureArcFlow_transport`.
- Eqs. (7)–(9): `IsDMTimingFeasibleForVehicle`, `IsDMTimingFeasible`, `IsDMFeasible`,
  `IsDMFeasible.mono_M`, `IsDMFeasible.antitone_d`.
- Route-ordering interpretation (lines 141, 150, 167): `IsDMFeasible.exists_vehicle_chains`,
  `chainFlow`, `hasValidDepotArcs_chainFlow`, `isDMRoutingFeasible_chainFlow`,
  `isDMFeasible_chainFlow`, and `exists_nontrivial_dm_two_vehicle_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2203_17033

open Optimization

/-! ### Node indexing on `Fin (2 * n + 2)` and augmented-network equivalence -/

section NodeIndexing

/-- Distinguished depot source node `0` in `Fin (2 * n + 2)`. -/
def sourceIdx (n : ℕ) : Fin (2 * n + 2) := ⟨0, by omega⟩
/-- Distinguished depot terminal node `2 * n + 1` in `Fin (2 * n + 2)`. -/
def terminalIdx (n : ℕ) : Fin (2 * n + 2) := ⟨2 * n + 1, by omega⟩
/-- Pickup node `i + 1` in `Fin (2 * n + 2)` associated with task `i : Fin n`. -/
def pickupIdx {n : ℕ} (i : Fin n) : Fin (2 * n + 2) := ⟨i.val + 1, by omega⟩
/-- Delivery node `i + n + 1` in `Fin (2 * n + 2)` associated with task `i : Fin n`. -/
def deliveryIdx {n : ℕ} (i : Fin n) : Fin (2 * n + 2) := ⟨i.val + n + 1, by omega⟩

lemma sourceIdx_def (n : ℕ) : sourceIdx n = ⟨0, by omega⟩ := rfl
lemma terminalIdx_def (n : ℕ) : terminalIdx n = ⟨2 * n + 1, by omega⟩ := rfl
lemma pickupIdx_def {n : ℕ} (i : Fin n) : pickupIdx i = ⟨i.val + 1, by omega⟩ := rfl
lemma deliveryIdx_def {n : ℕ} (i : Fin n) : deliveryIdx i = ⟨i.val + n + 1, by omega⟩ := rfl

@[simp, grind =] lemma sourceIdx_val (n : ℕ) : (sourceIdx n).val = 0 := rfl
@[simp, grind =] lemma terminalIdx_val (n : ℕ) : (terminalIdx n).val = 2 * n + 1 := rfl
@[simp, grind =] lemma pickupIdx_val {n : ℕ} (i : Fin n) : (pickupIdx i).val = i.val + 1 := rfl
@[simp, grind =] lemma deliveryIdx_val {n : ℕ} (i : Fin n) :
    (deliveryIdx i).val = i.val + n + 1 := rfl

@[simp] lemma sourceIdx_ne_terminalIdx (n : ℕ) : sourceIdx n ≠ terminalIdx n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv
@[simp] lemma terminalIdx_ne_sourceIdx (n : ℕ) : terminalIdx n ≠ sourceIdx n :=
  (sourceIdx_ne_terminalIdx n).symm

/-- Injectivity of the pickup-node embedding `pickupIdx : Fin n → Fin (2 * n + 2)`. -/
lemma pickupIdx_injective (n : ℕ) : Function.Injective (pickupIdx (n := n)) := fun i j h ↦ by
  have hv := congrArg Fin.val h; simp only [pickupIdx_val] at hv; exact Fin.ext (by omega)

/-- Injectivity of the delivery-node embedding `deliveryIdx : Fin n → Fin (2 * n + 2)`. -/
lemma deliveryIdx_injective (n : ℕ) : Function.Injective (deliveryIdx (n := n)) := fun i j h ↦ by
  have hv := congrArg Fin.val h; simp only [deliveryIdx_val] at hv; exact Fin.ext (by omega)

@[simp] lemma pickupIdx_inj {n : ℕ} {i j : Fin n} : pickupIdx i = pickupIdx j ↔ i = j :=
  (pickupIdx_injective n).eq_iff
@[simp] lemma deliveryIdx_inj {n : ℕ} {i j : Fin n} : deliveryIdx i = deliveryIdx j ↔ i = j :=
  (deliveryIdx_injective n).eq_iff
@[simp] lemma pickupIdx_ne_sourceIdx {n : ℕ} (i : Fin n) : pickupIdx i ≠ sourceIdx n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv
@[simp] lemma sourceIdx_ne_pickupIdx {n : ℕ} (i : Fin n) : sourceIdx n ≠ pickupIdx i :=
  (pickupIdx_ne_sourceIdx i).symm
@[simp] lemma pickupIdx_ne_terminalIdx {n : ℕ} (i : Fin n) : pickupIdx i ≠ terminalIdx n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
@[simp] lemma terminalIdx_ne_pickupIdx {n : ℕ} (i : Fin n) : terminalIdx n ≠ pickupIdx i :=
  (pickupIdx_ne_terminalIdx i).symm
@[simp] lemma deliveryIdx_ne_sourceIdx {n : ℕ} (i : Fin n) : deliveryIdx i ≠ sourceIdx n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv
@[simp] lemma sourceIdx_ne_deliveryIdx {n : ℕ} (i : Fin n) : sourceIdx n ≠ deliveryIdx i :=
  (deliveryIdx_ne_sourceIdx i).symm
@[simp] lemma deliveryIdx_ne_terminalIdx {n : ℕ} (i : Fin n) : deliveryIdx i ≠ terminalIdx n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
@[simp] lemma terminalIdx_ne_deliveryIdx {n : ℕ} (i : Fin n) : terminalIdx n ≠ deliveryIdx i :=
  (deliveryIdx_ne_terminalIdx i).symm
@[simp] lemma pickupIdx_ne_deliveryIdx {n : ℕ} (i j : Fin n) : pickupIdx i ≠ deliveryIdx j :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
@[simp] lemma deliveryIdx_ne_pickupIdx {n : ℕ} (i j : Fin n) : deliveryIdx j ≠ pickupIdx i :=
  (pickupIdx_ne_deliveryIdx i j).symm

/-- Finset `P = {1, ..., n}` of pickup nodes in `Fin (2 * n + 2)`. -/
def pickupNodes (n : ℕ) : Finset (Fin (2 * n + 2)) :=
  Finset.univ.map ⟨pickupIdx, pickupIdx_injective n⟩
/-- Finset `D = {n + 1, ..., 2n}` of delivery nodes in `Fin (2 * n + 2)`. -/
def deliveryNodes (n : ℕ) : Finset (Fin (2 * n + 2)) :=
  Finset.univ.map ⟨deliveryIdx, deliveryIdx_injective n⟩
/-- Finset `N = P ∪ D = {1, ..., 2n}` of service nodes in `Fin (2 * n + 2)`. -/
def serviceNodes (n : ℕ) : Finset (Fin (2 * n + 2)) := pickupNodes n ∪ deliveryNodes n

lemma pickupNodes_def (n : ℕ) :
    pickupNodes n = Finset.univ.map ⟨pickupIdx, pickupIdx_injective n⟩ := rfl
lemma deliveryNodes_def (n : ℕ) :
    deliveryNodes n = Finset.univ.map ⟨deliveryIdx, deliveryIdx_injective n⟩ := rfl
lemma serviceNodes_def (n : ℕ) : serviceNodes n = pickupNodes n ∪ deliveryNodes n := rfl

@[simp, grind =] lemma mem_pickupNodes_iff {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ pickupNodes n ↔ ∃ i : Fin n, pickupIdx i = u := by simp [pickupNodes_def]
@[simp, grind =] lemma mem_deliveryNodes_iff {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ deliveryNodes n ↔ ∃ i : Fin n, deliveryIdx i = u := by simp [deliveryNodes_def]
@[simp, grind =] lemma mem_serviceNodes_iff {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ serviceNodes n ↔ u ∈ pickupNodes n ∨ u ∈ deliveryNodes n := by simp [serviceNodes_def]

lemma pickupIdx_mem_pickupNodes {n : ℕ} (i : Fin n) : pickupIdx i ∈ pickupNodes n :=
  mem_pickupNodes_iff.mpr ⟨i, rfl⟩
lemma deliveryIdx_mem_deliveryNodes {n : ℕ} (i : Fin n) : deliveryIdx i ∈ deliveryNodes n :=
  mem_deliveryNodes_iff.mpr ⟨i, rfl⟩
lemma pickupIdx_mem_serviceNodes {n : ℕ} (i : Fin n) : pickupIdx i ∈ serviceNodes n :=
  mem_serviceNodes_iff.mpr (Or.inl (pickupIdx_mem_pickupNodes i))
lemma deliveryIdx_mem_serviceNodes {n : ℕ} (i : Fin n) : deliveryIdx i ∈ serviceNodes n :=
  mem_serviceNodes_iff.mpr (Or.inr (deliveryIdx_mem_deliveryNodes i))

/-- Value characterization of `pickupNodes n`: `1 ≤ u.val ∧ u.val ≤ n`. -/
lemma mem_pickupNodes_iff_val {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ pickupNodes n ↔ 1 ≤ u.val ∧ u.val ≤ n := by
  rw [mem_pickupNodes_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; simp; omega, fun ⟨h1, hn⟩ ↦
    ⟨⟨u.val - 1, by omega⟩, Fin.ext (by simp only [pickupIdx_val]; omega)⟩⟩

/-- Value characterization of `deliveryNodes n`: `n + 1 ≤ u.val ∧ u.val ≤ 2 * n`. -/
lemma mem_deliveryNodes_iff_val {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ deliveryNodes n ↔ n + 1 ≤ u.val ∧ u.val ≤ 2 * n := by
  rw [mem_deliveryNodes_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; simp; omega, fun ⟨hn, h2n⟩ ↦
    ⟨⟨u.val - n - 1, by omega⟩, Fin.ext (by simp only [deliveryIdx_val]; omega)⟩⟩

/-- Value characterization of `serviceNodes n`: `1 ≤ u.val ∧ u.val ≤ 2 * n`. -/
lemma mem_serviceNodes_iff_val {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ serviceNodes n ↔ 1 ≤ u.val ∧ u.val ≤ 2 * n := by
  rw [mem_serviceNodes_iff, mem_pickupNodes_iff_val, mem_deliveryNodes_iff_val]; omega

/-- Non-depot characterization of `serviceNodes n`. -/
lemma mem_serviceNodes_iff_ne {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ serviceNodes n ↔ u ≠ sourceIdx n ∧ u ≠ terminalIdx n := by
  rw [mem_serviceNodes_iff_val]
  refine ⟨fun ⟨h1, h2n⟩ ↦ ⟨fun h ↦ by simp [h] at h1, fun h ↦ by simp [h] at h2n⟩,
    fun ⟨hs, ht⟩ ↦ ?_⟩
  have hs' : u.val ≠ 0 := fun h ↦ hs (Fin.ext h)
  have ht' : u.val ≠ 2 * n + 1 := fun h ↦ ht (Fin.ext h)
  omega

lemma sourceIdx_notMem_serviceNodes (n : ℕ) : sourceIdx n ∉ serviceNodes n := by
  rw [mem_serviceNodes_iff_ne]; exact fun h ↦ h.1 rfl
lemma terminalIdx_notMem_serviceNodes (n : ℕ) : terminalIdx n ∉ serviceNodes n := by
  rw [mem_serviceNodes_iff_ne]; exact fun h ↦ h.2 rfl

/-- The pickup and delivery node sets are disjoint. -/
theorem disjoint_pickupNodes_deliveryNodes (n : ℕ) :
    Disjoint (pickupNodes n) (deliveryNodes n) := by
  rw [Finset.disjoint_left]; intro u hpu hdu
  rw [mem_pickupNodes_iff_val] at hpu; rw [mem_deliveryNodes_iff_val] at hdu; omega

/-- Cardinality of `pickupNodes n` is `n`. -/
theorem card_pickupNodes (n : ℕ) : (pickupNodes n).card = n := by
  rw [pickupNodes_def, Finset.card_map, Finset.card_fin]
/-- Cardinality of `deliveryNodes n` is `n`. -/
theorem card_deliveryNodes (n : ℕ) : (deliveryNodes n).card = n := by
  rw [deliveryNodes_def, Finset.card_map, Finset.card_fin]
/-- Cardinality of `serviceNodes n` is `2 * n`. -/
theorem card_serviceNodes (n : ℕ) : (serviceNodes n).card = 2 * n := by
  rw [serviceNodes_def, Finset.card_union_of_disjoint (disjoint_pickupNodes_deliveryNodes n),
    card_pickupNodes, card_deliveryNodes]; omega

/-- Service-task index `⟨i.val, _⟩ : Fin (2 * n)` corresponding to pickup `i : Fin n`. -/
def pickupService {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩
/-- Service-task index `⟨i.val + n, _⟩ : Fin (2 * n)` corresponding to delivery `i : Fin n`. -/
def deliveryService {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨i.val + n, by omega⟩

lemma pickupService_def {n : ℕ} (i : Fin n) : pickupService i = ⟨i.val, by omega⟩ := rfl
lemma deliveryService_def {n : ℕ} (i : Fin n) : deliveryService i = ⟨i.val + n, by omega⟩ := rfl
@[simp, grind =] lemma pickupService_val {n : ℕ} (i : Fin n) :
    (pickupService i).val = i.val := rfl
@[simp, grind =] lemma deliveryService_val {n : ℕ} (i : Fin n) :
    (deliveryService i).val = i.val + n := rfl

/-- Injectivity of `pickupService`. -/
lemma pickupService_injective (n : ℕ) : Function.Injective (pickupService (n := n)) :=
  fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- Injectivity of `deliveryService`. -/
lemma deliveryService_injective (n : ℕ) : Function.Injective (deliveryService (n := n)) :=
  fun i j h ↦ Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)

@[simp] lemma pickupService_inj {n : ℕ} {i j : Fin n} :
    pickupService i = pickupService j ↔ i = j := (pickupService_injective n).eq_iff
@[simp] lemma deliveryService_inj {n : ℕ} {i j : Fin n} :
    deliveryService i = deliveryService j ↔ i = j := (deliveryService_injective n).eq_iff
@[simp] lemma pickupService_ne_deliveryService {n : ℕ} (i j : Fin n) :
    pickupService i ≠ deliveryService j :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
@[simp] lemma deliveryService_ne_pickupService {n : ℕ} (i j : Fin n) :
    deliveryService j ≠ pickupService i := (pickupService_ne_deliveryService i j).symm

/-- Canonical equivalence identifying `Fin (2 * n + 2)` with the augmented sequencing network
`Bool ⊕ Fin (2 * n)`: `0 ↔ sourceNode`, `2 * n + 1 ↔ sinkNode`, and `j + 1 ↔ Sum.inr j`. -/
def nodeToAug (n : ℕ) : Fin (2 * n + 2) ≃ Bool ⊕ Fin (2 * n) where
  toFun u :=
    if h0 : u.val = 0 then Scheduling.sourceNode
    else if hlast : u.val = 2 * n + 1 then Scheduling.sinkNode
    else Sum.inr ⟨u.val - 1, by omega⟩
  invFun
    | Sum.inl false => sourceIdx n
    | Sum.inl true => terminalIdx n
    | Sum.inr j => ⟨j.val + 1, by omega⟩
  left_inv u := by
    dsimp only; split_ifs with h0 hlast
    · exact Fin.ext h0.symm
    · exact Fin.ext hlast.symm
    · exact Fin.ext (by dsimp only; omega)
  right_inv z := by
    rcases z with b | j
    · cases b
      · dsimp only; split_ifs with h0 <;>
          first | rfl | exact (h0 (sourceIdx_val n)).elim
      · dsimp only; split_ifs with h0 hlast <;>
          first | (rw [terminalIdx_val] at h0; omega) | rfl | exact (hlast (terminalIdx_val n)).elim
    · dsimp only; split_ifs <;>
        first | contradiction | omega | exact congrArg Sum.inr (Fin.ext (by simp))

/-- Inverse of `nodeToAug n`, mapping `Bool ⊕ Fin (2 * n)` back to `Fin (2 * n + 2)`. -/
def augToNode (n : ℕ) : (Bool ⊕ Fin (2 * n)) ≃ Fin (2 * n + 2) := (nodeToAug n).symm
lemma augToNode_def (n : ℕ) : augToNode n = (nodeToAug n).symm := rfl

@[simp, grind =] lemma nodeToAug_augToNode (n : ℕ) (z : Bool ⊕ Fin (2 * n)) :
    nodeToAug n (augToNode n z) = z := (nodeToAug n).apply_symm_apply z
@[simp, grind =] lemma augToNode_nodeToAug (n : ℕ) (u : Fin (2 * n + 2)) :
    augToNode n (nodeToAug n u) = u := (nodeToAug n).symm_apply_apply u
@[simp, grind =] lemma nodeToAug_sourceIdx (n : ℕ) : nodeToAug n (sourceIdx n) =
    Scheduling.sourceNode := (Equiv.eq_symm_apply (nodeToAug n)).mp rfl
@[simp, grind =] lemma nodeToAug_terminalIdx (n : ℕ) : nodeToAug n (terminalIdx n) =
    Scheduling.sinkNode := (Equiv.eq_symm_apply (nodeToAug n)).mp rfl
@[simp, grind =] lemma nodeToAug_pickupIdx {n : ℕ} (i : Fin n) :
    nodeToAug n (pickupIdx i) = Sum.inr (pickupService i) :=
  (Equiv.eq_symm_apply (nodeToAug n)).mp rfl
@[simp, grind =] lemma nodeToAug_deliveryIdx {n : ℕ} (i : Fin n) :
    nodeToAug n (deliveryIdx i) = Sum.inr (deliveryService i) :=
  (Equiv.eq_symm_apply (nodeToAug n)).mp rfl
@[simp, grind =] lemma augToNode_sourceNode (n : ℕ) :
    augToNode n Scheduling.sourceNode = sourceIdx n := rfl
@[simp, grind =] lemma augToNode_sinkNode (n : ℕ) :
    augToNode n Scheduling.sinkNode = terminalIdx n := rfl

/-- Formula for `augToNode n` on a service node `Sum.inr j`. -/
lemma augToNode_inr {n : ℕ} (j : Fin (2 * n)) :
    augToNode n (Sum.inr j) = ⟨j.val + 1, by omega⟩ := rfl
@[simp, grind =] lemma augToNode_inr_pickupService {n : ℕ} (i : Fin n) :
    augToNode n (Sum.inr (pickupService i)) = pickupIdx i := rfl
@[simp, grind =] lemma augToNode_inr_deliveryService {n : ℕ} (i : Fin n) :
    augToNode n (Sum.inr (deliveryService i)) = deliveryIdx i := rfl

/-- Every task image `augToNode n (Sum.inr j)` belongs to `serviceNodes n`. -/
lemma augToNode_inr_mem_serviceNodes {n : ℕ} (j : Fin (2 * n)) :
    augToNode n (Sum.inr j) ∈ serviceNodes n := by
  rw [mem_serviceNodes_iff_val, augToNode_inr]; dsimp only; omega

/-- Membership in `serviceNodes n` is equivalent to mapping to `Sum.inr j` under `nodeToAug n`. -/
lemma mem_serviceNodes_iff_exists_aug {n : ℕ} {u : Fin (2 * n + 2)} :
    u ∈ serviceNodes n ↔ ∃ j : Fin (2 * n), nodeToAug n u = Sum.inr j := by
  refine ⟨fun hu ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · have hs : u ≠ sourceIdx n := fun h ↦ (sourceIdx_notMem_serviceNodes n) (h ▸ hu)
    have ht : u ≠ terminalIdx n := fun h ↦ (terminalIdx_notMem_serviceNodes n) (h ▸ hu)
    rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr (nodeToAug n u) with h1 | h2 | hj
    · exact (hs (by simpa using congrArg (augToNode n) h1)).elim
    · exact (ht (by simpa using congrArg (augToNode n) h2)).elim
    · exact hj
  · rw [show u = augToNode n (Sum.inr j) by rw [← hj, augToNode_nodeToAug]]
    exact augToNode_inr_mem_serviceNodes j

/-- Reindexing a sum over `Fin (2 * n + 2)` across `augToNode n`. -/
lemma sum_node_eq_sum_aug {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin (2 * n + 2) → R) :
    (∑ u : Fin (2 * n + 2), f u) = ∑ z : Bool ⊕ Fin (2 * n), f (augToNode n z) :=
  (Fintype.sum_equiv (augToNode n) (fun z ↦ f (augToNode n z)) f (fun _ ↦ rfl)).symm

end NodeIndexing

/-! ### Deterministic Modified PDPTW feasibility and optimality predicates -/

section DepotAndVehicleTiming

variable {n : ℕ} {K : Type*} {d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
  {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}

/-- Exclusion of self-loops, arcs entering `sourceIdx n`, and arcs leaving `terminalIdx n`. -/
def HasValidDepotArcs (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) : Prop :=
  (∀ k u, x k u u = 0) ∧ (∀ k u, x k u (sourceIdx n) = 0) ∧ (∀ k v, x k (terminalIdx n) v = 0)

lemma hasValidDepotArcs_def (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    HasValidDepotArcs x = ((∀ k u, x k u u = 0) ∧ (∀ k u, x k u (sourceIdx n) = 0) ∧
      (∀ k v, x k (terminalIdx n) v = 0)) := rfl
@[simp, grind =] lemma hasValidDepotArcs_iff {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} :
    HasValidDepotArcs x ↔ (∀ k u, x k u u = 0) ∧ (∀ k u, x k u (sourceIdx n) = 0) ∧
      (∀ k v, x k (terminalIdx n) v = 0) := Iff.rfl

/-- Per-vehicle deterministic timing feasibility: nonnegativity `0 ≤ wk i`, Big-$M$ arc timing
for `i ∈ serviceNodes n`, pickup-before-delivery precedence
`wk (pickupIdx i) + d (pickupIdx i) (deliveryIdx i) ≤ wk (deliveryIdx i)`, and time windows
`a i ≤ wk i ≤ b i` on all `i : Fin (2 * n + 2)`. -/
def IsDMTimingFeasibleForVehicle (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M : ℝ) (xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (wk : Fin (2 * n + 2) → ℝ) : Prop :=
  (∀ i, 0 ≤ wk i) ∧ (∀ i ∈ serviceNodes n, ∀ j, wk i + d i j - M * (1 - xk i j) ≤ wk j) ∧
  (∀ i : Fin n, wk (pickupIdx i) + d (pickupIdx i) (deliveryIdx i) ≤ wk (deliveryIdx i)) ∧
  (∀ i, a i ≤ wk i ∧ wk i ≤ b i)

lemma isDMTimingFeasibleForVehicle_def (xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (wk : Fin (2 * n + 2) → ℝ) : IsDMTimingFeasibleForVehicle d a b M xk wk = ((∀ i, 0 ≤ wk i) ∧
      (∀ i ∈ serviceNodes n, ∀ j, wk i + d i j - M * (1 - xk i j) ≤ wk j) ∧
      (∀ i : Fin n, wk (pickupIdx i) + d (pickupIdx i) (deliveryIdx i) ≤ wk (deliveryIdx i)) ∧
      (∀ i, a i ≤ wk i ∧ wk i ≤ b i)) := rfl
@[simp, grind =] lemma isDMTimingFeasibleForVehicle_iff
    {xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {wk : Fin (2 * n + 2) → ℝ} :
    IsDMTimingFeasibleForVehicle d a b M xk wk ↔ (∀ i, 0 ≤ wk i) ∧
      (∀ i ∈ serviceNodes n, ∀ j, wk i + d i j - M * (1 - xk i j) ≤ wk j) ∧
      (∀ i : Fin n, wk (pickupIdx i) + d (pickupIdx i) (deliveryIdx i) ≤ wk (deliveryIdx i)) ∧
      (∀ i, a i ≤ wk i ∧ wk i ≤ b i) := Iff.rfl

/-- Fleet-wide deterministic timing feasibility: every vehicle `k : K` satisfies
`IsDMTimingFeasibleForVehicle d a b M (x k) (w k)`. -/
def IsDMTimingFeasible (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M : ℝ) (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → ℝ) : Prop :=
  ∀ k : K, IsDMTimingFeasibleForVehicle d a b M (x k) (w k)

lemma isDMTimingFeasible_def (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → ℝ) : IsDMTimingFeasible d a b M x w =
      (∀ k : K, IsDMTimingFeasibleForVehicle d a b M (x k) (w k)) := rfl
@[simp, grind =] lemma isDMTimingFeasible_iff
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {w : K → Fin (2 * n + 2) → ℝ} :
    IsDMTimingFeasible d a b M x w ↔
      ∀ k : K, IsDMTimingFeasibleForVehicle d a b M (x k) (w k) := Iff.rfl

end DepotAndVehicleTiming

section ModelPredicates

variable {n : ℕ} {K : Type*} [Fintype K]

/-- Repaired deterministic PDPTW routing feasibility for binary arc indicators `x`:
binary entries (`IsBinary`), Eq. (2) pickup assignment, repaired Eq. (3) pickup–delivery pairing
on each vehicle, Eq. (4) source departure, repaired Eq. (5) terminal arrival, and repaired Eq. (6)
flow conservation at every service node `u ∈ serviceNodes n`. -/
def IsDMRoutingFeasible (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) : Prop :=
  (∀ k i j, IsBinary (x k i j)) ∧
  (∀ i : Fin n, ∑ k : K, ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j = 1) ∧
  (∀ i : Fin n, ∀ k : K,
    ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j = ∑ j : Fin (2 * n + 2), x k (deliveryIdx i) j) ∧
  (∀ k : K, ∑ j : Fin (2 * n + 2), x k (sourceIdx n) j = 1) ∧
  (∀ k : K, ∑ i : Fin (2 * n + 2), x k i (terminalIdx n) = 1) ∧
  (∀ u ∈ serviceNodes n, ∀ k : K,
    ∑ v : Fin (2 * n + 2), x k u v = ∑ v : Fin (2 * n + 2), x k v u)

lemma isDMRoutingFeasible_def (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    IsDMRoutingFeasible x = ((∀ k i j, IsBinary (x k i j)) ∧
      (∀ i : Fin n, ∑ k : K, ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j = 1) ∧
      (∀ i : Fin n, ∀ k : K,
        ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j =
          ∑ j : Fin (2 * n + 2), x k (deliveryIdx i) j) ∧
      (∀ k : K, ∑ j : Fin (2 * n + 2), x k (sourceIdx n) j = 1) ∧
      (∀ k : K, ∑ i : Fin (2 * n + 2), x k i (terminalIdx n) = 1) ∧
      (∀ u ∈ serviceNodes n, ∀ k : K,
        ∑ v : Fin (2 * n + 2), x k u v = ∑ v : Fin (2 * n + 2), x k v u)) := rfl

@[simp, grind =] lemma isDMRoutingFeasible_iff {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} :
    IsDMRoutingFeasible x ↔ (∀ k i j, IsBinary (x k i j)) ∧
      (∀ i : Fin n, ∑ k : K, ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j = 1) ∧
      (∀ i : Fin n, ∀ k : K,
        ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j =
          ∑ j : Fin (2 * n + 2), x k (deliveryIdx i) j) ∧
      (∀ k : K, ∑ j : Fin (2 * n + 2), x k (sourceIdx n) j = 1) ∧
      (∀ k : K, ∑ i : Fin (2 * n + 2), x k i (terminalIdx n) = 1) ∧
      (∀ u ∈ serviceNodes n, ∀ k : K,
        ∑ v : Fin (2 * n + 2), x k u v = ∑ v : Fin (2 * n + 2), x k v u) := Iff.rfl

section Feasible

variable (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (a b : Fin (2 * n + 2) → ℝ) (M : ℝ)

/-- Full feasibility of `(x, w)` for the deterministic modified PDPTW `DM(d)`. -/
def IsDMFeasible (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → ℝ) : Prop :=
  IsDMRoutingFeasible x ∧ IsDMTimingFeasible d a b M x w

lemma isDMFeasible_def (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → ℝ) :
    IsDMFeasible d a b M x w = (IsDMRoutingFeasible x ∧ IsDMTimingFeasible d a b M x w) := rfl
@[simp, grind =] lemma isDMFeasible_iff {d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {w : K → Fin (2 * n + 2) → ℝ} :
    IsDMFeasible d a b M x w ↔ IsDMRoutingFeasible x ∧ IsDMTimingFeasible d a b M x w := Iff.rfl

end Feasible

section Objective

variable (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
  (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (a b : Fin (2 * n + 2) → ℝ) (M : ℝ)

/-- Optimal objective value `DM(d) = inf {f x | ∃ w, IsDMFeasible d a b M x w}` (note that
`sInf ∅ = 0` in `ℝ`; guard comparisons with nonemptiness). -/
noncomputable def dmOptVal : ℝ := sInf (f '' {x | ∃ w, IsDMFeasible d a b M x w})

lemma dmOptVal_def : dmOptVal f d a b M = sInf (f '' {x | ∃ w, IsDMFeasible d a b M x w}) := rfl
@[simp, grind =] lemma dmOptVal_apply :
    dmOptVal f d a b M = sInf (f '' {x | ∃ w, IsDMFeasible d a b M x w}) := rfl

/-- Optimality of `(x, w)` for `DM(d)` with objective `f`: `(x, w)` is `DM(d)`-feasible and
achieves `f x ≤ f x'` against every `DM(d)`-feasible `(x', w')`. -/
def IsDMOptimal (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → ℝ) : Prop :=
  IsDMFeasible d a b M x w ∧ ∀ x' w', IsDMFeasible d a b M x' w' → f x ≤ f x'

lemma isDMOptimal_def (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → ℝ) :
    IsDMOptimal f d a b M x w =
      (IsDMFeasible d a b M x w ∧ ∀ x' w', IsDMFeasible d a b M x' w' → f x ≤ f x') := rfl
@[simp, grind =] lemma isDMOptimal_iff {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {w : K → Fin (2 * n + 2) → ℝ} :
    IsDMOptimal f d a b M x w ↔
      IsDMFeasible d a b M x w ∧ ∀ x' w', IsDMFeasible d a b M x' w' → f x ≤ f x' := Iff.rfl

end Objective

end ModelPredicates

/-! ### Routing structure, flow transport, and chain correspondence -/

section RoutingAndChains

private lemma finite_binary_routing {n : ℕ} {K : Type*} [Finite K] :
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ | ∀ k i j, IsBinary (x k i j)}.Finite := by
  have h2 : ∀ i : Fin (2 * n + 2), {xi : Fin (2 * n + 2) → ℝ | ∀ j, IsBinary (xi j)}.Finite :=
    fun _ ↦ by
      rw [show {xi : Fin (2 * n + 2) → ℝ | ∀ j, IsBinary (xi j)} =
          {xi | ∀ j : Fin (2 * n + 2), xi j ∈ ({0, 1} : Set ℝ)} by
        ext xi; simp [Optimization.isBinary_iff]]
      exact Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0
  exact Set.Finite.pi' fun _ ↦ Set.Finite.pi' h2

private lemma sum_pickup_isBinary {n : ℕ} {K : Type*} [Fintype K]
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    (hx : IsDMRoutingFeasible x) (i : Fin n) (k : K) :
    IsBinary (∑ j : Fin (2 * n + 2), x k (pickupIdx i) j) := by
  have hnonneg : ∀ k' : K, 0 ≤ ∑ j : Fin (2 * n + 2), x k' (pickupIdx i) j := fun k' ↦
    Finset.sum_nonneg fun j _ ↦ (hx.1 k' (pickupIdx i) j).nonneg
  have hle : ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j ≤ 1 := by
    calc ∑ j : Fin (2 * n + 2), x k (pickupIdx i) j
        ≤ ∑ k' : K, ∑ j : Fin (2 * n + 2), x k' (pickupIdx i) j :=
          Finset.single_le_sum (fun k' _ ↦ hnonneg k') (Finset.mem_univ k)
      _ = 1 := hx.2.1 i
  exact Scheduling.isBinary_sum_of_le_one Finset.univ (fun j _ ↦ hx.1 k (pickupIdx i) j) hle

private lemma sum_binary_eq_zero_forall {α : Type*} [Fintype α] {g : α → ℝ}
    (hg : ∀ a, IsBinary (g a)) (hsum : ∑ a : α, g a = 0) (a : α) : g a = 0 :=
  ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ (hg x).nonneg).mp hsum) a (Finset.mem_univ a)

/-- In any routing-feasible solution `x`, each task `i : Fin n` is served by a unique vehicle
`k : K`, which has unique outgoing unit arcs from `pickupIdx i` and `deliveryIdx i`, while all
other vehicles `k' ≠ k` have zero outgoing flow at both nodes. -/
theorem IsDMRoutingFeasible.existsUnique_vehicle_pickup {n : ℕ} {K : Type*} [Fintype K]
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    (hx : IsDMRoutingFeasible x) (i : Fin n) :
    ∃! k : K,
      (∃! v : Fin (2 * n + 2), x k (pickupIdx i) v = 1) ∧
      (∃! v : Fin (2 * n + 2), x k (deliveryIdx i) v = 1) ∧
      (∀ k' : K, k' ≠ k →
        (∀ v : Fin (2 * n + 2), x k' (pickupIdx i) v = 0) ∧
        (∀ v : Fin (2 * n + 2), x k' (deliveryIdx i) v = 0)) := by
  obtain ⟨k, hk1, hkuniq⟩ := Scheduling.existsUnique_of_sum_binary_eq_one
    (sum_pickup_isBinary hx i) (hx.2.1 i)
  refine ⟨k, ⟨Scheduling.existsUnique_of_sum_binary_eq_one (hx.1 k (pickupIdx i)) hk1,
    Scheduling.existsUnique_of_sum_binary_eq_one (hx.1 k (deliveryIdx i))
      ((hx.2.2.1 i k).symm.trans hk1), fun k' hne ↦ ?_⟩, ?_⟩
  · have hk0 : ∑ j : Fin (2 * n + 2), x k' (pickupIdx i) j = 0 :=
      (sum_pickup_isBinary hx i k').eq_zero_of_ne_one fun h1 ↦ hne (hkuniq k' h1)
    exact ⟨sum_binary_eq_zero_forall (hx.1 k' (pickupIdx i)) hk0,
      sum_binary_eq_zero_forall (hx.1 k' (deliveryIdx i)) ((hx.2.2.1 i k').symm.trans hk0)⟩
  · rintro k₁ ⟨⟨v, hv1, _⟩, _, _⟩
    by_contra hne
    have h0 : ∑ j : Fin (2 * n + 2), x k₁ (pickupIdx i) j = 0 :=
      (sum_pickup_isBinary hx i k₁).eq_zero_of_ne_one fun h1 ↦ hne (hkuniq k₁ h1)
    linarith [sum_binary_eq_zero_forall (hx.1 k₁ (pickupIdx i)) h0 v]

/-- Under `IsDMRoutingFeasible x` and `HasValidDepotArcs x`, transporting each vehicle flow `x k`
across `nodeToAug n` yields a `Scheduling.IsPureArcFlow` on `Bool ⊕ Fin (2 * n)`. -/
theorem IsDMRoutingFeasible.isPureArcFlow_transport {n : ℕ} {K : Type*} [Fintype K]
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    (hx : IsDMRoutingFeasible x) (hdep : HasValidDepotArcs x) (k : K) :
    Scheduling.IsPureArcFlow (fun u v : Bool ⊕ Fin (2 * n) ↦
      x k (augToNode n u) (augToNode n v)) := by
  rw [Scheduling.isPureArcFlow_iff]
  refine ⟨fun u ↦ hdep.1 k (augToNode n u),
    fun u ↦ by rw [augToNode_sourceNode]; exact hdep.2.1 k (augToNode n u),
    fun v ↦ by rw [augToNode_sinkNode]; exact hdep.2.2 k (augToNode n v), ?_, ?_, ?_⟩
  · rw [augToNode_sourceNode, ← sum_node_eq_sum_aug n (fun v ↦ x k (sourceIdx n) v)]
    exact hx.2.2.2.1 k
  · rw [augToNode_sinkNode, ← sum_node_eq_sum_aug n (fun u ↦ x k u (terminalIdx n))]
    exact hx.2.2.2.2.1 k
  · intro j
    rw [← sum_node_eq_sum_aug n (fun v ↦ x k (augToNode n (Sum.inr j)) v),
      ← sum_node_eq_sum_aug n (fun u ↦ x k u (augToNode n (Sum.inr j)))]
    exact hx.2.2.2.2.2 (augToNode n (Sum.inr j)) (augToNode_inr_mem_serviceNodes j) k

private lemma rel_of_pairwise_of_precedes {J : Type*} {R : J → J → Prop} {L : List J}
    (hpair : L.Pairwise R) {a b : J} (hprec : Scheduling.Precedes L a b) : R a b := by
  induction L with
  | nil => exact (Scheduling.not_precedes_nil a b hprec).elim
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpair
    rcases Scheduling.precedes_cons_iff.mp hprec with ⟨rfl, hb⟩ | hxs
    · exact hpair.1 b hb
    · exact ih hpair.2 hxs

/-- Chain extraction for `DM(d)`: under `HasValidDepotArcs x` and strict positivity of `d`
between distinct service nodes, every `DM(d)`-feasible `(x, w)` decomposes into per-vehicle
duplicate-free chains `L : K → List (Fin (2 * n))` representing `x`, strictly ordered by `w k`,
and assigning each task `i : Fin n` to a unique vehicle `k` with `pickupService i` preceding
`deliveryService i` in `L k`. -/
theorem IsDMFeasible.exists_vehicle_chains {n : ℕ} {K : Type*} [Fintype K]
    {d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {w : K → Fin (2 * n + 2) → ℝ}
    (hfeas : IsDMFeasible d a b M x w) (hdep : HasValidDepotArcs x)
    (hd : ∀ u ∈ serviceNodes n, ∀ v ∈ serviceNodes n, u ≠ v → 0 < d u v) :
    ∃ L : K → List (Fin (2 * n)),
      (∀ k : K, (L k).Nodup) ∧
      (∀ k u v, x k u v = Scheduling.yOfChain (L k) (nodeToAug n u) (nodeToAug n v)) ∧
      (∀ k : K, (L k).Pairwise (fun j j' ↦
        w k (augToNode n (Sum.inr j)) < w k (augToNode n (Sum.inr j')))) ∧
      (∀ i : Fin n, ∃! k : K, pickupService i ∈ L k) ∧
      (∀ i : Fin n, ∀ k : K, pickupService i ∈ L k ↔ deliveryService i ∈ L k) ∧
      (∀ i : Fin n, ∀ k : K, pickupService i ∈ L k →
        Scheduling.Precedes (L k) (pickupService i) (deliveryService i)) := by
  classical
  have hchain : ∀ k : K, ∃ Lk : List (Fin (2 * n)), Lk.Nodup ∧
      (Scheduling.outFlow (fun u v : Bool ⊕ Fin (2 * n) ↦ x k (augToNode n u) (augToNode n v)),
        fun u v : Bool ⊕ Fin (2 * n) ↦ x k (augToNode n u) (augToNode n v)) =
          Scheduling.chainToFlow Lk ∧ Lk.Pairwise (fun j j' ↦
            w k (augToNode n (Sum.inr j)) < w k (augToNode n (Sum.inr j'))) := fun k ↦ by
    refine Scheduling.IsImmediateFlow.exists_chainToFlow
      (fun u v ↦ hfeas.1.1 k (augToNode n u) (augToNode n v))
      (Scheduling.isPureArcFlow_iff_isImmediateFlow_outFlow.mp
        (hfeas.1.isPureArcFlow_transport hdep k))
      (δ := fun j j' ↦ d (augToNode n (Sum.inr j)) (augToNode n (Sum.inr j')))
      (fun j j' hne ↦ hd _ (augToNode_inr_mem_serviceNodes j) _ (augToNode_inr_mem_serviceNodes j')
        fun hEq ↦ hne (Sum.inr.inj ((augToNode n).injective hEq)))
      fun j j' _ hy1 ↦ by
        have hbm := (hfeas.2 k).2.1 (augToNode n (Sum.inr j)) (augToNode_inr_mem_serviceNodes j)
          (augToNode n (Sum.inr j'))
        have hx1 : x k (augToNode n (Sum.inr j)) (augToNode n (Sum.inr j')) = 1 := hy1
        rw [hx1, sub_self, mul_zero, sub_zero] at hbm; exact hbm
  choose L hNodup hEq hStrict using hchain
  have hyEq : ∀ k u v, x k u v = Scheduling.yOfChain (L k) (nodeToAug n u) (nodeToAug n v) :=
    fun k u v ↦ by
      simpa [Scheduling.chainToFlow_snd] using
        congrFun (congrFun (congrArg Prod.snd (hEq k)) (nodeToAug n u)) (nodeToAug n v)
  have hxOutEq : ∀ k j,
      ∑ v : Fin (2 * n + 2), x k (augToNode n (Sum.inr j)) v = Scheduling.xOfChain (L k) j := by
    intro k j; have h1 := congrFun (congrArg Prod.fst (hEq k)) j; dsimp only at h1
    rw [Scheduling.chainToFlow_fst, Scheduling.outFlow_apply,
      ← sum_node_eq_sum_aug n (fun v ↦ x k (augToNode n (Sum.inr j)) v)] at h1; exact h1
  have hmemPickup : ∀ i k, pickupService i ∈ L k ↔
      ∑ v : Fin (2 * n + 2), x k (pickupIdx i) v = 1 := fun i k ↦ by
    rw [← Scheduling.xOfChain_eq_one_iff, ← hxOutEq k (pickupService i),
      augToNode_inr_pickupService]
  have hmemDelivery : ∀ i k, deliveryService i ∈ L k ↔
      ∑ v : Fin (2 * n + 2), x k (deliveryIdx i) v = 1 := fun i k ↦ by
    rw [← Scheduling.xOfChain_eq_one_iff, ← hxOutEq k (deliveryService i),
      augToNode_inr_deliveryService]
  refine ⟨L, hNodup, hyEq, hStrict, ?_, fun i k ↦ ?_, fun i k hp ↦ ?_⟩
  · intro i
    obtain ⟨k, hk1, hkuniq⟩ := Scheduling.existsUnique_of_sum_binary_eq_one
      (sum_pickup_isBinary hfeas.1 i) (hfeas.1.2.1 i)
    exact ⟨k, (hmemPickup i k).mpr hk1, fun k' hk' ↦ hkuniq k' ((hmemPickup i k').mp hk')⟩
  · rw [hmemPickup i k, hmemDelivery i k, hfeas.1.2.2.1 i k]
  · have hdp : deliveryService i ∈ L k :=
      (hmemDelivery i k).mpr ((hfeas.1.2.2.1 i k).symm.trans ((hmemPickup i k).mp hp))
    rcases Scheduling.precedes_xor_of_nodup (hNodup k) hp hdp
        (pickupService_ne_deliveryService i i) with ⟨hprec, _⟩ | ⟨hrev, _⟩
    · exact hprec
    · exfalso
      have hlt : w k (deliveryIdx i) < w k (pickupIdx i) := by
        simpa using rel_of_pairwise_of_precedes (hStrict k) hrev
      have hprecW := (hfeas.2 k).2.2.1 i
      have hdpos : 0 < d (pickupIdx i) (deliveryIdx i) := hd _ (pickupIdx_mem_serviceNodes i) _
        (deliveryIdx_mem_serviceNodes i) (pickupIdx_ne_deliveryIdx i i)
      linarith

/-- Routing tensor `chainFlow L` induced by per-vehicle task lists `L : K → List (Fin (2 * n))`
via `Scheduling.yOfChain` transported across `nodeToAug n`. -/
noncomputable def chainFlow {n : ℕ} {K : Type*} (L : K → List (Fin (2 * n))) :
    K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ :=
  fun k u v ↦ Scheduling.yOfChain (L k) (nodeToAug n u) (nodeToAug n v)

lemma chainFlow_def {n : ℕ} {K : Type*} (L : K → List (Fin (2 * n))) :
    chainFlow L = fun k u v ↦ Scheduling.yOfChain (L k) (nodeToAug n u) (nodeToAug n v) := rfl

@[simp, grind =] lemma chainFlow_apply {n : ℕ} {K : Type*} (L : K → List (Fin (2 * n)))
    (k : K) (u v : Fin (2 * n + 2)) :
    chainFlow L k u v = Scheduling.yOfChain (L k) (nodeToAug n u) (nodeToAug n v) := rfl

/-- Any duplicate-free family of chains `L` induces valid depot arcs (no self-loops, no inbound
source arcs, and no outbound terminal arcs). -/
theorem hasValidDepotArcs_chainFlow {n : ℕ} {K : Type*} {L : K → List (Fin (2 * n))}
    (hNodup : ∀ k : K, (L k).Nodup) : HasValidDepotArcs (chainFlow L) := by
  refine ⟨fun k u ↦ ?_, fun k u ↦ ?_, fun k v ↦ ?_⟩
  · rw [chainFlow_apply, Scheduling.yOfChain_eq_zero_iff]
    exact Scheduling.not_isChainArc_self (hNodup k) (nodeToAug n u)
  · rw [chainFlow_apply, nodeToAug_sourceIdx, Scheduling.yOfChain_eq_zero_iff]
    exact Scheduling.not_isChainArc_sourceNode_right (L k) (nodeToAug n u)
  · rw [chainFlow_apply, nodeToAug_terminalIdx, Scheduling.yOfChain_eq_zero_iff]
    exact Scheduling.not_isChainArc_sinkNode_left (L k) (nodeToAug n v)

/-- Converse routing feasibility: duplicate-free per-vehicle chains `L` partitioning the pickup
nodes (`∃! k, pickupService i ∈ L k`) and pairing each pickup with its delivery
(`pickupService i ∈ L k ↔ deliveryService i ∈ L k`) yield a routing-feasible `chainFlow L`. -/
theorem isDMRoutingFeasible_chainFlow {n : ℕ} {K : Type*} [Fintype K]
    {L : K → List (Fin (2 * n))} (hNodup : ∀ k : K, (L k).Nodup)
    (hAssign : ∀ i : Fin n, ∃! k : K, pickupService i ∈ L k)
    (hPair : ∀ i : Fin n, ∀ k : K, pickupService i ∈ L k ↔ deliveryService i ∈ L k) :
    IsDMRoutingFeasible (chainFlow L) := by
  classical
  have hflow : ∀ k : K,
      Scheduling.IsImmediateFlow (Scheduling.xOfChain (L k)) (Scheduling.yOfChain (L k)) :=
    fun k ↦ Scheduling.isImmediateFlow_xOfChain_yOfChain (hNodup k)
  have hsum_out : ∀ k : K, ∀ j : Fin (2 * n),
      ∑ v : Fin (2 * n + 2), chainFlow L k (augToNode n (Sum.inr j)) v =
        Scheduling.xOfChain (L k) j := by
    intro k j
    rw [sum_node_eq_sum_aug n (fun v ↦ chainFlow L k (augToNode n (Sum.inr j)) v)]
    simp only [chainFlow_apply, nodeToAug_augToNode]; exact (hflow k).sum_out_task j
  refine ⟨fun k u v ↦ Scheduling.isBinary_yOfChain _ _ _, fun i ↦ ?_, fun i k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, fun u hu k ↦ ?_⟩
  · obtain ⟨k₀, hk₀, huniq⟩ := hAssign i
    simp_rw [fun k ↦ show ∑ v : Fin (2 * n + 2), chainFlow L k (pickupIdx i) v =
        Scheduling.xOfChain (L k) (pickupService i) by
      simpa [augToNode_inr_pickupService] using hsum_out k (pickupService i)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
      Scheduling.xOfChain_eq_one_iff.mpr hk₀,
      Finset.sum_eq_zero fun k hk ↦ Scheduling.xOfChain_eq_zero_iff.mpr fun hmem ↦
        (Finset.ne_of_mem_erase hk) (huniq k hmem), add_zero]
  · have hp := hsum_out k (pickupService i); have hd := hsum_out k (deliveryService i)
    simp only [augToNode_inr_pickupService, augToNode_inr_deliveryService] at hp hd; rw [hp, hd]
    by_cases hmem : pickupService i ∈ L k
    · rw [Scheduling.xOfChain_eq_one_iff.mpr hmem,
        Scheduling.xOfChain_eq_one_iff.mpr ((hPair i k).mp hmem)]
    · rw [Scheduling.xOfChain_eq_zero_iff.mpr hmem,
        Scheduling.xOfChain_eq_zero_iff.mpr (mt (hPair i k).mpr hmem)]
  · rw [sum_node_eq_sum_aug n (fun v ↦ chainFlow L k (sourceIdx n) v)]
    simp only [chainFlow_apply, nodeToAug_sourceIdx, nodeToAug_augToNode]
    exact (hflow k).sum_out_sourceNode
  · rw [sum_node_eq_sum_aug n (fun u ↦ chainFlow L k u (terminalIdx n))]
    simp only [chainFlow_apply, nodeToAug_terminalIdx, nodeToAug_augToNode]
    exact (hflow k).sum_in_sinkNode
  · obtain ⟨j, hj⟩ := mem_serviceNodes_iff_exists_aug.mp hu
    rw [show u = augToNode n (Sum.inr j) by rw [← hj, augToNode_nodeToAug],
      sum_node_eq_sum_aug n (fun v ↦ chainFlow L k (augToNode n (Sum.inr j)) v),
      sum_node_eq_sum_aug n (fun v ↦ chainFlow L k v (augToNode n (Sum.inr j)))]
    simp only [chainFlow_apply, nodeToAug_augToNode]
    rw [(hflow k).sum_out_task j, (hflow k).sum_in_task j]

/-- Converse feasibility construction for `DM(d)`: given valid chains `L` and a timing assignment
`w` satisfying nonnegativity, consecutive chain-arc timing, pickup-before-delivery precedence, time
windows, and Big-$M$ dominance `w k u + d u v - w k v ≤ M` for `u ∈ serviceNodes n`,
`(chainFlow L, w)` is `DM(d)`-feasible. -/
theorem isDMFeasible_chainFlow {n : ℕ} {K : Type*} [Fintype K]
    {d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
    {L : K → List (Fin (2 * n))} {w : K → Fin (2 * n + 2) → ℝ}
    (hNodup : ∀ k : K, (L k).Nodup)
    (hAssign : ∀ i : Fin n, ∃! k : K, pickupService i ∈ L k)
    (hPair : ∀ i : Fin n, ∀ k : K, pickupService i ∈ L k ↔ deliveryService i ∈ L k)
    (hwNonneg : ∀ k u, 0 ≤ w k u)
    (hwArc : ∀ k, ∀ u ∈ serviceNodes n, ∀ v,
      Scheduling.IsChainArc (L k) (nodeToAug n u) (nodeToAug n v) → w k u + d u v ≤ w k v)
    (hwPrec : ∀ k (i : Fin n),
      w k (pickupIdx i) + d (pickupIdx i) (deliveryIdx i) ≤ w k (deliveryIdx i))
    (hwWin : ∀ k u, a u ≤ w k u ∧ w k u ≤ b u)
    (hM : ∀ k, ∀ u ∈ serviceNodes n, ∀ v, w k u + d u v - w k v ≤ M) :
    IsDMFeasible d a b M (chainFlow L) w := by
  refine ⟨isDMRoutingFeasible_chainFlow hNodup hAssign hPair, fun k ↦
    ⟨hwNonneg k, fun u hu v ↦ ?_, hwPrec k, hwWin k⟩⟩
  rw [chainFlow_apply]
  by_cases harc : Scheduling.IsChainArc (L k) (nodeToAug n u) (nodeToAug n v)
  · rw [Scheduling.yOfChain_eq_one_iff.mpr harc, sub_self, mul_zero, sub_zero]
    exact hwArc k u hu v harc
  · rw [Scheduling.yOfChain_eq_zero_iff.mpr harc, sub_zero, mul_one]
    linarith [hM k u hu v]

end RoutingAndChains

/-! ### Optimality attainment, monotonicity, and concrete two-vehicle witness -/

section AttainmentAndMonotonicity

variable {n : ℕ} {K : Type*} [Fintype K] {d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
  {a b : Fin (2 * n + 2) → ℝ} {M : ℝ}
  {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {w : K → Fin (2 * n + 2) → ℝ}

/-- Monotonicity of `IsDMFeasible` in the Big-$M$ constant: enlarging `M ≤ M'` preserves
feasibility of `(x, w)`. -/
theorem IsDMFeasible.mono_M (h : IsDMFeasible d a b M x w) {M' : ℝ} (hM : M ≤ M') :
    IsDMFeasible d a b M' x w := by
  refine ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun i hi j ↦ ?_, (h.2 k).2.2.1, (h.2 k).2.2.2⟩⟩
  have hmul := mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr (h.1.1 k i j).le_one)
  linarith [(h.2 k).2.1 i hi j]

/-- Antitonicity of `IsDMFeasible` in travel times `d`: decreasing `d u v ≤ d' u v` preserves
feasibility of `(x, w)`. -/
theorem IsDMFeasible.antitone_d {d' : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    (h : IsDMFeasible d' a b M x w) (hd : ∀ u v, d u v ≤ d' u v) :
    IsDMFeasible d a b M x w :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun i hi j ↦ by linarith [(h.2 k).2.1 i hi j, hd i j],
    fun i ↦ by linarith [(h.2 k).2.2.1 i, hd (pickupIdx i) (deliveryIdx i)], (h.2 k).2.2.2⟩⟩

section OptAttainment

variable {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}

private lemma feasible_obj_bddBelow :
    BddBelow (f '' {x | ∃ w, IsDMFeasible d a b M x w}) := by
  by_cases hne : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
      ∃ w, IsDMFeasible d a b M x w}.Nonempty
  · have hSfin : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w, IsDMFeasible d a b M x w}.Finite :=
      finite_binary_routing.subset fun _ ⟨_, hw⟩ ↦ hw.1.1
    obtain ⟨x₀, _, hxMin⟩ := hSfin.toFinset.exists_min_image f
      (let ⟨x₁, hx₁⟩ := hne; ⟨x₁, hSfin.mem_toFinset.mpr hx₁⟩)
    exact ⟨f x₀, fun _ ⟨x', hx', hEq⟩ ↦ hEq ▸ hxMin x' (hSfin.mem_toFinset.mpr hx')⟩
  · rw [show f '' {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
        ∃ w, IsDMFeasible d a b M x w} = ∅ from
      Set.image_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact bddBelow_empty

/-- Any `DM(d)`-feasible `(x, w)` bounds `dmOptVal` from above. -/
theorem dmOptVal_le_of_feasible (hfeas : IsDMFeasible d a b M x w) :
    dmOptVal f d a b M ≤ f x :=
  csInf_le (feasible_obj_bddBelow (f := f) (d := d) (a := a) (b := b) (M := M))
    ⟨x, ⟨w, hfeas⟩, rfl⟩

/-- Any optimal pair `(x, w)` achieves `f x = dmOptVal f d a b M`. -/
theorem IsDMOptimal.eq_dmOptVal (hopt : IsDMOptimal f d a b M x w) :
    f x = dmOptVal f d a b M := by
  refine le_antisymm ?_ (dmOptVal_le_of_feasible hopt.1)
  refine le_csInf ⟨f x, ⟨x, ⟨w, hopt.1⟩, rfl⟩⟩ ?_
  rintro _ ⟨x', ⟨w', hfeas'⟩, rfl⟩; exact hopt.2 x' w' hfeas'

/-- Characterization of `IsDMOptimal` in terms of `IsDMFeasible` and `dmOptVal`. -/
theorem isDMOptimal_iff_eq_dmOptVal :
    IsDMOptimal f d a b M x w ↔ IsDMFeasible d a b M x w ∧ f x = dmOptVal f d a b M :=
  ⟨fun h ↦ ⟨h.1, h.eq_dmOptVal⟩, fun ⟨hfeas, heq⟩ ↦
    ⟨hfeas, fun _ _ hfeas' ↦ heq ▸ dmOptVal_le_of_feasible hfeas'⟩⟩

end OptAttainment

/-- Attainment of `dmOptVal`: whenever the set of routing- and timing-feasible routing tensors `x`
is nonempty, there exists `(x, w)` satisfying `IsDMOptimal f d a b M x w` (and attaining
`f x = dmOptVal f d a b M`), because binary routing tensors form a finite set. -/
theorem exists_isDMOptimal_of_nonempty
    (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    (hne : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
      IsDMRoutingFeasible x ∧ ∃ w, IsDMTimingFeasible d a b M x w}.Nonempty) :
    ∃ x w, IsDMOptimal f d a b M x w ∧ f x = dmOptVal f d a b M := by
  have hSfin : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
      IsDMRoutingFeasible x ∧ ∃ w, IsDMTimingFeasible d a b M x w}.Finite :=
    finite_binary_routing.subset fun _ hx ↦ hx.1.1
  obtain ⟨x, hxF, hxMin⟩ := hSfin.toFinset.exists_min_image f
    (let ⟨x₀, hx₀⟩ := hne; ⟨x₀, hSfin.mem_toFinset.mpr hx₀⟩)
  obtain ⟨hxRout, w, hxTime⟩ := hSfin.mem_toFinset.mp hxF
  have hopt : IsDMOptimal f d a b M x w :=
    ⟨⟨hxRout, hxTime⟩, fun x' _ hfeas' ↦ hxMin x' (hSfin.mem_toFinset.mpr ⟨hfeas'.1, _, hfeas'.2⟩)⟩
  exact ⟨x, w, hopt, hopt.eq_dmOptVal⟩

end AttainmentAndMonotonicity

section BellmanFordTiming

/-- Edge lower-bound weight `vehicleEdgeWeight d M₁ xk u v` combining Eq. (7) Big-$M$ arc timing on
`serviceNodes n` with Eq. (8) paired pickup-to-delivery precedence. -/
noncomputable def vehicleEdgeWeight {n : ℕ}
    (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (u v : Fin (2 * n + 2)) : Option ℝ :=
  @ite _ (u ∈ serviceNodes n) (Classical.propDecidable _)
    (@ite _ (∃ i : Fin n, u = pickupIdx i ∧ v = deliveryIdx i) (Classical.propDecidable _)
      (some (max (d u v - M₁ * (1 - xk u v)) (d u v)))
      (some (d u v - M₁ * (1 - xk u v))))
    none

lemma vehicleEdgeWeight_def {n : ℕ}
    (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (u v : Fin (2 * n + 2)) :
    vehicleEdgeWeight d M₁ xk u v =
      @ite _ (u ∈ serviceNodes n) (Classical.propDecidable _)
        (@ite _ (∃ i : Fin n, u = pickupIdx i ∧ v = deliveryIdx i) (Classical.propDecidable _)
          (some (max (d u v - M₁ * (1 - xk u v)) (d u v)))
          (some (d u v - M₁ * (1 - xk u v))))
        none := rfl

/-- Single Bellman–Ford forward relaxation step `diffStep L w v = max_{u} (w u + L u v)` over a
finite vertex set `V`. -/
noncomputable def diffStep {V : Type*} [Fintype V] (L : V → V → Option ℝ)
    (w : V → ℝ) (v : V) : ℝ :=
  Finset.univ.fold max (w v) (fun u ↦ match L u v with | none => w v | some c => w u + c)

lemma diffStep_def {V : Type*} [Fintype V] (L : V → V → Option ℝ)
    (w : V → ℝ) (v : V) :
    diffStep L w v =
      Finset.univ.fold max (w v) (fun u ↦ match L u v with | none => w v | some c => w u + c) :=
  rfl

private lemma fold_max_mem {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    s.fold max b f = b ∨ ∃ x ∈ s, s.fold max b f = f x := by
  classical
  induction s using Finset.induction with
  | empty => exact Or.inl rfl
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases le_total (f a) (s.fold max b f) with hle | hle
    · rw [max_eq_right hle]
      exact ih.imp id fun ⟨x, hx, hEq⟩ ↦ ⟨x, Finset.mem_insert_of_mem hx, hEq⟩
    · rw [max_eq_left hle]
      exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩

private lemma le_diffStep {V : Type*} [Fintype V] (L : V → V → Option ℝ) (w : V → ℝ) (v : V) :
    w v ≤ diffStep L w v :=
  (Finset.le_fold_max (w v)).mpr (Or.inl le_rfl)

private lemma le_iterate_diffStep {V : Type*} [Fintype V] (L : V → V → Option ℝ) (w : V → ℝ)
    {s t : ℕ} (hst : s ≤ t) (v : V) :
    (diffStep L)^[s] w v ≤ (diffStep L)^[t] w v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right s d)).trans (le_diffStep L _ v)

private lemma step_edge_le_diffStep {V : Type*} [Fintype V] (L : V → V → Option ℝ) (w : V → ℝ)
    {u v : V} {c : ℝ} (hL : L u v = some c) :
    w u + c ≤ diffStep L w v :=
  (Finset.le_fold_max (w u + c)).mpr (Or.inr ⟨u, Finset.mem_univ u, by simp [hL]⟩)

private lemma diffStep_mono {V : Type*} [Fintype V] (L : V → V → Option ℝ) {w₁ w₂ : V → ℝ}
    (hle : ∀ u, w₁ u ≤ w₂ u) (v : V) :
    diffStep L w₁ v ≤ diffStep L w₂ v := by
  refine (Finset.fold_max_le _).mpr ⟨(hle v).trans (le_diffStep L w₂ v), fun u _ ↦ ?_⟩
  cases h : L u v with
  | none => exact (hle v).trans (le_diffStep L w₂ v)
  | some c => exact (by linarith [hle u] : w₁ u + c ≤ w₂ u + c).trans (step_edge_le_diffStep L w₂ h)

private lemma diffStep_eq_of_feasible {V : Type*} [Fintype V] (L : V → V → Option ℝ) (w : V → ℝ)
    (hf : ∀ u v c, L u v = some c → w u + c ≤ w v) :
    diffStep L w = w := by
  ext v
  refine le_antisymm ((Finset.fold_max_le _).mpr ⟨le_rfl, fun u _ ↦ ?_⟩) (le_diffStep L w v)
  cases h : L u v with
  | none => exact le_rfl
  | some c => exact hf u v c h

private lemma iterate_diffStep_le_of_feasible {V : Type*} [Fintype V] (L : V → V → Option ℝ)
    (w₀ w : V → ℝ) (h0 : ∀ v, w₀ v ≤ w v)
    (hf : ∀ u v c, L u v = some c → w u + c ≤ w v) (t : ℕ) (v : V) :
    (diffStep L)^[t] w₀ v ≤ w v := by
  induction t generalizing v with
  | zero => exact h0 v
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (diffStep_mono L ih v).trans (by rw [diffStep_eq_of_feasible L w hf])

private lemma lt_diffStep_iff {V : Type*} [Fintype V] (L : V → V → Option ℝ) (w : V → ℝ) (v : V) :
    w v < diffStep L w v ↔ ∃ u c, L u v = some c ∧ diffStep L w v = w u + c ∧ w v < w u + c := by
  refine ⟨fun hlt ↦ ?_, fun ⟨u, c, _, hEq, hlt⟩ ↦ hEq ▸ hlt⟩
  rcases fold_max_mem Finset.univ (w v)
      (fun u : V ↦ match L u v with | none => w v | some c => w u + c) with hEq | ⟨u, _, hEq⟩
  · exact absurd hEq hlt.ne'
  · cases hL : L u v with
    | none => simp only [hL] at hEq; exact absurd hEq hlt.ne'
    | some c =>
      simp only [hL] at hEq
      have hEq' : diffStep L w v = w u + c := hEq
      exact ⟨u, c, hL, hEq', hEq' ▸ hlt⟩

private lemma pred_chain_of_strict_step {V : Type*} [Fintype V] (L : V → V → Option ℝ)
    (w₀ : V → ℝ) :
    ∀ (t : ℕ) (v : V), (diffStep L)^[t] w₀ v < (diffStep L)^[t + 1] w₀ v →
      ∃ f : Fin (t + 2) → V, f (Fin.last (t + 1)) = v ∧
        ∀ r : Fin (t + 1), ∃ c, L (f r.castSucc) (f r.succ) = some c ∧
          (diffStep L)^[r.val + 1] w₀ (f r.succ) = (diffStep L)^[r.val] w₀ (f r.castSucc) + c ∧
          (diffStep L)^[r.val] w₀ (f r.succ) < (diffStep L)^[r.val + 1] w₀ (f r.succ) := by
  intro t
  induction t with
  | zero =>
    intro v hlt
    rw [Function.iterate_zero_apply, Function.iterate_one] at hlt
    obtain ⟨u, c, hL, hEq, hlt'⟩ := (lt_diffStep_iff L w₀ v).mp hlt
    refine ⟨fun i : Fin 2 ↦ if i.val = 0 then u else v, rfl, fun r ↦ ?_⟩
    fin_cases r
    exact ⟨c, hL, by simpa using hEq, by simpa using hEq.symm ▸ hlt'⟩
  | succ t ih =>
    intro v hlt
    have hlt' : (diffStep L)^[t + 1] w₀ v < diffStep L ((diffStep L)^[t + 1] w₀) v := by
      simpa [Function.iterate_succ_apply' _ (t + 1)] using hlt
    obtain ⟨u, c, hL, hEq, _⟩ := (lt_diffStep_iff L ((diffStep L)^[t + 1] w₀) v).mp hlt'
    have hu_strict : (diffStep L)^[t] w₀ u < (diffStep L)^[t + 1] w₀ u := by
      have hprev : (diffStep L)^[t] w₀ u + c ≤ (diffStep L)^[t + 1] w₀ v := by
        rw [Function.iterate_succ_apply' _ t]
        exact step_edge_le_diffStep L ((diffStep L)^[t] w₀) hL
      linarith
    obtain ⟨g, hgu, hgstep⟩ := ih u hu_strict
    refine ⟨Fin.snoc g v, by simp, fun r ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · refine ⟨c, ?_, ?_, ?_⟩
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hgu]; exact hL
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hgu,
          show (Fin.last (t + 1)).val + 1 = t + 2 from rfl,
          Function.iterate_succ_apply' _ (t + 1)]
        exact hEq
      · rw [Fin.succ_last, Fin.snoc_last]; exact hlt
    · obtain ⟨c', hL', hEq', hlt''⟩ := hgstep i
      refine ⟨c', ?_, ?_, ?_⟩
      · rwa [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      · rwa [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.val_castSucc]
      · rwa [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.val_castSucc]

private lemma chain_diff_le_feasible_aux {V : Type*} [Fintype V] {L : V → V → Option ℝ}
    {w₀ w : V → ℝ} (hw : ∀ u v c, L u v = some c → w u + c ≤ w v)
    {m : ℕ} {f : Fin (m + 1) → V}
    (hf : ∀ r : Fin m, ∃ c, L (f r.castSucc) (f r.succ) = some c ∧
      (diffStep L)^[r.val + 1] w₀ (f r.succ) = (diffStep L)^[r.val] w₀ (f r.castSucc) + c ∧
      (diffStep L)^[r.val] w₀ (f r.succ) < (diffStep L)^[r.val + 1] w₀ (f r.succ))
    (i : Fin (m + 1)) (d : ℕ) (hd : i.val + d < m + 1) :
    (diffStep L)^[i.val + d] w₀ (f ⟨i.val + d, hd⟩) - (diffStep L)^[i.val] w₀ (f i) ≤
      w (f ⟨i.val + d, hd⟩) - w (f i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let r : Fin m := ⟨i.val + d, by omega⟩
    have hprev := ih (by omega)
    obtain ⟨c, hL, hEq, _⟩ := hf r
    have hw_edge := hw (f r.castSucc) (f r.succ) c hL
    have hr_succ : (⟨i.val + (d + 1), hd⟩ : Fin (m + 1)) = r.succ :=
      Fin.ext (by dsimp [r]; omega)
    have hr_cast : (⟨i.val + d, by omega⟩ : Fin (m + 1)) = r.castSucc := rfl
    rw [hr_succ, show i.val + (d + 1) = r.val + 1 by dsimp [r]; omega, hEq]
    rw [hr_cast] at hprev
    have hvalc : i.val + d = r.val := rfl
    rw [hvalc] at hprev
    linarith

private lemma diffStep_stabilizes_of_feasible {V : Type*} [Fintype V] (L : V → V → Option ℝ)
    (w₀ w : V → ℝ) (hw : ∀ u v c, L u v = some c → w u + c ≤ w v) :
    (diffStep L)^[Fintype.card V + 1] w₀ = (diffStep L)^[Fintype.card V] w₀ := by
  ext v
  refine le_antisymm ?_ (by rw [Function.iterate_succ_apply']; exact le_diffStep L _ v)
  by_contra hnot
  push Not at hnot
  obtain ⟨f, _, hfstep⟩ := pred_chain_of_strict_step L w₀ (Fintype.card V) v hnot
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hcard; omega
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hij : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij.le)
  have hj_mk : j = ⟨i.val + d, by omega⟩ := Fin.ext hd
  have hdiff := chain_diff_le_feasible_aux hw hfstep i d (by omega)
  rw [← hj_mk, ← hd, hij_eq, sub_self] at hdiff
  let r : Fin (Fintype.card V + 1) := ⟨j.val - 1, by omega⟩
  have hj_succ : j = r.succ := Fin.ext (by dsimp [r]; omega)
  have hir : i.val ≤ r.val := by dsimp [r]; omega
  obtain ⟨_, _, _, hstrict⟩ := hfstep r
  have hmono := le_iterate_diffStep L w₀ hir (f j)
  have hlt_ij : (diffStep L)^[i.val] w₀ (f j) < (diffStep L)^[j.val] w₀ (f j) :=
    hmono.trans_lt (by simpa [hj_succ] using hstrict)
  linarith

private lemma iterate_card_edge_feasible {V : Type*} [Fintype V] (L : V → V → Option ℝ)
    (w₀ w : V → ℝ) (hw : ∀ u v c, L u v = some c → w u + c ≤ w v)
    {u v : V} {c : ℝ} (hL : L u v = some c) :
    (diffStep L)^[Fintype.card V] w₀ u + c ≤ (diffStep L)^[Fintype.card V] w₀ v := by
  calc (diffStep L)^[Fintype.card V] w₀ u + c
      ≤ diffStep L ((diffStep L)^[Fintype.card V] w₀) v :=
        step_edge_le_diffStep L ((diffStep L)^[Fintype.card V] w₀) hL
    _ = (diffStep L)^[Fintype.card V + 1] w₀ v := by
        rw [← Function.iterate_succ_apply' (diffStep L) (Fintype.card V)]
    _ = (diffStep L)^[Fintype.card V] w₀ v := by rw [diffStep_stabilizes_of_feasible L w₀ w hw]

/-- Canonical earliest-arrival timing vector for a single vehicle computed via `2 * n + 2`
Bellman–Ford relaxation steps from `fun u ↦ max 0 (a u)`. -/
noncomputable def canonicalVehicleTiming {n : ℕ}
    (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (a : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (v : Fin (2 * n + 2)) : ℝ :=
  (diffStep (vehicleEdgeWeight d M₁ xk))^[2 * n + 2] (fun u ↦ max 0 (a u)) v

lemma canonicalVehicleTiming_def {n : ℕ}
    (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (a : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (v : Fin (2 * n + 2)) :
    canonicalVehicleTiming d a M₁ xk v =
      (diffStep (vehicleEdgeWeight d M₁ xk))^[2 * n + 2] (fun u ↦ max 0 (a u)) v := rfl

/-- Exact Bellman–Ford characterization of per-vehicle timing feasibility: `canonicalVehicleTiming`
satisfies `IsDMTimingFeasibleForVehicle` if and only if some timing vector `wk` is feasible. -/
theorem isDMTimingFeasibleForVehicle_canonicalVehicleTiming_iff {n : ℕ}
    (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (xk : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    IsDMTimingFeasibleForVehicle d a b M₁ xk (canonicalVehicleTiming d a M₁ xk) ↔
      ∃ wk : Fin (2 * n + 2) → ℝ, IsDMTimingFeasibleForVehicle d a b M₁ xk wk := by
  refine ⟨fun h ↦ ⟨_, h⟩, fun ⟨wk, hwk⟩ ↦ ?_⟩
  have hL : ∀ u v c, vehicleEdgeWeight d M₁ xk u v = some c → wk u + c ≤ wk v := by
    intro u v c hc
    rw [vehicleEdgeWeight_def] at hc
    split_ifs at hc with hu hp
    · injection hc with hc; subst hc
      obtain ⟨i, rfl, rfl⟩ := hp
      have h1 := hwk.2.1 (pickupIdx i) hu (deliveryIdx i)
      have h2 := hwk.2.2.1 i
      rcases le_total (d (pickupIdx i) (deliveryIdx i) -
          M₁ * (1 - xk (pickupIdx i) (deliveryIdx i)))
          (d (pickupIdx i) (deliveryIdx i)) with hle | hle
      · rw [max_eq_right hle]; exact h2
      · rw [max_eq_left hle]; linarith
    · injection hc with hc; subst hc
      linarith [hwk.2.1 u hu v]
  have hw0 : ∀ u, max 0 (a u) ≤ wk u := fun u ↦ max_le (hwk.1 u) (hwk.2.2.2 u).1
  have hcard : Fintype.card (Fin (2 * n + 2)) = 2 * n + 2 := Fintype.card_fin _
  have hle_w : ∀ v, canonicalVehicleTiming d a M₁ xk v ≤ wk v := fun v ↦ by
    rw [canonicalVehicleTiming_def]
    exact iterate_diffStep_le_of_feasible _ _ wk hw0 hL (2 * n + 2) v
  have hge_w0 : ∀ v, max 0 (a v) ≤ canonicalVehicleTiming d a M₁ xk v := fun v ↦ by
    rw [canonicalVehicleTiming_def]
    exact le_iterate_diffStep (vehicleEdgeWeight d M₁ xk)
      (fun u ↦ max 0 (a u)) (Nat.zero_le (2 * n + 2)) v
  refine ⟨fun v ↦ (le_max_left 0 (a v)).trans (hge_w0 v), fun u hu v ↦ ?_, fun i ↦ ?_,
    fun v ↦ ⟨(le_max_right 0 (a v)).trans (hge_w0 v), (hle_w v).trans (hwk.2.2.2 v).2⟩⟩
  · rw [canonicalVehicleTiming_def d a M₁ xk u, canonicalVehicleTiming_def d a M₁ xk v]
    by_cases hp : ∃ i : Fin n, u = pickupIdx i ∧ v = deliveryIdx i
    · have hE : vehicleEdgeWeight d M₁ xk u v =
          some (max (d u v - M₁ * (1 - xk u v)) (d u v)) := by
        rw [vehicleEdgeWeight_def]; simp [hu, hp]
      have hedge := hcard ▸ iterate_card_edge_feasible _ (fun z ↦ max 0 (a z)) wk hL hE
      have hmax := le_max_left (d u v - M₁ * (1 - xk u v)) (d u v)
      linarith
    · have hE : vehicleEdgeWeight d M₁ xk u v = some (d u v - M₁ * (1 - xk u v)) := by
        rw [vehicleEdgeWeight_def]; simp [hu, hp]
      have hedge := hcard ▸ iterate_card_edge_feasible _ (fun z ↦ max 0 (a z)) wk hL hE
      linarith
  · rw [canonicalVehicleTiming_def d a M₁ xk (pickupIdx i),
      canonicalVehicleTiming_def d a M₁ xk (deliveryIdx i)]
    have hu : pickupIdx i ∈ serviceNodes n := pickupIdx_mem_serviceNodes i
    have hE : vehicleEdgeWeight d M₁ xk (pickupIdx i) (deliveryIdx i) =
        some (max (d (pickupIdx i) (deliveryIdx i) -
          M₁ * (1 - xk (pickupIdx i) (deliveryIdx i)))
          (d (pickupIdx i) (deliveryIdx i))) := by
      rw [vehicleEdgeWeight_def]; simp [hu]
    have hedge := hcard ▸ iterate_card_edge_feasible _ (fun z ↦ max 0 (a z)) wk hL hE
    have hmax := le_max_right (d (pickupIdx i) (deliveryIdx i) -
      M₁ * (1 - xk (pickupIdx i) (deliveryIdx i))) (d (pickupIdx i) (deliveryIdx i))
    linarith

/-- Fleet-wide Bellman–Ford characterization of `IsDMTimingFeasible`:
`fun k ↦ canonicalVehicleTiming d a M₁ (x k)` is timing-feasible if and only if some fleet timing
vector `w` is feasible. -/
theorem isDMTimingFeasible_canonicalVehicleTiming_iff {n : ℕ} {K : Type*}
    (d : Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    IsDMTimingFeasible d a b M₁ x (fun k ↦ canonicalVehicleTiming d a M₁ (x k)) ↔
      ∃ w : K → Fin (2 * n + 2) → ℝ, IsDMTimingFeasible d a b M₁ x w := by
  refine ⟨fun h ↦ ⟨_, h⟩, fun ⟨w, hw⟩ k ↦
    (isDMTimingFeasibleForVehicle_canonicalVehicleTiming_iff d a b M₁ (x k)).mpr ⟨w k, hw k⟩⟩

end BellmanFordTiming

section Witnesses

private lemma isChainArc_pair_iff {J : Type*} {a b : J} {u v : Bool ⊕ J} :
    Scheduling.IsChainArc [a, b] u v ↔
      (u = Scheduling.sourceNode ∧ v = Sum.inr a) ∨
      (u = Sum.inr a ∧ v = Sum.inr b) ∨
      (u = Sum.inr b ∧ v = Scheduling.sinkNode) := by
  rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr u with rfl | rfl | ⟨j, rfl⟩ <;>
    rcases Scheduling.eq_sourceNode_or_sinkNode_or_inr v with rfl | rfl | ⟨j', rfl⟩
  all_goals try (simp only [Scheduling.not_isChainArc_sourceNode_right,
    Scheduling.not_isChainArc_sinkNode_left, Scheduling.isChainArc_sourceNode_cons_iff]; simp; done)
  · simp only [Scheduling.isChainArc_sinkNode_iff_of_ne_nil (by simp : ([a, b] : List J) ≠ [])]
    simp
  · rw [Scheduling.isChainArc_inr_inr_iff]
    simp only [Scheduling.inr_ne_sourceNode, false_and, Scheduling.inr_ne_sinkNode, and_false,
      or_false, Sum.inr.injEq, false_or]
    refine ⟨?_, fun ⟨rfl, rfl⟩ ↦ ⟨[], [], rfl⟩⟩
    rintro ⟨l₁, l₂, h⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact ⟨h.1.symm, h.2.1.symm⟩
    | cons _ l₁' => have hlen := congrArg List.length h; simp at hlen; omega

/-- Concrete `n = 2`, `K = Fin 2` witness proving joint intended-domain non-vacuity of
`IsDMFeasible d a b M x w ∧ HasValidDepotArcs x` with strictly positive off-diagonal service travel
times and genuinely distinct multi-vehicle routes (`0 → 1 → 3 → 5` and `0 → 2 → 4 → 5`). -/
theorem exists_nontrivial_dm_two_vehicle_witness :
    ∃ (d : Fin 6 → Fin 6 → ℝ) (a b : Fin 6 → ℝ) (M : ℝ)
      (x : Fin 2 → Fin 6 → Fin 6 → ℝ) (w : Fin 2 → Fin 6 → ℝ),
      (∀ u ∈ serviceNodes 2, ∀ v ∈ serviceNodes 2, u ≠ v → 0 < d u v) ∧
      IsDMFeasible (n := 2) d a b M x w ∧ HasValidDepotArcs (n := 2) x ∧ x 0 ≠ x 1 ∧
      x 0 0 1 = 1 ∧ x 0 1 3 = 1 ∧ x 0 3 5 = 1 ∧
      x 1 0 2 = 1 ∧ x 1 2 4 = 1 ∧ x 1 4 5 = 1 := by
  let d : Fin 6 → Fin 6 → ℝ := fun u v ↦ if u = v then 0 else 1
  let a : Fin 6 → ℝ := fun _ ↦ 0; let b : Fin 6 → ℝ := fun _ ↦ 10; let M : ℝ := 10
  let L : Fin 2 → List (Fin 4) := fun k ↦
    if k = 0 then [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)]
    else [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)]
  let w : Fin 2 → Fin 6 → ℝ := fun _ u ↦ (u.val : ℝ)
  have hNodup : ∀ k : Fin 2, (L k).Nodup := fun k ↦ by
    fin_cases k <;> simp [L, pickupService, deliveryService]
  have hAssign : ∀ i : Fin 2, ∃! k : Fin 2, pickupService i ∈ L k := fun i ↦ by
    fin_cases i <;> [exact ⟨0, by simp [L], fun k hk ↦ by
      fin_cases k <;> [rfl; simp [L, pickupService, deliveryService] at hk]⟩;
      exact ⟨1, by simp [L], fun k hk ↦ by
      fin_cases k <;> [simp [L, pickupService, deliveryService] at hk; rfl]⟩]
  have hPair : ∀ i : Fin 2, ∀ k : Fin 2, pickupService i ∈ L k ↔ deliveryService i ∈ L k :=
    fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [L, pickupService, deliveryService]
  have hL0 : L 0 = [pickupService (0 : Fin 2), deliveryService (0 : Fin 2)] := by simp [L]
  have hL1 : L 1 = [pickupService (1 : Fin 2), deliveryService (1 : Fin 2)] := by simp [L]
  have hwArc : ∀ k, ∀ u ∈ serviceNodes 2, ∀ v,
      Scheduling.IsChainArc (L k) (nodeToAug 2 u) (nodeToAug 2 v) → w k u + d u v ≤ w k v := by
    intro k u _ v harc
    have hstep : ∀ p q : Fin 6, u = p → v = q → p.val + 1 ≤ q.val →
        w k u + d u v ≤ w k v := by
      rintro p q rfl rfl hpq
      have hne : u ≠ v := fun h ↦ by subst h; omega
      have hpqR : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by exact_mod_cast hpq
      dsimp only [w]; rw [show d u v = 1 by dsimp only [d]; simp [hne]]; exact hpqR
    have inj := (nodeToAug 2).injective
    fin_cases k
    · change Scheduling.IsChainArc (L 0) _ _ at harc; rw [hL0, isChainArc_pair_iff] at harc
      rcases harc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hstep 0 1 (inj (hu.trans (nodeToAug_sourceIdx 2).symm))
          (inj (hv.trans (nodeToAug_pickupIdx (0 : Fin 2)).symm)) (by decide)
      · exact hstep 1 3 (inj (hu.trans (nodeToAug_pickupIdx (0 : Fin 2)).symm))
          (inj (hv.trans (nodeToAug_deliveryIdx (0 : Fin 2)).symm)) (by decide)
      · exact hstep 3 5 (inj (hu.trans (nodeToAug_deliveryIdx (0 : Fin 2)).symm))
          (inj (hv.trans (nodeToAug_terminalIdx 2).symm)) (by decide)
    · change Scheduling.IsChainArc (L 1) _ _ at harc; rw [hL1, isChainArc_pair_iff] at harc
      rcases harc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hstep 0 2 (inj (hu.trans (nodeToAug_sourceIdx 2).symm))
          (inj (hv.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm)) (by decide)
      · exact hstep 2 4 (inj (hu.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm))
          (inj (hv.trans (nodeToAug_deliveryIdx (1 : Fin 2)).symm)) (by decide)
      · exact hstep 4 5 (inj (hu.trans (nodeToAug_deliveryIdx (1 : Fin 2)).symm))
          (inj (hv.trans (nodeToAug_terminalIdx 2).symm)) (by decide)
  have hwPrec : ∀ k (i : Fin 2),
      w k (pickupIdx i) + d (pickupIdx i) (deliveryIdx i) ≤ w k (deliveryIdx i) := fun k i ↦ by
    have hd1 : d (pickupIdx i) (deliveryIdx i) ≤ 1 := by dsimp only [d]; split_ifs <;> norm_num
    have hval : ((pickupIdx i).val : ℝ) + 1 ≤ ((deliveryIdx i).val : ℝ) := by
      simp only [pickupIdx_val, deliveryIdx_val]
      exact_mod_cast (by omega : i.val + 1 + 1 ≤ i.val + 2 + 1)
    dsimp only [w]; linarith
  have hwWin : ∀ k u, a u ≤ w k u ∧ w k u ≤ b u := fun _ u ↦ by
    dsimp only [a, b, w]; exact ⟨Nat.cast_nonneg u.val, by exact_mod_cast (by omega : u.val ≤ 10)⟩
  have hM : ∀ k, ∀ u ∈ serviceNodes 2, ∀ v, w k u + d u v - w k v ≤ M := fun _ u _ v ↦ by
    have hu : (u.val : ℝ) ≤ 5 := by exact_mod_cast (by omega : u.val ≤ 5)
    have hv : (0 : ℝ) ≤ v.val := Nat.cast_nonneg v.val
    have hd1 : d u v ≤ 1 := by dsimp only [d]; split_ifs <;> norm_num
    dsimp only [w, M]; linarith
  have hfeas := isDMFeasible_chainFlow (n := 2) hNodup hAssign hPair
    (fun _ u ↦ Nat.cast_nonneg u.val) hwArc hwPrec hwWin hM
  have hdep := hasValidDepotArcs_chainFlow (n := 2) hNodup
  have h001 : chainFlow (n := 2) L 0 0 1 = 1 := by
    rw [chainFlow_apply, hL0, Scheduling.yOfChain_eq_one_iff, isChainArc_pair_iff]
    exact Or.inl ⟨nodeToAug_sourceIdx 2, nodeToAug_pickupIdx (0 : Fin 2)⟩
  have h013 : chainFlow (n := 2) L 0 1 3 = 1 := by
    rw [chainFlow_apply, hL0, Scheduling.yOfChain_eq_one_iff, isChainArc_pair_iff]
    exact Or.inr (Or.inl ⟨nodeToAug_pickupIdx (0 : Fin 2), nodeToAug_deliveryIdx (0 : Fin 2)⟩)
  have h035 : chainFlow (n := 2) L 0 3 5 = 1 := by
    rw [chainFlow_apply, hL0, Scheduling.yOfChain_eq_one_iff, isChainArc_pair_iff]
    exact Or.inr (Or.inr ⟨nodeToAug_deliveryIdx (0 : Fin 2), nodeToAug_terminalIdx 2⟩)
  have h102 : chainFlow (n := 2) L 1 0 2 = 1 := by
    rw [chainFlow_apply, hL1, Scheduling.yOfChain_eq_one_iff, isChainArc_pair_iff]
    exact Or.inl ⟨nodeToAug_sourceIdx 2, nodeToAug_pickupIdx (1 : Fin 2)⟩
  have h124 : chainFlow (n := 2) L 1 2 4 = 1 := by
    rw [chainFlow_apply, hL1, Scheduling.yOfChain_eq_one_iff, isChainArc_pair_iff]
    exact Or.inr (Or.inl ⟨nodeToAug_pickupIdx (1 : Fin 2), nodeToAug_deliveryIdx (1 : Fin 2)⟩)
  have h145 : chainFlow (n := 2) L 1 4 5 = 1 := by
    rw [chainFlow_apply, hL1, Scheduling.yOfChain_eq_one_iff, isChainArc_pair_iff]
    exact Or.inr (Or.inr ⟨nodeToAug_deliveryIdx (1 : Fin 2), nodeToAug_terminalIdx 2⟩)
  have h101 : chainFlow (n := 2) L 1 0 1 = 0 := by
    rw [chainFlow_apply, hL1, Scheduling.yOfChain_eq_zero_iff, isChainArc_pair_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
      [have hEq := (nodeToAug 2).injective (h.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm);
       have hEq := (nodeToAug 2).injective (h.trans (nodeToAug_pickupIdx (1 : Fin 2)).symm);
       have hEq := (nodeToAug 2).injective (h.trans (nodeToAug_deliveryIdx (1 : Fin 2)).symm)] <;>
      exact absurd (congrArg Fin.val hEq) (by simp)
  exact ⟨d, a, b, M, chainFlow (n := 2) L, w, fun u _ v _ huv ↦ by dsimp only [d]; simp [huv],
    hfeas, hdep, fun hEq ↦ by linarith [congrFun (congrFun hEq 0) 1, h001, h101],
    h001, h013, h035, h102, h124, h145⟩

end Witnesses

end Papers.arxiv_2203_17033
