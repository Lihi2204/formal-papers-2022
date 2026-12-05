module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Jana, Partha Sarathi Mandal,
   "Approximation Algorithms for Drone Delivery Packing Problem", arXiv:2208.14304,
   https://arxiv.org/abs/2208.14304. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card

/-!
# Drone Delivery Packing Problem (DDP): Model and Preliminaries

This module formalizes Section 2 (, Definition ) of
Saswata Jana and Partha Sarathi Mandal, *Approximation Algorithms for Drone Delivery Packing
Problem* (`arXiv:2208.14304`).

## Main definitions

* `Papers.arxiv_2208_14304.Delivery`: a delivery with launch time, rendezvous time, and cost.
* `Papers.arxiv_2208_14304.DDPInstance`: an instance of DDP with `n` deliveries, valid closed
  delivery time intervals `[t_j^L, t_j^R]`, identical drone battery budget `B > 0`, and delivery
  energy costs `0 < c_j ≤ B`.
* `Papers.arxiv_2208_14304.DDPInstance.intervalGraph`: the interval conflict graph `G = (V, E)`
  on `Fin n` where distinct deliveries are adjacent iff their closed time intervals intersect.
* `Papers.arxiv_2208_14304.DDPInstance.IsCompatibleSet`, `IsFeasibleSet`,
  `IsFeasibleAssignment`, `IsFeasibleSchedule`, `HasFeasibleSchedule`, `opt`: compatibility,
  drone-assignment feasibility, schedules of opened drones, and optimal drone count `OPT`.

## Main results

* `Papers.arxiv_2208_14304.DDPInstance.conflicts_iff`: closed intervals conflict iff
  `t_j^L ≤ t_k^R ∧ t_k^L ≤ t_j^R` (and `j ≠ k`).
* `Papers.arxiv_2208_14304.DDPInstance.hasFeasibleSchedule_iff_exists_assignment`: equivalence
  between partition-style schedules of opened drones and assignment maps `Fin n → Fin m`.
* `Papers.arxiv_2208_14304.DDPInstance.hasFeasibleSchedule_opt`, `opt_le_card`: existence and
  upper bound `OPT ≤ n`.
* `Papers.arxiv_2208_14304.DDPInstance.totalCost_le_opt_nsmul_budget`,
  `totalCost_le_opt_mul_budget`: `∑ c_j ≤ OPT * B`.
* `Papers.arxiv_2208_14304.DDPInstance.cliqueNum_le_opt`: `ω(G) ≤ OPT`.
* `Papers.arxiv_2208_14304.DDPInstance.cliqueNum_le_maxDegree_add_one`: `ω(G) ≤ Δ(G) + 1`.
-/

public section

namespace Papers.arxiv_2208_14304

/-- A single drone delivery specifying its launch time `launch`, rendezvous time `rendezvous`,
and battery energy cost `cost`. -/
@[ext]
structure Delivery (τ κ : Type*) where
  /-- Launch time `t_j^L` when a drone departs from the truck. -/
  launch : τ
  /-- Rendezvous time `t_j^R` when the drone rejoins the truck. -/
  rendezvous : τ
  /-- Energy cost `c_j` required to perform the delivery. -/
  cost : κ
  deriving DecidableEq, Repr

/-- An instance of the **Drone-Delivery Packing Problem (DDP)** (Section 2, Definition 1
 of `arXiv:2208.14304`) with `n` deliveries, closed delivery time intervals
`I_j = [t_j^L, t_j^R]`, identical drone battery budget `B > 0`, and costs `0 < c_j ≤ B`. -/
@[ext]
structure DDPInstance (n : ℕ) (τ κ : Type*) [Preorder τ] [Preorder κ] [Zero κ] where
  /-- The `n` deliveries indexed by `Fin n`. -/
  deliveries : Fin n → Delivery τ κ
  /-- Identical battery capacity / budget `B` of every drone. -/
  budget : κ
  /-- Every drone has positive battery budget `0 < B`. -/
  budget_pos : 0 < budget
  /-- Each delivery interval `[t_j^L, t_j^R]` is nonempty (`t_j^L ≤ t_j^R`). -/
  launch_le_rendezvous : ∀ j : Fin n, (deliveries j).launch ≤ (deliveries j).rendezvous
  /-- Each delivery has strictly positive energy cost (`0 < c_j`). -/
  cost_pos : ∀ j : Fin n, 0 < (deliveries j).cost
  /-- Each delivery cost fits within a single drone's battery budget (`c_j ≤ B`). -/
  cost_le_budget : ∀ j : Fin n, (deliveries j).cost ≤ budget

namespace DDPInstance

section Accessors

variable {n : ℕ} {τ κ : Type*} [Preorder τ] [Preorder κ] [Zero κ]

/-- Launch time `t_j^L` of delivery `j`. -/
@[expose] def launch (I : DDPInstance n τ κ) (j : Fin n) : τ :=
  (I.deliveries j).launch

/-- Rendezvous time `t_j^R` of delivery `j`. -/
@[expose] def rendezvous (I : DDPInstance n τ κ) (j : Fin n) : τ :=
  (I.deliveries j).rendezvous

/-- Energy cost `c_j` of delivery `j`. -/
@[expose] def cost (I : DDPInstance n τ κ) (j : Fin n) : κ :=
  (I.deliveries j).cost

/-- Closed delivery time interval `I_j = [t_j^L, t_j^R]` of delivery `j`. -/
@[expose] def interval (I : DDPInstance n τ κ) (j : Fin n) : Set τ :=
  Set.Icc (I.launch j) (I.rendezvous j)

/-- Launch time is at most rendezvous time. -/
theorem launch_le_rendezvous' (I : DDPInstance n τ κ) (j : Fin n) :
    I.launch j ≤ I.rendezvous j :=
  I.launch_le_rendezvous j

/-- Every delivery has strictly positive cost. -/
theorem cost_pos' (I : DDPInstance n τ κ) (j : Fin n) : 0 < I.cost j :=
  I.cost_pos j

/-- Every delivery cost is at most the drone battery budget. -/
theorem cost_le_budget' (I : DDPInstance n τ κ) (j : Fin n) : I.cost j ≤ I.budget :=
  I.cost_le_budget j

/-- Two deliveries `j` and `k` are **compatible** (conflict-free) when their closed delivery
time intervals are disjoint: `I_j ∩ I_k = ∅`. -/
def Compatible (I : DDPInstance n τ κ) (j k : Fin n) : Prop :=
  Disjoint (I.interval j) (I.interval k)

/-- Two distinct deliveries `j` and `k` **conflict** when their closed delivery time intervals
have nonempty intersection. -/
def Conflicts (I : DDPInstance n τ κ) (j k : Fin n) : Prop :=
  j ≠ k ∧ (I.interval j ∩ I.interval k).Nonempty

/-- `Compatible` is symmetric. -/
theorem Compatible.symm {I : DDPInstance n τ κ} {j k : Fin n} (h : I.Compatible j k) :
    I.Compatible k j :=
  Disjoint.symm h

/-- `Conflicts` is symmetric. -/
theorem Conflicts.symm {I : DDPInstance n τ κ} {j k : Fin n} (h : I.Conflicts j k) :
    I.Conflicts k j :=
  ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩

/-- Conflicting deliveries are not compatible. -/
theorem not_compatible_of_conflicts {I : DDPInstance n τ κ} {j k : Fin n}
    (h : I.Conflicts j k) : ¬ I.Compatible j k := by
  intro hc
  rw [Compatible, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at hc
  exact hc h.2

/-- Distinct incompatible deliveries conflict. -/
theorem conflicts_of_not_compatible {I : DDPInstance n τ κ} {j k : Fin n}
    (hne : j ≠ k) (hnc : ¬ I.Compatible j k) : I.Conflicts j k := by
  refine ⟨hne, ?_⟩
  rw [Compatible, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    not_not] at hnc
  exact hnc

/-- The **interval graph** `G = (V, E)` constructed from the delivery time intervals of `I`
(Section 2, `main.tex:191`): vertices are `Fin n` and distinct vertices are adjacent iff their
closed delivery intervals intersect. -/
def intervalGraph (I : DDPInstance n τ κ) : SimpleGraph (Fin n) where
  Adj j k := I.Conflicts j k
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Adjacency in `I.intervalGraph` is `I.Conflicts`. -/
@[simp]
theorem intervalGraph_adj (I : DDPInstance n τ κ) {j k : Fin n} :
    I.intervalGraph.Adj j k ↔ I.Conflicts j k := by
  rfl

/-- A set of deliveries `S ⊆ Fin n` is **compatible** if all distinct pairs in `S` are
compatible (equivalently, `S` is an independent set in `I.intervalGraph`). -/
def IsCompatibleSet (I : DDPInstance n τ κ) (S : Finset (Fin n)) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S, j ≠ k → I.Compatible j k

/-- Characterization of `IsCompatibleSet`. -/
theorem isCompatibleSet_iff (I : DDPInstance n τ κ) (S : Finset (Fin n)) :
    I.IsCompatibleSet S ↔ ∀ j ∈ S, ∀ k ∈ S, j ≠ k → I.Compatible j k := by
  rfl

/-- `S` is compatible iff `(S : Set (Fin n))` is an independent set in `I.intervalGraph`. -/
theorem isCompatibleSet_iff_isIndepSet (I : DDPInstance n τ κ) (S : Finset (Fin n)) :
    I.IsCompatibleSet S ↔ I.intervalGraph.IsIndepSet (S : Set (Fin n)) := by
  simp only [IsCompatibleSet, SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe,
    intervalGraph_adj, Conflicts, Compatible, Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty]
  constructor
  · intro h j hj k hk hne ⟨_, hinter⟩
    exact h j hj k hk hne hinter
  · intro h j hj k hk hne hinter
    exact h hj hk hne ⟨hne, hinter⟩

/-- Every singleton set of deliveries is compatible. -/
theorem isCompatibleSet_singleton (I : DDPInstance n τ κ) (j : Fin n) :
    I.IsCompatibleSet {j} := by
  intro a ha b hb hne
  simp only [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hne

/-- The empty set of deliveries is compatible. -/
theorem isCompatibleSet_empty (I : DDPInstance n τ κ) :
    I.IsCompatibleSet ∅ := by
  intro _ h
  exact (Finset.notMem_empty _ h).elim

/-- Any subset of a compatible set is compatible. -/
theorem IsCompatibleSet.subset {I : DDPInstance n τ κ} {S T : Finset (Fin n)}
    (hT : I.IsCompatibleSet T) (hST : S ⊆ T) : I.IsCompatibleSet S :=
  fun j hj k hk hne => hT j (hST hj) k (hST hk) hne

end Accessors

section LinearTime

variable {n : ℕ} {τ κ : Type*} [LinearOrder τ] [Preorder κ] [Zero κ]

/-- Every delivery's launch time lies in its closed delivery time interval. -/
theorem launch_mem_interval (I : DDPInstance n τ κ) (j : Fin n) :
    I.launch j ∈ I.interval j :=
  ⟨le_rfl, I.launch_le_rendezvous j⟩

/-- Every delivery's rendezvous time lies in its closed delivery time interval. -/
theorem rendezvous_mem_interval (I : DDPInstance n τ κ) (j : Fin n) :
    I.rendezvous j ∈ I.interval j :=
  ⟨I.launch_le_rendezvous j, le_rfl⟩

/-- Two closed delivery intervals intersect iff each launches by the other's rendezvous time. -/
theorem interval_inter_nonempty_iff (I : DDPInstance n τ κ) (j k : Fin n) :
    (I.interval j ∩ I.interval k).Nonempty ↔
      I.launch j ≤ I.rendezvous k ∧ I.launch k ≤ I.rendezvous j := by
  constructor
  · rintro ⟨t, ⟨hjL, hjR⟩, ⟨hkL, hkR⟩⟩
    exact ⟨hjL.trans hkR, hkL.trans hjR⟩
  · rintro ⟨hjk, hkj⟩
    refine ⟨max (I.launch j) (I.launch k), ?_, ?_⟩
    · exact ⟨le_max_left _ _, max_le (I.launch_le_rendezvous j) hkj⟩
    · exact ⟨le_max_right _ _, max_le hjk (I.launch_le_rendezvous k)⟩

/-- Characterization of `Compatible` via endpoint inequalities. -/
theorem compatible_iff (I : DDPInstance n τ κ) (j k : Fin n) :
    I.Compatible j k ↔ I.rendezvous j < I.launch k ∨ I.rendezvous k < I.launch j := by
  rw [Compatible, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    interval_inter_nonempty_iff]
  simp only [not_and_or, not_le, or_comm]

/-- Characterization of `Conflicts` via endpoint inequalities. -/
theorem conflicts_iff (I : DDPInstance n τ κ) (j k : Fin n) :
    I.Conflicts j k ↔ j ≠ k ∧ I.launch j ≤ I.rendezvous k ∧ I.launch k ≤ I.rendezvous j := by
  rw [Conflicts, interval_inter_nonempty_iff]

/-- Decidable instance for `Conflicts`. -/
instance instDecidableRelConflicts (I : DDPInstance n τ κ) :
    DecidableRel I.Conflicts := fun j k =>
  decidable_of_iff (j ≠ k ∧ I.launch j ≤ I.rendezvous k ∧ I.launch k ≤ I.rendezvous j)
    (I.conflicts_iff j k).symm

/-- Decidable instance for `Compatible`. -/
instance instDecidableRelCompatible (I : DDPInstance n τ κ) :
    DecidableRel I.Compatible := fun j k =>
  decidable_of_iff (I.rendezvous j < I.launch k ∨ I.rendezvous k < I.launch j)
    (I.compatible_iff j k).symm

/-- Decidable adjacency on `I.intervalGraph`. -/
instance instDecidableRelIntervalGraphAdj (I : DDPInstance n τ κ) :
    DecidableRel I.intervalGraph.Adj := fun j k =>
  decidable_of_iff (I.Conflicts j k) (I.intervalGraph_adj).symm

/-- Maximum degree `Δ` of the interval graph `G`. -/
@[expose] def maxDegree (I : DDPInstance n τ κ) : ℕ :=
  I.intervalGraph.maxDegree

/-- Total number of edges `n_e = |E|` of the interval graph `G`. -/
@[expose] def edgeCount (I : DDPInstance n τ κ) : ℕ :=
  I.intervalGraph.edgeFinset.card

/-- Maximum clique size `ω = ω(G)` of the interval graph `G`. -/
@[expose] noncomputable def cliqueNum (I : DDPInstance n τ κ) : ℕ :=
  I.intervalGraph.cliqueNum

/-- Handshake identity for `I.intervalGraph`: the sum of vertex degrees equals `2 * n_e`. -/
theorem sum_degrees_eq_two_mul_edgeCount (I : DDPInstance n τ κ) :
    ∑ j : Fin n, I.intervalGraph.degree j = 2 * I.edgeCount :=
  I.intervalGraph.sum_degrees_eq_twice_card_edges

/-- Every vertex degree in `I.intervalGraph` is bounded by `I.maxDegree`. -/
theorem degree_le_maxDegree (I : DDPInstance n τ κ) (j : Fin n) :
    I.intervalGraph.degree j ≤ I.maxDegree :=
  I.intervalGraph.degree_le_maxDegree j

/-- If every vertex degree in `I.intervalGraph` is at most `k`, then `I.maxDegree ≤ k`. -/
theorem maxDegree_le_of_forall_degree_le (I : DDPInstance n τ κ) {k : ℕ}
    (h : ∀ j : Fin n, I.intervalGraph.degree j ≤ k) : I.maxDegree ≤ k :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ k h

/-- In any finite graph, the clique number satisfies `ω(G) ≤ Δ(G) + 1`. -/
theorem cliqueNum_le_maxDegree_add_one (I : DDPInstance n τ κ) :
    I.cliqueNum ≤ I.maxDegree + 1 := by
  rcases Nat.eq_zero_or_pos I.cliqueNum with h0 | hpos
  · omega
  · obtain ⟨K, hK⟩ := I.intervalGraph.exists_isNClique_cliqueNum
    have hKne : K.Nonempty := Finset.card_pos.mp (hK.card_eq.symm ▸ hpos)
    obtain ⟨v, hv⟩ := hKne
    have hsub : K.erase v ⊆ I.intervalGraph.neighborFinset v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hK.isClique hv hw.2 hw.1.symm
    have hcard : K.card - 1 ≤ I.intervalGraph.degree v := by
      calc
        K.card - 1 = (K.erase v).card := (Finset.card_erase_of_mem hv).symm
        _ ≤ (I.intervalGraph.neighborFinset v).card := Finset.card_le_card hsub
        _ = I.intervalGraph.degree v := rfl
    have hdeg : I.intervalGraph.degree v ≤ I.maxDegree := I.degree_le_maxDegree v
    have hKcard : K.card = I.cliqueNum := hK.card_eq
    omega

end LinearTime

section Additive

variable {n : ℕ} {τ κ : Type*} [Preorder τ] [AddCommMonoid κ] [Preorder κ]

/-- Total energy cost `W(S) = ∑_{j ∈ S} c_j` of a set of deliveries `S`. -/
def setWeight (I : DDPInstance n τ κ) (S : Finset (Fin n)) : κ :=
  ∑ j ∈ S, I.cost j

/-- Expansion of `setWeight` as a finite sum. -/
theorem setWeight_eq_sum (I : DDPInstance n τ κ) (S : Finset (Fin n)) :
    I.setWeight S = ∑ j ∈ S, I.cost j := by
  rfl

/-- Total energy cost of all deliveries in `I`. -/
def totalCost (I : DDPInstance n τ κ) : κ :=
  ∑ j : Fin n, I.cost j

/-- Expansion of `totalCost` as a finite sum. -/
theorem totalCost_eq_sum (I : DDPInstance n τ κ) :
    I.totalCost = ∑ j : Fin n, I.cost j := by
  rfl

/-- A set of deliveries `S` is **feasible** for a single drone iff it is compatible and its
total energy cost does not exceed the battery budget `B` (`main.tex:188`). -/
def IsFeasibleSet (I : DDPInstance n τ κ) (S : Finset (Fin n)) : Prop :=
  I.IsCompatibleSet S ∧ I.setWeight S ≤ I.budget

/-- Characterization of `IsFeasibleSet`. -/
theorem isFeasibleSet_iff (I : DDPInstance n τ κ) (S : Finset (Fin n)) :
    I.IsFeasibleSet S ↔ I.IsCompatibleSet S ∧ I.setWeight S ≤ I.budget := by
  rfl

/-- Every singleton delivery `{j}` forms a feasible drone assignment. -/
theorem isFeasibleSet_singleton (I : DDPInstance n τ κ) (j : Fin n) :
    I.IsFeasibleSet {j} := by
  refine ⟨I.isCompatibleSet_singleton j, ?_⟩
  simp only [setWeight, Finset.sum_singleton]
  exact I.cost_le_budget j

/-- The empty assignment is feasible (zero cost is at most `B`). -/
theorem isFeasibleSet_empty (I : DDPInstance n τ κ) :
    I.IsFeasibleSet ∅ := by
  refine ⟨I.isCompatibleSet_empty, ?_⟩
  simp only [setWeight, Finset.sum_empty]
  exact I.budget_pos.le

/-- An assignment function `assign : Fin n → Fin m` mapping each delivery to one of `m` drones
is **feasible** iff every drone's assigned delivery set is feasible. -/
def IsFeasibleAssignment (I : DDPInstance n τ κ) {m : ℕ} (assign : Fin n → Fin m) : Prop :=
  ∀ i : Fin m, I.IsFeasibleSet (Finset.univ.filter fun j => assign j = i)

/-- Characterization of `IsFeasibleAssignment`. -/
theorem isFeasibleAssignment_iff (I : DDPInstance n τ κ) {m : ℕ} (assign : Fin n → Fin m) :
    I.IsFeasibleAssignment assign ↔
      ∀ i : Fin m, I.IsFeasibleSet (Finset.univ.filter fun j => assign j = i) := by
  rfl

/-- A family of `m` drone assignments `S : Fin m → Finset (Fin n)` is a **feasible schedule**
(Definition 1, `main.tex:200-204`) if every delivery belongs to a unique drone assignment and
every drone's assignment is feasible. -/
structure IsFeasibleSchedule (I : DDPInstance n τ κ) {m : ℕ}
    (S : Fin m → Finset (Fin n)) : Prop where
  /-- Every delivery is assigned to at least one drone. -/
  cover : ∀ j : Fin n, ∃ i : Fin m, j ∈ S i
  /-- Assignments of distinct drones are pairwise disjoint. -/
  disjoint : ∀ ⦃i₁ i₂ : Fin m⦄, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)
  /-- Every drone's assignment is feasible (compatible and within budget). -/
  feasible : ∀ i : Fin m, I.IsFeasibleSet (S i)

/-- A feasible schedule is **all-used** (all drones opened) if every drone receives at least one
delivery (`main.tex:188`). -/
def IsUsedSchedule (I : DDPInstance n τ κ) {m : ℕ} (S : Fin m → Finset (Fin n)) : Prop :=
  I.IsFeasibleSchedule S ∧ ∀ i : Fin m, (S i).Nonempty

/-- Characterization of `IsUsedSchedule`. -/
theorem isUsedSchedule_iff (I : DDPInstance n τ κ) {m : ℕ} (S : Fin m → Finset (Fin n)) :
    I.IsUsedSchedule S ↔ I.IsFeasibleSchedule S ∧ ∀ i : Fin m, (S i).Nonempty := by
  rfl

/-- An all-used schedule is in particular a feasible schedule. -/
theorem IsUsedSchedule.isFeasibleSchedule {I : DDPInstance n τ κ} {m : ℕ}
    {S : Fin m → Finset (Fin n)} (h : I.IsUsedSchedule S) : I.IsFeasibleSchedule S :=
  h.1

/-- Every drone in an all-used schedule receives at least one delivery. -/
theorem IsUsedSchedule.nonempty {I : DDPInstance n τ κ} {m : ℕ}
    {S : Fin m → Finset (Fin n)} (h : I.IsUsedSchedule S) (i : Fin m) : (S i).Nonempty :=
  h.2 i

/-- From a feasible assignment function `assign : Fin n → Fin m`, build the corresponding
partition-style feasible schedule. -/
theorem isFeasibleSchedule_of_assignment {I : DDPInstance n τ κ} {m : ℕ}
    {assign : Fin n → Fin m} (h : I.IsFeasibleAssignment assign) :
    I.IsFeasibleSchedule (fun i => Finset.univ.filter fun j => assign j = i) where
  cover j := ⟨assign j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  disjoint i₁ i₂ hne := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    exact hne (hj₁.2.symm.trans hj₂.2)
  feasible := h

/-- Every feasible schedule induces a feasible assignment function `Fin n → Fin m`. -/
theorem exists_isFeasibleAssignment_of_schedule {I : DDPInstance n τ κ} {m : ℕ}
    {S : Fin m → Finset (Fin n)} (h : I.IsFeasibleSchedule S) :
    ∃ assign : Fin n → Fin m, I.IsFeasibleAssignment assign ∧
      ∀ i : Fin m, (Finset.univ.filter fun j => assign j = i) = S i := by
  classical
  refine ⟨fun j => (h.cover j).choose, ?_, ?_⟩
  · have hEq : ∀ i : Fin m,
        (Finset.univ.filter fun j => (h.cover j).choose = i) = S i := by
      intro i
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl
        exact (h.cover j).choose_spec
      · intro hj
        by_contra hne
        exact Finset.disjoint_left.mp (h.disjoint hne) (h.cover j).choose_spec hj
    intro i
    rw [hEq i]
    exact h.feasible i
  · intro i
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      exact (h.cover j).choose_spec
    · intro hj
      by_contra hne
      exact Finset.disjoint_left.mp (h.disjoint hne) (h.cover j).choose_spec hj

/-- Predicate asserting that `I` admits a feasible DDP schedule using `m` drones. -/
def HasFeasibleSchedule (I : DDPInstance n τ κ) (m : ℕ) : Prop :=
  ∃ S : Fin m → Finset (Fin n), I.IsFeasibleSchedule S

/-- A concrete feasible `m`-drone schedule witnesses `I.HasFeasibleSchedule m`. -/
theorem IsFeasibleSchedule.hasFeasibleSchedule {I : DDPInstance n τ κ} {m : ℕ}
    {S : Fin m → Finset (Fin n)} (h : I.IsFeasibleSchedule S) : I.HasFeasibleSchedule m :=
  ⟨S, h⟩

/-- Equivalence between `HasFeasibleSchedule` and existence of a feasible assignment map. -/
theorem hasFeasibleSchedule_iff_exists_assignment (I : DDPInstance n τ κ) (m : ℕ) :
    I.HasFeasibleSchedule m ↔ ∃ assign : Fin n → Fin m, I.IsFeasibleAssignment assign := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨assign, ha, _⟩ := exists_isFeasibleAssignment_of_schedule hS
    exact ⟨assign, ha⟩
  · rintro ⟨assign, ha⟩
    exact ⟨_, isFeasibleSchedule_of_assignment ha⟩

/-- Every DDP instance can be scheduled using `n` drones (one delivery per drone,
`main.tex:224`). -/
theorem hasFeasibleSchedule_card (I : DDPInstance n τ κ) :
    I.HasFeasibleSchedule n := by
  rw [hasFeasibleSchedule_iff_exists_assignment]
  refine ⟨fun j => j, fun i => ?_⟩
  have hfilt : (Finset.univ.filter fun j : Fin n => j = i) = {i} := by
    ext j
    simp
  rw [hfilt]
  exact I.isFeasibleSet_singleton i

/-- Adding unused drones preserves feasibility. -/
theorem HasFeasibleSchedule.mono {I : DDPInstance n τ κ} {m₁ m₂ : ℕ}
    (h : I.HasFeasibleSchedule m₁) (hle : m₁ ≤ m₂) : I.HasFeasibleSchedule m₂ := by
  rw [hasFeasibleSchedule_iff_exists_assignment] at h ⊢
  obtain ⟨assign, ha⟩ := h
  refine ⟨fun j => Fin.castLE hle (assign j), fun i => ?_⟩
  by_cases hi : i.val < m₁
  · let i' : Fin m₁ := ⟨i.val, hi⟩
    have hfilt : (Finset.univ.filter fun j => Fin.castLE hle (assign j) = i) =
        (Finset.univ.filter fun j => assign j = i') := by
      ext j
      simp [Fin.ext_iff, i']
    rw [hfilt]
    exact ha i'
  · have hfilt : (Finset.univ.filter fun j => Fin.castLE hle (assign j) = i) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      have := congrArg Fin.val heq
      simp only [Fin.val_castLE] at this
      exact hi (this ▸ (assign j).isLt)
    rw [hfilt]
    exact I.isFeasibleSet_empty

/-- Dropping unused drones from any feasible schedule yields an all-used schedule with at most
as many drones. -/
theorem exists_isUsedSchedule_le {I : DDPInstance n τ κ} {m : ℕ}
    {S : Fin m → Finset (Fin n)} (hS : I.IsFeasibleSchedule S) :
    ∃ (m' : ℕ) (S' : Fin m' → Finset (Fin n)), m' ≤ m ∧ I.IsUsedSchedule S' := by
  classical
  let used : Finset (Fin m) := Finset.univ.filter fun i => (S i).Nonempty
  let e : Fin used.card ≃ used := (Fintype.equivFinOfCardEq (Fintype.card_coe used)).symm
  refine ⟨used.card, fun k => S (e k).1, ?_, ?_, ?_⟩
  · simpa using Finset.card_le_univ used
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      obtain ⟨i, hi⟩ := hS.cover j
      have hmem : i ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hi⟩⟩
      exact ⟨e.symm ⟨i, hmem⟩, by simpa using hi⟩
    · intro k₁ k₂ hne
      exact hS.disjoint fun heq => hne (e.injective (Subtype.ext heq))
    · intro k
      exact hS.feasible (e k).1
  · intro k
    exact (Finset.mem_filter.mp (e k).2).2

/-- The optimal number of drones `OPT` required for the DDP instance `I`
(Definition 1, `main.tex:200-204`). -/
noncomputable def opt (I : DDPInstance n τ κ) : ℕ :=
  sInf {m : ℕ | I.HasFeasibleSchedule m}

/-- `OPT` is attained by a feasible schedule. -/
theorem hasFeasibleSchedule_opt (I : DDPInstance n τ κ) :
    I.HasFeasibleSchedule I.opt :=
  Nat.sInf_mem (s := {m : ℕ | I.HasFeasibleSchedule m}) ⟨n, I.hasFeasibleSchedule_card⟩

/-- Any feasible schedule using `m` drones witnesses `OPT ≤ m`. -/
theorem opt_le_of_hasFeasibleSchedule {I : DDPInstance n τ κ} {m : ℕ}
    (h : I.HasFeasibleSchedule m) : I.opt ≤ m :=
  Nat.sInf_le h

/-- `OPT ≤ n` since each delivery can be assigned to its own drone (`main.tex:224`). -/
theorem opt_le_card (I : DDPInstance n τ κ) : I.opt ≤ n :=
  I.opt_le_of_hasFeasibleSchedule I.hasFeasibleSchedule_card

/-- An optimal schedule has every drone opened (nonempty). -/
theorem exists_isUsedSchedule_opt (I : DDPInstance n τ κ) :
    ∃ S : Fin I.opt → Finset (Fin n), I.IsUsedSchedule S := by
  obtain ⟨S, hS⟩ := I.hasFeasibleSchedule_opt
  obtain ⟨m', S', hle, hused⟩ := exists_isUsedSchedule_le hS
  have hge : I.opt ≤ m' := I.opt_le_of_hasFeasibleSchedule ⟨S', hused.1⟩
  obtain rfl : m' = I.opt := le_antisymm hle hge
  exact ⟨S', hused⟩

/-- In any feasible schedule, the sum of all delivery costs equals the sum of per-drone costs. -/
theorem totalCost_eq_sum_setWeight {I : DDPInstance n τ κ} {m : ℕ}
    {S : Fin m → Finset (Fin n)} (hS : I.IsFeasibleSchedule S) :
    I.totalCost = ∑ i : Fin m, I.setWeight (S i) := by
  classical
  have hbiUnion : Finset.univ.biUnion S = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hS.cover j
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) S :=
    fun i₁ _ i₂ _ hne => hS.disjoint hne
  rw [totalCost, ← hbiUnion, Finset.sum_biUnion hdisj]
  rfl

/-- In any feasible `m`-drone schedule, total delivery cost is at most `m • B`. -/
theorem totalCost_le_nsmul_budget [IsOrderedAddMonoid κ] {I : DDPInstance n τ κ} {m : ℕ}
    (h : I.HasFeasibleSchedule m) : I.totalCost ≤ m • I.budget := by
  obtain ⟨S, hS⟩ := h
  rw [totalCost_eq_sum_setWeight hS]
  calc
    ∑ i : Fin m, I.setWeight (S i) ≤ ∑ _i : Fin m, I.budget :=
      Finset.sum_le_sum fun i _ => (hS.feasible i).2
    _ = m • I.budget := by simp

/-- Total delivery cost is at most `OPT • B` (`main.tex:433, 559`). -/
theorem totalCost_le_opt_nsmul_budget [IsOrderedAddMonoid κ] (I : DDPInstance n τ κ) :
    I.totalCost ≤ I.opt • I.budget :=
  I.totalCost_le_nsmul_budget I.hasFeasibleSchedule_opt

end Additive

/-- Every feasible `m`-drone schedule requires at least `ω(G)` drones (`main.tex:574`),
because pairwise conflicting deliveries in a maximum clique must be assigned to distinct drones. -/
theorem cliqueNum_le_of_hasFeasibleSchedule {n : ℕ} {τ κ : Type*} [LinearOrder τ]
    [AddCommMonoid κ] [Preorder κ] {I : DDPInstance n τ κ} {m : ℕ}
    (h : I.HasFeasibleSchedule m) : I.cliqueNum ≤ m := by
  rw [hasFeasibleSchedule_iff_exists_assignment] at h
  obtain ⟨assign, ha⟩ := h
  obtain ⟨K, hK⟩ := I.intervalGraph.exists_isNClique_cliqueNum
  have hinj : Set.InjOn assign (K : Set (Fin n)) := by
    intro u hu v hv heq
    by_contra hne
    have hadj : I.Conflicts u v := hK.isClique hu hv hne
    have hcomp : I.Compatible u v :=
      (ha (assign u)).1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
        v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq.symm⟩) hne
    exact I.not_compatible_of_conflicts hadj hcomp
  calc
    I.cliqueNum = K.card := hK.card_eq.symm
    _ = (K.image assign).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
    _ = m := Fintype.card_fin m

/-- The maximum clique size is a lower bound on the optimal number of drones: `ω(G) ≤ OPT`
(`main.tex:574`). -/
theorem cliqueNum_le_opt {n : ℕ} {τ κ : Type*} [LinearOrder τ]
    [AddCommMonoid κ] [Preorder κ] (I : DDPInstance n τ κ) :
    I.cliqueNum ≤ I.opt :=
  I.cliqueNum_le_of_hasFeasibleSchedule I.hasFeasibleSchedule_opt

/-- For real-valued delivery costs, total delivery cost is at most `OPT * B`. -/
theorem totalCost_le_opt_mul_budget {n : ℕ} {τ : Type*} [Preorder τ]
    (I : DDPInstance n τ ℝ) : I.totalCost ≤ (I.opt : ℝ) * I.budget := by
  simpa [nsmul_eq_mul] using I.totalCost_le_opt_nsmul_budget

end DDPInstance

end Papers.arxiv_2208_14304
