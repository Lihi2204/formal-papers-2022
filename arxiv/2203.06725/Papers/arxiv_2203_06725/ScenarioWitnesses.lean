module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changpeng Yang, Jintao You, Xiaoming Yuan,
   Pengxiang Zhao, "Network Bandwidth Allocation Problem For Cloud Computing", arXiv:2203.06725
   (v1), https://arxiv.org/abs/2203.06725. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06725.CloudScenarios

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses for `CDN-BA`, `LVDN-BA`, and `RTCN-BA`

This module constructs concrete, non-degenerate finite witnesses demonstrating joint satisfiability
of the hypotheses and theorems of `Papers.arxiv_2203_06725.CloudScenarios` across all three
cloud-computing bandwidth allocation scenarios from Section 4.1–4.3 of Changpeng Yang, Jintao You,
Xiaoming Yuan, and Pengxiang Zhao, *Network Bandwidth Allocation Problem For Cloud Computing*
(`arXiv:2203.06725v1`):

1. **Three-layer `CDN-BA` witness (`Fin 4` server tree, `Fin 2` customers, `p = 2` slots)**:
   source root `0 → 1` (central server) `→ {2, 3}` (edge servers) with non-unit demands, positive
   cache-miss rates, exact recursive egress cascade (`0` and `1` strictly nonzero), Remark 1/2
   delivery-subdigraph properties, and `IsCdnFeasible`.
2. **Multicast `LVDN-BA` witness (`Fin 5` nodes, `p = 2` slots)**:
   servers `{0, 1}`, producer `{2}`, viewers `{3, 4}`, showing `IsLvdnFeasible`, strict server
   ingress-below-egress (`2 < 4` at replicating server `0`).
3. **Three-participant `RTCN-BA` witness (`Fin 5` nodes, `p = 2` slots)**:
   servers `{0, 1}`, conference group `{2, 3, 4}` with bidirectional server relay `0 → 1`,
   showing `IsRtcnFeasible` and the induced `LVDN-BA` feasibility equivalence.

## Source correspondence

- `main.tex`:
  - Section 4.1 (`CDN-BA`): `cdnWitnessDigraph_isRootedTree`, `cdnWitnessPlan_isCdnFeasible`,
    `cdnWitnessPlan_egress_values`, `cdnWitnessPlan_deliverySubdigraph_props`.
  - Section 4.2 (`LVDN-BA`): `lvdnWitnessPlan_isLvdnFeasible`,
    `lvdnWitnessPlan_ingress_lt_egress`.
  - Section 4.3 (`RTCN-BA`): `rtcnWitnessPlan_isRtcnFeasible`,
    `rtcnWitnessPlan_isLvdnFeasible`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2203_06725

/-! ### 1. Three-Layer `CDN-BA` Witness on `Fin 4` -/

section CdnWitness

/-- Three-layer CDN server digraph on `Fin 4`: root `0 → 1` (central) and `1 → 2`, `1 → 3`
(edge servers). -/
@[expose] def cdnWitnessDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 2 ∨ v = 3))

@[simp, grind =] theorem cdnWitnessDigraph_adj (u v : Fin 4) :
    cdnWitnessDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) := .rfl

/-- `cdnWitnessDigraph` is a genuine rooted out-tree (`Digraph.IsRootedTree`). -/
theorem cdnWitnessDigraph_isRootedTree : cdnWitnessDigraph.IsRootedTree := by
  have hor : cdnWitnessDigraph.IsOriented := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp at huv hvu
  have hsub : ∀ v : Fin 4, (cdnWitnessDigraph.inNeighborSet v).Subsingleton := by
    intro v u₁ hu₁ u₂ hu₂
    fin_cases v <;> simp only [Digraph.mem_inNeighborSet_iff, cdnWitnessDigraph_adj] at hu₁ hu₂ <;>
      omega
  have hconn : cdnWitnessDigraph.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 4, cdnWitnessDigraph.toSimpleGraphInclusive.Reachable 0 x := by
      have h01 : cdnWitnessDigraph.toSimpleGraphInclusive.Reachable 0 1 :=
        SimpleGraph.Adj.reachable ⟨by decide, .inl (.inl ⟨rfl, rfl⟩)⟩
      have h12 : cdnWitnessDigraph.toSimpleGraphInclusive.Reachable 1 2 :=
        SimpleGraph.Adj.reachable ⟨by decide, .inl (.inr ⟨rfl, .inl rfl⟩)⟩
      have h13 : cdnWitnessDigraph.toSimpleGraphInclusive.Reachable 1 3 :=
        SimpleGraph.Adj.reachable ⟨by decide, .inl (.inr ⟨rfl, .inr rfl⟩)⟩
      intro x; fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01
      · exact h01.trans h12
      · exact h01.trans h13
    exact (h0 u).symm.trans (h0 v)
  have hcard : Nat.card cdnWitnessDigraph.toSimpleGraphInclusive.edgeSet + 1 =
      Nat.card (Fin 4) := by
    classical
    have horient : cdnWitnessDigraph.IsOrientationOf cdnWitnessDigraph.toSimpleGraphInclusive :=
      ⟨hor, rfl⟩
    have harc : cdnWitnessDigraph.arcCount = 3 := by
      rw [Digraph.arcCount_eq_card_filter]
      have hset : Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ cdnWitnessDigraph.Adj p.1 p.2) =
          {(0, 1), (1, 2), (1, 3)} := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [cdnWitnessDigraph_adj]
      rw [hset, Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
        Finset.card_singleton]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← horient.arcCount_eq_card_edgeFinset, harc, Fintype.card_fin]
  exact ⟨⟨hor, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩, hsub⟩

/-- Edge-server vs internal-server roles in `cdnWitnessDigraph`. -/
theorem cdnWitnessDigraph_roles :
    cdnWitnessDigraph.IsSource 0 ∧ ¬ cdnWitnessDigraph.IsSink 0 ∧
      ¬ cdnWitnessDigraph.IsSink 1 ∧ cdnWitnessDigraph.IsSink 2 ∧ cdnWitnessDigraph.IsSink 3 := by
  refine ⟨fun u hu ↦ by fin_cases u <;> simp at hu,
    fun h ↦ h 1 (.inl ⟨rfl, rfl⟩), fun h ↦ h 2 (.inr ⟨rfl, .inl rfl⟩),
    fun w hw ↦ by fin_cases w <;> simp at hw,
    fun w hw ↦ by fin_cases w <;> simp at hw⟩

/-- Active customers in the 2-slot CDN witness: `{0, 1}` in slot `0`, `{0}` in slot `1`. -/
@[expose]
def cdnWitnessCustomers : Fin 2 → Set (Fin 2)
  | 0 => Set.univ
  | 1 => {0}

/-- Customer bandwidth demands for the 2-slot CDN witness. -/
@[expose]
def cdnWitnessDemands : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 2
  | 0, 1 => 3
  | 1, 0 => 4
  | 1, 1 => 0

/-- Cache-miss probabilities on the 3-layer CDN witness (`Fin 4` servers). -/
@[expose]
noncomputable def cdnWitnessMiss : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 1
  | 0, 1 => 1 / 2
  | 0, 2 => 1 / 4
  | 0, 3 => 1 / 2
  | 1, 0 => 1
  | 1, 1 => 1 / 4
  | 1, 2 => 1 / 2
  | 1, 3 => 1 / 4

/-- Server egress capacities (`10` at every server). -/
@[expose]
def cdnWitnessCap : Fin 4 → ℝ := fun _ ↦ 10

/-- Binary assignment plan: in slot `0`, customer `0 → edge 2`, customer `1 → edge 3`; in slot `1`,
customer `0 → edge 2`. -/
@[expose]
def cdnWitnessPlan : Fin 2 → Fin 4 → Fin 2 → ℕ
  | 0, 2, 0 => 1
  | 0, 3, 1 => 1
  | 1, 2, 0 => 1
  | _, _, _ => 0

/-- Explicit recursive egress bandwidths in slot `0` across all three layers of `cdnWitnessDigraph`:
edge servers `2` (`2`), `3` (`3`), central server `1` (`1/4 * 2 + 1/2 * 3 = 2`), and root `0`
(`1/2 * 2 = 1`), plus slot `1` values (`4, 0, 2, 1/2`). -/
theorem cdnWitnessPlan_egress_values :
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 2 0 = 2 ∧
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 3 0 = 3 ∧
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 1 0 = 2 ∧
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 0 0 = 1 ∧
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 2 1 = 4 ∧
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 3 1 = 0 ∧
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 1 1 = 2 ∧
    cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss
      cdnWitnessPlan 0 1 = 1 / 2 := by
  have hroles := cdnWitnessDigraph_roles
  have hAcyc := cdnWitnessDigraph_isRootedTree.isAcyclic
  have h20 : cdnEdgeEgress cdnWitnessDemands cdnWitnessPlan 2 0 = 2 := by
    simp [cdnEdgeEgress_apply, cdnWitnessDemands, cdnWitnessPlan]
  have h30 : cdnEdgeEgress cdnWitnessDemands cdnWitnessPlan 3 0 = 3 := by
    simp [cdnEdgeEgress_apply, cdnWitnessDemands, cdnWitnessPlan]
  have h21 : cdnEdgeEgress cdnWitnessDemands cdnWitnessPlan 2 1 = 4 := by
    simp [cdnEdgeEgress_apply, cdnWitnessDemands, cdnWitnessPlan]
  have h31 : cdnEdgeEgress cdnWitnessDemands cdnWitnessPlan 3 1 = 0 := by
    simp [cdnEdgeEgress_apply, cdnWitnessDemands, cdnWitnessPlan]
  have h10 : cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 1 0 =
      2 := by
    rw [cdnServerEgress_of_children_isSink hAcyc _ _ _ hroles.2.2.1]
    · simp only [Fin.sum_univ_four]
      simp [-cdnEdgeEgress_apply, cdnWitnessDigraph_adj, h20, h30]
      norm_num [cdnWitnessMiss]
    · intro i hi; fin_cases i <;> simp at hi <;> [exact hroles.2.2.2.1; exact hroles.2.2.2.2]
  have h00 : cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 0 0 =
      1 := by
    rw [cdnServerEgress_apply, cdnRecursiveEgress_of_not_isSink hAcyc _ _ hroles.2.1]
    simp only [Fin.sum_univ_four]
    have h10' : cdnRecursiveEgress cdnWitnessDigraph
        (fun i ↦ cdnEdgeEgress cdnWitnessDemands cdnWitnessPlan i 0) (cdnWitnessMiss 0) 1 = 2 :=
      h10
    simp [-cdnEdgeEgress_apply, cdnWitnessDigraph_adj, h10']
    norm_num [cdnWitnessMiss]
  have h11 : cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 1 1 =
      2 := by
    rw [cdnServerEgress_of_children_isSink hAcyc _ _ _ hroles.2.2.1]
    · simp only [Fin.sum_univ_four]
      simp [-cdnEdgeEgress_apply, cdnWitnessDigraph_adj, h21, h31]
      norm_num [cdnWitnessMiss]
    · intro i hi; fin_cases i <;> simp at hi <;> [exact hroles.2.2.2.1; exact hroles.2.2.2.2]
  have h01 : cdnServerEgress cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss cdnWitnessPlan 0 1 =
      1 / 2 := by
    rw [cdnServerEgress_apply, cdnRecursiveEgress_of_not_isSink hAcyc _ _ hroles.2.1]
    simp only [Fin.sum_univ_four]
    have h11' : cdnRecursiveEgress cdnWitnessDigraph
        (fun i ↦ cdnEdgeEgress cdnWitnessDemands cdnWitnessPlan i 1) (cdnWitnessMiss 1) 1 = 2 :=
      h11
    simp [-cdnEdgeEgress_apply, cdnWitnessDigraph_adj, h11']
    norm_num [cdnWitnessMiss]
  refine ⟨(cdnServerEgress_of_isSink cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss
      cdnWitnessPlan hroles.2.2.2.1 0).trans h20,
    (cdnServerEgress_of_isSink cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss
      cdnWitnessPlan hroles.2.2.2.2 0).trans h30,
    h10, h00,
    (cdnServerEgress_of_isSink cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss
      cdnWitnessPlan hroles.2.2.2.1 1).trans h21,
    (cdnServerEgress_of_isSink cdnWitnessDigraph cdnWitnessDemands cdnWitnessMiss
      cdnWitnessPlan hroles.2.2.2.2 1).trans h31,
    h11, h01⟩

/-- `cdnWitnessPlan` is CDN-feasible (`IsCdnFeasible`). -/
theorem cdnWitnessPlan_isCdnFeasible :
    IsCdnFeasible cdnWitnessDigraph cdnWitnessCustomers cdnWitnessDemands cdnWitnessMiss
      cdnWitnessCap cdnWitnessPlan := by
  have hroles := cdnWitnessDigraph_roles
  have hegr := cdnWitnessPlan_egress_values
  refine ⟨⟨fun t i j ↦ ?_, fun t i j hne ↦ ?_⟩, fun t j hj ↦ ?_, fun t v ↦ ?_⟩
  · fin_cases t <;> fin_cases i <;> fin_cases j <;> simp [cdnWitnessPlan]
  · fin_cases t <;> fin_cases i <;> fin_cases j <;> simp [cdnWitnessPlan] at hne <;>
      first
      | exact ⟨hroles.2.2.2.1, Set.mem_univ _⟩
      | exact ⟨hroles.2.2.2.2, Set.mem_univ _⟩
      | exact ⟨hroles.2.2.2.1, rfl⟩
  · fin_cases t <;> fin_cases j <;>
      simp [cdnWitnessCustomers, Fin.sum_univ_four, cdnWitnessPlan] at hj ⊢
  · match t, v with
    | 0, 0 => rw [hegr.2.2.2.1]; norm_num [cdnWitnessCap]
    | 0, 1 => rw [hegr.2.2.1]; norm_num [cdnWitnessCap]
    | 0, 2 => rw [hegr.1]; norm_num [cdnWitnessCap]
    | 0, 3 => rw [hegr.2.1]; norm_num [cdnWitnessCap]
    | 1, 0 => rw [hegr.2.2.2.2.2.2.2]; norm_num [cdnWitnessCap]
    | 1, 1 => rw [hegr.2.2.2.2.2.2.1]; norm_num [cdnWitnessCap]
    | 1, 2 => rw [hegr.2.2.2.2.1]; norm_num [cdnWitnessCap]
    | 1, 3 => rw [hegr.2.2.2.2.2.1]; norm_num [cdnWitnessCap]

/-- Non-vacuous verification of Remarks 1 and 2 on `cdnWitnessPlan`: the delivery subdigraph is a
rooted forest, root `0` has positive outdegree, and central server `1` satisfies
`inDegree ≤ outDegree`. -/
theorem cdnWitnessPlan_deliverySubdigraph_props :
    (cdnDeliverySubdigraph cdnWitnessDigraph cdnWitnessCustomers cdnWitnessPlan 0).IsRootedForest ∧
    1 ≤ (cdnDeliverySubdigraph cdnWitnessDigraph cdnWitnessCustomers cdnWitnessPlan 0).outDegree 0 ∧
    (cdnDeliverySubdigraph cdnWitnessDigraph cdnWitnessCustomers cdnWitnessPlan 0).inDegree 1 ≤
      (cdnDeliverySubdigraph cdnWitnessDigraph cdnWitnessCustomers cdnWitnessPlan 0).outDegree 1 :=
  ⟨isRootedForest_cdnDeliverySubdigraph cdnWitnessDigraph_isRootedTree _ _ 0,
    one_le_outDegree_root_cdnDeliverySubdigraph cdnWitnessDigraph_isRootedTree
      cdnWitnessPlan_isCdnFeasible ⟨0, Set.mem_univ _⟩ cdnWitnessDigraph_roles.1,
    inDegree_le_outDegree_cdnDeliverySubdigraph_of_not_isSink cdnWitnessDigraph_isRootedTree
      cdnWitnessPlan_isCdnFeasible 0 cdnWitnessDigraph_roles.2.2.1⟩

end CdnWitness

/-! ### 2. Multicast `LVDN-BA` Witness on `Fin 5` -/

section LvdnWitness

/-- Servers `{0, 1}` in the 5-node LVDN/RTCN universe `Fin 5`. -/
@[expose]
def witnessServers : Set (Fin 5) := {i | i = 0 ∨ i = 1}
/-- Single active producer `{2}` in the LVDN witness. -/
@[expose]
def lvdnWitnessProducers : Fin 2 → Set (Fin 5) := fun _ ↦ {2}
/-- Active viewers `{3, 4}` for producer `2`. -/
@[expose]
def lvdnWitnessViewers : Fin 2 → Fin 5 → Set (Fin 5) :=
  fun _ s ↦ if s = 2 then {j | j = 3 ∨ j = 4} else ∅
/-- Producer demands (`2` in slot `0`, `1` in slot `1`). -/
@[expose]
def lvdnWitnessDemands : Fin 2 → Fin 5 → ℝ
  | 0, 2 => 2
  | 1, 2 => 1
  | _, _ => 0
/-- Server egress capacity (`5` at both servers). -/
@[expose]
def witnessCap : Fin 5 → ℝ := fun _ ↦ 5

/-- Multicast LVDN plan: producer `2` uploads to server `0`, server `0` relays `0 → 1` and delivers
`0 → 3`, and server `1` delivers `1 → 4`. -/
@[expose]
def lvdnWitnessPlan : Fin 2 → Fin 5 → Fin 5 → Fin 5 → ℕ
  | _, 2, 2, 0 => 1
  | _, 2, 0, 1 => 1
  | _, 2, 0, 3 => 1
  | _, 2, 1, 4 => 1
  | _, _, _, _ => 0

/-- `lvdnWitnessPlan` is LVDN-feasible (`IsLvdnFeasible`). -/
theorem lvdnWitnessPlan_isLvdnFeasible :
    IsLvdnFeasible witnessServers lvdnWitnessProducers lvdnWitnessViewers lvdnWitnessDemands
      witnessCap lvdnWitnessPlan := by
  refine ⟨⟨fun t s i j ↦ ?_, fun t s i j hne ↦ ?_⟩, fun t s hs ↦ ?_, fun t s hs j hj ↦ ?_,
      fun t i hi ↦ ?_, fun t s hs j hj ↦ ?_⟩
  · fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [lvdnWitnessPlan]
  · fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [lvdnWitnessPlan] at hne <;>
      refine ⟨rfl, ?_, ?_, by decide⟩ <;>
      simp [mem_lvdnNodes_iff, witnessServers, lvdnWitnessProducers, lvdnWitnessViewers]
  · rw [Set.mem_singleton_iff.mp hs]
    simp [Fin.sum_univ_five, witnessServers, lvdnWitnessPlan]
  · rw [Set.mem_singleton_iff.mp hs] at hj ⊢
    rcases hj with rfl | rfl <;> simp [Fin.sum_univ_five, witnessServers, lvdnWitnessPlan]
  · fin_cases t <;> rcases hi with rfl | rfl <;>
      norm_num [lvdnServerEgress_apply, Fin.sum_univ_five, lvdnWitnessDemands, lvdnWitnessPlan,
        witnessCap]
  · rw [Set.mem_singleton_iff.mp hs]
    rcases hj with rfl | rfl <;> simp [Fin.sum_univ_five, lvdnWitnessPlan]

/-- Strict ingress-below-egress witness at replicating server `0` in slot `0`: `ingress = 2 < 4 =
egress`. -/
theorem lvdnWitnessPlan_ingress_lt_egress :
    lvdnServerIngress lvdnWitnessDemands lvdnWitnessPlan 0 0 = 2 ∧
    lvdnServerEgress lvdnWitnessDemands lvdnWitnessPlan 0 0 = 4 ∧
    lvdnServerIngress lvdnWitnessDemands lvdnWitnessPlan 0 0 <
      lvdnServerEgress lvdnWitnessDemands lvdnWitnessPlan 0 0 := by
  norm_num [lvdnServerIngress_apply, lvdnServerEgress_apply, Fin.sum_univ_five, lvdnWitnessDemands,
    lvdnWitnessPlan]

/-- Non-vacuous witness verifying the role-disjointness and 3-tier arc-architecture hypotheses of
`exists_twoStageDecomposition_of_isLvdnFeasible` (LVDN Remark 3) on `lvdnWitnessPlan`. -/
theorem lvdnWitnessPlan_twoStage_witness :
    (∀ t, Disjoint witnessServers (lvdnWitnessProducers t)) ∧
      (∀ t s i j, lvdnWitnessPlan t s i j ≠ 0 →
        (i = s ∧ j ∈ witnessServers) ∨
        (i ∈ witnessServers ∧ j ∈ witnessServers) ∨
        (i ∈ witnessServers ∧ j ∈ lvdnWitnessViewers t s)) := by
  refine ⟨fun _ ↦ Set.disjoint_left.mpr ?_, fun t s i j hne ↦ ?_⟩
  · rintro _ (rfl | rfl) h <;> simp [lvdnWitnessProducers] at h
  · fin_cases t <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [lvdnWitnessPlan] at hne <;>
      simp [witnessServers, lvdnWitnessViewers]

end LvdnWitness

/-! ### 3. Three-Participant `RTCN-BA` Witness on `Fin 5` -/

section RtcnWitness

/-- Three active conference participants `{2, 3, 4}` in `Fin 5`. -/
@[expose]
def rtcnWitnessParticipants : Fin 2 → Set (Fin 5) := fun _ ↦ {s | s = 2 ∨ s = 3 ∨ s = 4}
/-- Single 3-participant conference group `{{2, 3, 4}}`. -/
@[expose]
def rtcnWitnessGroups : Fin 2 → Set (Set (Fin 5)) := fun _ ↦ {{s | s = 2 ∨ s = 3 ∨ s = 4}}
/-- Unit bandwidth demand per active conference participant. -/
@[expose]
def rtcnWitnessDemands : Fin 2 → Fin 5 → ℝ := fun _ s ↦ if s = 2 ∨ s = 3 ∨ s = 4 then 1 else 0
/-- Server egress capacities (`6` at both servers). -/
@[expose]
def rtcnWitnessCap : Fin 5 → ℝ := fun _ ↦ 6

/-- Symmetric two-server conference routing plan on `{2, 3, 4}`: every participant uploads to
server `0`, server `0` relays `0 → 1` and delivers `0 → 3` (to peers ≠ 3), and server `1` delivers
`1 → 2` and `1 → 4` (to distinct peers). -/
@[expose]
def rtcnWitnessPlan : Fin 2 → Fin 5 → Fin 5 → Fin 5 → ℕ
  | _, s, i, j =>
    if s = 2 ∨ s = 3 ∨ s = 4 then
      if (i = s ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3 ∧ j ≠ s) ∨
          (i = 1 ∧ (j = 2 ∨ j = 4) ∧ j ≠ s) then 1 else 0
    else 0

/-- `rtcnWitnessPlan` is RTCN-feasible (`IsRtcnFeasible`) with strict non-vacuous conference routing
for all three participants. -/
theorem rtcnWitnessPlan_isRtcnFeasible :
    IsRtcnFeasible witnessServers rtcnWitnessParticipants rtcnWitnessGroups rtcnWitnessDemands
      rtcnWitnessCap rtcnWitnessPlan := by
  refine ⟨⟨fun t s i j ↦ ?_, fun t s i j hne ↦ ?_⟩, fun t s hs ↦ ?_,
      fun t A hA s hs j hj hne ↦ ?_, fun t i hi ↦ ?_, fun t s hs j hj ↦ ?_⟩
  · dsimp [rtcnWitnessPlan]; split_ifs <;> omega
  · dsimp [rtcnWitnessPlan] at hne
    by_cases hs : s = 2 ∨ s = 3 ∨ s = 4
    · rw [ite_eq_left hs] at hne
      have hadj : (rtcnAvail witnessServers rtcnWitnessParticipants t).Adj i j := by
        split_ifs at hne with h
        · rcases hs with rfl | rfl | rfl <;>
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl | rfl, _⟩ <;>
            refine ⟨?_, ?_, by decide⟩ <;>
            simp [mem_rtcnNodes_iff, witnessServers, rtcnWitnessParticipants]
        · exact (hne rfl).elim
      exact ⟨hs, hadj⟩
    · rw [ite_eq_right hs] at hne; exact (hne rfl).elim
  · rcases hs with rfl | rfl | rfl <;> simp [Fin.sum_univ_five, witnessServers, rtcnWitnessPlan]
  · rw [Set.mem_singleton_iff.mp hA] at hs hj
    rcases hs with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | simp [Fin.sum_univ_five, witnessServers, rtcnWitnessPlan]
  · rcases hi with rfl | rfl <;>
      · simp only [rtcnServerEgress_apply, Fin.sum_univ_five, rtcnWitnessDemands, rtcnWitnessPlan,
          rtcnWitnessCap]
        norm_num
  · rcases hs with rfl | rfl | rfl <;> rcases hj with rfl | rfl <;>
      · simp only [Fin.sum_univ_five, rtcnWitnessPlan]; decide

/-- By the exact group-to-peer equivalence theorem, `rtcnWitnessPlan` is also LVDN-feasible for
the peer-destination mapping `rtcnPeerDests rtcnWitnessGroups`. -/
theorem rtcnWitnessPlan_isLvdnFeasible :
    IsLvdnFeasible witnessServers rtcnWitnessParticipants (rtcnPeerDests rtcnWitnessGroups)
      rtcnWitnessDemands rtcnWitnessCap rtcnWitnessPlan :=
  (isRtcnFeasible_iff_isLvdnFeasible fun _ _ hA ↦ (Set.mem_singleton_iff.mp hA).subset).mp
    rtcnWitnessPlan_isRtcnFeasible

end RtcnWitness

end Papers.arxiv_2203_06725
