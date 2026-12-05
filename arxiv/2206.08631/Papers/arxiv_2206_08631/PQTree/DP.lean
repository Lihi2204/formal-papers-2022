module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.PQTree.PNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burkard–Deineko–Woeginger PQ-Tree TSP Solver (`O(2 ^ d * N ^ 3)`)

This module combines the bottom-up leaf, Q-node (`PQTree/QNode.lean`), and P-node
(`PQTree/PNode.lean`) dynamic programs into the full Burkard–Deineko–Woeginger (1996) PQ-tree TSP
solver `pqTreeTSPM` used in Theorem 2 (`arXiv:2206.08631`, Section 4.4, lines 411–420).

## Main definitions
- `buildDPM`: bottom-up `TimeM ℕ` DP builder over a PQ-tree `T`.
- `pqTreeTSPM`: full PQ-tree TSP solver returning an optimal tour `L ∈ T.perms`.

## Main results
- `pqTreeTSPM_memPerms_and_optimal`: `(pqTreeTSPM D T).ret ∈ T.perms` and minimizes `cycleCost D`.
- `pqTreeTSPM_time_le`: `(pqTreeTSPM D T).time ≤ 32 * 2 ^ T.maxDegree * T.leavesList.length ^ 3`.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Algorithms.Lean

namespace PQTree

/-- Bottom-up `TimeM ℕ` dynamic programming over a PQ-tree `T`. -/
@[expose] def buildDPM {α : Type*} [DecidableEq α] (D : α → α → ℕ) :
    PQTree α → TimeM ℕ (DPNode α)
  | .leaf a => leafDPM a
  | .qNode cs => do
    let nodes ← buildDPList D cs
    qNodeDPM D nodes
  | .pNode cs => do
    let nodes ← buildDPList D cs
    pNodeDPM D nodes
where
  /-- Helper running `buildDPM` sequentially on each child subtree. -/
  buildDPList (D : α → α → ℕ) : List (PQTree α) → TimeM ℕ (List (DPNode α))
    | [] => pure []
    | c :: cs => do
      let n ← buildDPM D c
      let ns ← buildDPList D cs
      pure (n :: ns)

private theorem buildDPList_spec {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) :
    (buildDPM.buildDPList D cs).ret = cs.map (fun c ↦ (buildDPM D c).ret) ∧
    (buildDPM.buildDPList D cs).time = (cs.map fun c ↦ (buildDPM D c).time).sum := by
  induction cs with
  | nil => simp [buildDPM.buildDPList]
  | cons c rest ih =>
    simp [buildDPM.buildDPList, ih.1, ih.2]

private theorem buildDPM_leaves {α : Type*} [DecidableEq α] (D : α → α → ℕ) :
    ∀ T : PQTree α, (buildDPM D T).ret.leaves = T.leavesList
  | .leaf a => rfl
  | .qNode cs => by
    simp only [buildDPM, TimeM.ret_bind, (buildDPList_spec D cs).1, qNodeDPM_leaves,
      leavesList_qNode, List.map_map, Function.comp_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun c hc ↦ buildDPM_leaves D c
  | .pNode cs => by
    simp only [buildDPM, TimeM.ret_bind, (buildDPList_spec D cs).1, pNodeDPM_leaves,
      leavesList_pNode, List.map_map, Function.comp_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun c hc ↦ buildDPM_leaves D c
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hc
    decreasing_tactic

private theorem sum_three_mul_sub_two {α : Type*} (l : List (PQTree α))
    (hl : ∀ c ∈ l, 1 ≤ c.leavesList.length) :
    (l.map fun c ↦ 3 * c.leavesList.length - 2).sum + 2 * l.length =
      3 * (l.map fun c ↦ c.leavesList.length).sum := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hl c (by simp)
    have h2 := ih fun x hx ↦ hl x (by simp [hx])
    omega

private theorem buildDPM_satisfies {α : Type*} [DecidableEq α] (D : α → α → ℕ) :
    ∀ (T : PQTree α), T.Valid →
      (buildDPM D T).ret.Satisfies D (TreeOrder T) (3 * T.leavesList.length - 2)
  | .leaf a, _ => leafDPM_satisfies D a
  | .qNode cs, hvalid => by
    have h2 : 2 ≤ cs.length := ((proper_qNode_iff cs).1 hvalid.1).1
    have hprop : ∀ c ∈ cs, c.Proper := ((proper_qNode_iff cs).1 hvalid.1).2
    let nodes := cs.map fun c ↦ (buildDPM D c).ret
    let bounds := cs.map fun c ↦ 3 * c.leavesList.length - 2
    have hnodes : ∀ i (hi : i < cs.length),
        (nodes[i]'(by simp [nodes, hi])).leaves = cs[i].leavesList ∧
        (nodes[i]'(by simp [nodes, hi])).Satisfies D (TreeOrder cs[i])
          (bounds[i]'(by simp [bounds, hi])) := fun i hi ↦ by
      have hmem : cs[i] ∈ cs := List.getElem_mem hi
      simp only [nodes, bounds, List.getElem_map]
      exact ⟨buildDPM_leaves D cs[i], buildDPM_satisfies D cs[i] (hvalid.child_valid_of_qNode hmem)⟩
    have hq := qNodeDPM_satisfies D cs nodes bounds (by simp [nodes]) (by simp [bounds]) h2 hprop
      hnodes
    have hbd_le : cs.length + bounds.sum ≤ 3 * (qNode cs).leavesList.length - 2 := by
      have hlen_q : (qNode cs).leavesList.length = (cs.map fun c ↦ c.leavesList.length).sum := by
        rw [leavesList_qNode, List.length_flatMap]
      have hs := sum_three_mul_sub_two cs fun c hc ↦ (hprop c hc).leavesList_length_pos
      rw [hlen_q]
      change cs.length + (cs.map fun c ↦ 3 * c.leavesList.length - 2).sum ≤ _
      omega
    simp only [buildDPM, TimeM.ret_bind, (buildDPList_spec D cs).1]
    exact ⟨fun x y c hc ↦ ⟨(hq.1 x y c hc).1, fun acc ↦ by
      obtain ⟨L, hL, hcost, hret, htime⟩ := (hq.1 x y c hc).2 acc
      exact ⟨L, hL, hcost, hret, htime.trans hbd_le⟩⟩, hq.2⟩
  | .pNode cs, hvalid => by
    have h2 : 2 ≤ cs.length := ((proper_pNode_iff cs).1 hvalid.1).1
    have hprop : ∀ c ∈ cs, c.Proper := ((proper_pNode_iff cs).1 hvalid.1).2
    let nodes := cs.map fun c ↦ (buildDPM D c).ret
    let bounds := cs.map fun c ↦ 3 * c.leavesList.length - 2
    have hnodes : ∀ i (hi : i < cs.length),
        (nodes[i]'(by simp [nodes, hi])).leaves = cs[i].leavesList ∧
        (nodes[i]'(by simp [nodes, hi])).Satisfies D (TreeOrder cs[i])
          (bounds[i]'(by simp [bounds, hi])) := fun i hi ↦ by
      have hmem : cs[i] ∈ cs := List.getElem_mem hi
      simp only [nodes, bounds, List.getElem_map]
      exact ⟨buildDPM_leaves D cs[i], buildDPM_satisfies D cs[i] (hvalid.child_valid_of_pNode hmem)⟩
    have hp := pNodeDPM_satisfies D cs nodes bounds (by simp [nodes]) (by simp [bounds]) hvalid
      hnodes
    have hbd_le : cs.length + bounds.sum ≤ 3 * (pNode cs).leavesList.length - 2 := by
      have hlen_p : (pNode cs).leavesList.length = (cs.map fun c ↦ c.leavesList.length).sum := by
        rw [leavesList_pNode, List.length_flatMap]
      have hs := sum_three_mul_sub_two cs fun c hc ↦ (hprop c hc).leavesList_length_pos
      rw [hlen_p]
      change cs.length + (cs.map fun c ↦ 3 * c.leavesList.length - 2).sum ≤ _
      omega
    simp only [buildDPM, TimeM.ret_bind, (buildDPList_spec D cs).1]
    exact ⟨fun x y c hc ↦ ⟨(hp.1 x y c hc).1, fun acc ↦ by
      obtain ⟨L, hL, hcost, hret, htime⟩ := (hp.1 x y c hc).2 acc
      exact ⟨L, hL, hcost, hret, htime.trans hbd_le⟩⟩, hp.2⟩
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hmem
    decreasing_tactic

private theorem sum_time_le_of_pointwise {α : Type*} [DecidableEq α] (D : α → α → ℕ) (d N : ℕ)
    (l : List (PQTree α))
    (hl : ∀ c ∈ l, (buildDPM D c).time ≤ 20 * 2 ^ d * N * c.sumCrossPairs + c.leavesList.length) :
    (l.map fun c ↦ (buildDPM D c).time).sum ≤
      20 * 2 ^ d * N * (l.map sumCrossPairs).sum + (l.map fun c ↦ c.leavesList.length).sum := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hl c (by simp)
    have h2 := ih fun x hx ↦ hl x (by simp [hx])
    linarith

private theorem buildDPM_time_le_aux {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (d N : ℕ) :
    ∀ (T : PQTree α), T.Proper → T.maxDegree ≤ d → T.leavesList.length ≤ N →
      (buildDPM D T).time ≤ 20 * 2 ^ d * N * T.sumCrossPairs + T.leavesList.length
  | .leaf _, _, _, _ => by simp [buildDPM, leafDPM, sumCrossPairs]
  | .qNode cs, hpropT, hdeg, hN => by
    rw [proper_qNode_iff] at hpropT
    obtain ⟨_, hprop⟩ := hpropT
    have hlen_q : (qNode cs).leavesList.length = (cs.map fun c ↦ c.leavesList.length).sum := by
      rw [leavesList_qNode, List.length_flatMap]
    have hrec_sum :
        (cs.map fun c ↦ (buildDPM D c).time).sum ≤
          20 * 2 ^ d * N * (cs.map sumCrossPairs).sum +
            (cs.map fun c ↦ c.leavesList.length).sum := by
      refine sum_time_le_of_pointwise D d N cs fun c hc ↦
        buildDPM_time_le_aux D d N c (hprop c hc) ?_ ?_
      · exact (maxDegree_le_maxSubtreeDegree c).trans
          ((maxList_ge_of_mem hc).trans ((le_max_right _ _).trans hdeg))
      · exact (List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)).trans (hlen_q ▸ hN)
    let nodes := cs.map fun c ↦ (buildDPM D c).ret
    have hfwd := chainListM_time_le_of_trees D cs nodes (by simp [nodes])
      (fun i hi ↦ by simp [nodes, buildDPM_leaves]) hprop
    have hrev := chainListM_time_le_of_trees D cs.reverse nodes.reverse (by simp [nodes])
      (fun i hi ↦ by
        simp only [nodes, List.getElem_reverse, List.length_map, List.getElem_map]
        exact buildDPM_leaves D _) (fun c hc ↦ hprop c (List.mem_reverse.1 hc))
    have hrev_nc : nodeCrossPairs cs.reverse = nodeCrossPairs cs := nodeCrossPairs_reverse cs
    have hrev_sum : (cs.reverse.map fun c ↦ c.leavesList.length).sum =
        (cs.map fun c ↦ c.leavesList.length).sum := by
      simp [List.map_reverse, List.sum_reverse]
    rw [hrev_nc, hrev_sum] at hrev
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hS_le_N : (cs.map fun c ↦ c.leavesList.length).sum ≤ N := hlen_q ▸ hN
    have hq_time : (qNodeDPM D nodes).time ≤ 20 * 2 ^ d * N * nodeCrossPairs cs := by
      rw [qNodeDPM_time]
      have h1 : (chainListM D nodes).time + (chainListM D nodes.reverse).time ≤
          20 * (cs.map fun c ↦ c.leavesList.length).sum * nodeCrossPairs cs := by linarith
      have h2 : 20 * (cs.map fun c ↦ c.leavesList.length).sum ≤ 20 * 2 ^ d * N := by
        calc 20 * (cs.map fun c ↦ c.leavesList.length).sum
          ≤ 20 * N := Nat.mul_le_mul_left 20 hS_le_N
          _ = 20 * 1 * N := by ring
          _ ≤ 20 * 2 ^ d * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 20 hpow_pos)
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    simp only [buildDPM, TimeM.time_bind, (buildDPList_spec D cs).1, (buildDPList_spec D cs).2,
      sumCrossPairs_qNode]
    rw [hlen_q]
    linarith
  | .pNode cs, hpropT, hdeg, hN => by
    rw [proper_pNode_iff] at hpropT
    obtain ⟨h2, hprop⟩ := hpropT
    have hlen_p : (pNode cs).leavesList.length = (cs.map fun c ↦ c.leavesList.length).sum := by
      rw [leavesList_pNode, List.length_flatMap]
    have hrec_sum :
        (cs.map fun c ↦ (buildDPM D c).time).sum ≤
          20 * 2 ^ d * N * (cs.map sumCrossPairs).sum +
            (cs.map fun c ↦ c.leavesList.length).sum := by
      refine sum_time_le_of_pointwise D d N cs fun c hc ↦
        buildDPM_time_le_aux D d N c (hprop c hc) ?_ ?_
      · exact (maxDegree_le_maxSubtreeDegree c).trans
          ((maxList_ge_of_mem hc).trans ((le_max_right _ _).trans hdeg))
      · exact (List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)).trans (hlen_p ▸ hN)
    let nodes := cs.map fun c ↦ (buildDPM D c).ret
    have hp := pNodeDPM_time_le D cs nodes (by simp [nodes]) h2 hprop
      (fun i hi ↦ by simp [nodes, buildDPM_leaves])
    have hk_le_d : cs.length ≤ d := (le_max_left _ _).trans hdeg
    have hpow_le : 2 ^ cs.length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk_le_d
    have hS_le_N : (cs.map fun c ↦ c.leavesList.length).sum ≤ N := hlen_p ▸ hN
    have hp_time : (pNodeDPM D nodes).time ≤ 20 * 2 ^ d * N * nodeCrossPairs cs := by
      have h1 : 12 * 2 ^ cs.length * (cs.map fun c ↦ c.leavesList.length).sum ≤
          20 * 2 ^ d * N := by
        calc 12 * 2 ^ cs.length * (cs.map fun c ↦ c.leavesList.length).sum
          ≤ 12 * 2 ^ d * N := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hpow_le) hS_le_N
          _ ≤ 20 * 2 ^ d * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right _ (by omega))
      exact hp.trans (Nat.mul_le_mul_right _ h1)
    simp only [buildDPM, TimeM.time_bind, (buildDPList_spec D cs).1, (buildDPList_spec D cs).2,
      sumCrossPairs_pNode]
    rw [hlen_p]
    linarith
termination_by T => sizeOf T
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hc
    decreasing_tactic

private theorem exists_memPerms {α : Type*} : ∀ S : PQTree α, ∃ L₀ : List α, MemPerms S L₀
  | .leaf a => ⟨[a], MemPerms.leaf a⟩
  | .pNode cs => by
    have hch : ∀ i : Fin cs.length, ∃ L₀, MemPerms (cs[i.val]'i.isLt) L₀ := fun i ↦
      exists_memPerms cs[i.val]
    choose ls hls using hch
    exact ⟨(List.finRange cs.length).flatMap fun i ↦ ls i, MemPerms.pNode cs 1 ls hls⟩
  | .qNode cs => by
    have hch : ∀ i : Fin cs.length, ∃ L₀, MemPerms (cs[i.val]'i.isLt) L₀ := fun i ↦
      exists_memPerms cs[i.val]
    choose ls hls using hch
    exact ⟨(List.finRange cs.length).flatMap ls, MemPerms.qNode_fwd cs ls hls⟩
termination_by S => sizeOf S
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
    decreasing_tactic

/-- **Burkard–Deineko–Woeginger (1996) PQ-tree TSP solver (`TimeM ℕ`)**:
given a distance matrix `D : α → α → ℕ` and a PQ-tree `T`, builds the bottom-up open-walk DP table,
selects the optimal closing pair `(x, y)` minimizing `cost x y + D y x`, and reconstructs a
minimum-length TSP tour `L ∈ Π(T)` in `O(2 ^ d * N ^ 3)` time. -/
@[expose] def pqTreeTSPM {α : Type*} [DecidableEq α] (D : α → α → ℕ) (T : PQTree α) :
    TimeM ℕ (List α) := do
  let root ← buildDPM D T
  let pairs := root.leaves.flatMap fun x ↦ root.leaves.map (x, ·)
  let best ← minByListM pairs fun xy ↦
    (root.cost xy.1 xy.2).map fun c ↦ (c + D xy.2 xy.1, xy)
  match best with
  | none => pure root.leaves
  | some (_, (x, y)) => root.recon x y []

/-- Correctness and optimality of `pqTreeTSPM` (**Burkard–Deineko–Woeginger 1996**, used in
`arXiv:2206.08631`, Theorem 2): for every valid PQ-tree `T`, `pqTreeTSPM D T` returns a tour
`L ∈ T.perms` minimizing `Cslib.Algorithms.Lean.TSP.cycleCost D L` over all `L' ∈ T.perms`. -/
theorem pqTreeTSPM_memPerms_and_optimal {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {T : PQTree α} (hT : T.Valid) :
    MemPerms T (pqTreeTSPM D T).ret ∧
      ∀ L' : List α, MemPerms T L' →
        Cslib.Algorithms.Lean.TSP.cycleCost D (pqTreeTSPM D T).ret ≤
          Cslib.Algorithms.Lean.TSP.cycleCost D L' := by
  have hsat := buildDPM_satisfies D T hT
  let root := (buildDPM D T).ret
  have hleaves : root.leaves = T.leavesList := buildDPM_leaves D T
  let pairs := root.leaves.flatMap fun x ↦ root.leaves.map (x, ·)
  cases hbest : (minByListM pairs fun xy ↦
      (root.cost xy.1 xy.2).map fun c ↦ (c + D xy.2 xy.1, xy)).ret with
  | none =>
    exfalso
    obtain ⟨L₀, hL₀⟩ := exists_memPerms T
    have hne₀ := hL₀.nonempty hT.1
    let x₀ := L₀.head hne₀
    let y₀ := L₀.getLast hne₀
    have hpair_mem : (x₀, y₀) ∈ pairs := by
      simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, hleaves]
      exact ⟨x₀, hL₀.mem_leavesList (List.head_mem hne₀),
        y₀, hL₀.mem_leavesList (List.getLast_mem hne₀), rfl, rfl⟩
    have hnone_pair := minByListM_spec_none.1 hbest (x₀, y₀) hpair_mem
    cases hc₀ : root.cost x₀ y₀ with
    | none => exact hsat.2 x₀ y₀ hc₀ L₀ ⟨hL₀, hne₀, rfl, rfl⟩
    | some c₀ => simp [hc₀] at hnone_pair
  | some cxy =>
    rcases cxy with ⟨c_best, x, y⟩
    obtain ⟨⟨⟨x', y'⟩, _, hf_xy⟩, hmin_le⟩ := minByListM_spec_some hbest
    cases hc : root.cost x' y' with
    | none => simp [hc] at hf_xy
    | some c_open =>
      simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf_xy
      obtain ⟨rfl, rfl, rfl⟩ := hf_xy
      obtain ⟨L, ⟨hL_mem, hneL, hhL, hlL⟩, hcostL, hretL, _⟩ := (hsat.1 x' y' c_open hc).2 []
      have hret_eq : (pqTreeTSPM D T).ret = L := by
        simp only [pqTreeTSPM, TimeM.ret_bind]
        change (match (minByListM pairs fun xy ↦
            (root.cost xy.1 xy.2).map fun c ↦ (c + D xy.2 xy.1, xy)).ret with
          | none => pure root.leaves
          | some (_, (x, y)) => root.recon x y []).ret = L
        rw [hbest]
        simpa using hretL
      rw [hret_eq]
      refine ⟨hL_mem, fun L' hL' ↦ ?_⟩
      have hneL' := hL'.nonempty hT.1
      let x'L := L'.head hneL'
      let y'L := L'.getLast hneL'
      have hpair' : (x'L, y'L) ∈ pairs := by
        simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, hleaves]
        exact ⟨x'L, hL'.mem_leavesList (List.head_mem hneL'),
          y'L, hL'.mem_leavesList (List.getLast_mem hneL'), rfl, rfl⟩
      cases hc' : root.cost x'L y'L with
      | none => exact absurd ⟨hL', hneL', rfl, rfl⟩ (hsat.2 x'L y'L hc' L')
      | some c_open' =>
        have hc'_le : c_open' ≤ openWalkCost D L' :=
          (hsat.1 x'L y'L c_open' hc').1 L' ⟨hL', hneL', rfl, rfl⟩
        have hbest_le : c_open + D y' x' ≤ c_open' + D y'L x'L :=
          hmin_le (x'L, y'L) hpair' (c_open' + D y'L x'L) (x'L, y'L) (by simp [hc'])
        rw [cycleCost_eq_openWalkCost_add D hneL, cycleCost_eq_openWalkCost_add D hneL',
          hhL, hlL, hcostL]
        dsimp only [x'L, y'L] at hbest_le
        omega

/-- Explicit `O(2 ^ d * N ^ 3)` worst-case running time bound for `pqTreeTSPM`
(**Burkard–Deineko–Woeginger 1996**, used in `arXiv:2206.08631`, Theorem 2). -/
theorem pqTreeTSPM_time_le {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {T : PQTree α} (hT : T.Valid) :
    (pqTreeTSPM D T).time ≤ 32 * 2 ^ T.maxDegree * T.leavesList.length ^ 3 := by
  let N := T.leavesList.length
  let d := T.maxDegree
  have hN_pos : 1 ≤ N := hT.1.leavesList_length_pos
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hbuild := buildDPM_time_le_aux D d N T hT.1 le_rfl le_rfl
  have hsc := sumCrossPairs_le_sq T
  have hsat := buildDPM_satisfies D T hT
  unfold pqTreeTSPM
  simp only [TimeM.time_bind, minByListM_time]
  let root := (buildDPM D T).ret
  have hleaves : root.leaves = T.leavesList := buildDPM_leaves D T
  let pairs := root.leaves.flatMap fun x ↦ root.leaves.map (x, ·)
  have hpairs_len : pairs.length = N ^ 2 := by
    simp only [pairs, List.length_flatMap, List.length_map, list_map_const_sum, hleaves, sq]
    rfl
  have hrecon_le :
      (match (minByListM pairs fun xy ↦
          (root.cost xy.1 xy.2).map fun c ↦ (c + D xy.2 xy.1, xy)).ret with
        | none => pure root.leaves
        | some (_, (x, y)) => root.recon x y []).time ≤ 3 * N := by
    cases hbest : (minByListM pairs fun xy ↦
        (root.cost xy.1 xy.2).map fun c ↦ (c + D xy.2 xy.1, xy)).ret with
    | none => simp
    | some cxy =>
      rcases cxy with ⟨_, x, y⟩
      obtain ⟨⟨⟨x', y'⟩, _, hf_xy⟩, _⟩ := minByListM_spec_some hbest
      cases hc : root.cost x' y' with
      | none => simp [hc] at hf_xy
      | some c_open =>
        simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf_xy
        obtain ⟨_, rfl, rfl⟩ := hf_xy
        obtain ⟨_, _, _, _, htime⟩ := (hsat.1 x' y' c_open hc).2 []
        dsimp only [root]
        omega
  have hN_le : N ≤ N ^ 3 := by nlinarith
  have hN2_le : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hbuild_le : (buildDPM D T).time ≤ 21 * 2 ^ d * N ^ 3 := by
    have h1 : 20 * 2 ^ d * N * T.sumCrossPairs ≤ 20 * 2 ^ d * N ^ 3 := by
      calc 20 * 2 ^ d * N * T.sumCrossPairs
        ≤ 20 * 2 ^ d * N * N ^ 2 := Nat.mul_le_mul_left _ hsc
        _ = 20 * 2 ^ d * N ^ 3 := by ring
    nlinarith
  change (buildDPM D T).time + (pairs.length + _) ≤ 32 * 2 ^ d * N ^ 3
  rw [hpairs_len]
  nlinarith

end PQTree

end Papers.arxiv_2206_08631
