module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.EvenCycleFreeCut
public import Papers.arxiv_2202_13727.GreedyCut
public import Papers.arxiv_2202_13727.SubgraphAlg
import Mathlib.Tactic.Linarith

/-!
# Core Subroutines for Sparse Max-Cut Approximation Algorithms

This module provides linear-time `TimeM ℕ` building blocks shared by Theorems 2 and 3 of
`arXiv:2202.13727`:

## Main definitions

* `countCompTwiceEdges` and `isLastCompTree`: `O(n + m)`-time edge-count test distinguishing
  whether the final component `H_{t-1}` of a tree-bipartite decomposition is a tree or a CB graph.
* `mergeSuffixLoop` and `findMaxEvenCycleFreeSuffix`: `O(n + m)`-time backward merge pass
  locating the smallest suffix index `k₀` for which `G[H_{≥ k₀}]` has no even cycles.
* `inducedEdges`, `cutEdgesOf`, and `liftedExtractedEdges`: lifted edge-set characterizations for
  edge-disjoint subgraph decompositions.
* `writeSubColor`, `buildGlueFixed`, and `tryGlueBipartiteAndECF`: `O(n + m)`-time gluing of a
  proper 2-coloring on a connected subgraph `G₁` with Lemma 4 (`solveEvenCycleFreeCut`) on an
  even-cycle-free subgraph `G₂`.

## Main results

* `isLastCompTree_spec` and `findMaxEvenCycleFreeSuffix_spec`.
* `cutSizeBool_induce_eq_add_of_edge_partition`: cut-size and edge-count additivity across
  edge-disjoint extracted subgraphs.
* `tryGlueBipartiteAndECF_spec`: exact soundness, completeness, and `O(n + m)` time bound.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

private theorem vec_get_set_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) :
    (v.set i x)[i] = x := by
  change (v.set i.val x)[i.val] = x
  simp

private theorem vec_get_set_ne {α : Type*} {n : ℕ} (v : Vector α n) {i j : Fin n} (h : j ≠ i)
    (x : α) :
    (v.set i x)[j] = v[j] := by
  change (v.set i.val x)[j.val] = v[j.val]
  have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
  simp [hne]

section LastCompAndMerge

private def countCompNbr {n : ℕ} (compId : Vector ℕ n) (k : ℕ) (acc : ℕ) (w : Fin n) :
    TimeM ℕ ℕ := do
  let cw ← vget compId w
  if cw == k then pure (acc + 1) else pure acc

private def countCompOuter {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (k : ℕ) (acc : ℕ) (u : Fin n) : TimeM ℕ ℕ := do
  let nbrs ← vget adj u
  listFoldM nbrs acc (countCompNbr compId k)

/-- Counts twice the number of edges inside component `k` in `O(|V| + ∑ deg)` ticks. -/
def countCompTwiceEdges {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) (k : ℕ)
    (verts : List (Fin n)) : TimeM ℕ ℕ :=
  listFoldM verts 0 (countCompOuter adj compId k)

/-- Tests whether the last component `H_{t-1}` of a tree-bipartite decomposition is a tree by
comparing `2 * |E(H_{t-1})|` against `2 * (|V(H_{t-1})| - 1)`. -/
def isLastCompTree {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (comps : List (TBDComp n)) : TimeM ℕ Bool := do
  match comps.reverse with
  | [] => pure true
  | lastComp :: _ =>
    TimeM.tick (comps.length + 1)
    let twoE ← countCompTwiceEdges adj compId (comps.length - 1) lastComp.verts
    pure (twoE == 2 * (lastComp.verts.length - 1))

private theorem countCompTwiceEdges_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (compId : Vector ℕ n) (k : ℕ) (verts : List (Fin n)) (hnd : verts.Nodup)
    (hcid : ∀ v : Fin n, compId[v] = k ↔ v ∈ verts) :
    (countCompTwiceEdges A.adj compId k verts).ret =
      2 * (G.induce (verts.toFinset : Set (Fin n))).edgeFinset.card ∧
    (countCompTwiceEdges A.adj compId k verts).time ≤
      2 * (∑ u ∈ verts.toFinset, (A.adj[u]).length) + 3 * verts.length + 1 := by
  have hinner : ∀ (L : List (Fin n)) (acc : ℕ),
      (listFoldM L acc (countCompNbr compId k)).ret =
        acc + (L.filter (fun w => compId[w] == k)).length ∧
      (listFoldM L acc (countCompNbr compId k)).time ≤ 2 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons w ws ih =>
      intro acc
      have hst_r : (countCompNbr compId k acc w).ret =
          if compId[w] == k then acc + 1 else acc := by
        simp only [countCompNbr, vget_bind]
        split_ifs <;> rfl
      have hst_t : (countCompNbr compId k acc w).time ≤ 1 := by
        simp only [countCompNbr, vget_bind]
        split_ifs <;> simp
      have hc_r : (listFoldM (w :: ws) acc (countCompNbr compId k)).ret =
          (listFoldM ws (countCompNbr compId k acc w).ret (countCompNbr compId k)).ret := by
        simp
      have hc_t : (listFoldM (w :: ws) acc (countCompNbr compId k)).time =
          1 + (countCompNbr compId k acc w).time +
            (listFoldM ws (countCompNbr compId k acc w).ret (countCompNbr compId k)).time := by
        simp only [listFoldM_cons_time]; omega
      obtain ⟨ihr, iht⟩ := ih (countCompNbr compId k acc w).ret
      refine ⟨?_, by rw [hc_t, List.length_cons]; omega⟩
      rw [hc_r, ihr, hst_r, List.filter_cons]
      cases hcw : (compId[w] == k) <;> simp [Nat.add_assoc, Nat.add_comm]
  have houter : ∀ (L : List (Fin n)) (acc : ℕ), L.Nodup →
      (listFoldM L acc (countCompOuter A.adj compId k)).ret =
        acc + ∑ u ∈ L.toFinset, ((A.adj[u]).filter (fun w => compId[w] == k)).length ∧
      (listFoldM L acc (countCompOuter A.adj compId k)).time ≤
        2 * (∑ u ∈ L.toFinset, (A.adj[u]).length) + 3 * L.length + 1 := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons u us ih =>
      intro acc hL
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hL
      have hu_not_f : u ∉ us.toFinset := by simpa using hu_not
      have hst_r : (countCompOuter A.adj compId k acc u).ret =
          acc + ((A.adj[u]).filter (fun w => compId[w] == k)).length := by
        simp only [countCompOuter, vget_bind]
        exact (hinner A.adj[u] acc).1
      have hst_t : (countCompOuter A.adj compId k acc u).time ≤ 2 * (A.adj[u]).length + 2 := by
        unfold countCompOuter
        rw [TimeM.time_bind]
        have t1 : (vget A.adj u).time = 1 := rfl
        have t2 := (hinner A.adj[u] acc).2
        change (vget A.adj u).time + (listFoldM A.adj[u] acc (countCompNbr compId k)).time ≤ _
        omega
      have hc_r : (listFoldM (u :: us) acc (countCompOuter A.adj compId k)).ret =
          (listFoldM us (countCompOuter A.adj compId k acc u).ret
            (countCompOuter A.adj compId k)).ret := by simp
      have hc_t : (listFoldM (u :: us) acc (countCompOuter A.adj compId k)).time =
          1 + (countCompOuter A.adj compId k acc u).time +
            (listFoldM us (countCompOuter A.adj compId k acc u).ret
              (countCompOuter A.adj compId k)).time := by
        simp only [listFoldM_cons_time]; omega
      obtain ⟨ihr, iht⟩ := ih (countCompOuter A.adj compId k acc u).ret hus_nd
      refine ⟨?_, ?_⟩
      · rw [hc_r, ihr, hst_r, List.toFinset_cons, Finset.sum_insert hu_not_f]; omega
      · rw [hc_t, List.toFinset_cons, Finset.sum_insert hu_not_f, List.length_cons]; omega
  obtain ⟨hval, htime⟩ := houter verts 0 hnd
  have hdeg_eq : ∀ u : (verts.toFinset : Set (Fin n)),
      ((A.adj[u.1]).filter (fun w => compId[w] == k)).length =
        (G.induce (verts.toFinset : Set (Fin n))).degree u := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnd_f : ((A.adj[u.1]).filter (fun w => compId[w] == k)).Nodup :=
      (A.nodup u.1).filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine Finset.card_bij
      (fun w hw => ⟨w, by
        rw [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hw
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr ((hcid w).mp hw.2))⟩) ?_ ?_ ?_
    · intro w hw
      rw [List.mem_toFinset, List.mem_filter, A.mem_iff] at hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hw.1
    · intro w₁ _ w₂ _ heq
      exact congrArg Subtype.val heq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwv : w.1 ∈ verts := List.mem_toFinset.mp (Finset.mem_coe.mp w.2)
      refine ⟨w.1, ?_, Subtype.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter, A.mem_iff, beq_iff_eq]
      exact ⟨hw, (hcid w.1).mpr hwv⟩
  have hsum_eq :
      (∑ u ∈ verts.toFinset, ((A.adj[u]).filter (fun w => compId[w] == k)).length) =
        2 * (G.induce (verts.toFinset : Set (Fin n))).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    symm
    calc ∑ u : (verts.toFinset : Set (Fin n)), (G.induce (verts.toFinset : Set (Fin n))).degree u
        = ∑ u : (verts.toFinset : Set (Fin n)),
            ((A.adj[u.1]).filter (fun w => compId[w] == k)).length :=
          Finset.sum_congr rfl fun u _ => (hdeg_eq u).symm
      _ = ∑ u ∈ verts.toFinset, ((A.adj[u]).filter (fun w => compId[w] == k)).length :=
          Finset.sum_coe_sort verts.toFinset
            (fun u => ((A.adj[u]).filter (fun w => compId[w] == k)).length)
  exact ⟨by unfold countCompTwiceEdges; rw [hval, Nat.zero_add, hsum_eq], htime⟩

/-- Specification of `isLastCompTree`: distinguishes whether the final component `H_{t-1}` of a
tree-bipartite decomposition is a tree or a CB graph in `O(n + m)` ticks. -/
theorem isLastCompTree_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : AdjList G) (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i) :
    let H := tbdFinsets comps
    let hlast : H.length - 1 < H.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil htbd.ne_nil) Nat.one_pos
    ((isLastCompTree A.adj compId comps).ret = true ↔
      (G.induce (H[H.length - 1]'hlast : Set (Fin n))).IsTree) ∧
    ((isLastCompTree A.adj compId comps).ret = false ↔
      IsCBGraph (G.induce (H[H.length - 1]'hlast : Set (Fin n)))) ∧
    (isLastCompTree A.adj compId comps).time ≤ 2 * adjListSize A.adj + 4 * n + 5 := by
  classical
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hne_comps : comps ≠ [] := fun h => by
    have h0 : H.length = 0 := by rw [hlenH, h]; rfl
    exact htbd.ne_nil (List.eq_nil_of_length_eq_zero h0)
  have hpos : 0 < comps.length := List.length_pos_of_ne_nil hne_comps
  have hlast_c : comps.length - 1 < comps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_H : H.length - 1 < H.length := by omega
  have hrev_ne : comps.reverse ≠ [] := by simpa using hne_comps
  cases hrev : comps.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons lastComp restRev =>
    have hlast_eq : lastComp = comps[comps.length - 1]'hlast_c := by
      have h1 : (comps.reverse)[0]'(by rw [hrev]; exact Nat.zero_lt_succ _) = lastComp := by
        simp [hrev]
      rw [← h1, List.getElem_reverse]
      rfl
    have hmem_last : lastComp ∈ comps := hlast_eq ▸ List.getElem_mem hlast_c
    obtain ⟨hlast_nd, hlast_ne⟩ := hnd lastComp hmem_last
    have hHlast_eq : H[H.length - 1]'hlast_H = lastComp.verts.toFinset := by
      rw [tbdFinsets_getElem]
      have hidx : H.length - 1 = comps.length - 1 := by omega
      simp only [hlast_eq, hidx]
    have hcid_last : ∀ v : Fin n, compId[v] = comps.length - 1 ↔ v ∈ lastComp.verts := by
      intro v
      constructor
      · intro hv
        obtain ⟨S, hS, hvS⟩ := htbd.cover v
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hS
        have hj_c : j < comps.length := by omega
        have hvj : v ∈ (comps[j]'hj_c).verts := by
          rw [tbdFinsets_getElem] at hvS
          exact List.mem_toFinset.mp hvS
        have hcj : compId[v] = j := hcid j hj_c v hvj
        have hjeq : j = comps.length - 1 := by omega
        subst hjeq
        rwa [hlast_eq]
      · intro hv
        exact hcid (comps.length - 1) hlast_c v (hlast_eq ▸ hv)
    obtain ⟨hcnt_val, hcnt_t⟩ :=
      countCompTwiceEdges_spec A compId (comps.length - 1) lastComp.verts hlast_nd hcid_last
    have hret_eq : (isLastCompTree A.adj compId comps).ret =
        ((countCompTwiceEdges A.adj compId (comps.length - 1) lastComp.verts).ret ==
          2 * (lastComp.verts.length - 1)) := by
      simp [isLastCompTree, hrev]
    have ht_eq : (isLastCompTree A.adj compId comps).time =
        (comps.length + 1) +
          (countCompTwiceEdges A.adj compId (comps.length - 1) lastComp.verts).time := by
      simp only [isLastCompTree, hrev, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]; omega
    have hcard_last : lastComp.verts.toFinset.card = lastComp.verts.length :=
      List.toFinset_card_of_nodup hlast_nd
    have hcard_pos : 1 ≤ lastComp.verts.length := List.length_pos_of_ne_nil hlast_ne
    have hcard_le : lastComp.verts.length ≤ n := by
      rw [← hcard_last]
      simpa using Finset.card_le_univ lastComp.verts.toFinset
    have hcomps_le : comps.length ≤ n := by
      let pick : Fin comps.length → Fin n := fun i =>
        (htbd.nonempty_parts (H[i.val]'(by omega)) (List.getElem_mem _)).choose
      have hinj : Function.Injective pick := by
        intro i j hij
        have hi_m : pick i ∈ H[i.val]'(by omega) :=
          (htbd.nonempty_parts (H[i.val]'(by omega)) (List.getElem_mem _)).choose_spec
        have hj_m : pick j ∈ H[j.val]'(by omega) :=
          (htbd.nonempty_parts (H[j.val]'(by omega)) (List.getElem_mem _)).choose_spec
        by_contra hne
        exact Finset.disjoint_left.mp
          (htbd.disjoint_getElem (by omega) (by omega) (fun h => hne (Fin.ext h)))
          hi_m (hij ▸ hj_m)
      simpa using Fintype.card_le_of_injective pick hinj
    have hsum_le : (∑ u ∈ lastComp.verts.toFinset, (A.adj[u]).length) ≤ adjListSize A.adj :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hnot_both : ∀ hcb : IsCBGraph (G.induce (H[H.length - 1]'hlast_H : Set (Fin n))),
        ¬ (G.induce (H[H.length - 1]'hlast_H : Set (Fin n))).IsTree := by
      intro hcb htr
      obtain ⟨u, p, hp⟩ := hasCycle_iff.mp (isCBGraph_iff.mp hcb).2.2
      exact htr.2 p hp
    have hcv : Fintype.card (H[H.length - 1]'hlast_H : Set (Fin n)) = lastComp.verts.length := by
      rw [hHlast_eq]
      simpa [hcard_last] using Fintype.card_coe lastComp.verts.toFinset
    have htree_iff : (isLastCompTree A.adj compId comps).ret = true ↔
        (G.induce (H[H.length - 1]'hlast_H : Set (Fin n))).IsTree := by
      rw [hret_eq, hcnt_val, beq_iff_eq, ← hHlast_eq]
      rcases htbd.last_cb_or_tree with hcb | htr
      · constructor
        · intro heq
          exfalso
          have hge := card_le_card_edgeFinset_of_connected_hasCycle
            (isCBGraph_iff.mp hcb).1 (isCBGraph_iff.mp hcb).2.2
          rw [hcv] at hge
          omega
        · intro htr; exact absurd htr (hnot_both hcb)
      · constructor
        · intro _; exact htr
        · intro _
          have hc := htr.card_edgeFinset
          rw [hcv] at hc
          omega
    have hcb_iff : (isLastCompTree A.adj compId comps).ret = false ↔
        IsCBGraph (G.induce (H[H.length - 1]'hlast_H : Set (Fin n))) := by
      rcases htbd.last_cb_or_tree with hcb | htr
      · have hf : (isLastCompTree A.adj compId comps).ret = false := by
          cases h : (isLastCompTree A.adj compId comps).ret with
          | false => rfl
          | true => exact absurd (htree_iff.mp h) (hnot_both hcb)
        exact ⟨fun _ => hcb, fun _ => hf⟩
      · have ht : (isLastCompTree A.adj compId comps).ret = true := htree_iff.mpr htr
        exact ⟨(fun hf => by rw [ht] at hf; cases hf), fun hcb => absurd htr (hnot_both hcb)⟩
    exact ⟨htree_iff, hcb_iff, by omega⟩

/-- Backward suffix-merging loop scanning `comps` from `t - 2` down to `0` while the next
component is an IOC tree with exactly `2` cross-edges to the current suffix. -/
def mergeSuffixLoop {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n) :
    List (TBDComp n) → ℕ → TimeM ℕ ℕ
  | [], k => pure k
  | c :: cs, k => do
    TimeM.tick 1
    if c.isIOC then
      let cross ← findCrossEdges adj compId (k - 1) c.verts
      if cross.length == 2 then
        mergeSuffixLoop adj compId cs (k - 1)
      else pure k
    else pure k

/-- Finds the smallest suffix index `k₀ < comps.length` such that `G[H_{≥ k₀}]` has no even
cycles (assuming the final component `H_{t-1}` is a tree). -/
def findMaxEvenCycleFreeSuffix {n : ℕ} (adj : Vector (List (Fin n)) n) (compId : Vector ℕ n)
    (comps : List (TBDComp n)) : TimeM ℕ ℕ := do
  TimeM.tick (comps.length + 1)
  match comps.reverse with
  | [] => pure 0
  | _ :: revInit => mergeSuffixLoop adj compId revInit (comps.length - 1)

private theorem cross_length_eq_card_edgesBetween {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {cross : List (Fin n × Fin n)} (hnd : cross.Nodup)
    (hmem : ∀ p : Fin n × Fin n, p ∈ cross ↔ p.1 ∈ S ∧ G.Adj p.1 p.2 ∧ p.2 ∈ T) :
    cross.length = (edgesBetween G S T).card := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := (hmem p).mp (List.mem_toFinset.mp hp)
    exact mem_edgesBetween.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h2, p.1, h1, p.2, h3, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨h1a, _, h1b⟩ := (hmem p₁).mp (List.mem_toFinset.mp hp₁)
    obtain ⟨h2a, _, h2b⟩ := (hmem p₂).mp (List.mem_toFinset.mp hp₂)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact absurd (ha ▸ h1a) (Finset.disjoint_right.mp hdisj h2b)
  · intro e he
    obtain ⟨hedge, x, hx, y, hy, rfl⟩ := mem_edgesBetween.mp he
    refine ⟨(x, y), List.mem_toFinset.mpr ((hmem (x, y)).mpr
      ⟨hx, SimpleGraph.mem_edgeFinset.mp hedge, hy⟩), rfl⟩

/-- Specification of `findMaxEvenCycleFreeSuffix`: when the final component `H_{t-1}` is a tree,
returns `k₀ < comps.length` such that `G[H_{≥ k₀}]` has no even cycles and (if `k₀ > 0`)
`G[H_{≥ k₀ - 1}]` contains an even cycle, in `O(n + m)` ticks. -/
theorem findMaxEvenCycleFreeSuffix_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : AdjList G) (comps : List (TBDComp n)) (compId : Vector ℕ n)
    (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ [])
    (hioc_iff : ∀ (i : ℕ) (hi : i < comps.length),
      (comps[i]'hi).isIOC = true ↔
        IsIOCTree G (tbdFinsets comps) i (by rw [tbdFinsets_length]; exact hi))
    (hcid : ∀ (i : ℕ) (hi : i < comps.length) (v : Fin n),
      v ∈ (comps[i]'hi).verts → compId[v] = i)
    (hlast_tree : (G.induce
      ((tbdFinsets comps)[(tbdFinsets comps).length - 1]'(Nat.sub_lt
        (List.length_pos_of_ne_nil htbd.ne_nil) Nat.one_pos) : Set (Fin n))).IsTree) :
    let H := tbdFinsets comps
    let k₀ := (findMaxEvenCycleFreeSuffix A.adj compId comps).ret
    k₀ < comps.length ∧
    ¬ HasEvenCycle (G.induce (suffixVerts H k₀ : Set (Fin n))) ∧
    (0 < k₀ → HasEvenCycle (G.induce (suffixVerts H (k₀ - 1) : Set (Fin n)))) ∧
    (findMaxEvenCycleFreeSuffix A.adj compId comps).time ≤ 2 * adjListSize A.adj + 6 * n + 3 := by
  classical
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  have hne_comps : comps ≠ [] := fun h => by
    have h0 : H.length = 0 := by rw [hlenH, h]; rfl
    exact htbd.ne_nil (List.eq_nil_of_length_eq_zero h0)
  have hpos : 0 < comps.length := List.length_pos_of_ne_nil hne_comps
  have hcid_iff : ∀ (i : ℕ) (v : Fin n), i < compId[v] ↔ v ∈ strictSuffixVerts H i := by
    intro i v
    obtain ⟨S, hS, hvS⟩ := htbd.cover v
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hS
    have hj_c : j < comps.length := by omega
    have hvj : v ∈ (comps[j]'hj_c).verts := by
      rw [tbdFinsets_getElem] at hvS
      exact List.mem_toFinset.mp hvS
    have hcj : compId[v] = j := hcid j hj_c v hvj
    rw [hcj, mem_strictSuffixVerts]
    constructor
    · intro hij; exact ⟨j, hij, hj, hvS⟩
    · rintro ⟨j', hij', hj', hvj'⟩
      have hjeq : j = j' := by
        by_contra hne
        exact Finset.disjoint_left.mp (htbd.disjoint_getElem hj hj' hne) hvS hvj'
      omega
  have hloop : ∀ (L : List (TBDComp n)) (k : ℕ)
      (hk : k < comps.length) (hlen : L.length = k),
      (∀ (j : ℕ) (hj : j < k), L[j]'(by omega) = comps[k - 1 - j]'(by omega)) →
      ¬ HasEvenCycle (G.induce (suffixVerts H k : Set (Fin n))) →
      let res := (mergeSuffixLoop A.adj compId L k).ret
      res < comps.length ∧
      ¬ HasEvenCycle (G.induce (suffixVerts H res : Set (Fin n))) ∧
      (0 < res → HasEvenCycle (G.induce (suffixVerts H (res - 1) : Set (Fin n)))) ∧
      (mergeSuffixLoop A.adj compId L k).time ≤
        2 * (L.map fun c => ∑ u ∈ c.verts.toFinset, (A.adj[u]).length).sum +
        3 * (L.map fun c => c.verts.length).sum + 2 * L.length := by
    intro L
    induction L with
    | nil =>
      intro k hk hlen _ hno
      have hk0 : k = 0 := by simpa using hlen.symm
      subst hk0
      exact ⟨hk, hno, fun h => by simp [mergeSuffixLoop] at h, by simp [mergeSuffixLoop]⟩
    | cons c cs ih =>
      intro k hk hlen hget hno
      have hk_pos : 0 < k := by simp only [List.length_cons] at hlen; omega
      have hk1 : k - 1 < comps.length := by omega
      have hc_eq : c = comps[k - 1]'hk1 := by
        have := hget 0 hk_pos
        simpa using this
      have hcs_get : ∀ (j : ℕ) (hj : j < k - 1),
          cs[j]'(by simp only [List.length_cons] at hlen; omega) =
            comps[k - 1 - 1 - j]'(by omega) := by
        intro j hj
        have h1 := hget (j + 1) (by omega)
        have hidx : k - 1 - (j + 1) = k - 1 - 1 - j := by omega
        simpa [hidx] using h1
      have hc_nd : c.verts.Nodup := (hnd c (hc_eq ▸ List.getElem_mem hk1)).1
      have hH_k1 : H[k - 1]'(by omega) = c.verts.toFinset := by
        rw [tbdFinsets_getElem, hc_eq]
      cases hioc_b : c.isIOC with
      | false =>
        have hret : (mergeSuffixLoop A.adj compId (c :: cs) k).ret = k := by
          simp [mergeSuffixLoop, hioc_b]
        have htm : (mergeSuffixLoop A.adj compId (c :: cs) k).time = 1 := by
          simp [mergeSuffixLoop, hioc_b]
        have hcb : IsCBGraph (G.induce (H[k - 1]'(by omega) : Set (Fin n))) := by
          rcases htbd.init_ioc_or_cb (k - 1) (by omega) with hioc | hcb
          · exfalso
            have ht := (hioc_iff (k - 1) hk1).mpr hioc
            rw [← hc_eq, hioc_b] at ht; cases ht
          · exact hcb
        have heven : HasEvenCycle (G.induce (suffixVerts H (k - 1) : Set (Fin n))) := by
          have hsub : (H[k - 1]'(by omega) : Set (Fin n)) ⊆
              (suffixVerts H (k - 1) : Set (Fin n)) := by
            intro x hx
            rw [Finset.mem_coe, suffixVerts_eq_union (by omega)]
            exact Finset.mem_union_left _ (Finset.mem_coe.mp hx)
          exact hasEvenCycle_induce_mono hsub hcb.hasEvenCycle
        dsimp only
        rw [hret, htm]
        exact ⟨hk, hno, fun _ => heven, by simp; omega⟩
      | true =>
        have hioc_k1 : IsIOCTree G H (k - 1) (by omega) :=
          (hioc_iff (k - 1) hk1).mp (hc_eq ▸ hioc_b)
        obtain ⟨hcr_nd, hcr_mem, hcr_t⟩ := findCrossEdges_spec A compId (k - 1) c.verts hc_nd
        set cross := (findCrossEdges A.adj compId (k - 1) c.verts).ret
        have hsuf_eq : strictSuffixVerts H (k - 1) = suffixVerts H k := by
          rw [strictSuffixVerts_eq]; congr 1; omega
        have hdisj : Disjoint (H[k - 1]'(by omega)) (suffixVerts H k) := by
          rw [← hsuf_eq]; exact htbd.disjoint_strictSuffixVerts (by omega)
        have hcr_len :
            cross.length = (edgesBetween G (H[k - 1]'(by omega)) (suffixVerts H k)).card :=
          cross_length_eq_card_edgesBetween hdisj hcr_nd fun p => by
            rw [hcr_mem p, hcid_iff (k - 1) p.2, hsuf_eq, hH_k1, List.mem_toFinset]
        have hmerge_iff :=
          htbd.not_hasEvenCycle_merge_iff hk_pos (by omega) hno hioc_k1
        by_cases hlen2 : cross.length = 2
        · have hbeq2 : (cross.length == 2) = true := beq_iff_eq.mpr hlen2
          have hno_prev : ¬ HasEvenCycle (G.induce (suffixVerts H (k - 1) : Set (Fin n))) :=
            hmerge_iff.mpr (by rw [← hcr_len, hlen2])
          obtain ⟨ih1, ih2, ih3, iht⟩ :=
            ih (k - 1) hk1 (by simp only [List.length_cons] at hlen; omega) hcs_get hno_prev
          have hret : (mergeSuffixLoop A.adj compId (c :: cs) k).ret =
              (mergeSuffixLoop A.adj compId cs (k - 1)).ret := by
            simp only [mergeSuffixLoop, hioc_b, ↓reduceIte, TimeM.ret_bind]
            change (if cross.length == 2 then
                mergeSuffixLoop A.adj compId cs (k - 1) else pure k).ret = _
            rw [hbeq2]; rfl
          have htm : (mergeSuffixLoop A.adj compId (c :: cs) k).time =
              1 + (findCrossEdges A.adj compId (k - 1) c.verts).time +
                (mergeSuffixLoop A.adj compId cs (k - 1)).time := by
            simp only [mergeSuffixLoop, hioc_b, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
            change 1 + ((findCrossEdges A.adj compId (k - 1) c.verts).time +
              (if cross.length == 2 then
                mergeSuffixLoop A.adj compId cs (k - 1) else pure k).time) = _
            rw [hbeq2]; simp; omega
          dsimp only
          rw [hret, htm]
          refine ⟨ih1, ih2, ih3, ?_⟩
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
        · have hbeq2 : (cross.length == 2) = false := beq_false_of_ne hlen2
          have hret : (mergeSuffixLoop A.adj compId (c :: cs) k).ret = k := by
            simp only [mergeSuffixLoop, hioc_b, ↓reduceIte, TimeM.ret_bind]
            change (if cross.length == 2 then
                mergeSuffixLoop A.adj compId cs (k - 1) else pure k).ret = _
            rw [hbeq2]; rfl
          have htm : (mergeSuffixLoop A.adj compId (c :: cs) k).time =
              1 + (findCrossEdges A.adj compId (k - 1) c.verts).time := by
            simp only [mergeSuffixLoop, hioc_b, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
            change 1 + ((findCrossEdges A.adj compId (k - 1) c.verts).time +
              (if cross.length == 2 then
                mergeSuffixLoop A.adj compId cs (k - 1) else pure k).time) = _
            rw [hbeq2]; simp
          have heven : HasEvenCycle (G.induce (suffixVerts H (k - 1) : Set (Fin n))) := by
            by_contra hno_prev
            exact hlen2 (by rw [hcr_len]; exact hmerge_iff.mp hno_prev)
          dsimp only
          rw [hret, htm]
          refine ⟨hk, hno, fun _ => heven, ?_⟩
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
  have hrev_ne : comps.reverse ≠ [] := by simpa using hne_comps
  cases hrev : comps.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons lastComp revInit =>
    have hlen_init : revInit.length = comps.length - 1 := by
      have := congrArg List.length hrev
      simp only [List.length_reverse, List.length_cons] at this
      omega
    have hget_init : ∀ (j : ℕ) (hj : j < comps.length - 1),
        revInit[j]'(by omega) = comps[comps.length - 1 - 1 - j]'(by omega) := by
      intro j hj
      have h1 : (comps.reverse)[j + 1]'(by rw [hrev, List.length_cons]; omega) =
          revInit[j]'(by omega) := by simp [hrev]
      rw [← h1, List.getElem_reverse]
      congr 1; omega
    have hno_last : ¬ HasEvenCycle (G.induce (suffixVerts H (comps.length - 1) : Set (Fin n))) := by
      have hsuf : suffixVerts H (comps.length - 1) = H[H.length - 1]'(by omega) := by
        rw [suffixVerts_eq_union (by omega), strictSuffixVerts_eq,
          suffixVerts_of_length_le (by omega), Finset.union_empty]
        congr 1; omega
      rw [hsuf]
      intro hev
      obtain ⟨u, p, hp_cyc, _⟩ := hasEvenCycle_iff.mp hev
      exact hlast_tree.2 p hp_cyc
    obtain ⟨h1, h2, h3, ht_loop⟩ := hloop revInit (comps.length - 1)
      (Nat.sub_lt hpos Nat.one_pos) hlen_init hget_init hno_last
    have hpw_comps : comps.Pairwise fun c₁ c₂ =>
        Disjoint c₁.verts.toFinset c₂.verts.toFinset := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have h1' : H[i]'(by omega) = (comps[i]'hi).verts.toFinset := tbdFinsets_getElem comps i _
      have h2' : H[j]'(by omega) = (comps[j]'hj).verts.toFinset := tbdFinsets_getElem comps j _
      rw [← h1', ← h2']
      exact htbd.disjoint_getElem (by omega) (by omega) (Nat.ne_of_lt hij)
    have hpw_init : revInit.Pairwise fun c₁ c₂ =>
        Disjoint c₁.verts.toFinset c₂.verts.toFinset := by
      have hpw_rev : comps.reverse.Pairwise fun c₁ c₂ =>
          Disjoint c₁.verts.toFinset c₂.verts.toFinset :=
        List.pairwise_reverse.mpr (hpw_comps.imp fun h => h.symm)
      rw [hrev] at hpw_rev
      exact (List.pairwise_cons.mp hpw_rev).2
    have hsum_disj : ∀ (L : List (TBDComp n)) (f : Fin n → ℕ),
        L.Pairwise (fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset) →
        (L.map fun c => ∑ u ∈ c.verts.toFinset, f u).sum ≤ ∑ u : Fin n, f u := by
      intro L f
      suffices h : ∀ (L : List (TBDComp n)),
          L.Pairwise (fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset) →
          (L.map fun c => ∑ u ∈ c.verts.toFinset, f u).sum =
            ∑ u ∈ L.foldr (fun c acc => c.verts.toFinset ∪ acc) (∅ : Finset (Fin n)), f u by
        intro hpw
        rw [h L hpw]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      intro L'
      induction L' with
      | nil => intro _; simp
      | cons c cs ihc =>
        intro hpw
        obtain ⟨hd, hpw'⟩ := List.pairwise_cons.mp hpw
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        rw [ihc hpw']
        have hdisj_u : Disjoint c.verts.toFinset
            (cs.foldr (fun d acc => d.verts.toFinset ∪ acc) (∅ : Finset (Fin n))) := by
          rw [Finset.disjoint_left]
          intro x hxc hxcs
          have hmem_fold : ∀ (M : List (TBDComp n)),
              x ∈ M.foldr (fun d acc => d.verts.toFinset ∪ acc) (∅ : Finset (Fin n)) →
              ∃ d ∈ M, x ∈ d.verts.toFinset := by
            intro M
            induction M with
            | nil => simp
            | cons d ds ihd =>
              intro hm
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact ⟨d, List.mem_cons_self, h1⟩
              · obtain ⟨d', hd', hx'⟩ := ihd h2
                exact ⟨d', List.mem_cons_of_mem d hd', hx'⟩
          obtain ⟨d, hdM, hxd⟩ := hmem_fold cs hxcs
          exact Finset.disjoint_left.mp (hd d hdM) hxc hxd
        rw [Finset.sum_union hdisj_u]
    have hdeg_le : (revInit.map fun c => ∑ u ∈ c.verts.toFinset, (A.adj[u]).length).sum ≤
        adjListSize A.adj :=
      hsum_disj revInit (fun u => (A.adj[u]).length) hpw_init
    have hlen_le : (revInit.map fun c => c.verts.length).sum ≤ n := by
      have h1_eq : (revInit.map fun c => c.verts.length) =
          (revInit.map fun c => ∑ _ ∈ c.verts.toFinset, 1) := by
        refine List.map_congr_left fun c hc => ?_
        have hcm : c ∈ comps := by
          have : c ∈ comps.reverse := hrev ▸ List.mem_cons_of_mem lastComp hc
          exact List.mem_reverse.mp this
        simp [List.toFinset_card_of_nodup (hnd c hcm).1]
      rw [h1_eq]
      have hle := hsum_disj revInit (fun _ => 1) hpw_init
      simpa using hle
    have hcomps_le : comps.length ≤ n := by
      let pick : Fin comps.length → Fin n := fun i =>
        (htbd.nonempty_parts (H[i.val]'(by omega)) (List.getElem_mem _)).choose
      have hinj : Function.Injective pick := by
        intro i j hij
        have hi_m : pick i ∈ H[i.val]'(by omega) :=
          (htbd.nonempty_parts (H[i.val]'(by omega)) (List.getElem_mem _)).choose_spec
        have hj_m : pick j ∈ H[j.val]'(by omega) :=
          (htbd.nonempty_parts (H[j.val]'(by omega)) (List.getElem_mem _)).choose_spec
        by_contra hne
        exact Finset.disjoint_left.mp
          (htbd.disjoint_getElem (by omega) (by omega) (fun h => hne (Fin.ext h)))
          hi_m (hij ▸ hj_m)
      simpa using Fintype.card_le_of_injective pick hinj
    have hret_f : (findMaxEvenCycleFreeSuffix A.adj compId comps).ret =
        (mergeSuffixLoop A.adj compId revInit (comps.length - 1)).ret := by
      simp [findMaxEvenCycleFreeSuffix, hrev]
    have ht_f : (findMaxEvenCycleFreeSuffix A.adj compId comps).time =
        (comps.length + 1) + (mergeSuffixLoop A.adj compId revInit (comps.length - 1)).time := by
      simp only [findMaxEvenCycleFreeSuffix, hrev, TimeM.time_bind, TimeM.time_tick]
    dsimp only
    rw [hret_f, ht_f]
    exact ⟨h1, h2, h3, by omega⟩

end LastCompAndMerge

section EdgePartitionAndIso

/-- Edges of `G` with both endpoints in `V'`. -/
def inducedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V' : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ V'

/-- Membership characterization for `inducedEdges`. -/
theorem mem_inducedEdges_mk {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {V' : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ inducedEdges G V' ↔ G.Adj a b ∧ a ∈ V' ∧ b ∈ V' := by
  simp only [inducedEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hab, h⟩
    exact ⟨hab, h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)⟩
  · rintro ⟨hab, ha, hb⟩
    refine ⟨hab, fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    exact hv.elim (· ▸ ha) (· ▸ hb)

/-- Subset of `Eset` consisting of edges whose endpoints receive distinct colors under `c`. -/
def cutEdgesOf {n : ℕ} (Eset : Finset (Sym2 (Fin n))) (c : Fin n → Bool) :
    Finset (Sym2 (Fin n)) :=
  Eset.filter fun e =>
    (e.lift ⟨fun u v => decide (c u ≠ c v), fun u v => by simp [ne_comm]⟩) = true

/-- Lifted edge set of a masked extracted graph inside `Sym2 (Fin n)`. -/
def liftedExtractedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (keepE : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, G.Adj u v → keepE u v = keepE v u)
    (E : ExtractedGraph n) : Finset (Sym2 (Fin n)) :=
  (maskedSimpleGraph G keepE hsym E).edgeFinset.image (Sym2.map fun i : Fin E.k => E.toOrig[i])

/-- Membership characterization for `liftedExtractedEdges`. -/
theorem mem_liftedExtractedEdges_mk {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {keepE : Fin n → Fin n → Bool}
    {hsym : ∀ u v : Fin n, G.Adj u v → keepE u v = keepE v u}
    {E : ExtractedGraph n} {a b : Fin n} :
    s(a, b) ∈ liftedExtractedEdges G keepE hsym E ↔
      G.Adj a b ∧ keepE a b = true ∧ (∃ i : Fin E.k, E.toOrig[i] = a) ∧
        (∃ j : Fin E.k, E.toOrig[j] = b) := by
  simp only [liftedExtractedEdges, Finset.mem_image, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e, he, heq⟩
    refine Sym2.ind (fun i j hij hmap => ?_) e he heq
    have hij' : G.Adj E.toOrig[i] E.toOrig[j] ∧ keepE E.toOrig[i] E.toOrig[j] = true :=
      maskedSimpleGraph_adj.mp hij
    change s(E.toOrig[i], E.toOrig[j]) = s(a, b) at hmap
    rw [Sym2.eq_iff] at hmap
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hij'.1, hij'.2, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · exact ⟨hij'.1.symm, by rw [← hsym _ _ hij'.1]; exact hij'.2, ⟨j, rfl⟩, ⟨i, rfl⟩⟩
  · rintro ⟨hab, hk, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨s(i, j), maskedSimpleGraph_adj.mpr ⟨hab, hk⟩, rfl⟩

/-- Induced-subgraph edge count equals `(inducedEdges G V').card`. -/
theorem card_inducedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V' : Finset (Fin n)) :
    (G.induce (V' : Set (Fin n))).edgeFinset.card = (inducedEdges G V').card := by
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    exact mem_inducedEdges_mk.mpr ⟨SimpleGraph.mem_edgeFinset.mp hab,
      Finset.mem_coe.mp a.2, Finset.mem_coe.mp b.2⟩
  · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    obtain ⟨h1, h2, h3⟩ := mem_inducedEdges_mk.mp hab
    exact ⟨s(⟨a, Finset.mem_coe.mpr h2⟩, ⟨b, Finset.mem_coe.mpr h3⟩),
      SimpleGraph.mem_edgeFinset.mpr h1, rfl⟩

/-- Induced-subgraph cut size equals `(cutEdgesOf (inducedEdges G V') c).card`. -/
theorem cutSizeBool_induce_eq_card_cutEdgesOf {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (V' : Finset (Fin n)) (c : Fin n → Bool) :
    cutSizeBool (G.induce (V' : Set (Fin n))) (fun z => c z.1) =
      (cutEdgesOf (inducedEdges G V') c).card := by
  rw [cutSizeBool_eq_card_filter]
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hab
    change s(a.1, b.1) ∈ cutEdgesOf (inducedEdges G V') c
    simp only [cutEdgesOf, Finset.mem_filter, mem_inducedEdges_mk]
    exact ⟨⟨hab.1, Finset.mem_coe.mp a.2, Finset.mem_coe.mp b.2⟩, hab.2⟩
  · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    simp only [cutEdgesOf, Finset.mem_filter, mem_inducedEdges_mk] at hab
    refine ⟨s(⟨a, Finset.mem_coe.mpr hab.1.2.1⟩, ⟨b, Finset.mem_coe.mpr hab.1.2.2⟩), ?_, rfl⟩
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hab.1.1, hab.2⟩

/-- Masked-subgraph edge count equals `(liftedExtractedEdges G keepE hsym E).card`. -/
theorem card_liftedExtractedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (keepE : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, G.Adj u v → keepE u v = keepE v u)
    (E : ExtractedGraph n) (hinj : Function.Injective (fun i : Fin E.k => E.toOrig[i])) :
    (maskedSimpleGraph G keepE hsym E).edgeFinset.card =
      (liftedExtractedEdges G keepE hsym E).card :=
  (Finset.card_image_of_injective _ (Sym2.map.injective hinj)).symm

/-- Masked-subgraph cut size equals `(cutEdgesOf (liftedExtractedEdges ...) c).card`. -/
theorem cutSizeBool_masked_eq_card_cutEdgesOf {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (keepE : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, G.Adj u v → keepE u v = keepE v u)
    (E : ExtractedGraph n) (hinj : Function.Injective (fun i : Fin E.k => E.toOrig[i]))
    (c : Fin n → Bool) :
    cutSizeBool (maskedSimpleGraph G keepE hsym E) (fun i => c E.toOrig[i]) =
      (cutEdgesOf (liftedExtractedEdges G keepE hsym E) c).card := by
  rw [cutSizeBool_eq_card_filter]
  refine Finset.card_bij (fun e _ => Sym2.map (fun i : Fin E.k => E.toOrig[i]) e) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun i j hij => ?_) e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hij
    change s(E.toOrig[i], E.toOrig[j]) ∈ cutEdgesOf (liftedExtractedEdges G keepE hsym E) c
    simp only [cutEdgesOf, Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hij.1, rfl⟩, hij.2⟩
  · intro _ _ _ _ h; exact Sym2.map.injective hinj h
  · intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    simp only [cutEdgesOf, Finset.mem_filter, mem_liftedExtractedEdges_mk] at hab
    obtain ⟨⟨hadj, hke, ⟨i, rfl⟩, ⟨j, rfl⟩⟩, hcut⟩ := hab
    refine ⟨s(i, j), ?_, rfl⟩
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨maskedSimpleGraph_adj.mpr ⟨hadj, hke⟩, hcut⟩

/-- Edge-count and cut-size additivity across an edge-disjoint partition of `G[V']` into two
masked extracted subgraphs `E₁` and `E₂`. -/
theorem cutSizeBool_induce_eq_add_of_edge_partition {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (V' : Finset (Fin n))
    {k₁ k₂ : Fin n → Fin n → Bool}
    {hsym₁ : ∀ u v : Fin n, G.Adj u v → k₁ u v = k₁ v u}
    {hsym₂ : ∀ u v : Fin n, G.Adj u v → k₂ u v = k₂ v u}
    {E₁ E₂ : ExtractedGraph n}
    (hinj₁ : Function.Injective (fun i : Fin E₁.k => E₁.toOrig[i]))
    (hinj₂ : Function.Injective (fun j : Fin E₂.k => E₂.toOrig[j]))
    (hdisj : Disjoint (liftedExtractedEdges G k₁ hsym₁ E₁) (liftedExtractedEdges G k₂ hsym₂ E₂))
    (hpart : inducedEdges G V' =
      liftedExtractedEdges G k₁ hsym₁ E₁ ∪ liftedExtractedEdges G k₂ hsym₂ E₂) :
    (G.induce (V' : Set (Fin n))).edgeFinset.card =
      (maskedSimpleGraph G k₁ hsym₁ E₁).edgeFinset.card +
        (maskedSimpleGraph G k₂ hsym₂ E₂).edgeFinset.card ∧
    ∀ c : Fin n → Bool,
      cutSizeBool (G.induce (V' : Set (Fin n))) (fun z => c z.1) =
        cutSizeBool (maskedSimpleGraph G k₁ hsym₁ E₁) (fun i => c E₁.toOrig[i]) +
          cutSizeBool (maskedSimpleGraph G k₂ hsym₂ E₂) (fun j => c E₂.toOrig[j]) := by
  refine ⟨?_, fun c => ?_⟩
  · rw [card_inducedEdges, hpart, Finset.card_union_of_disjoint hdisj,
      card_liftedExtractedEdges _ _ _ _ hinj₁, card_liftedExtractedEdges _ _ _ _ hinj₂]
  · rw [cutSizeBool_induce_eq_card_cutEdgesOf, cutSizeBool_masked_eq_card_cutEdgesOf _ _ _ _ hinj₁,
      cutSizeBool_masked_eq_card_cutEdgesOf _ _ _ _ hinj₂, hpart]
    have hcu : cutEdgesOf
        (liftedExtractedEdges G k₁ hsym₁ E₁ ∪ liftedExtractedEdges G k₂ hsym₂ E₂) c =
        cutEdgesOf (liftedExtractedEdges G k₁ hsym₁ E₁) c ∪
          cutEdgesOf (liftedExtractedEdges G k₂ hsym₂ E₂) c := by
      simp [cutEdgesOf, Finset.filter_union]
    have hdisj_c : Disjoint (cutEdgesOf (liftedExtractedEdges G k₁ hsym₁ E₁) c)
        (cutEdgesOf (liftedExtractedEdges G k₂ hsym₂ E₂) c) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hcu, Finset.card_union_of_disjoint hdisj_c]

/-- Graph isomorphism between a full-edge masked extraction of `S` and `G.induce (S : Set _)`. -/
noncomputable def extractedIsoInduce {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {E : ExtractedGraph n}
    (hinj : Function.Injective (fun i : Fin E.k => E.toOrig[i]))
    (hsurj : ∀ v : Fin n, (∃ i : Fin E.k, E.toOrig[i] = v) ↔ v ∈ S) :
    maskedSimpleGraph G (fun _ _ => true) (fun _ _ _ => rfl) E ≃g
      G.induce (S : Set (Fin n)) where
  toFun i := ⟨E.toOrig[i], Finset.mem_coe.mpr ((hsurj E.toOrig[i]).mp ⟨i, rfl⟩)⟩
  invFun v := ((hsurj v.1).mpr (Finset.mem_coe.mp v.2)).choose
  left_inv i := hinj ((hsurj E.toOrig[i]).mpr ((hsurj E.toOrig[i]).mp ⟨i, rfl⟩)).choose_spec
  right_inv v := Subtype.ext ((hsurj v.1).mpr (Finset.mem_coe.mp v.2)).choose_spec
  map_rel_iff' := fun {a b} => by
    rw [maskedSimpleGraph_adj]
    simp

/-- Transfer of connectedness across graph isomorphism. -/
theorem iso_connected {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h₂ : G₂.Connected) : G₁.Connected := by
  have : Nonempty α := ⟨φ.symm h₂.nonempty.some⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨w⟩ := h₂ (φ a) (φ b)
  have h : G₁.Reachable (φ.symm (φ a)) (φ.symm (φ b)) := ⟨w.map φ.symm.toHom⟩
  simpa using h

/-- Transfer of `HasEvenCycle` across graph isomorphism. -/
theorem iso_hasEvenCycle {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h : HasEvenCycle G₁) : HasEvenCycle G₂ := by
  rw [hasEvenCycle_iff] at h ⊢
  obtain ⟨u, p, hp, hev⟩ := h
  exact ⟨φ u, p.map φ.toHom, hp.map φ.injective, by simpa using hev⟩

/-- Transfer of `oddCycleCount` across graph isomorphism. -/
theorem iso_oddCycleCount {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} (φ : G₁ ≃g G₂) :
    oddCycleCount G₁ = oddCycleCount G₂ := by
  classical
  let mapF : Finset (Sym2 α) → Finset (Sym2 β) := Finset.image (Sym2.map φ)
  have hmap_inj : Function.Injective mapF := by
    intro s t hst
    ext e
    have hiff : Sym2.map φ e ∈ mapF s ↔ Sym2.map φ e ∈ mapF t := by rw [hst]
    simp only [mapF, Finset.mem_image] at hiff
    constructor
    · intro he
      obtain ⟨e', he', heq⟩ := hiff.mp ⟨e, he, rfl⟩
      exact (Sym2.map.injective φ.injective heq) ▸ he'
    · intro he
      obtain ⟨e', he', heq⟩ := hiff.mpr ⟨e, he, rfl⟩
      exact (Sym2.map.injective φ.injective heq) ▸ he'
  have himg : mapF '' oddCycleEdgeSets G₁ = oddCycleEdgeSets G₂ := by
    ext E
    simp only [Set.mem_image, mem_oddCycleEdgeSets]
    constructor
    · rintro ⟨E₁, ⟨u, p, hp_cyc, hp_odd, rfl⟩, rfl⟩
      refine ⟨φ u, p.map φ.toHom, hp_cyc.map φ.injective, by simpa using hp_odd, ?_⟩
      ext e
      simp only [mapF, Finset.mem_image, List.mem_toFinset, SimpleGraph.Walk.edges_map,
        List.mem_map]
      rfl
    · rintro ⟨v, q, hq_cyc, hq_odd, rfl⟩
      refine ⟨(q.map φ.symm.toHom).edges.toFinset,
        ⟨φ.symm v, q.map φ.symm.toHom, hq_cyc.map φ.symm.injective, by simpa using hq_odd, rfl⟩,
        ?_⟩
      ext e
      simp only [mapF, Finset.mem_image, List.mem_toFinset, SimpleGraph.Walk.edges_map,
        List.mem_map]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
        have hcomp : Sym2.map φ (Sym2.map φ.symm.toHom e') = e' := by
          refine Sym2.ind (fun a b => ?_) e'
          simp
        rwa [hcomp]
      · intro he
        refine ⟨Sym2.map φ.symm.toHom e, ⟨e, he, rfl⟩, ?_⟩
        refine Sym2.ind (fun a b => ?_) e
        simp
  rw [oddCycleCount_eq_ncard, oddCycleCount_eq_ncard, ← himg,
    Set.ncard_image_of_injective _ hmap_inj]

/-- Transfer of `IsTree` across graph isomorphism. -/
theorem iso_isTree {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (φ : G₁ ≃g G₂) (h₂ : G₂.IsTree) : G₁.IsTree :=
  ⟨iso_connected φ h₂.1, fun _ p hp => h₂.2 (p.map φ.toHom) (hp.map φ.injective)⟩

end EdgePartitionAndIso

section Gluing

/-- Writes a coloring `col : Vector Bool k` on an extracted subgraph back into a global coloring
vector `base : Vector Bool n` via `toOrig`, in `O(k)` ticks. -/
def writeSubColor {n k : ℕ} (toOrig : Vector (Fin n) k) (col : Vector Bool k)
    (base : Vector Bool n) : TimeM ℕ (Vector Bool n) :=
  finFoldM k base fun acc i => do
    let u ← vget toOrig i
    let c ← vget col i
    vset acc u c

/-- Specification of `writeSubColor`. -/
theorem writeSubColor_spec {n k : ℕ} (toOrig : Vector (Fin n) k) (col : Vector Bool k)
    (base : Vector Bool n) (hinj : Function.Injective (fun i : Fin k => toOrig[i])) :
    (∀ i : Fin k, (writeSubColor toOrig col base).ret[toOrig[i]] = col[i]) ∧
    (∀ v : Fin n, (∀ i : Fin k, toOrig[i] ≠ v) →
      (writeSubColor toOrig col base).ret[v] = base[v]) ∧
    (writeSubColor toOrig col base).time ≤ 4 * k + 1 := by
  let step : Vector Bool n → Fin k → TimeM ℕ (Vector Bool n) := fun acc i => do
    let u ← vget toOrig i
    let c ← vget col i
    vset acc u c
  have hfold : ∀ (L : List (Fin k)) (b : Vector Bool n), L.Nodup →
      (∀ i ∈ L, (listFoldM L b step).ret[toOrig[i]] = col[i]) ∧
      (∀ v : Fin n, (∀ i ∈ L, toOrig[i] ≠ v) → (listFoldM L b step).ret[v] = b[v]) := by
    intro L
    induction L with
    | nil => intro b _; exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    | cons i is ih =>
      intro b hnd
      obtain ⟨hi_not, his_nd⟩ := List.nodup_cons.mp hnd
      have hcons : (listFoldM (i :: is) b step).ret =
          (listFoldM is (b.set toOrig[i] col[i]) step).ret := by
        simp [step]
      rw [hcons]
      obtain ⟨ih1, ih2⟩ := ih (b.set toOrig[i] col[i]) his_nd
      refine ⟨fun j hj => ?_, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hj'
        · rw [ih2 toOrig[j] fun m hm heq => hi_not (hinj heq ▸ hm)]
          exact vec_get_set_eq b toOrig[j] col[j]
        · exact ih1 j hj'
      · rw [ih2 v fun m hm => hv m (List.mem_cons_of_mem i hm)]
        exact vec_get_set_ne b (Ne.symm (hv i List.mem_cons_self)) col[i]
  obtain ⟨h1, h2⟩ := hfold (List.finRange k) base (List.nodup_finRange k)
  have ht : (writeSubColor toOrig col base).time ≤ 4 * k + 1 := by
    unfold writeSubColor
    have hle := finFoldM_time_le k base step 3 (fun _ _ => by simp [step])
    change (finFoldM k base step).time ≤ 4 * k + 1
    omega
  exact ⟨fun i => h1 i (List.mem_finRange i),
    fun v hv => h2 v fun i _ => hv i, ht⟩

/-- Builds the `Option Bool` constraint vector on `E₂` induced by fixing vertices shared with `E₁`
to their colors in `col₁`, in `O(E₂.k)` ticks. -/
def buildGlueFixed {n k₁ k₂ : ℕ} (toSub₁ : Vector (Option (Fin k₁)) n) (col₁ : Vector Bool k₁)
    (toOrig₂ : Vector (Fin n) k₂) : TimeM ℕ (Vector (Option Bool) k₂) := do
  let f0 ← vinit k₂ (none : Option Bool)
  finFoldM k₂ f0 fun acc j => do
    let v ← vget toOrig₂ j
    let opt ← vget toSub₁ v
    match opt with
    | none => pure acc
    | some i₁ => do
      let c ← vget col₁ i₁
      vset acc j (some c)

private theorem buildGlueFixed_spec {n k₁ k₂ : ℕ} (toSub₁ : Vector (Option (Fin k₁)) n)
    (col₁ : Vector Bool k₁) (toOrig₂ : Vector (Fin n) k₂) :
    (∀ j : Fin k₂, (buildGlueFixed toSub₁ col₁ toOrig₂).ret[j] =
      (toSub₁[toOrig₂[j]]).map fun i₁ => col₁[i₁]) ∧
    (buildGlueFixed toSub₁ col₁ toOrig₂).time ≤ 6 * k₂ + 2 := by
  let step : Vector (Option Bool) k₂ → Fin k₂ → TimeM ℕ (Vector (Option Bool) k₂) :=
    fun acc j => do
      let v ← vget toOrig₂ j
      let opt ← vget toSub₁ v
      match opt with
      | none => pure acc
      | some i₁ => do
        let c ← vget col₁ i₁
        vset acc j (some c)
  have hfold : ∀ (L : List (Fin k₂)) (b : Vector (Option Bool) k₂), L.Nodup →
      (∀ j ∈ L, (listFoldM L b step).ret[j] =
        match toSub₁[toOrig₂[j]] with
        | none => b[j]
        | some i₁ => some col₁[i₁]) ∧
      (∀ j : Fin k₂, j ∉ L → (listFoldM L b step).ret[j] = b[j]) := by
    intro L
    induction L with
    | nil => intro b _; exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    | cons a as ih =>
      intro b hnd
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      have hcons : (listFoldM (a :: as) b step).ret =
          (listFoldM as (step b a).ret step).ret := by simp
      have hst : (step b a).ret = match toSub₁[toOrig₂[a]] with
          | none => b
          | some i₁ => b.set a (some col₁[i₁]) := by
        simp only [step, vget_bind]
        cases toSub₁[toOrig₂[a]] <;> rfl
      rw [hcons, hst]
      obtain ⟨ih1, ih2⟩ := ih _ has_nd
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hj'
        · rw [ih2 j ha_not]
          cases toSub₁[toOrig₂[j]] with
          | none => rfl
          | some i₁ => exact vec_get_set_eq b j (some col₁[i₁])
        · rw [ih1 j hj']
          have hne : j ≠ a := fun h => ha_not (h ▸ hj')
          cases toSub₁[toOrig₂[a]] with
          | none => rfl
          | some i₁ =>
            cases toSub₁[toOrig₂[j]] with
            | none => exact vec_get_set_ne b hne (some col₁[i₁])
            | some _ => rfl
      · have hne : j ≠ a := fun h => hj (h ▸ List.mem_cons_self)
        have hnot : j ∉ as := fun h => hj (List.mem_cons_of_mem a h)
        rw [ih2 j hnot]
        cases toSub₁[toOrig₂[a]] with
        | none => rfl
        | some i₁ => exact vec_get_set_ne b hne (some col₁[i₁])
  obtain ⟨h1, _⟩ := hfold (List.finRange k₂) (vinit k₂ (none : Option Bool)).ret
    (List.nodup_finRange k₂)
  have hret : (buildGlueFixed toSub₁ col₁ toOrig₂).ret =
      (listFoldM (List.finRange k₂) (vinit k₂ (none : Option Bool)).ret step).ret := by
    simp [buildGlueFixed, finFoldM_ret_eq, step]
  have ht : (buildGlueFixed toSub₁ col₁ toOrig₂).time ≤ 6 * k₂ + 2 := by
    unfold buildGlueFixed
    rw [TimeM.time_bind]
    have t0 : (vinit k₂ (none : Option Bool)).time = k₂ + 1 := rfl
    have t1 := finFoldM_time_le k₂ (vinit k₂ (none : Option Bool)).ret step 4 (fun acc j => by
      simp only [step, vget_bind]
      cases toSub₁[toOrig₂[j]] <;> simp)
    change (vinit k₂ (none : Option Bool)).time +
      (finFoldM k₂ (vinit k₂ (none : Option Bool)).ret step).time ≤ _
    omega
  refine ⟨fun j => ?_, ht⟩
  rw [hret, h1 j (List.mem_finRange j)]
  cases toSub₁[toOrig₂[j]] with
  | none => simp
  | some i₁ => rfl

/-- Given a proper 2-coloring `col₁` of `E₁` and an even-cycle-free extracted graph `E₂`, runs
Lemma 4 (`solveEvenCycleFreeCut`) on `E₂` with vertices shared with `E₁` fixed to `col₁`, and
glues the resulting colorings into a global vector `Vector Bool n` when successful. -/
def tryGlueBipartiteAndECF {n : ℕ} (E₁ : ExtractedGraph n) (col₁ : Vector Bool E₁.k)
    (E₂ : ExtractedGraph n) : TimeM ℕ (Option (Vector Bool n)) := do
  let fixed₂ ← buildGlueFixed E₁.toSub col₁ E₂.toOrig
  let ans₂ ← solveEvenCycleFreeCut E₂.adj fixed₂
  match ans₂ with
  | none => pure none
  | some col₂ => do
    let init0 ← vinit n false
    let init1 ← writeSubColor E₁.toOrig col₁ init0
    let init2 ← writeSubColor E₂.toOrig col₂ init1
    pure (some init2)

/-- Soundness, completeness, and `O(n + m)` time bound for `tryGlueBipartiteAndECF`. -/
theorem tryGlueBipartiteAndECF_spec {n : ℕ} {E₁ E₂ : ExtractedGraph n}
    {G₁ : SimpleGraph (Fin E₁.k)} (hconn₁ : G₁.Connected)
    (col₁ : Vector Bool E₁.k)
    (hprop₁ : ∀ a b : Fin E₁.k, G₁.Adj a b → col₁[a] ≠ col₁[b])
    (hinj₁ : Function.Injective (fun i : Fin E₁.k => E₁.toOrig[i]))
    (hiff₁ : ∀ v : Fin n, ∀ i : Fin E₁.k, E₁.toSub[v] = some i ↔ E₁.toOrig[i] = v)
    (hk₁_le : E₁.k ≤ n)
    {G₂ : SimpleGraph (Fin E₂.k)} [DecidableRel G₂.Adj] (A₂ : AdjList G₂)
    (hadj₂ : A₂.adj = E₂.adj) (hk₂_pos : 0 < E₂.k) (hk₂_le : E₂.k ≤ n)
    (hconn₂ : G₂.Connected) (hno₂ : ¬ HasEvenCycle G₂)
    (hinj₂ : Function.Injective (fun j : Fin E₂.k => E₂.toOrig[j])) :
    (∀ initCol : Vector Bool n, (tryGlueBipartiteAndECF E₁ col₁ E₂).ret = some initCol →
      (∀ i : Fin E₁.k, initCol[E₁.toOrig[i]] = col₁[i]) ∧
      cutSizeBool G₂ (fun j => initCol[E₂.toOrig[j]]) =
        G₂.edgeFinset.card - oddCycleCount G₂) ∧
    ((tryGlueBipartiteAndECF E₁ col₁ E₂).ret = none →
      ∀ c : Fin n → Bool,
        (∀ a b : Fin E₁.k, G₁.Adj a b → c E₁.toOrig[a] ≠ c E₁.toOrig[b]) →
        cutSizeBool G₂ (fun j => c E₂.toOrig[j]) ≠ G₂.edgeFinset.card - oddCycleCount G₂) ∧
    (tryGlueBipartiteAndECF E₁ col₁ E₂).time ≤ 30 * adjListSize E₂.adj + 156 * n + 65 := by
  obtain ⟨hfix_at, hfix_t⟩ := buildGlueFixed_spec E₁.toSub col₁ E₂.toOrig
  set fixed₂ := (buildGlueFixed E₁.toSub col₁ E₂.toOrig).ret
  obtain ⟨hs_iff, hs_some, hs_t⟩ := solveEvenCycleFreeCut_spec hk₂_pos A₂ hconn₂ hno₂ fixed₂
  rw [hadj₂] at hs_iff hs_some hs_t
  have hret_eq : (tryGlueBipartiteAndECF E₁ col₁ E₂).ret =
      match (solveEvenCycleFreeCut E₂.adj fixed₂).ret with
      | none => none
      | some col₂ =>
        some (writeSubColor E₂.toOrig col₂
          (writeSubColor E₁.toOrig col₁ (vinit n false).ret).ret).ret := by
    simp only [tryGlueBipartiteAndECF, fixed₂, TimeM.ret_bind]
    cases (solveEvenCycleFreeCut E₂.adj
      (buildGlueFixed E₁.toSub col₁ E₂.toOrig).ret).ret <;> simp
  have htime_le : (tryGlueBipartiteAndECF E₁ col₁ E₂).time ≤
      30 * adjListSize E₂.adj + 156 * n + 65 := by
    unfold tryGlueBipartiteAndECF
    rw [TimeM.time_bind, TimeM.time_bind]
    change (buildGlueFixed E₁.toSub col₁ E₂.toOrig).time +
      ((solveEvenCycleFreeCut E₂.adj fixed₂).time +
        (match (solveEvenCycleFreeCut E₂.adj fixed₂).ret with
        | none => pure none
        | some col₂ => do
          let init0 ← vinit n false
          let init1 ← writeSubColor E₁.toOrig col₁ init0
          let init2 ← writeSubColor E₂.toOrig col₂ init1
          pure (some init2)).time) ≤ _
    cases hres : (solveEvenCycleFreeCut E₂.adj fixed₂).ret with
    | none =>
      simp only [TimeM.time_pure]
      omega
    | some col₂ =>
      simp only [TimeM.time_bind, TimeM.time_pure]
      have t0 : (vinit n false).time = n + 1 := rfl
      have t1 := (writeSubColor_spec E₁.toOrig col₁ (vinit n false).ret hinj₁).2.2
      have t2 := (writeSubColor_spec E₂.toOrig col₂
        (writeSubColor E₁.toOrig col₁ (vinit n false).ret).ret hinj₂).2.2
      omega
  refine ⟨?_, ?_, htime_le⟩
  · intro initCol hsome
    rw [hret_eq] at hsome
    cases hres : (solveEvenCycleFreeCut E₂.adj fixed₂).ret with
    | none => rw [hres] at hsome; cases hsome
    | some col₂ =>
      rw [hres] at hsome
      injection hsome with hinit
      subst hinit
      obtain ⟨hcut₂, hagree₂⟩ := hs_some col₂ hres
      obtain ⟨hw1_in, _, _⟩ := writeSubColor_spec E₁.toOrig col₁ (vinit n false).ret hinj₁
      obtain ⟨hw2_in, hw2_out, _⟩ := writeSubColor_spec E₂.toOrig col₂
        (writeSubColor E₁.toOrig col₁ (vinit n false).ret).ret hinj₂
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hex : ∃ j : Fin E₂.k, E₂.toOrig[j] = E₁.toOrig[i]
        · obtain ⟨j, hj⟩ := hex
          have hget_eq : (writeSubColor E₂.toOrig col₂
              (writeSubColor E₁.toOrig col₁ (vinit n false).ret).ret).ret[E₁.toOrig[i]] =
              (writeSubColor E₂.toOrig col₂
              (writeSubColor E₁.toOrig col₁ (vinit n false).ret).ret).ret[E₂.toOrig[j]] :=
            congrArg (fun v : Fin n => (writeSubColor E₂.toOrig col₂
              (writeSubColor E₁.toOrig col₁ (vinit n false).ret).ret).ret[v]) hj.symm
          rw [hget_eq, hw2_in j]
          have hsub : E₁.toSub[E₂.toOrig[j]] = some i := (hiff₁ E₂.toOrig[j] i).mpr hj.symm
          have hfj : fixed₂[j] = some col₁[i] := by rw [hfix_at j, hsub]; rfl
          exact hagree₂ j col₁[i] hfj
        · push Not at hex
          rw [hw2_out E₁.toOrig[i] hex, hw1_in i]
      · have hfn : (fun j : Fin E₂.k =>
            (writeSubColor E₂.toOrig col₂
              (writeSubColor E₁.toOrig col₁ (vinit n false).ret).ret).ret[E₂.toOrig[j]]) =
            (fun j : Fin E₂.k => col₂[j]) := funext hw2_in
        rw [hfn, hcut₂]
  · intro hnone c hc_prop hc_cut
    rw [hret_eq] at hnone
    cases hres : (solveEvenCycleFreeCut E₂.adj fixed₂).ret with
    | some col₂ => rw [hres] at hnone; cases hnone
    | none =>
      have hnot_some : (solveEvenCycleFreeCut E₂.adj fixed₂).ret.isSome ≠ true := by simp [hres]
      apply hnot_some
      rw [hs_iff]
      rcases eq_or_eq_not_of_isProper_connected hconn₁ hc_prop hprop₁ with heq | hneq
      · refine ⟨fun j => c E₂.toOrig[j], hc_cut, fun j cv hfj => ?_⟩
        rw [hfix_at j] at hfj
        cases hopt : E₁.toSub[E₂.toOrig[j]] with
        | none => rw [hopt] at hfj; cases hfj
        | some i₁ =>
          rw [hopt] at hfj
          simp only [Option.map_some, Option.some.injEq] at hfj
          have hto : E₁.toOrig[i₁] = E₂.toOrig[j] := (hiff₁ E₂.toOrig[j] i₁).mp hopt
          dsimp only
          rw [← hfj, ← hto]
          exact congrFun heq i₁
      · refine ⟨fun j => !(c E₂.toOrig[j]), by rw [cutSizeBool_not]; exact hc_cut,
          fun j cv hfj => ?_⟩
        rw [hfix_at j] at hfj
        cases hopt : E₁.toSub[E₂.toOrig[j]] with
        | none => rw [hopt] at hfj; cases hfj
        | some i₁ =>
          rw [hopt] at hfj
          simp only [Option.map_some, Option.some.injEq] at hfj
          have hto : E₁.toOrig[i₁] = E₂.toOrig[j] := (hiff₁ E₂.toOrig[j] i₁).mp hopt
          dsimp only
          rw [← hfj, ← hto]
          have := congrFun hneq i₁
          simp only [this, Bool.not_not]

end Gluing

end Papers.arxiv_2202_13727
