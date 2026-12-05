module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Hessert and Sudipta Mallik,
   "The Inverse of the Incidence Matrix of a Unicyclic Graph", arXiv:2201.02580 (v1),
   https://arxiv.org/abs/2201.02580. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02580.CycleComponents

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Cycle-Deleted Forest, Closest Cycle Vertex, and Branch Sizes of Unicyclic Graphs

This module develops the cycle-deleted spanning forest `G \ E(C)`, the unique closest cycle vertex
`j^*` (`closestCycleVertex`), additive distance decompositions through `j^*` and in single-edge
cycle deletions `G \ e`, and the cycle branch sizes `n_t` (`branchSize`) for finite unicyclic
graphs, supporting Sections 1 and 2 of Ryan Hessert and Sudipta Mallik, *"The Inverse of the
Incidence Matrix of a Unicyclic Graph"* (`arXiv:2201.02580v1`,
`main.tex` lines 112–127 and 239–284).

## Main declarations

* `Papers.arxiv_2201_02580.unicyclicForest`, `Papers.arxiv_2201_02580.unicyclicForest_def`,
  `Papers.arxiv_2201_02580.unicyclicForest_le`, `Papers.arxiv_2201_02580.unicyclicForest_adj`,
  `Papers.arxiv_2201_02580.unicyclicForest_isAcyclic`,
  `Papers.arxiv_2201_02580.existsUnique_reachable_unicyclicForest`:
  the cycle-deleted spanning forest `G \ E(C)` and unique reachability to `C`.
* `Papers.arxiv_2201_02580.closestCycleVertex`,
  `Papers.arxiv_2201_02580.closestCycleVertex_def`,
  `Papers.arxiv_2201_02580.closestCycleVertex_mem`,
  `Papers.arxiv_2201_02580.closestCycleVertex_reachable`,
  `Papers.arxiv_2201_02580.closestCycleVertex_eq_of_mem_of_reachable`,
  `Papers.arxiv_2201_02580.closestCycleVertex_eq_self`,
  `Papers.arxiv_2201_02580.closestCycleVertex_eq_of_adj_of_notMem`,
  `Papers.arxiv_2201_02580.dist_eq_dist_closestCycleVertex_add`,
  `Papers.arxiv_2201_02580.dist_closestCycleVertex_lt_of_ne`,
  `Papers.arxiv_2201_02580.deleteEdge_dist_closestCycleVertex_eq`,
  `Papers.arxiv_2201_02580.deleteEdge_dist_eq_add_dist_closestCycleVertex`,
  `Papers.arxiv_2201_02580.sum_dist_cycle_endpoints_deleteEdge`:
  the closest cycle vertex `j^*`, unique distance minimization, and cycle-deleted tree distances.
* `Papers.arxiv_2201_02580.branchVerts`, `Papers.arxiv_2201_02580.branchVerts_def`,
  `Papers.arxiv_2201_02580.mem_branchVerts_iff`,
  `Papers.arxiv_2201_02580.branchVerts_eq_filter`, `Papers.arxiv_2201_02580.branchSize`,
  `Papers.arxiv_2201_02580.branchSize_def`, `Papers.arxiv_2201_02580.one_le_branchSize`,
  `Papers.arxiv_2201_02580.sum_branchSize_eq_card`,
  `Papers.arxiv_2201_02580.branchSize_sub_one_eq_sum_nonCycleCompVerts`,
  `Papers.arxiv_2201_02580.sum_branchSize_mul_dist_eq`:
  tree branches at cycle vertices, `∑ n_t = n`, incidence-component decompositions, and weighted
  branch distance sums.

## Source correspondence

* `main.tex` (Section 2, lines 112–125 and Lemma
  part (d), lines 253–256): definitions and identities for $j^*$, $n_t$, $\sum_{t \in C} n_t = n$,
  and $\sum_{t \in C} n_t d_{G \setminus e_i}(r_i, t) = \sum_{k=1}^n d_{G \setminus e_i}(r_i, k^*)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph

section Helpers

private lemma exists_adj_of_mem_incidenceSet {V : Type*} {G : SimpleGraph V} {t : V}
    {e : Sym2 V} (he : e ∈ G.incidenceSet t) : ∃ u : V, G.Adj t u ∧ e = s(t, u) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk'_mem_incidenceSet_iff] at he
    rcases he.2 with rfl | rfl
    · exact ⟨b, he.1, rfl⟩
    · exact ⟨a, he.1.symm, Sym2.eq_swap⟩

private lemma mem_nonCycleCompVerts_of_mem_support' {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hU : G.IsUnicyclic) {e : Sym2 V} {u v : V}
    (hu : u ∈ nonCycleCompVerts hU e) (p : (G.deleteEdges {e}).Walk u v) {x : V}
    (hx : x ∈ p.support) : x ∈ nonCycleCompVerts hU e := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hu
  | @cons a b c hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact hu
    · have hab := deleteEdges_adj.mp hadj
      exact ih ((adj_mem_nonCycleCompVerts_iff_of_ne hU hab.1 hab.2).mp hu) hxq

end Helpers

/-! ### 1. Cycle-Deleted Forest `G \ E(C)` and Closest Cycle Vertex `j^*` -/

section CycleDeletedForest

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The cycle-deleted spanning forest `G \ E(C)` of a unicyclic graph `G`. -/
noncomputable def unicyclicForest (hU : G.IsUnicyclic) : SimpleGraph V :=
  G.deleteEdges (unicyclicCycle hU).edges

/-- Definitional unfolding of `unicyclicForest`. -/
theorem unicyclicForest_def (hU : G.IsUnicyclic) :
    unicyclicForest hU = G.deleteEdges (unicyclicCycle hU).edges := by
  unfold unicyclicForest
  rfl

/-- The cycle-deleted forest `unicyclicForest hU` is a spanning subgraph of `G`. -/
theorem unicyclicForest_le (hU : G.IsUnicyclic) : unicyclicForest hU ≤ G := by
  rw [unicyclicForest_def]
  exact deleteEdges_le _

@[simp, grind =]
theorem unicyclicForest_adj (hU : G.IsUnicyclic) {u v : V} :
    (unicyclicForest hU).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ (unicyclicCycle hU).edges := by
  rw [unicyclicForest_def, deleteEdges_adj]
  rfl

/-- Deleting all edges of the unique cycle of a unicyclic graph yields an acyclic graph. -/
theorem unicyclicForest_isAcyclic (hU : G.IsUnicyclic) : (unicyclicForest hU).IsAcyclic := by
  intro v c hc
  have hnil : c.edges ≠ [] := by simp [hc.not_nil]
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges hnil
  have he_forest : e ∈ (unicyclicForest hU).edgeSet := c.edges_subset_edgeSet he
  rw [unicyclicForest_def, edgeSet_deleteEdges] at he_forest
  let c' : G.Walk v v := c.mapLe (unicyclicForest_le hU)
  have hc' : c'.IsCycle := hc.map Function.injective_id
  have heq : SimpleCycle.ofWalk c' hc' = unicyclicCycle hU :=
    simpleCycle_eq_unicyclicCycle hU (SimpleCycle.ofWalk c' hc')
  have he_c' : e ∈ c'.edges := by simpa [c'] using he
  have he_cyc : e ∈ (unicyclicCycle hU).edges := by
    rwa [← heq, SimpleCycle.mem_edges_ofWalk_iff]
  exact he_forest.2 he_cyc

private lemma exists_takeUntil_unicyclicForest [DecidableEq V] (hU : G.IsUnicyclic) {a b : V}
    (p : G.Walk a b) (hb : b ∈ unicyclicCycleVerts hU) :
    ∃ (t : V) (ht : t ∈ p.support), t ∈ unicyclicCycleVerts hU ∧
      (unicyclicForest hU).Reachable a t ∧
      ∀ e ∈ (p.takeUntil t ht).edges, e ∉ (unicyclicCycle hU).edges := by
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, hb, Reachable.refl _, by simp⟩
  | @cons x y z hadj q ih =>
    by_cases hx : x ∈ unicyclicCycleVerts hU
    · exact ⟨x, Walk.start_mem_support _, hx, Reachable.refl _, by simp⟩
    · obtain ⟨t, hqt, ht_mem, hreach, hedges⟩ := ih hb
      have hxt : x ≠ t := fun heq ↦ hx (heq ▸ ht_mem)
      have hxy : s(x, y) ∉ (unicyclicCycle hU).edges := fun hmem ↦
        hx (mem_unicyclicCycleVerts_of_mem_edges hU hmem (Sym2.mem_mk_left x y))
      have hadjF : (unicyclicForest hU).Adj x y := (unicyclicForest_adj hU).mpr ⟨hadj, hxy⟩
      refine ⟨t, List.mem_cons_of_mem x hqt, ht_mem, hadjF.reachable.trans hreach, ?_⟩
      intro e he
      rw [Walk.takeUntil_cons hqt hxt hadj, Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact hxy
      · exact hedges e heq

/-- Every vertex `j` of a unicyclic graph `G` is reachable in `unicyclicForest hU` to a unique
cycle vertex `t ∈ unicyclicCycleVerts hU`. -/
theorem existsUnique_reachable_unicyclicForest (hU : G.IsUnicyclic) (j : V) :
    ∃! t, t ∈ unicyclicCycleVerts hU ∧ (unicyclicForest hU).Reachable j t := by
  classical
  obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
  obtain ⟨p, _⟩ := hU.1.exists_isPath j u₀
  obtain ⟨t₀, _, ht₀_mem, ht₀_reach, _⟩ := exists_takeUntil_unicyclicForest hU p hu₀
  refine ⟨t₀, ⟨ht₀_mem, ht₀_reach⟩, fun t₁ ⟨ht₁_mem, ht₁_reach⟩ ↦ ?_⟩
  by_contra hne
  have hreach_F : (unicyclicForest hU).Reachable t₁ t₀ := ht₁_reach.symm.trans ht₀_reach
  obtain ⟨pF, hpF⟩ := hreach_F.exists_isPath
  let pG : G.Walk t₁ t₀ := pF.mapLe (unicyclicForest_le hU)
  have hpG : pG.IsPath := hpF.map Function.injective_id
  have hpG_not : ∀ e ∈ pG.edges, e ∉ (unicyclicCycle hU).edges := by
    intro e he
    have heF : e ∈ pF.edges := by simpa [pG] using he
    have heSet := pF.edges_subset_edgeSet heF
    rw [unicyclicForest_def, edgeSet_deleteEdges] at heSet
    exact heSet.2
  obtain ⟨w, c, hc, hceq⟩ := (unicyclicCycle hU).exists_ofWalk_eq
  have ht₁_c : t₁ ∈ c.support :=
    (mem_support_of_mem_unicyclicCycleVerts hU hc hceq).mp ht₁_mem
  have ht₀_c : t₀ ∈ c.support :=
    (mem_support_of_mem_unicyclicCycleVerts hU hc hceq).mp ht₀_mem
  let c₁ : G.Walk t₁ t₁ := c.rotate t₁ ht₁_c
  have hc₁ : c₁.IsCycle := hc.rotate ht₁_c
  have ht₀_c₁ : t₀ ∈ c₁.support := (c.mem_support_rotate_iff t₁ ht₁_c).mpr ht₀_c
  let q : G.Walk t₁ t₀ := c₁.takeUntil t₀ ht₀_c₁
  have hq : q.IsPath := hc₁.isPath_takeUntil ht₀_c₁
  have hq_mem : ∀ e ∈ q.edges, e ∈ (unicyclicCycle hU).edges := by
    intro e he
    have he_c₁ : e ∈ c₁.edges := c₁.edges_takeUntil_subset_edges ht₀_c₁ he
    have he_c : e ∈ c.edges := (c.rotate_edges t₁ ht₁_c).mem_iff.mp he_c₁
    rwa [← hceq, SimpleCycle.mem_edges_ofWalk_iff]
  have hpG_ne_q : pG ≠ q := by
    intro heq
    have hnil_pG : ¬pG.Nil := Walk.not_nil_of_ne hne
    have hmem_e : pG.edges ≠ [] := by simp [hnil_pG]
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil pG.edges hmem_e
    exact hpG_not e he (hq_mem e (heq ▸ he))
  obtain ⟨u', v', p', q', hp'sub, _, hcyc⟩ := hpG.exists_isCycle_of_ne hq hpG_ne_q
  have hp'_not_nil : ¬p'.Nil := by
    intro hnil
    have huv : u' = v' := Walk.Nil.eq hnil
    subst huv
    have hq'path : q'.IsPath := Walk.isPath_of_isSubwalk ‹q'.IsSubwalk q› hq
    have hq'nil : q'.Nil := Walk.isPath_iff_nil.mp hq'path
    have hlen0 : (p'.append q'.reverse).length = 0 := by
      simp [Walk.length_eq_zero_iff.mpr hnil, Walk.length_eq_zero_iff.mpr hq'nil]
    have h3 := hcyc.three_le_length
    omega
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil p'.edges (by simp [hp'_not_nil])
  have he₀_pG : e₀ ∈ pG.edges := hp'sub.edges_subset he₀
  have he₀_cyc : e₀ ∈ (p'.append q'.reverse).edges := by
    rw [Walk.edges_append]
    exact List.mem_append_left _ he₀
  have h_eq_cyc := simpleCycle_eq_unicyclicCycle hU (SimpleCycle.ofWalk _ hcyc)
  have he₀_in : e₀ ∈ (unicyclicCycle hU).edges := by
    rwa [← h_eq_cyc, SimpleCycle.mem_edges_ofWalk_iff]
  exact hpG_not e₀ he₀_pG he₀_in

/-- The unique vertex `j^*` on `unicyclicCycle hU` closest to `j` (equivalently, reachable from
`j` in the cycle-deleted forest `unicyclicForest hU`). -/
noncomputable def closestCycleVertex (hU : G.IsUnicyclic) (j : V) : V :=
  (existsUnique_reachable_unicyclicForest hU j).choose

/-- Definitional unfolding of `closestCycleVertex`. -/
theorem closestCycleVertex_def (hU : G.IsUnicyclic) (j : V) :
    closestCycleVertex hU j = (existsUnique_reachable_unicyclicForest hU j).choose := by
  unfold closestCycleVertex
  rfl

/-- `closestCycleVertex hU j` lies on `unicyclicCycleVerts hU`. -/
theorem closestCycleVertex_mem (hU : G.IsUnicyclic) (j : V) :
    closestCycleVertex hU j ∈ unicyclicCycleVerts hU :=
  (existsUnique_reachable_unicyclicForest hU j).choose_spec.1.1

/-- `j` is reachable to `closestCycleVertex hU j` in the cycle-deleted forest
`unicyclicForest hU`. -/
theorem closestCycleVertex_reachable (hU : G.IsUnicyclic) (j : V) :
    (unicyclicForest hU).Reachable j (closestCycleVertex hU j) :=
  (existsUnique_reachable_unicyclicForest hU j).choose_spec.1.2

/-- Uniqueness characterization of `closestCycleVertex hU j`: any cycle vertex reachable from `j`
in `unicyclicForest hU` equals `closestCycleVertex hU j`. -/
theorem closestCycleVertex_eq_of_mem_of_reachable (hU : G.IsUnicyclic) {j t : V}
    (ht : t ∈ unicyclicCycleVerts hU) (hreach : (unicyclicForest hU).Reachable j t) :
    closestCycleVertex hU j = t :=
  ((existsUnique_reachable_unicyclicForest hU j).choose_spec.2 t ⟨ht, hreach⟩).symm

/-- Every cycle vertex is its own closest cycle vertex. -/
@[simp]
theorem closestCycleVertex_eq_self (hU : G.IsUnicyclic) {t : V}
    (ht : t ∈ unicyclicCycleVerts hU) :
    closestCycleVertex hU t = t :=
  closestCycleVertex_eq_of_mem_of_reachable hU ht (Reachable.refl t)

/-- Adjacent vertices connected by an edge outside `unicyclicCycle hU` share the same closest
cycle vertex. -/
theorem closestCycleVertex_eq_of_adj_of_notMem (hU : G.IsUnicyclic) {u v : V}
    (hadj : G.Adj u v) (hnot : s(u, v) ∉ (unicyclicCycle hU).edges) :
    closestCycleVertex hU u = closestCycleVertex hU v := by
  have hadjF : (unicyclicForest hU).Adj u v := (unicyclicForest_adj hU).mpr ⟨hadj, hnot⟩
  exact closestCycleVertex_eq_of_mem_of_reachable hU (closestCycleVertex_mem hU v)
    (hadjF.reachable.trans (closestCycleVertex_reachable hU v))

/-- For any vertex `j` and any cycle vertex `c ∈ unicyclicCycleVerts hU`, the graph distance
from `j` to `c` decomposes additively through `closestCycleVertex hU j`. -/
theorem dist_eq_dist_closestCycleVertex_add (hU : G.IsUnicyclic) (j : V) {c : V}
    (hc : c ∈ unicyclicCycleVerts hU) :
    G.dist j c =
      G.dist j (closestCycleVertex hU j) + G.dist (closestCycleVertex hU j) c := by
  classical
  have hle :
      G.dist j c ≤ G.dist j (closestCycleVertex hU j) + G.dist (closestCycleVertex hU j) c :=
    hU.1.dist_triangle
  obtain ⟨p, _, hplen⟩ := hU.1.exists_path_of_dist j c
  obtain ⟨t, ht_supp, ht_mem, hreach, _⟩ := exists_takeUntil_unicyclicForest hU p hc
  have hteq : t = closestCycleVertex hU j :=
    (closestCycleVertex_eq_of_mem_of_reachable hU ht_mem hreach).symm
  have hj_supp : closestCycleVertex hU j ∈ p.support := hteq ▸ ht_supp
  have hge :
      G.dist j (closestCycleVertex hU j) + G.dist (closestCycleVertex hU j) c ≤ G.dist j c := by
    have hsplit : (p.takeUntil (closestCycleVertex hU j) hj_supp).length +
        (p.dropUntil (closestCycleVertex hU j) hj_supp).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec p hj_supp]
    have h1 := dist_le (p.takeUntil (closestCycleVertex hU j) hj_supp)
    have h2 := dist_le (p.dropUntil (closestCycleVertex hU j) hj_supp)
    omega
  exact le_antisymm hle hge

/-- `closestCycleVertex hU j` is strictly closer to `j` in `G` than every other vertex on
`unicyclicCycleVerts hU`. -/
theorem dist_closestCycleVertex_lt_of_ne (hU : G.IsUnicyclic) (j : V) {c : V}
    (hc : c ∈ unicyclicCycleVerts hU) (hne : c ≠ closestCycleVertex hU j) :
    G.dist j (closestCycleVertex hU j) < G.dist j c := by
  have hadd := dist_eq_dist_closestCycleVertex_add hU j hc
  have hpos : 0 < G.dist (closestCycleVertex hU j) c := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hne (((hU.1 (closestCycleVertex hU j) c).dist_eq_zero_iff).mp h0).symm
  omega

end CycleDeletedForest

/-! ### 2. Single Cycle-Edge Deletions `G \ e` -/

section SingleEdgeDeletion

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private lemma exists_cycleWalk_snd_eq (hU : G.IsUnicyclic) {r s : V}
    (he : s(r, s) ∈ (unicyclicCycle hU).edges) :
    ∃ (c : G.Walk r r) (hc : c.IsCycle),
      SimpleCycle.ofWalk c hc = unicyclicCycle hU ∧ c.snd = s := by
  classical
  obtain ⟨u, c₀, hc₀, hceq₀⟩ := (unicyclicCycle hU).exists_ofWalk_eq
  have he_c₀ : s(r, s) ∈ c₀.edges := by
    rw [← SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀, hceq₀]
    exact he
  have hr_c₀ : r ∈ c₀.support := c₀.fst_mem_support_of_mem_edges he_c₀
  let c₁ : G.Walk r r := c₀.rotate r hr_c₀
  have hc₁ : c₁.IsCycle := hc₀.rotate hr_c₀
  have hceq₁ : SimpleCycle.ofWalk c₁ hc₁ = unicyclicCycle hU := by
    simpa [c₁] using (SimpleCycle.ofWalk_rotate c₀ hc₀ hr_c₀).trans hceq₀
  have he_c₁ : s(r, s) ∈ c₁.edges := (c₀.rotate_edges r hr_c₀).mem_iff.mpr he_c₀
  rcases hc₁.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he_c₁ with hsnd | hpen
  · exact ⟨c₁, hc₁, hceq₁, hsnd.symm⟩
  · refine ⟨c₁.reverse, hc₁.reverse, ?_, ?_⟩
    · rwa [SimpleCycle.ofWalk_reverse]
    · rw [Walk.snd_reverse, hpen]

private lemma exists_cyclePath_deleteEdge (hU : G.IsUnicyclic) {a b : V}
    (he : s(a, b) ∈ (unicyclicCycle hU).edges) :
    ∃ p : G.Walk b a, p.IsPath ∧ s(a, b) ∉ p.edges ∧
      p.length = (unicyclicCycle hU).length - 1 ∧
      (∀ v : V, v ∈ p.support ↔ v ∈ unicyclicCycleVerts hU) ∧
      (∀ e' ∈ p.edges, e' ∈ (unicyclicCycle hU).edges) := by
  obtain ⟨c, hc, hceq, hsnd⟩ := exists_cycleWalk_snd_eq hU he
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ hadj p =>
    simp only [Walk.snd_cons] at hsnd
    subst hsnd
    rcases (Walk.cons_isCycle_iff p hadj).mp hc with ⟨hp, hnot⟩
    refine ⟨p, hp, hnot, ?_, ?_, ?_⟩
    · have hlen := SimpleCycle.length_ofWalk (Walk.cons hadj p) hc
      rw [hceq, Walk.length_cons] at hlen
      omega
    · intro v
      rw [mem_support_of_mem_unicyclicCycleVerts hU hc hceq, Walk.support_cons, List.mem_cons]
      exact ⟨fun hv ↦ Or.inr hv, fun h ↦ h.elim (fun heq ↦ heq ▸ p.end_mem_support) id⟩
    · intro e' he'
      rw [← hceq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons]
      exact List.mem_cons_of_mem _ he'

/-- Deleting any cycle edge `e ∈ (unicyclicCycle hU).edges` preserves the distance between any
vertex `j` and its closest cycle vertex `closestCycleVertex hU j`. -/
theorem deleteEdge_dist_closestCycleVertex_eq (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ (unicyclicCycle hU).edges) (j : V) :
    (G.deleteEdges {e}).dist j (closestCycleVertex hU j) =
      G.dist j (closestCycleVertex hU j) := by
  classical
  have hle_G : G.dist j (closestCycleVertex hU j) ≤
      (G.deleteEdges {e}).dist j (closestCycleVertex hU j) := by
    have hreach_F : (unicyclicForest hU).Reachable j (closestCycleVertex hU j) :=
      closestCycleVertex_reachable hU j
    have hsub : unicyclicForest hU ≤ G.deleteEdges {e} := by
      rw [unicyclicForest_def]
      exact deleteEdges_anti (Set.singleton_subset_iff.mpr he)
    exact (hreach_F.mono hsub).dist_anti (deleteEdges_le {e})
  obtain ⟨p, _, hplen⟩ := hU.1.exists_path_of_dist j (closestCycleVertex hU j)
  obtain ⟨t, ht_supp, ht_mem, hreach, hedges⟩ :=
    exists_takeUntil_unicyclicForest hU p (closestCycleVertex_mem hU j)
  have hteq : t = closestCycleVertex hU j :=
    (closestCycleVertex_eq_of_mem_of_reachable hU ht_mem hreach).symm
  have hj_supp : closestCycleVertex hU j ∈ p.support := hteq ▸ ht_supp
  have hedges' : ∀ e' ∈ (p.takeUntil (closestCycleVertex hU j) hj_supp).edges,
      e' ∉ ({e} : Set (Sym2 V)) := by
    intro e' he' hmem
    rw [Set.mem_singleton_iff] at hmem
    exact hedges e' (hteq ▸ he') (hmem ▸ he)
  have hge_G : (G.deleteEdges {e}).dist j (closestCycleVertex hU j) ≤
      G.dist j (closestCycleVertex hU j) := by
    have hlen_le := p.length_takeUntil_le_length hj_supp
    have hd := dist_le ((p.takeUntil (closestCycleVertex hU j) hj_supp).toDeleteEdges {e}
      hedges')
    rw [Walk.length_transfer] at hd
    omega
  exact le_antisymm hge_G hle_G

/-- Deleting a cycle edge `e ∈ (unicyclicCycle hU).edges` leaves a tree in which the distance
from any cycle vertex `r` to any vertex `j` decomposes additively through
`closestCycleVertex hU j`. -/
theorem deleteEdge_dist_eq_add_dist_closestCycleVertex (hU : G.IsUnicyclic) {e : Sym2 V}
    (he : e ∈ (unicyclicCycle hU).edges) {r : V} (hr : r ∈ unicyclicCycleVerts hU) (j : V) :
    (G.deleteEdges {e}).dist r j =
      (G.deleteEdges {e}).dist r (closestCycleVertex hU j) +
        G.dist j (closestCycleVertex hU j) := by
  classical
  have hT : (G.deleteEdges {e}).IsTree := hU.deleteEdge_isTree_of_mem he
  let j' := closestCycleVertex hU j
  have hj'_mem : j' ∈ unicyclicCycleVerts hU := closestCycleVertex_mem hU j
  have hsub_FG : unicyclicForest hU ≤ G.deleteEdges {e} := by
    rw [unicyclicForest_def]
    exact deleteEdges_anti (Set.singleton_subset_iff.mpr he)
  obtain ⟨qF, hqF⟩ := (closestCycleVertex_reachable hU j).symm.exists_isPath
  let qT : (G.deleteEdges {e}).Walk j' j := qF.mapLe hsub_FG
  have hqT_path : qT.IsPath := hqF.map Function.injective_id
  have hqT_tail_notMem : ∀ x ∈ qT.support.tail, x ∉ unicyclicCycleVerts hU := by
    intro x hx hx_mem
    have hx_qF : x ∈ qF.support := by
      have : x ∈ qT.support := List.mem_of_mem_tail hx
      simpa [qT] using this
    have hreach_x : (unicyclicForest hU).Reachable j x :=
      (closestCycleVertex_reachable hU j).trans
        (Walk.reachable_of_mem_support qF.start_mem_support hx_qF)
    have hxeq : x = j' := (closestCycleVertex_eq_of_mem_of_reachable hU hx_mem hreach_x).symm
    have hx_qF_tail : x ∈ qF.support.tail := by simpa [qT] using hx
    have hcons : qF.support = j' :: qF.support.tail := by simp
    have hnodup := hqF.support_nodup
    rw [hcons, List.nodup_cons] at hnodup
    exact hnodup.1 (hxeq ▸ hx_qF_tail)
  have hw_exists : ∃ w : (G.deleteEdges {e}).Walk r j',
      w.IsPath ∧ ∀ x ∈ w.support, x ∈ unicyclicCycleVerts hU := by
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨pC, hpC, hnot_ab, _, hpC_supp, _⟩ := exists_cyclePath_deleteEdge hU he
      let pT : (G.deleteEdges {s(a, b)}).Walk b a := pC.toDeleteEdge s(a, b) hnot_ab
      have hpT_path : pT.IsPath := by
        rw [Walk.isPath_def, Walk.support_transfer]
        exact hpC.support_nodup
      have hr_pT : r ∈ pT.support := by
        rw [Walk.support_transfer]
        exact (hpC_supp r).mpr hr
      have hj'_pT : j' ∈ pT.support := by
        rw [Walk.support_transfer]
        exact (hpC_supp j').mpr hj'_mem
      have hsub_pT : ∀ x ∈ pT.support, x ∈ unicyclicCycleVerts hU := by
        intro x hx
        rw [Walk.support_transfer] at hx
        exact (hpC_supp x).mp hx
      have hsplit : j' ∈ (pT.takeUntil r hr_pT).support ∨
          j' ∈ (pT.dropUntil r hr_pT).support := by
        rw [← Walk.mem_support_append_iff, Walk.take_spec pT hr_pT]
        exact hj'_pT
      rcases hsplit with hleft | hright
      · let rev := (pT.takeUntil r hr_pT).reverse
        have hrev_path : rev.IsPath := (hpT_path.takeUntil hr_pT).reverse
        have hj'_rev : j' ∈ rev.support := by simpa [rev] using hleft
        refine ⟨rev.takeUntil j' hj'_rev, hrev_path.takeUntil hj'_rev, fun x hx ↦ hsub_pT x ?_⟩
        have hx1 := (rev.support_takeUntil_subset_support hj'_rev) hx
        rw [Walk.support_reverse, List.mem_reverse] at hx1
        exact pT.support_takeUntil_subset_support hr_pT hx1
      · refine ⟨(pT.dropUntil r hr_pT).takeUntil j' hright,
          (hpT_path.dropUntil hr_pT).takeUntil hright, fun x hx ↦ hsub_pT x ?_⟩
        exact pT.support_dropUntil_subset_support hr_pT
          ((pT.dropUntil r hr_pT).support_takeUntil_subset_support hright hx)
  obtain ⟨w, hw_path, hw_supp⟩ := hw_exists
  have hdisj : w.support.Disjoint qT.support.tail := by
    rw [List.disjoint_left]
    intro x hxw hxq
    exact hqT_tail_notMem x hxq (hw_supp x hxw)
  have hwq_path : (w.append qT).IsPath :=
    (Walk.isPath_append w qT).mpr ⟨hw_path, hqT_path.tail, hdisj⟩
  have hwq_eq : w.append qT = hT.uniquePath r j := hT.uniquePath_eq_of_isPath hwq_path
  have hw_eq : w = hT.uniquePath r j' := hT.uniquePath_eq_of_isPath hw_path
  have hqT_eq : qT = hT.uniquePath j' j := hT.uniquePath_eq_of_isPath hqT_path
  rw [← hT.uniquePath_length_eq_dist r j, ← hwq_eq, Walk.length_append, hw_eq, hqT_eq,
    hT.uniquePath_length_eq_dist r j', hT.uniquePath_length_eq_dist j' j, dist_comm (u := j'),
    deleteEdge_dist_closestCycleVertex_eq hU he j]

/-- For any edge `s(r, s)` on `unicyclicCycle hU` and any cycle vertex `t`, the distances in
`G.deleteEdges {s(r, s)}` from `r` and `s` to `t` sum to `(unicyclicCycle hU).length - 1`. -/
theorem sum_dist_cycle_endpoints_deleteEdge (hU : G.IsUnicyclic) {r s : V}
    (he : s(r, s) ∈ (unicyclicCycle hU).edges) {t : V} (ht : t ∈ unicyclicCycleVerts hU) :
    (G.deleteEdges {s(r, s)}).dist r t + (G.deleteEdges {s(r, s)}).dist s t =
      (unicyclicCycle hU).length - 1 := by
  have hT : (G.deleteEdges {s(r, s)}).IsTree := hU.deleteEdge_isTree_of_mem he
  obtain ⟨p, hp, hnot, hlen, hp_supp, _⟩ := exists_cyclePath_deleteEdge hU he
  let pT : (G.deleteEdges {s(r, s)}).Walk s r := p.toDeleteEdge s(r, s) hnot
  have hpT : pT.IsPath := by
    rw [Walk.isPath_def, Walk.support_transfer]
    exact hp.support_nodup
  have hpT_eq : pT = hT.uniquePath s r := hT.uniquePath_eq_of_isPath hpT
  have ht_supp : t ∈ (hT.uniquePath s r).support := by
    rw [← hpT_eq, Walk.support_transfer]
    exact (hp_supp t).mpr ht
  have hdist := hT.dist_add_dist_eq_of_mem_uniquePath_support ht_supp
  rw [← hT.uniquePath_length_eq_dist s r, ← hpT_eq, Walk.length_transfer, hlen,
    dist_comm (u := t) (v := r)] at hdist
  omega

end SingleEdgeDeletion

/-! ### 3. Cycle Branches and Branch Sizes `n_t` -/

section CycleBranches

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The branch vertices attached to `t : V`: all vertices whose closest cycle vertex is `t`. -/
noncomputable def branchVerts (hU : G.IsUnicyclic) (t : V) : Finset V :=
  (Set.toFinite {j : V | closestCycleVertex hU j = t}).toFinset

/-- Definitional unfolding of `branchVerts`. -/
theorem branchVerts_def (hU : G.IsUnicyclic) (t : V) :
    branchVerts hU t = (Set.toFinite {j : V | closestCycleVertex hU j = t}).toFinset := by
  unfold branchVerts
  rfl

@[simp, grind =]
theorem mem_branchVerts_iff (hU : G.IsUnicyclic) {t j : V} :
    j ∈ branchVerts hU t ↔ closestCycleVertex hU j = t :=
  Set.Finite.mem_toFinset _

/-- Explicit `Finset.filter` representation of `branchVerts hU t` when `[DecidableEq V]` is
available. -/
theorem branchVerts_eq_filter [DecidableEq V] (hU : G.IsUnicyclic) (t : V) :
    branchVerts hU t = Finset.univ.filter fun j ↦ closestCycleVertex hU j = t := by
  ext j
  simp

/-- The branch size `n_t` at vertex `t : V`: the number of vertices whose closest cycle vertex
is `t`. -/
noncomputable def branchSize (hU : G.IsUnicyclic) (t : V) : ℕ :=
  (branchVerts hU t).card

/-- Definitional unfolding of `branchSize`. -/
theorem branchSize_def (hU : G.IsUnicyclic) (t : V) :
    branchSize hU t = (branchVerts hU t).card := by
  unfold branchSize
  rfl

/-- Every cycle vertex `t` belongs to its own branch, so `1 ≤ branchSize hU t`. -/
theorem one_le_branchSize (hU : G.IsUnicyclic) {t : V} (ht : t ∈ unicyclicCycleVerts hU) :
    1 ≤ branchSize hU t := by
  rw [branchSize_def]
  exact Finset.card_pos.mpr ⟨t, (mem_branchVerts_iff hU).mpr (closestCycleVertex_eq_self hU ht)⟩

/-- The branch sizes at the cycle vertices sum to the total number of vertices `|V|`. -/
theorem sum_branchSize_eq_card (hU : G.IsUnicyclic) :
    ∑ t ∈ unicyclicCycleVerts hU, branchSize hU t = Fintype.card V := by
  classical
  have hmaps :
      ∀ j ∈ (Finset.univ : Finset V), closestCycleVertex hU j ∈ unicyclicCycleVerts hU :=
    fun j _ ↦ closestCycleVertex_mem hU j
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [branchSize_def, branchVerts_eq_filter]

private lemma nonCycleCompVerts_subset_branchVerts_erase [DecidableEq V] (hU : G.IsUnicyclic)
    {t : V} (ht : t ∈ unicyclicCycleVerts hU) {e : Sym2 V} (he_inc : e ∈ G.incidenceSet t)
    (he_not : e ∉ (unicyclicCycle hU).edges) :
    nonCycleCompVerts hU e ⊆ (branchVerts hU t).erase t := by
  obtain ⟨u, hadj, rfl⟩ := exists_adj_of_mem_incidenceSet he_inc
  have ht_cyc : t ∈ cycleCompVerts hU s(t, u) :=
    unicyclicCycleVerts_subset_cycleCompVerts hU s(t, u) ht
  have hu_non : u ∈ nonCycleCompVerts hU s(t, u) := by
    rcases endpoints_split_of_notMem hU hadj he_not with ⟨_, hu⟩ | ⟨ht', _⟩
    · exact hu
    · exact absurd ht_cyc ((mem_nonCycleCompVerts_iff hU).mp ht')
  intro j hj
  have hj_ne : j ≠ t := fun hjt ↦ (mem_nonCycleCompVerts_iff hU).mp hj (hjt ▸ ht_cyc)
  have hreach_del : (G.deleteEdges {s(t, u)}).Reachable u j :=
    reachable_deleteEdges_of_mem_nonCycleCompVerts hU hadj he_not hu_non hj
  obtain ⟨p, _⟩ := hreach_del.exists_isPath
  have hp_not_cyc : ∀ e' ∈ p.edges, e' ∉ (unicyclicCycle hU).edges := by
    intro e' he' he'_cyc
    induction e' using Sym2.ind with
    | _ x y =>
      have hx_supp : x ∈ p.support := p.fst_mem_support_of_mem_edges he'
      have hx_non : x ∈ nonCycleCompVerts hU s(t, u) :=
        mem_nonCycleCompVerts_of_mem_support' hU hu_non p hx_supp
      have hx_cyc : x ∈ cycleCompVerts hU s(t, u) :=
        unicyclicCycleVerts_subset_cycleCompVerts hU s(t, u)
          (mem_unicyclicCycleVerts_of_mem_edges hU he'_cyc (Sym2.mem_mk_left x y))
      exact (mem_nonCycleCompVerts_iff hU).mp hx_non hx_cyc
  let pG : G.Walk u j := p.mapLe (deleteEdges_le {s(t, u)})
  let pF : (unicyclicForest hU).Walk u j :=
    (pG.toDeleteEdges ((unicyclicCycle hU).edges : Set (Sym2 V))
      (fun e' he' ↦ hp_not_cyc e' (by simpa [pG] using he'))).copy rfl rfl
  have hadjF : (unicyclicForest hU).Adj t u := (unicyclicForest_adj hU).mpr ⟨hadj, he_not⟩
  have hreach_jt : (unicyclicForest hU).Reachable j t :=
    (hadjF.reachable.trans ⟨pF⟩).symm
  exact Finset.mem_erase.mpr ⟨hj_ne, (mem_branchVerts_iff hU).mpr
    (closestCycleVertex_eq_of_mem_of_reachable hU ht hreach_jt)⟩

/-- At any cycle vertex `t ∈ unicyclicCycleVerts hU`, `branchSize hU t - 1` equals the sum of
`|G \ e(C)|` over all edges `e` incident to `t` outside the cycle `unicyclicCycle hU`. -/
theorem branchSize_sub_one_eq_sum_nonCycleCompVerts [DecidableEq V] (hU : G.IsUnicyclic)
    {t : V} (ht : t ∈ unicyclicCycleVerts hU) :
    branchSize hU t - 1 =
      ∑ e ∈ (G.incidenceFinset t).filter (· ∉ (unicyclicCycle hU).edges),
        (nonCycleCompVerts hU e).card := by
  let E_t := (G.incidenceFinset t).filter (· ∉ (unicyclicCycle hU).edges)
  have hpart : (branchVerts hU t).erase t = E_t.biUnion (nonCycleCompVerts hU) := by
    ext j
    rw [Finset.mem_biUnion]
    constructor
    · intro hj
      rw [Finset.mem_erase, mem_branchVerts_iff] at hj
      rcases hj with ⟨hjt, hcl⟩
      have hreach : (unicyclicForest hU).Reachable t j :=
        (hcl ▸ closestCycleVertex_reachable hU j).symm
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      cases p with
      | nil => exact (hjt rfl).elim
      | @cons _ u _ hadjF q =>
        obtain ⟨hadj, he_not⟩ := (unicyclicForest_adj hU).mp hadjF
        have he_inc : s(t, u) ∈ E_t :=
          Finset.mem_filter.mpr ⟨mem_incidenceFinset.mpr
            ((G.mem_incidenceSet t u).mpr hadj), he_not⟩
        have ht_not_q : t ∉ q.support := ((Walk.cons_isPath_iff hadjF q).mp hp).2
        have hnot_eq : ∀ e' ∈ q.edges, e' ∉ ({s(t, u)} : Set (Sym2 V)) := by
          intro e' he' hmem
          rw [Set.mem_singleton_iff] at hmem
          have ht_e' : t ∈ e' := hmem ▸ Sym2.mem_mk_left t u
          induction e' using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp ht_e' with rfl | rfl
            · exact ht_not_q (q.fst_mem_support_of_mem_edges he')
            · exact ht_not_q (q.snd_mem_support_of_mem_edges he')
        let q_del : (G.deleteEdges {s(t, u)}).Walk u j :=
          (q.mapLe (unicyclicForest_le hU)).toDeleteEdges {s(t, u)} (fun e' he' ↦
            hnot_eq e' (by simpa using he'))
        have hreach_del : (G.deleteEdges {s(t, u)}).Reachable u j := ⟨q_del⟩
        have ht_cyc : t ∈ cycleCompVerts hU s(t, u) :=
          unicyclicCycleVerts_subset_cycleCompVerts hU s(t, u) ht
        have hu_non : u ∈ nonCycleCompVerts hU s(t, u) := by
          rcases endpoints_split_of_notMem hU hadj he_not with ⟨_, hu⟩ | ⟨ht', _⟩
          · exact hu
          · exact absurd ht_cyc ((mem_nonCycleCompVerts_iff hU).mp ht')
        have hj_non : j ∈ nonCycleCompVerts hU s(t, u) := by
          rw [mem_nonCycleCompVerts_iff, mem_cycleCompVerts_iff_of_notMem hU he_not ht]
          intro htj
          exact (mem_nonCycleCompVerts_iff hU).mp hu_non
            ((mem_cycleCompVerts_iff_of_notMem hU he_not ht u).mpr (htj.trans hreach_del.symm))
        exact ⟨s(t, u), he_inc, hj_non⟩
    · rintro ⟨e, he, hj⟩
      rw [Finset.mem_filter, mem_incidenceFinset] at he
      exact nonCycleCompVerts_subset_branchVerts_erase hU ht he.1 he.2 hj
  have hdisj : Set.PairwiseDisjoint (E_t : Set (Sym2 V)) (nonCycleCompVerts hU) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, mem_incidenceFinset] at he₁ he₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨u₁, hadj₁, rfl⟩ := exists_adj_of_mem_incidenceSet he₁.1
    have ht_cyc₁ : t ∈ cycleCompVerts hU s(t, u₁) :=
      unicyclicCycleVerts_subset_cycleCompVerts hU s(t, u₁) ht
    have hu₁_non : u₁ ∈ nonCycleCompVerts hU s(t, u₁) := by
      rcases endpoints_split_of_notMem hU hadj₁ he₁.2 with ⟨_, hu⟩ | ⟨ht', _⟩
      · exact hu
      · exact absurd ht_cyc₁ ((mem_nonCycleCompVerts_iff hU).mp ht')
    obtain ⟨p, _⟩ :=
      (reachable_deleteEdges_of_mem_nonCycleCompVerts
        hU hadj₁ he₁.2 hu₁_non hj₁).exists_isPath
    have ht_not_supp : t ∉ p.support := fun htp ↦
      (mem_nonCycleCompVerts_iff hU).mp
        (mem_nonCycleCompVerts_of_mem_support' hU hu₁_non p htp) ht_cyc₁
    have he₂_not : e₂ ∉ p.edges := by
      intro he₂_mem
      have ht_e₂ : t ∈ e₂ := he₂.1.2
      induction e₂ using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp ht_e₂ with rfl | rfl
        · exact ht_not_supp (p.fst_mem_support_of_mem_edges he₂_mem)
        · exact ht_not_supp (p.snd_mem_support_of_mem_edges he₂_mem)
    let p_del₂ : (G.deleteEdges {e₂}).Walk u₁ j :=
      (p.mapLe (deleteEdges_le {s(t, u₁)})).toDeleteEdges {e₂} (fun e' he' hmem ↦ by
        rw [Set.mem_singleton_iff] at hmem
        exact he₂_not (by simpa [hmem] using he'))
    have hadj₂ : (G.deleteEdges {e₂}).Adj t u₁ := deleteEdges_adj.mpr ⟨hadj₁, hne⟩
    have hreach₂ : (G.deleteEdges {e₂}).Reachable t j := hadj₂.reachable.trans ⟨p_del₂⟩
    have hj_cyc₂ : j ∈ cycleCompVerts hU e₂ :=
      (mem_cycleCompVerts_iff_of_notMem hU he₂.2 ht j).mpr hreach₂
    exact (mem_nonCycleCompVerts_iff hU).mp hj₂ hj_cyc₂
  have ht_branch : t ∈ branchVerts hU t :=
    (mem_branchVerts_iff hU).mpr (closestCycleVertex_eq_self hU ht)
  rw [branchSize_def, ← Finset.card_erase_add_one ht_branch, Nat.add_sub_cancel, hpart]
  exact Finset.card_biUnion hdisj

/-- Weighted branch sum identity: summing `n_t * d_{G \ e}(r, t)` over all cycle vertices
`t ∈ C` equals summing `d_{G \ e}(r, k^*)` over all vertices `k : V`. -/
theorem sum_branchSize_mul_dist_eq (hU : G.IsUnicyclic) (e : Sym2 V) (r : V) :
    ∑ t ∈ unicyclicCycleVerts hU,
        (branchSize hU t : ℝ) * ((G.deleteEdges {e}).dist r t : ℝ) =
      ∑ k : V, ((G.deleteEdges {e}).dist r (closestCycleVertex hU k) : ℝ) := by
  classical
  have hmaps :
      ∀ k ∈ (Finset.univ : Finset V), closestCycleVertex hU k ∈ unicyclicCycleVerts hU :=
    fun k _ ↦ closestCycleVertex_mem hU k
  symm
  calc ∑ k : V, ((G.deleteEdges {e}).dist r (closestCycleVertex hU k) : ℝ)
      = ∑ t ∈ unicyclicCycleVerts hU,
          ∑ k ∈ Finset.univ.filter (fun j ↦ closestCycleVertex hU j = t),
            ((G.deleteEdges {e}).dist r (closestCycleVertex hU k) : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps
          fun k ↦ ((G.deleteEdges {e}).dist r (closestCycleVertex hU k) : ℝ)).symm
    _ = ∑ t ∈ unicyclicCycleVerts hU,
          ∑ _k ∈ branchVerts hU t, ((G.deleteEdges {e}).dist r t : ℝ) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hfilt :
            (Finset.univ.filter fun j ↦ closestCycleVertex hU j = t) = branchVerts hU t := by
          ext j
          simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [(mem_branchVerts_iff hU).mp hk]
    _ = ∑ t ∈ unicyclicCycleVerts hU,
          (branchSize hU t : ℝ) * ((G.deleteEdges {e}).dist r t : ℝ) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, branchSize_def]

end CycleBranches

end Papers.arxiv_2201_02580
