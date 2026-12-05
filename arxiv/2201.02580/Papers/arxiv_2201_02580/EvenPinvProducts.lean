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

public import Papers.arxiv_2201_02580.EvenPinvCandidate

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Matrix Products `H * S = 0` and `M * H = I - n⁻¹ S` for Even Unicyclic Graphs

This module formalizes Theorem  from Section 2 of Ryan Hessert and
Sudipta Mallik, *"The Inverse of the Incidence Matrix of a Unicyclic Graph"* (`arXiv:2201.02580v1`,
`main.tex` lines 288–449).

## Main declarations

* `Papers.arxiv_2201_02580.unicyclicPinvCandidate_mul_distSignMatrix`:
  proof that `unicyclicPinvCandidate hU * distSignMatrix G = 0` for every even unicyclic graph `G`
  (Theorem , part (a)).
* `Papers.arxiv_2201_02580.edgeIncMatrix_mul_unicyclicPinvCandidate`:
  proof that `G.edgeIncMatrix ℝ * unicyclicPinvCandidate hU = 1 - (Fintype.card V : ℝ)⁻¹ •
  distSignMatrix G` for every even unicyclic graph `G` (Theorem ,
  part (b)).

## Source correspondence

* `main.tex` (Section 2, Theorem ,
  lines 288–449):
  - Part (a): `unicyclicPinvCandidate_mul_distSignMatrix`.
  - Part (b): `edgeIncMatrix_mul_unicyclicPinvCandidate`.

## Formalization Notes

See `Papers/arxiv_2201_02580/Errata.lean` and `README.md#formalization-notes` for line 438
inside the informal proof of Theorem  part (b) Case 3, where
$d(e_{p_1}, j) = d(i, j) - 1$ rather than $1 + d(i, j)$ (leaving the parity sign and theorem
statement unaffected).
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph
open scoped Matrix

/-! ### 1. Structural Incidence and Component Helpers -/

section IncidenceTreeHelpers

private lemma notMem_edges_of_notMem_support {V : Type*} {H : SimpleGraph V} {a b i : V}
    (p : H.Walk a b) (hi : i ∉ p.support) {e : Sym2 V} (hie : i ∈ e) : e ∉ p.edges := by
  intro he
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hie with rfl | rfl
    · exact hi (p.fst_mem_support_of_mem_edges he)
    · exact hi (p.snd_mem_support_of_mem_edges he)

private lemma reachable_deleteEdges_of_walk_notMem_support {V : Type*} {G H : SimpleGraph V}
    (hle : H ≤ G) {a b i : V} (p : H.Walk a b) (hi : i ∉ p.support) {e : Sym2 V}
    (hie : i ∈ e) : (G.deleteEdges {e}).Reachable a b :=
  ⟨(p.mapLe hle).toDeleteEdges {e} (fun _ he' hmem ↦
    notMem_edges_of_notMem_support p hi (Set.mem_singleton_iff.mp hmem ▸ hie) (by simpa using he'))⟩

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private lemma exists_adj_of_mem_incidenceFinset {t : V} {e : Sym2 V}
    (he : e ∈ G.incidenceFinset t) : ∃ u : V, G.Adj t u ∧ e = s(t, u) := by
  rw [mem_incidenceFinset] at he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk'_mem_incidenceSet_iff] at he
    rcases he.2 with rfl | rfl
    · exact ⟨b, he.1, rfl⟩
    · exact ⟨a, he.1.symm, Sym2.eq_swap⟩

private lemma other_endpoint_nonCycle_of_mem_cycle (hU : G.IsUnicyclic) {i v : V}
    (hadj : G.Adj i v) (hnot : s(i, v) ∉ (unicyclicCycle hU).edges)
    (hi : i ∈ cycleCompVerts hU s(i, v)) : v ∈ nonCycleCompVerts hU s(i, v) := by
  rcases endpoints_split_of_notMem hU hadj hnot with ⟨_, hv'⟩ | ⟨hi', _⟩
  · exact hv'
  · exact absurd hi ((mem_nonCycleCompVerts_iff hU).mp hi')

private lemma mem_nonCycleCompVerts_of_reachable (hU : G.IsUnicyclic) {e : Sym2 V}
    (hnot : e ∉ (unicyclicCycle hU).edges) {t u j : V} (ht : t ∈ unicyclicCycleVerts hU)
    (hu : u ∈ nonCycleCompVerts hU e) (hreach : (G.deleteEdges {e}).Reachable u j) :
    j ∈ nonCycleCompVerts hU e := by
  rw [mem_nonCycleCompVerts_iff, mem_cycleCompVerts_iff_of_notMem hU hnot ht]
  exact fun htj ↦ (mem_nonCycleCompVerts_iff hU).mp hu
    ((mem_cycleCompVerts_iff_of_notMem hU hnot ht u).mpr (htj.trans hreach.symm))

private lemma disjoint_nonCycleCompVerts_of_mem_incidence (hU : G.IsUnicyclic) {i : V}
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.incidenceFinset i) (he₂ : e₂ ∈ G.incidenceFinset i)
    (hne : e₁ ≠ e₂) (hnot₁ : e₁ ∉ (unicyclicCycle hU).edges)
    (hnot₂ : e₂ ∉ (unicyclicCycle hU).edges)
    (hi₁ : i ∈ cycleCompVerts hU e₁) (hi₂ : i ∈ cycleCompVerts hU e₂) :
    Disjoint (nonCycleCompVerts hU e₁) (nonCycleCompVerts hU e₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  obtain ⟨u₁, hadj₁, rfl⟩ := exists_adj_of_mem_incidenceFinset he₁
  have hu₁_non := other_endpoint_nonCycle_of_mem_cycle hU hadj₁ hnot₁ hi₁
  obtain ⟨p, _⟩ :=
    (reachable_deleteEdges_of_mem_nonCycleCompVerts hU hadj₁ hnot₁ hu₁_non hj₁).exists_isPath
  have hi_not : i ∉ p.support := fun hip ↦
    (mem_nonCycleCompVerts_iff hU).mp
      (mem_nonCycleCompVerts_of_mem_support hU hu₁_non p hip) hi₁
  have hreach_uj := reachable_deleteEdges_of_walk_notMem_support (deleteEdges_le {s(i, u₁)}) p
    hi_not (mem_incidenceFinset.mp he₂).2
  obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
  exact (mem_nonCycleCompVerts_iff hU).mp hj₂
    ((mem_cycleCompVerts_iff_of_notMem hU hnot₂ hu₀ j).mpr
      (((mem_cycleCompVerts_iff_of_notMem hU hnot₂ hu₀ i).mp hi₂).trans
        ((deleteEdges_adj.mpr ⟨hadj₁, hne⟩).reachable.trans hreach_uj)))

private lemma mem_support_of_mem_verts_cycleWalk (hU : G.IsUnicyclic) {w t : V}
    {c : G.Walk w w} (hc : c.IsCycle) (hceq : SimpleCycle.ofWalk c hc = unicyclicCycle hU)
    (ht : t ∈ unicyclicCycleVerts hU) : t ∈ c.support := by
  obtain ⟨e, he, hte⟩ := (mem_unicyclicCycleVerts_iff hU).mp ht
  have he_c : e ∈ c.edges := by rwa [← hceq, SimpleCycle.mem_edges_ofWalk_iff] at he
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hte with rfl | rfl
    · exact c.fst_mem_support_of_mem_edges he_c
    · exact c.snd_mem_support_of_mem_edges he_c

private lemma exists_cycle_incident_edges (hU : G.IsUnicyclic) {i : V}
    (hi : i ∈ unicyclicCycleVerts hU) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj i u₁ ∧ G.Adj i u₂ ∧
      s(i, u₁) ∈ (unicyclicCycle hU).edges ∧ s(i, u₂) ∈ (unicyclicCycle hU).edges ∧
      (∀ e ∈ G.incidenceFinset i,
        e = s(i, u₁) ∨ e = s(i, u₂) ∨ e ∉ (unicyclicCycle hU).edges) ∧
      (∀ t ∈ unicyclicCycleVerts hU, t ≠ i →
        (G.deleteEdges {s(i, u₁)}).dist i t + (G.deleteEdges {s(i, u₂)}).dist i t =
          (unicyclicCycle hU).length) := by
  classical
  obtain ⟨w, c₀, hc₀, hceq₀⟩ := (unicyclicCycle hU).exists_ofWalk_eq
  let c : G.Walk i i := c₀.rotate i (mem_support_of_mem_verts_cycleWalk hU hc₀ hceq₀ hi)
  have hc : c.IsCycle := hc₀.rotate _
  have hceq : SimpleCycle.ofWalk c hc = unicyclicCycle hU :=
    (SimpleCycle.ofWalk_rotate c₀ hc₀ _).trans hceq₀
  let u₁ := c.snd
  let u₂ := c.penultimate
  have hne_u : u₁ ≠ u₂ := hc.snd_ne_penultimate
  have hadj₁ := c.adj_snd hc.not_nil
  have hadj₂ := (c.adj_penultimate hc.not_nil).symm
  have he₁ : s(i, u₁) ∈ (unicyclicCycle hU).edges := by
    rw [← hceq, SimpleCycle.mem_edges_ofWalk_iff]
    cases hcw : c with
    | nil => exact absurd hcw hc.ne_nil
    | cons _ _ => simp [u₁, hcw]
  have he₂ : s(i, u₂) ∈ (unicyclicCycle hU).edges := by
    rw [← hceq, SimpleCycle.mem_edges_ofWalk_iff]
    have hrev : s(i, c.reverse.snd) ∈ c.reverse.edges := by
      cases hcr : c.reverse with
      | nil => exact absurd hcr hc.reverse.ne_nil
      | cons _ _ => simp
    rwa [c.snd_reverse, Walk.edges_reverse, List.mem_reverse] at hrev
  have hne_e : s(i, u₁) ≠ s(i, u₂) := fun heq ↦ by
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hne_u h
    · exact hadj₂.ne h
  have he_filter : (unicyclicCycle hU).edges.filter (fun e ↦ i ∈ e) = {s(i, u₁), s(i, u₂)} := by
    have hcard2 := (unicyclicCycle hU).card_edges_incident_of_mem
      ⟨s(i, u₁), he₁, Sym2.mem_mk_left i u₁⟩
    refine (Finset.eq_of_subset_of_card_le (fun e he ↦ ?_)
      (by rw [hcard2, Finset.card_pair hne_e])).symm
    rcases Finset.mem_insert.mp he with rfl | h2
    · exact Finset.mem_filter.mpr ⟨he₁, Sym2.mem_mk_left i u₁⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_singleton.mp h2 ▸ he₂, Finset.mem_singleton.mp h2 ▸ Sym2.mem_mk_left i u₂⟩
  refine ⟨u₁, u₂, hne_u, hadj₁, hadj₂, he₁, he₂, fun e he_inc ↦ ?_, fun t ht hti ↦ ?_⟩
  · by_cases he_cyc : e ∈ (unicyclicCycle hU).edges
    · have hmem : e ∈ ({s(i, u₁), s(i, u₂)} : Finset (Sym2 V)) := by
        rw [← he_filter, Finset.mem_filter]
        exact ⟨he_cyc, (mem_incidenceFinset.mp he_inc).2⟩
      rcases Finset.mem_insert.mp hmem with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
    · exact Or.inr (Or.inr he_cyc)
  · have ht_c := mem_support_of_mem_verts_cycleWalk hU hc hceq ht
    cases hcw : c with
    | nil => exact absurd hcw hc.ne_nil
    | @cons _ w₁ _ hadj_w q =>
      have hw₁_eq : w₁ = u₁ := by simp [u₁, hcw]
      subst hw₁_eq
      rcases (Walk.cons_isCycle_iff q hadj_w).mp (hcw ▸ hc) with ⟨hq, hnot_e1⟩
      have ht_q : t ∈ q.support := by
        rw [hcw, Walk.support_cons, List.mem_cons] at ht_c
        exact ht_c.resolve_left hti
      let q₁ := q.takeUntil t ht_q
      let q₂ := q.dropUntil t ht_q
      have hi_not_q₁ := Walk.endpoint_notMem_support_takeUntil hq ht_q hti.symm
      have hnot_p₁ : s(i, u₂) ∉ (Walk.cons hadj_w q₁).edges := by
        rw [Walk.edges_cons, List.mem_cons]
        rintro (heq | hmem)
        · exact hne_e heq.symm
        · exact notMem_edges_of_notMem_support q₁ hi_not_q₁ (Sym2.mem_mk_left i u₂) hmem
      have hnot_p₂ : s(i, u₁) ∉ q₂.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]
        exact fun hm ↦ hnot_e1 (q.edges_dropUntil_subset_edges ht_q hm)
      have hT₁ := hU.deleteEdge_isTree_of_mem he₁
      have hT₂ := hU.deleteEdge_isTree_of_mem he₂
      have hp₁' : ((Walk.cons hadj_w q₁).toDeleteEdge s(i, u₂) hnot_p₁).IsPath := by
        rw [Walk.isPath_def, Walk.support_transfer]
        exact ((Walk.cons_isPath_iff hadj_w q₁).mpr ⟨hq.takeUntil ht_q, hi_not_q₁⟩).support_nodup
      have hp₂' : (q₂.reverse.toDeleteEdge s(i, u₁) hnot_p₂).IsPath := by
        rw [Walk.isPath_def, Walk.support_transfer]
        exact (hq.dropUntil ht_q).reverse.support_nodup
      have hqlen : q₁.length + q₂.length = q.length := by
        rw [← Walk.length_append, Walk.take_spec q ht_q]
      have hclen : c.length = (unicyclicCycle hU).length := by
        rw [← SimpleCycle.length_ofWalk c hc, hceq]
      rw [← hT₁.uniquePath_length_eq_dist i t, ← hT₁.uniquePath_eq_of_isPath hp₂',
        ← hT₂.uniquePath_length_eq_dist i t, ← hT₂.uniquePath_eq_of_isPath hp₁',
        Walk.length_transfer, Walk.length_transfer, ← hclen, hcw, Walk.length_cons]
      simp only [Walk.length_reverse, Walk.length_cons]
      omega

end IncidenceTreeHelpers

/-! ### 2. Branch and Incidence Partition Helpers -/

section IncidencePartitionHelpers

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma exists_parent_edge_of_notMem_verts (hU : G.IsUnicyclic) {i : V}
    (hi : i ∉ unicyclicCycleVerts hU) :
    ∃ u₀ : V, G.Adj i u₀ ∧ s(i, u₀) ∈ G.incidenceFinset i ∧
      s(i, u₀) ∉ (unicyclicCycle hU).edges ∧ u₀ ∈ cycleCompVerts hU s(i, u₀) ∧
      i ∈ nonCycleCompVerts hU s(i, u₀) ∧
      (∀ e ∈ (G.incidenceFinset i).erase s(i, u₀),
        e ∉ (unicyclicCycle hU).edges ∧ i ∈ cycleCompVerts hU e) ∧
      (nonCycleCompVerts hU s(i, u₀)).erase i =
        ((G.incidenceFinset i).erase s(i, u₀)).biUnion (nonCycleCompVerts hU) ∧
      Set.PairwiseDisjoint (((G.incidenceFinset i).erase s(i, u₀)) : Set (Sym2 V))
        (nonCycleCompVerts hU) := by
  obtain ⟨p, hp⟩ := (closestCycleVertex_reachable hU i).exists_isPath
  have ht := closestCycleVertex_mem hU i
  have hit : i ≠ closestCycleVertex hU i := fun h ↦ hi (h ▸ ht)
  generalize ht_eq : closestCycleVertex hU i = t at p hp ht hit
  rcases p with _ | ⟨hadjF, q⟩
  · exact (hit rfl).elim
  · rename_i u₀
    obtain ⟨hadj₀, he₀_not⟩ := (unicyclicForest_adj hU).mp hadjF
    let e₀ := s(i, u₀)
    have he₀_inc := mem_incidenceFinset.mpr ((G.mem_incidenceSet i u₀).mpr hadj₀)
    have hi_not_q := ((Walk.cons_isPath_iff hadjF q).mp hp).2
    have hu₀_cyc : u₀ ∈ cycleCompVerts hU e₀ :=
      (mem_cycleCompVerts_iff_of_notMem hU he₀_not ht u₀).mpr
        (reachable_deleteEdges_of_walk_notMem_support (unicyclicForest_le hU) q hi_not_q
          (Sym2.mem_mk_left i u₀)).symm
    have hi_non : i ∈ nonCycleCompVerts hU e₀ := by
      rcases endpoints_split_of_notMem hU hadj₀ he₀_not with ⟨_, hu₀'⟩ | ⟨hi', _⟩
      · exact absurd hu₀_cyc ((mem_nonCycleCompVerts_iff hU).mp hu₀')
      · exact hi'
    have hother : ∀ e ∈ (G.incidenceFinset i).erase e₀,
        e ∉ (unicyclicCycle hU).edges ∧ i ∈ cycleCompVerts hU e := fun e he_mem ↦ by
      rw [Finset.mem_erase] at he_mem
      have he_not := fun hc ↦ hi (mem_unicyclicCycleVerts_of_mem_edges hU hc
        (mem_incidenceFinset.mp he_mem.2).2)
      let p_del : (G.deleteEdges {e}).Walk i t :=
        ((Walk.cons hadjF q).mapLe (unicyclicForest_le hU)).toDeleteEdges {e} fun e' he' hmem ↦ by
          rw [Set.mem_singleton_iff] at hmem
          subst hmem
          rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ (by simpa using he' :
            e' ∈ (Walk.cons hadjF q).edges)) with h1 | h2
          · exact he_mem.1 h1
          · exact notMem_edges_of_notMem_support q hi_not_q
              (mem_incidenceFinset.mp he_mem.2).2 h2
      exact ⟨he_not, (mem_cycleCompVerts_iff_of_notMem hU he_not ht i).mpr ⟨p_del.reverse⟩⟩
    have hpart : (nonCycleCompVerts hU e₀).erase i =
        ((G.incidenceFinset i).erase e₀).biUnion (nonCycleCompVerts hU) := by
      ext j
      rw [Finset.mem_biUnion]
      constructor
      · intro hj
        rw [Finset.mem_erase] at hj
        obtain ⟨r, hr⟩ := (reachable_deleteEdges_of_mem_nonCycleCompVerts hU hadj₀ he₀_not
          hi_non hj.2).exists_isPath
        rcases r with _ | ⟨hadjR, r'⟩
        · exact (hj.1 rfl).elim
        · rename_i v
          obtain ⟨hadj_iv, hne_e₀⟩ := deleteEdges_adj.mp hadjR
          have he_inc : s(i, v) ∈ (G.incidenceFinset i).erase e₀ := Finset.mem_erase.mpr
            ⟨hne_e₀, mem_incidenceFinset.mpr ((G.mem_incidenceSet i v).mpr hadj_iv)⟩
          obtain ⟨he_not, hi_cyc⟩ := hother s(i, v) he_inc
          exact ⟨s(i, v), he_inc, mem_nonCycleCompVerts_of_reachable hU he_not ht
            (other_endpoint_nonCycle_of_mem_cycle hU hadj_iv he_not hi_cyc)
            (reachable_deleteEdges_of_walk_notMem_support (deleteEdges_le {e₀}) r'
              ((Walk.cons_isPath_iff hadjR r').mp hr).2 (Sym2.mem_mk_left i v))⟩
      · rintro ⟨e, he_mem, hj_non⟩
        obtain ⟨he_not, hi_cyc⟩ := hother e he_mem
        rw [Finset.mem_erase] at he_mem
        obtain ⟨v, hadj_iv, rfl⟩ := exists_adj_of_mem_incidenceFinset he_mem.2
        have hv_non := other_endpoint_nonCycle_of_mem_cycle hU hadj_iv he_not hi_cyc
        obtain ⟨r, _⟩ := (reachable_deleteEdges_of_mem_nonCycleCompVerts hU hadj_iv he_not
          hv_non hj_non).exists_isPath
        have hi_not_r : i ∉ r.support := fun hir ↦ (mem_nonCycleCompVerts_iff hU).mp
          (mem_nonCycleCompVerts_of_mem_support hU hv_non r hir) hi_cyc
        exact Finset.mem_erase.mpr
          ⟨fun hji ↦ (mem_nonCycleCompVerts_iff hU).mp hj_non (hji ▸ hi_cyc),
            mem_nonCycleCompVerts_of_reachable hU he₀_not ht hi_non
              ((deleteEdges_adj.mpr ⟨hadj_iv, he_mem.1⟩).reachable.trans
                (reachable_deleteEdges_of_walk_notMem_support (deleteEdges_le {s(i, v)}) r
                  hi_not_r (Sym2.mem_mk_left i u₀)))⟩
    have hdisj : Set.PairwiseDisjoint (((G.incidenceFinset i).erase e₀) : Set (Sym2 V))
        (nonCycleCompVerts hU) := fun e₁ he₁ e₂ he₂ hne ↦ by
      rw [Finset.mem_coe] at he₁ he₂
      exact disjoint_nonCycleCompVerts_of_mem_incidence hU (Finset.mem_of_mem_erase he₁)
        (Finset.mem_of_mem_erase he₂) hne (hother e₁ he₁).1 (hother e₂ he₂).1
        (hother e₁ he₁).2 (hother e₂ he₂).2
    exact ⟨u₀, hadj₀, he₀_inc, he₀_not, hu₀_cyc, hi_non, hother, hpart, hdisj⟩

private lemma branchVerts_erase_eq_biUnion_and_disjoint (hU : G.IsUnicyclic) {i : V}
    (hi : i ∈ unicyclicCycleVerts hU) :
    let E_i := (G.incidenceFinset i).filter (· ∉ (unicyclicCycle hU).edges)
    (branchVerts hU i).erase i = E_i.biUnion (nonCycleCompVerts hU) ∧
      Set.PairwiseDisjoint (E_i : Set (Sym2 V)) (nonCycleCompVerts hU) := by
  intro E_i
  have hpart : (branchVerts hU i).erase i = E_i.biUnion (nonCycleCompVerts hU) := by
    ext j
    rw [Finset.mem_biUnion]
    constructor
    · intro hj
      rw [Finset.mem_erase, mem_branchVerts_iff] at hj
      obtain ⟨p, hp⟩ := (hj.2 ▸ closestCycleVertex_reachable hU j).symm.exists_isPath
      rcases p with _ | ⟨hadjF, q⟩
      · exact (hj.1 rfl).elim
      · rename_i u
        obtain ⟨hadj, he_not⟩ := (unicyclicForest_adj hU).mp hadjF
        exact ⟨s(i, u), Finset.mem_filter.mpr
          ⟨mem_incidenceFinset.mpr ((G.mem_incidenceSet i u).mpr hadj), he_not⟩,
          mem_nonCycleCompVerts_of_reachable hU he_not hi
            (other_endpoint_nonCycle_of_mem_cycle hU hadj he_not
              (unicyclicCycleVerts_subset_cycleCompVerts hU s(i, u) hi))
            (reachable_deleteEdges_of_walk_notMem_support (unicyclicForest_le hU) q
              ((Walk.cons_isPath_iff hadjF q).mp hp).2 (Sym2.mem_mk_left i u))⟩
    · rintro ⟨e, he_mem, hj⟩
      rw [Finset.mem_filter] at he_mem
      obtain ⟨u, hadj, rfl⟩ := exists_adj_of_mem_incidenceFinset he_mem.1
      have hi_cyc := unicyclicCycleVerts_subset_cycleCompVerts hU s(i, u) hi
      have hu_non := other_endpoint_nonCycle_of_mem_cycle hU hadj he_mem.2 hi_cyc
      obtain ⟨p, _⟩ := (reachable_deleteEdges_of_mem_nonCycleCompVerts hU hadj he_mem.2
        hu_non hj).exists_isPath
      let pG : G.Walk u j := p.mapLe (deleteEdges_le {s(i, u)})
      have hnot_cyc : ∀ e' ∈ pG.edges, e' ∉ ((unicyclicCycle hU).edges : Set (Sym2 V)) := by
        intro e' he' he'_cyc
        have he'_p : e' ∈ p.edges := by simpa [pG] using he'
        induction e' using Sym2.ind with
        | _ x y =>
          have hx_non := mem_nonCycleCompVerts_of_mem_support hU hu_non p
            (p.fst_mem_support_of_mem_edges he'_p)
          exact (mem_nonCycleCompVerts_iff hU).mp hx_non
            (unicyclicCycleVerts_subset_cycleCompVerts hU s(i, u)
              (mem_unicyclicCycleVerts_of_mem_edges hU he'_cyc (Sym2.mem_mk_left x y)))
      have hreach_F : (unicyclicForest hU).Reachable u j := by
        rw [unicyclicForest_def]
        exact ⟨pG.toDeleteEdges ((unicyclicCycle hU).edges : Set (Sym2 V)) hnot_cyc⟩
      have hadjF : (unicyclicForest hU).Adj i u := (unicyclicForest_adj hU).mpr ⟨hadj, he_mem.2⟩
      exact Finset.mem_erase.mpr ⟨fun hji ↦ (mem_nonCycleCompVerts_iff hU).mp hj (hji ▸ hi_cyc),
        (mem_branchVerts_iff hU).mpr
          (closestCycleVertex_eq_of_mem_of_reachable hU hi (hadjF.reachable.trans hreach_F).symm)⟩
  have hdisj : Set.PairwiseDisjoint (E_i : Set (Sym2 V)) (nonCycleCompVerts hU) :=
    fun e₁ he₁ e₂ he₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      exact disjoint_nonCycleCompVerts_of_mem_incidence hU he₁.1 he₂.1 hne he₁.2 he₂.2
        (unicyclicCycleVerts_subset_cycleCompVerts hU e₁ hi)
        (unicyclicCycleVerts_subset_cycleCompVerts hU e₂ hi)
  exact ⟨hpart, hdisj⟩

end IncidencePartitionHelpers

/-! ### 3. Products `H * S` and `M * H` -/

section MatrixProductsMH

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]

private lemma offDiag_target_eq (i j : V) (hji : j ≠ i) :
    (1 - ((Fintype.card V : ℝ)⁻¹) • distSignMatrix G) i j =
      -(-1 : ℝ) ^ G.dist i j / (Fintype.card V : ℝ) := by
  rw [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hji), zero_sub, Matrix.smul_apply,
    smul_eq_mul, distSignMatrix_apply, div_eq_mul_inv]
  ring

private lemma diag_target_eq (i : V) (hn : (Fintype.card V : ℝ) ≠ 0) :
    (1 - ((Fintype.card V : ℝ)⁻¹) • distSignMatrix G) i i =
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, distSignMatrix_apply,
    dist_self, pow_zero, mul_one, inv_eq_one_div, sub_div, div_self hn]

variable [DecidableRel G.Adj]

private lemma sum_edgeFinset_ite_mem_eq_sum_incidenceFinset (i : V)
    (f : G.edgeFinset → ℝ) (g : Sym2 V → ℝ) (hg : ∀ e : G.edgeFinset, g e.1 = f e) :
    (∑ e : G.edgeFinset, if i ∈ e.1 then f e else 0) = ∑ e ∈ G.incidenceFinset i, g e := by
  rw [← Finset.sum_filter (p := fun e : G.edgeFinset ↦ i ∈ e.1)]
  refine Finset.sum_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    (fun e _ ↦ (hg e).symm)
  · intro e he
    rw [Finset.mem_filter] at he
    rw [incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨e.2, he.2⟩
  · intro e he
    rw [incidenceFinset_eq_filter, Finset.mem_filter] at he
    exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩

private lemma nonCycle_mul_distSign_entry_zero (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {e : G.edgeFinset} (he : e.1 ∉ (unicyclicCycle hU).edges) (j : V) :
    ∑ k : V, unicyclicPinvCandidate hU e k * distSignMatrix G k j = 0 := by
  have heSet := G.mem_edgeFinset.mp e.2
  rw [← cycleCompVerts_union_nonCycleCompVerts hU e.1,
    Finset.sum_union (disjoint_cycleCompVerts_nonCycleCompVerts hU e.1)]
  have hconst : ∀ (S : Finset V) (a : ℝ), (∑ _k ∈ S, a) = (S.card : ℝ) * a := fun S a ↦ by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hterm : ∀ (S : Finset V) (s c : ℝ)
      (h : ∀ k ∈ S, unicyclicPinvCandidate hU e k * distSignMatrix G k j =
        s * (-1 : ℝ) ^ G.edgeDist j e.1 * c / (Fintype.card V : ℝ)),
      ∑ k ∈ S, unicyclicPinvCandidate hU e k * distSignMatrix G k j =
        (S.card : ℝ) * (s * (-1 : ℝ) ^ G.edgeDist j e.1 * c / (Fintype.card V : ℝ)) :=
    fun S s c h ↦ by rw [Finset.sum_congr rfl h, hconst]
  by_cases hj : j ∈ nonCycleCompVerts hU e.1
  · rw [hterm _ (-1) ((nonCycleCompVerts hU e.1).card : ℝ) (fun k hk ↦ by
        rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU he hk,
          distSignMatrix_apply, div_mul_eq_mul_div, mul_assoc,
          mul_comm ((nonCycleCompVerts hU e.1).card : ℝ), ← mul_assoc, ← pow_add,
          parity1_nonCycle_nonCycle_of_mem_cycleCompVerts hU hBip heSet he hj hk]
        ring),
      hterm _ 1 ((cycleCompVerts hU e.1).card : ℝ) (fun k hk ↦ by
        rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU he hk,
          distSignMatrix_apply, div_mul_eq_mul_div, mul_assoc,
          mul_comm ((cycleCompVerts hU e.1).card : ℝ), ← mul_assoc, ← pow_add,
          parity1_nonCycle_nonCycle_of_mem_nonCycleCompVerts hU hBip heSet he hj hk]
        ring)]
    ring
  · have hj_cyc : j ∈ cycleCompVerts hU e.1 := by
      by_contra hnot
      exact hj ((mem_nonCycleCompVerts_iff hU).mpr hnot)
    rw [hterm _ 1 ((nonCycleCompVerts hU e.1).card : ℝ) (fun k hk ↦ by
        rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU he hk,
          distSignMatrix_apply, div_mul_eq_mul_div, mul_assoc,
          mul_comm ((nonCycleCompVerts hU e.1).card : ℝ), ← mul_assoc, ← pow_add,
          parity1_nonCycle_cycle_of_mem_cycleCompVerts hU hBip heSet he hj_cyc hk]
        ring),
      hterm _ (-1) ((cycleCompVerts hU e.1).card : ℝ) (fun k hk ↦ by
        rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU he hk,
          distSignMatrix_apply, div_mul_eq_mul_div, mul_assoc,
          mul_comm ((cycleCompVerts hU e.1).card : ℝ), ← mul_assoc, ← pow_add,
          parity1_nonCycle_cycle_of_mem_nonCycleCompVerts hU hBip heSet he hj_cyc hk]
        ring)]
    ring

/-- Matrix identity `H * distSignMatrix G = 0` for any even unicyclic graph `G`. -/
theorem unicyclicPinvCandidate_mul_distSignMatrix (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    unicyclicPinvCandidate hU * distSignMatrix G = 0 := by
  ext e j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases he : e.1 ∈ (unicyclicCycle hU).edges
  · let r := e.1.out.1
    have hr : r ∈ e.1 := Sym2.out_fst_mem e.1
    have hterm : ∀ k : V, unicyclicPinvCandidate hU e k * distSignMatrix G k j =
        ((-1 : ℝ) ^ (G.deleteEdges {e.1}).dist r j /
          ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ))) *
          (-(Fintype.card V : ℝ) * ((G.deleteEdges {e.1}).dist r (closestCycleVertex hU k) : ℝ) +
            ∑ t ∈ unicyclicCycleVerts hU,
              (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist r t : ℝ)) := fun k ↦ by
      rw [unicyclicPinvCandidate_apply_of_mem hU hBip he hr k, distSignMatrix_apply]
      have he' : s(e.1.out.1, e.1.out.2) ∈ (unicyclicCycle hU).edges := by
        rwa [e.1.mk_fst_out_snd_out]
      have hpar := parity1_cycle hU hBip he' j k
      rw [e.1.mk_fst_out_snd_out] at hpar
      rw [div_mul_eq_mul_div, mul_right_comm _ _ ((-1 : ℝ) ^ G.dist k j), ← pow_add, hpar]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← parity1_weighted_sum hU e.1 r]
    ring
  · exact nonCycle_mul_distSign_entry_zero hU hBip he j

private lemma sum_nonCycle_eval_of_mem_cycleCompVerts (hU : G.IsUnicyclic) {i j : V}
    (E : Finset (Sym2 V)) (hE_inc : ∀ e ∈ E, e ∈ G.incidenceFinset i)
    (hE_cyc : ∀ e ∈ E, e ∉ (unicyclicCycle hU).edges ∧ i ∈ cycleCompVerts hU e)
    (hE_j : ∀ e ∈ E, j ∈ cycleCompVerts hU e)
    (g : Sym2 V → ℝ)
    (hg : ∀ e (he : e ∈ G.edgeFinset), g e = unicyclicPinvCandidate hU ⟨e, he⟩ j) :
    ∑ e ∈ E, g e =
      (-1 : ℝ) ^ G.dist i j * (∑ e ∈ E, ((nonCycleCompVerts hU e).card : ℝ)) /
        (Fintype.card V : ℝ) := by
  have hcongr : ∑ e ∈ E, g e =
      ∑ e ∈ E, (-1 : ℝ) ^ G.dist i j * ((nonCycleCompVerts hU e).card : ℝ) /
        (Fintype.card V : ℝ) := Finset.sum_congr rfl fun e he_mem ↦ by
    have he_inc := hE_inc e he_mem
    have he_edge := G.incidenceFinset_subset i he_inc
    obtain ⟨hnot, hi_cyc⟩ := hE_cyc e he_mem
    obtain ⟨v, hadj_iv, rfl⟩ := exists_adj_of_mem_incidenceFinset he_inc
    rw [hg s(i, v) he_edge, unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU
        (e := ⟨s(i, v), he_edge⟩) hnot (hE_j s(i, v) he_mem),
      neg_one_pow_edgeDist_eq_of_adj_cycle hU hadj_iv hi_cyc
        (other_endpoint_nonCycle_of_mem_cycle hU hadj_iv hnot hi_cyc) (hE_j s(i, v) he_mem)]
  rw [hcongr]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]

private lemma sum_nonCycle_eval_of_mem_biUnion (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {i j : V} (E : Finset (Sym2 V)) (hE_inc : ∀ e ∈ E, e ∈ G.incidenceFinset i)
    (hE_cyc : ∀ e ∈ E, e ∉ (unicyclicCycle hU).edges ∧ i ∈ cycleCompVerts hU e)
    (hdisj : Set.PairwiseDisjoint (E : Set (Sym2 V)) (nonCycleCompVerts hU))
    {e₀ : Sym2 V} (he₀ : e₀ ∈ E) (hj_non₀ : j ∈ nonCycleCompVerts hU e₀)
    (g : Sym2 V → ℝ)
    (hg : ∀ e (he : e ∈ G.edgeFinset), g e = unicyclicPinvCandidate hU ⟨e, he⟩ j) :
    ∑ e ∈ E, g e = (-1 : ℝ) ^ G.dist i j *
      ((∑ e ∈ E, ((nonCycleCompVerts hU e).card : ℝ)) - (Fintype.card V : ℝ)) /
      (Fintype.card V : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := four_le_card hU hBip; omega)
  have he₀_inc := hE_inc e₀ he₀
  have he₀_edge := G.incidenceFinset_subset i he₀_inc
  obtain ⟨hnot₀, hi_cyc₀⟩ := hE_cyc e₀ he₀
  obtain ⟨v₀, hadj₀, rfl⟩ := exists_adj_of_mem_incidenceFinset he₀_inc
  have hg₀ : g s(i, v₀) = -(-1 : ℝ) ^ G.dist i j * ((cycleCompVerts hU s(i, v₀)).card : ℝ) /
      (Fintype.card V : ℝ) := by
    rw [hg s(i, v₀) he₀_edge, unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU
        (e := ⟨s(i, v₀), he₀_edge⟩) hnot₀ hj_non₀,
      neg_one_pow_edgeDist_succ_of_adj_cycle hU hadj₀ hi_cyc₀
        (other_endpoint_nonCycle_of_mem_cycle hU hadj₀ hnot₀ hi_cyc₀) hj_non₀]
  have hsum := sum_nonCycle_eval_of_mem_cycleCompVerts hU (E.erase s(i, v₀))
    (fun e hm ↦ hE_inc e (Finset.mem_of_mem_erase hm))
    (fun e hm ↦ hE_cyc e (Finset.mem_of_mem_erase hm)) (fun e hm ↦ by
      by_contra hnot_cyc
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_of_mem_erase hm) he₀
        (Finset.mem_erase.mp hm).1) ((mem_nonCycleCompVerts_iff hU).mpr hnot_cyc) hj_non₀) g hg
  have hadd := Finset.add_sum_erase E (fun e ↦ ((nonCycleCompVerts hU e).card : ℝ)) he₀
  have htot : ((cycleCompVerts hU s(i, v₀)).card : ℝ) +
      ((nonCycleCompVerts hU s(i, v₀)).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast card_cycleCompVerts_add_card_nonCycleCompVerts hU s(i, v₀)
  rw [← Finset.add_sum_erase E g he₀, hg₀, hsum]
  field_simp [hn]
  linarith

private lemma edgeIncMatrix_mul_unicyclicPinvCandidate_of_notMem (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {i : V} (hi : i ∉ unicyclicCycleVerts hU) (j : V) :
    (G.edgeIncMatrix ℝ * unicyclicPinvCandidate hU) i j =
      (1 - ((Fintype.card V : ℝ)⁻¹) • distSignMatrix G) i j := by
  have hn : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := four_le_card hU hBip; omega)
  let g : Sym2 V → ℝ := fun e ↦
    if he : e ∈ G.edgeFinset then unicyclicPinvCandidate hU ⟨e, he⟩ j else 0
  have hg_eq : ∀ e (he : e ∈ G.edgeFinset), g e = unicyclicPinvCandidate hU ⟨e, he⟩ j :=
    fun e he ↦ by dsimp only [g]; split_ifs; rfl
  rw [edgeIncMatrix_mul_apply, sum_edgeFinset_ite_mem_eq_sum_incidenceFinset i
    (fun e ↦ unicyclicPinvCandidate hU e j) g (fun e ↦ hg_eq e.1 e.2)]
  obtain ⟨u₀, hadj₀, he₀_inc, he₀_not, hu₀_cyc, hi_non, hother, hpart, hdisj⟩ :=
    exists_parent_edge_of_notMem_verts hU hi
  let e₀ := s(i, u₀)
  let E_other := (G.incidenceFinset i).erase e₀
  have he₀_edge := G.incidenceFinset_subset i he₀_inc
  rw [← Finset.add_sum_erase (G.incidenceFinset i) g he₀_inc]
  have hcard_part_R : ((nonCycleCompVerts hU e₀).card : ℝ) - 1 =
      ∑ e ∈ E_other, ((nonCycleCompVerts hU e).card : ℝ) := by
    have h1 : 1 ≤ (nonCycleCompVerts hU e₀).card := Finset.card_pos.mpr ⟨i, hi_non⟩
    have hnat : (nonCycleCompVerts hU e₀).card - 1 =
        ∑ e ∈ E_other, (nonCycleCompVerts hU e).card := by
      rw [← Finset.card_erase_of_mem hi_non, hpart]
      exact Finset.card_biUnion (fun _ hx _ hy hxy ↦ hdisj hx hy hxy)
    have hcast : (((nonCycleCompVerts hU e₀).card - 1 : ℕ) : ℝ) =
        ∑ e ∈ E_other, ((nonCycleCompVerts hU e).card : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub h1, Nat.cast_one] at hcast
  have hcard_tot : ((cycleCompVerts hU e₀).card : ℝ) +
      ((nonCycleCompVerts hU e₀).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast card_cycleCompVerts_add_card_nonCycleCompVerts hU e₀
  by_cases hji : j = i
  · rcases hji with rfl
    have hg₀ : g e₀ = ((cycleCompVerts hU e₀).card : ℝ) / (Fintype.card V : ℝ) := by
      rw [hg_eq e₀ he₀_edge, unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU
          (e := ⟨e₀, he₀_edge⟩) he₀_not hi_non,
        hU.1.edgeDist_eq_zero_iff.mpr (Sym2.mem_mk_left j u₀), pow_zero, one_mul]
    have hsum := sum_nonCycle_eval_of_mem_cycleCompVerts hU E_other
      (fun _ hm ↦ Finset.mem_of_mem_erase hm) hother (fun e hm ↦ (hother e hm).2) g hg_eq
    rw [hg₀, hsum, dist_self, pow_zero, one_mul, ← hcard_part_R, diag_target_eq j hn]
    field_simp [hn]
    linarith
  · rw [offDiag_target_eq i j hji]
    by_cases hj_non₀ : j ∈ nonCycleCompVerts hU e₀
    · have hj_erase : j ∈ (nonCycleCompVerts hU e₀).erase i := Finset.mem_erase.mpr ⟨hji, hj_non₀⟩
      rw [hpart, Finset.mem_biUnion] at hj_erase
      obtain ⟨e₂, he₂_mem, hj_non₂⟩ := hj_erase
      have hg₀ : g e₀ = (-1 : ℝ) ^ G.dist i j * ((cycleCompVerts hU e₀).card : ℝ) /
          (Fintype.card V : ℝ) := by
        rw [hg_eq e₀ he₀_edge, unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU
            (e := ⟨e₀, he₀_edge⟩) he₀_not hj_non₀,
          neg_one_pow_edgeDist_eq_of_adj_nonCycle hU hadj₀ hi_non hu₀_cyc hj_non₀]
      have hsum := sum_nonCycle_eval_of_mem_biUnion hU hBip E_other
        (fun _ hm ↦ Finset.mem_of_mem_erase hm) hother hdisj he₂_mem hj_non₂ g hg_eq
      rw [hg₀, hsum, ← hcard_part_R]
      field_simp [hn]
      linarith
    · have hj_cyc₀ : j ∈ cycleCompVerts hU e₀ := by
        by_contra hnot
        exact hj_non₀ ((mem_nonCycleCompVerts_iff hU).mpr hnot)
      have hg₀ : g e₀ = -(-1 : ℝ) ^ G.dist i j * ((nonCycleCompVerts hU e₀).card : ℝ) /
          (Fintype.card V : ℝ) := by
        rw [hg_eq e₀ he₀_edge, unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU
            (e := ⟨e₀, he₀_edge⟩) he₀_not hj_cyc₀,
          neg_one_pow_edgeDist_succ_of_adj_nonCycle hU hadj₀ hi_non hu₀_cyc hj_cyc₀]
      have hsum := sum_nonCycle_eval_of_mem_cycleCompVerts hU E_other
        (fun _ hm ↦ Finset.mem_of_mem_erase hm) hother (fun e hm ↦ by
          by_contra hnot_cyc
          have hj_er : j ∈ (nonCycleCompVerts hU e₀).erase i := by
            rw [hpart, Finset.mem_biUnion]
            exact ⟨e, hm, (mem_nonCycleCompVerts_iff hU).mpr hnot_cyc⟩
          exact (mem_nonCycleCompVerts_iff hU).mp (Finset.mem_erase.mp hj_er).2 hj_cyc₀) g hg_eq
      rw [hg₀, hsum, ← hcard_part_R]
      field_simp [hn]
      ring

private lemma sum_cycle_pair_eval (hU : G.IsUnicyclic) (hBip : G.IsBipartite) {i j u₁ u₂ : V}
    (hi : i ∈ unicyclicCycleVerts hU) (he₁ : s(i, u₁) ∈ (unicyclicCycle hU).edges)
    (he₂ : s(i, u₂) ∈ (unicyclicCycle hU).edges) (he₁_edge : s(i, u₁) ∈ G.edgeFinset)
    (he₂_edge : s(i, u₂) ∈ G.edgeFinset)
    (hpair_dist : ∀ t ∈ unicyclicCycleVerts hU, t ≠ i →
      (G.deleteEdges {s(i, u₁)}).dist i t + (G.deleteEdges {s(i, u₂)}).dist i t =
        (unicyclicCycle hU).length) :
    unicyclicPinvCandidate hU ⟨s(i, u₁), he₁_edge⟩ j +
        unicyclicPinvCandidate hU ⟨s(i, u₂), he₂_edge⟩ j =
      ((-1 : ℝ) ^ G.dist i j / ((Fintype.card V : ℝ) * ((unicyclicCycle hU).length : ℝ))) *
        (-(Fintype.card V : ℝ) *
            (((G.deleteEdges {s(i, u₁)}).dist i (closestCycleVertex hU j) : ℝ) +
              ((G.deleteEdges {s(i, u₂)}).dist i (closestCycleVertex hU j) : ℝ)) +
          ((Fintype.card V : ℝ) - (branchSize hU i : ℝ)) * ((unicyclicCycle hU).length : ℝ)) := by
  obtain ⟨col⟩ := coloringBool_of_isBipartite hBip
  have hsign : ∀ e ∈ (unicyclicCycle hU).edges,
      (-1 : ℝ) ^ (G.deleteEdges {e}).dist i j = (-1 : ℝ) ^ G.dist i j := fun e he ↦ by
    let col_e : (G.deleteEdges {e}).Coloring Bool :=
      Coloring.mk col fun hadj ↦ col.valid (deleteEdges_le {e} hadj)
    rw [neg_one_pow_dist_eq_colorSign (hU.deleteEdge_isTree_of_mem he).connected col_e i j,
      neg_one_pow_dist_eq_colorSign hU.1 col i j]
    rfl
  have hsum_t : (∑ t ∈ unicyclicCycleVerts hU,
        (branchSize hU t : ℝ) * ((G.deleteEdges {s(i, u₁)}).dist i t : ℝ)) +
      ∑ t ∈ unicyclicCycleVerts hU,
        (branchSize hU t : ℝ) * ((G.deleteEdges {s(i, u₂)}).dist i t : ℝ) =
      ((Fintype.card V : ℝ) - (branchSize hU i : ℝ)) * ((unicyclicCycle hU).length : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ hi, dist_self, dist_self,
      Nat.cast_zero, mul_zero, add_zero, zero_add]
    have hcongr : ∑ t ∈ (unicyclicCycleVerts hU).erase i,
        ((branchSize hU t : ℝ) * ((G.deleteEdges {s(i, u₁)}).dist i t : ℝ) +
          (branchSize hU t : ℝ) * ((G.deleteEdges {s(i, u₂)}).dist i t : ℝ)) =
        ∑ t ∈ (unicyclicCycleVerts hU).erase i,
          (branchSize hU t : ℝ) * ((unicyclicCycle hU).length : ℝ) :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [Finset.mem_erase] at ht
        have hdt : ((G.deleteEdges {s(i, u₁)}).dist i t : ℝ) +
            ((G.deleteEdges {s(i, u₂)}).dist i t : ℝ) = ((unicyclicCycle hU).length : ℝ) := by
          exact_mod_cast hpair_dist t ht.2 ht.1
        rw [← mul_add, hdt]
    have htot : ∑ t ∈ unicyclicCycleVerts hU, (branchSize hU t : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast sum_branchSize_eq_card hU
    rw [← Finset.add_sum_erase (unicyclicCycleVerts hU) (fun t ↦ (branchSize hU t : ℝ)) hi] at htot
    rw [hcongr, ← Finset.sum_mul]
    nlinarith
  rw [unicyclicPinvCandidate_apply_of_mem hU hBip he₁ (Sym2.mem_mk_left i u₁) j,
    unicyclicPinvCandidate_apply_of_mem hU hBip he₂ (Sym2.mem_mk_left i u₂) j,
    hsign _ he₁, hsign _ he₂]
  have hrw : ∀ a b₁ b₂ c₁ c₂ d : ℝ,
      (a * (-d * b₁ + c₁)) / (d * ((unicyclicCycle hU).length : ℝ)) +
        (a * (-d * b₂ + c₂)) / (d * ((unicyclicCycle hU).length : ℝ)) =
      (a / (d * ((unicyclicCycle hU).length : ℝ))) * (-d * (b₁ + b₂) + (c₁ + c₂)) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hrw, hsum_t]

private lemma edgeIncMatrix_mul_unicyclicPinvCandidate_of_mem (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {i : V} (hi : i ∈ unicyclicCycleVerts hU) (j : V) :
    (G.edgeIncMatrix ℝ * unicyclicPinvCandidate hU) i j =
      (1 - ((Fintype.card V : ℝ)⁻¹) • distSignMatrix G) i j := by
  have hn : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := four_le_card hU hBip; omega)
  have hc : ((unicyclicCycle hU).length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := four_le_unicyclicCycle_length hU hBip; omega)
  let g : Sym2 V → ℝ := fun e ↦
    if he : e ∈ G.edgeFinset then unicyclicPinvCandidate hU ⟨e, he⟩ j else 0
  have hg_eq : ∀ e (he : e ∈ G.edgeFinset), g e = unicyclicPinvCandidate hU ⟨e, he⟩ j :=
    fun e he ↦ by dsimp only [g]; split_ifs; rfl
  rw [edgeIncMatrix_mul_apply, sum_edgeFinset_ite_mem_eq_sum_incidenceFinset i
    (fun e ↦ unicyclicPinvCandidate hU e j) g (fun e ↦ hg_eq e.1 e.2)]
  obtain ⟨u₁, u₂, hne_u, hadj₁, hadj₂, he₁, he₂, hsplit_inc, hpair_dist⟩ :=
    exists_cycle_incident_edges hU hi
  let e₁ := s(i, u₁)
  let e₂ := s(i, u₂)
  have he₁_inc := mem_incidenceFinset.mpr ((G.mem_incidenceSet i u₁).mpr hadj₁)
  have he₂_inc := mem_incidenceFinset.mpr ((G.mem_incidenceSet i u₂).mpr hadj₂)
  have he₁_edge := G.incidenceFinset_subset i he₁_inc
  have he₂_edge := G.incidenceFinset_subset i he₂_inc
  have hne_e : e₁ ≠ e₂ := fun heq ↦ by
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hne_u h
    · exact hadj₂.ne h
  let E_i := (G.incidenceFinset i).filter (· ∉ (unicyclicCycle hU).edges)
  have hsplit_sum : ∑ e ∈ G.incidenceFinset i, g e = g e₁ + g e₂ + ∑ e ∈ E_i, g e := by
    rw [← Finset.add_sum_erase _ _ he₁_inc,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_e.symm, he₂_inc⟩), ← add_assoc]
    congr 2
    ext e
    simp only [Finset.mem_erase, Finset.mem_filter, E_i]
    refine ⟨fun ⟨h2, h1, hinc⟩ ↦ ⟨hinc, fun hc ↦ ?_⟩, fun ⟨hinc, hnot⟩ ↦
      ⟨fun h ↦ hnot (h ▸ he₂), fun h ↦ hnot (h ▸ he₁), hinc⟩⟩
    rcases hsplit_inc e hinc with rfl | rfl | hnot <;> tauto
  have hg_cyc := sum_cycle_pair_eval (j := j) hU hBip hi he₁ he₂ he₁_edge he₂_edge hpair_dist
  rw [← hg_eq e₁ he₁_edge, ← hg_eq e₂ he₂_edge] at hg_cyc
  obtain ⟨hpart, hdisj⟩ := branchVerts_erase_eq_biUnion_and_disjoint hU hi
  have hbranch_sum : ∑ e ∈ E_i, ((nonCycleCompVerts hU e).card : ℝ) =
      (branchSize hU i : ℝ) - 1 := by
    have h1 : 1 ≤ branchSize hU i := one_le_branchSize hU hi
    have hcast : ((branchSize hU i - 1 : ℕ) : ℝ) =
        ∑ e ∈ E_i, ((nonCycleCompVerts hU e).card : ℝ) := by
      exact_mod_cast branchSize_sub_one_eq_sum_nonCycleCompVerts hU hi
    rw [Nat.cast_sub h1, Nat.cast_one] at hcast
    exact hcast.symm
  have hEi_cyc : ∀ e ∈ E_i, e ∉ (unicyclicCycle hU).edges ∧ i ∈ cycleCompVerts hU e :=
    fun e hm ↦ ⟨(Finset.mem_filter.mp hm).2, unicyclicCycleVerts_subset_cycleCompVerts hU e hi⟩
  rw [hsplit_sum]
  by_cases hji : j = i
  · rcases hji with rfl
    simp only [closestCycleVertex_eq_self hU hi, dist_self, Nat.cast_zero, add_zero, mul_zero,
      zero_add, pow_zero] at hg_cyc
    have hsum := sum_nonCycle_eval_of_mem_cycleCompVerts hU E_i
      (fun _ hm ↦ (Finset.mem_filter.mp hm).1) hEi_cyc (fun e hm ↦ (hEi_cyc e hm).2) g hg_eq
    rw [hg_cyc, hsum, dist_self, pow_zero, one_mul, hbranch_sum, diag_target_eq j hn]
    field_simp [hn, hc]
    ring
  · rw [offDiag_target_eq i j hji]
    by_cases hcl : closestCycleVertex hU j = i
    · have hj_branch : j ∈ (branchVerts hU i).erase i :=
        Finset.mem_erase.mpr ⟨hji, (mem_branchVerts_iff hU).mpr hcl⟩
      rw [hpart, Finset.mem_biUnion] at hj_branch
      obtain ⟨e₀, he₀_mem, hj_non₀⟩ := hj_branch
      simp only [hcl, dist_self, Nat.cast_zero, add_zero, mul_zero, zero_add] at hg_cyc
      have hsum := sum_nonCycle_eval_of_mem_biUnion hU hBip E_i
        (fun _ hm ↦ (Finset.mem_filter.mp hm).1) hEi_cyc hdisj he₀_mem hj_non₀ g hg_eq
      rw [hg_cyc, hsum, hbranch_sum]
      field_simp [hn, hc]
      ring
    · have hpair_j : ((G.deleteEdges {e₁}).dist i (closestCycleVertex hU j) : ℝ) +
          ((G.deleteEdges {e₂}).dist i (closestCycleVertex hU j) : ℝ) =
          ((unicyclicCycle hU).length : ℝ) := by
        exact_mod_cast hpair_dist (closestCycleVertex hU j) (closestCycleVertex_mem hU j) hcl
      rw [hpair_j] at hg_cyc
      have hsum := sum_nonCycle_eval_of_mem_cycleCompVerts hU E_i
        (fun _ hm ↦ (Finset.mem_filter.mp hm).1) hEi_cyc (fun e hm ↦ by
          by_contra hnot_cyc
          have hj_er : j ∈ (branchVerts hU i).erase i := by
            rw [hpart, Finset.mem_biUnion]
            exact ⟨e, hm, (mem_nonCycleCompVerts_iff hU).mpr hnot_cyc⟩
          exact hcl ((mem_branchVerts_iff hU).mp (Finset.mem_erase.mp hj_er).2)) g hg_eq
      rw [hg_cyc, hsum, hbranch_sum]
      field_simp [hn, hc]
      ring

/-- Matrix identity `G.edgeIncMatrix ℝ * H = 1 - (Fintype.card V : ℝ)⁻¹ • distSignMatrix G`
for any even unicyclic graph `G`. -/
theorem edgeIncMatrix_mul_unicyclicPinvCandidate (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) :
    G.edgeIncMatrix ℝ * unicyclicPinvCandidate hU =
      1 - ((Fintype.card V : ℝ)⁻¹) • distSignMatrix G := by
  ext i j
  by_cases hi : i ∈ unicyclicCycleVerts hU
  · exact edgeIncMatrix_mul_unicyclicPinvCandidate_of_mem hU hBip hi j
  · exact edgeIncMatrix_mul_unicyclicPinvCandidate_of_notMem hU hBip hi j

end MatrixProductsMH

end Papers.arxiv_2201_02580
