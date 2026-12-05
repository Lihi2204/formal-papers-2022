module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2205_03357.Potential

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Graph Surgery Operations and Degree-Sum Reductions

Component-vertex merging (`mergeCompVertices`), connected single-edge swap (`edgeSwap`) and
universal-vertex existence for connected maximizers of strictly convex degree sums, and
incident-edge deletion (`G.deleteIncidenceSet v`) and neighbor degree-sum bounds
(`sum_degree_neighborFinset_le`) in `namespace Papers.arxiv_2205_03357`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

/-! ### Component-vertex merging (`mergeCompVertices`) -/

section MergeCompVertices

variable {V : Type*}

/-- When `u` and `v` are not adjacent in `G`, adjacency in `mergeCompVertices G u v` drops the
explicit `x ≠ y` guard. -/
theorem mergeCompVertices_adj_of_not_adj {G : SimpleGraph V} {u v : V} (huv : ¬ G.Adj u v)
    (x y : V) :
    (mergeCompVertices G u v).Adj x y ↔ (x ≠ v ∧ y ≠ v) ∧
      (G.Adj x y ∨ (x = u ∧ G.Adj v y) ∨ (y = u ∧ G.Adj v x)) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h.2 with hxx | ⟨rfl, hvx⟩ | ⟨rfl, hvx⟩
  · exact G.loopless.irrefl _ hxx
  · exact huv hvx.symm
  · exact huv hvx.symm

private lemma not_adj_of_connectedComponentMk_ne {G : SimpleGraph V} {u v : V}
    (huv : G.connectedComponentMk u ≠ G.connectedComponentMk v) : ¬ G.Adj u v :=
  fun hadj ↦ huv (ConnectedComponent.sound hadj.reachable)

private lemma ne_of_connectedComponentMk_ne {G : SimpleGraph V} {u v : V}
    (huv : G.connectedComponentMk u ≠ G.connectedComponentMk v) : u ≠ v :=
  fun heq ↦ huv (heq ▸ rfl)

private lemma not_adj_both_of_connectedComponentMk_ne {G : SimpleGraph V} {u v : V}
    (huv : G.connectedComponentMk u ≠ G.connectedComponentMk v) {y : V} :
    ¬ (G.Adj u y ∧ G.Adj v y) :=
  fun ⟨huy, hvy⟩ ↦ huv (ConnectedComponent.sound (huy.reachable.trans hvy.symm.reachable))

/-- Merging `v` into `u` leaves `v` isolated (degree `0`). -/
theorem degree_mergeCompVertices_right [Fintype V] (G : SimpleGraph V) (u v : V)
    [DecidableRel (mergeCompVertices G u v).Adj] :
    (mergeCompVertices G u v).degree v = 0 := by
  rw [degree_eq_zero]
  intro y hy
  rw [mergeCompVertices_adj] at hy
  exact hy.2.1.1 rfl

section FiniteMergeCompVertices

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Merging two vertices from different connected components preserves the number of edges. -/
theorem card_edgeFinset_mergeCompVertices {u v : V}
    [DecidableRel (mergeCompVertices G u v).Adj]
    (huv : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    #(mergeCompVertices G u v).edgeFinset = #G.edgeFinset := by
  classical
  have hne : u ≠ v := ne_of_connectedComponentMk_ne huv
  have hnadj : ¬ G.Adj u v := not_adj_of_connectedComponentMk_ne huv
  have hdisj : Disjoint (G.deleteIncidenceSet v).edgeFinset
      ((G.neighborFinset v).image (s(u, ·))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he2
    obtain ⟨y, hy, rfl⟩ := he2
    rw [mem_edgeFinset, mem_edgeSet, deleteIncidenceSet_adj] at he1
    rw [mem_neighborFinset] at hy
    exact not_adj_both_of_connectedComponentMk_ne huv ⟨he1.1, hy⟩
  have hedge : (mergeCompVertices G u v).edgeFinset =
      (G.deleteIncidenceSet v).edgeFinset ∪ (G.neighborFinset v).image (s(u, ·)) := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, mergeCompVertices_adj_of_not_adj hnadj,
      Finset.mem_union, deleteIncidenceSet_adj, Finset.mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨⟨hxv, hyv⟩, hxy | ⟨rfl, hvy⟩ | ⟨rfl, hvx⟩⟩
      · exact Or.inl ⟨hxy, hxv, hyv⟩
      · exact Or.inr ⟨y, hvy, rfl⟩
      · exact Or.inr ⟨x, hvx, Sym2.eq_swap⟩
    · rintro (⟨hxy, hxv, hyv⟩ | ⟨z, hvz, hz⟩)
      · exact ⟨⟨hxv, hyv⟩, Or.inl hxy⟩
      · rw [Sym2.eq_iff] at hz
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hne, hvz.ne.symm⟩, Or.inr (Or.inl ⟨rfl, hvz⟩)⟩
        · exact ⟨⟨hvz.ne.symm, hne⟩, Or.inr (Or.inr ⟨rfl, hvz⟩)⟩
  have hinj : Function.Injective (fun y : V ↦ s(u, y)) := by
    intro y1 y2 h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hy⟩ | ⟨h1, h2⟩
    · exact hy
    · exact h2.trans h1
  rw [hedge, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    card_neighborFinset_eq_degree]
  convert congrArg (· + G.degree v) (G.card_edgeFinset_deleteIncidenceSet v) using 1
  exact (Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)).symm

/-- Merging `v` into `u` from distinct connected components gives `u` degree
`G.degree u + G.degree v`. -/
theorem degree_mergeCompVertices_left {u v : V}
    [DecidableRel (mergeCompVertices G u v).Adj]
    (huv : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    (mergeCompVertices G u v).degree u = G.degree u + G.degree v := by
  classical
  have hne : u ≠ v := ne_of_connectedComponentMk_ne huv
  have hnadj : ¬ G.Adj u v := not_adj_of_connectedComponentMk_ne huv
  have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro y hyu hyv
    rw [mem_neighborFinset] at hyu hyv
    exact not_adj_both_of_connectedComponentMk_ne huv ⟨hyu, hyv⟩
  have hnf : (mergeCompVertices G u v).neighborFinset u =
      G.neighborFinset u ∪ G.neighborFinset v := by
    ext y
    simp only [mem_neighborFinset, mergeCompVertices_adj_of_not_adj hnadj, Finset.mem_union]
    constructor
    · rintro ⟨⟨_, hyv⟩, huy | ⟨_, hvy⟩ | ⟨rfl, hvu⟩⟩
      · exact Or.inl huy
      · exact Or.inr hvy
      · exact absurd hvu.symm hnadj
    · rintro (huy | hvy)
      · exact ⟨⟨hne, fun heq ↦ hnadj (heq ▸ huy)⟩, Or.inl huy⟩
      · exact ⟨⟨hne, hvy.ne.symm⟩, Or.inr (Or.inl ⟨trivial, hvy⟩)⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

/-- Every vertex other than `u` and `v` keeps its degree when merging `v` into `u` from distinct
connected components. -/
theorem degree_mergeCompVertices_of_ne {u v w : V}
    [DecidableRel (mergeCompVertices G u v).Adj]
    (huv : G.connectedComponentMk u ≠ G.connectedComponentMk v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (mergeCompVertices G u v).degree w = G.degree w := by
  classical
  have hnadj : ¬ G.Adj u v := not_adj_of_connectedComponentMk_ne huv
  by_cases hvw : G.Adj v w
  · have hnf : (mergeCompVertices G u v).neighborFinset w =
        insert u ((G.neighborFinset w).erase v) := by
      ext y
      simp only [mem_neighborFinset, mergeCompVertices_adj_of_not_adj hnadj, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hyv⟩, hwy | ⟨hwu', _⟩ | ⟨rfl, _⟩⟩
        · exact Or.inr ⟨hyv, hwy⟩
        · exact absurd hwu' hwu
        · exact Or.inl rfl
      · rintro (rfl | ⟨hyv, hwy⟩)
        · exact ⟨⟨hwv, ne_of_connectedComponentMk_ne huv⟩, Or.inr (Or.inr ⟨rfl, hvw⟩)⟩
        · exact ⟨⟨hwv, hyv⟩, Or.inl hwy⟩
    have hv_mem : v ∈ G.neighborFinset w := (mem_neighborFinset G w v).mpr hvw.symm
    have hu_notMem : u ∉ (G.neighborFinset w).erase v := fun hu ↦
      not_adj_both_of_connectedComponentMk_ne huv
        ⟨((mem_neighborFinset G w u).mp (Finset.mem_of_mem_erase hu)).symm, hvw⟩
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hu_notMem,
      Finset.card_erase_of_mem hv_mem, card_neighborFinset_eq_degree]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hv_mem⟩)
  · have hnf : (mergeCompVertices G u v).neighborFinset w = G.neighborFinset w := by
      ext y
      simp only [mem_neighborFinset, mergeCompVertices_adj_of_not_adj hnadj]
      constructor
      · rintro ⟨_, hwy | ⟨hwu', _⟩ | ⟨_, hvw'⟩⟩
        · exact hwy
        · exact absurd hwu' hwu
        · exact absurd hvw' hvw
      · intro hwy
        refine ⟨⟨hwv, fun heq ↦ hvw (heq ▸ hwy.symm)⟩, Or.inl hwy⟩
    rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree]

/-- Merging two positive-degree vertices from different connected components strictly increases the
sum of any strictly convex function on `[0, ∞)` evaluated at vertex degrees. -/
theorem sum_degree_lt_mergeCompVertices {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {u v : V} [DecidableRel (mergeCompVertices G u v).Adj]
    (hu : 0 < G.degree u) (hv : 0 < G.degree v)
    (huv : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    ∑ w, f (G.degree w) < ∑ w, f ((mergeCompVertices G u v).degree w) := by
  classical
  have hne : u ≠ v := ne_of_connectedComponentMk_ne huv
  have hsum_eq : ∑ w ∈ (Finset.univ.erase u).erase v, f (G.degree w) =
      ∑ w ∈ (Finset.univ.erase u).erase v, f ((mergeCompVertices G u v).degree w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    rw [degree_mergeCompVertices_of_ne huv hw.2.1 hw.1]
  have hsplit1 : ∑ w, f (G.degree w) =
      f (G.degree u) + f (G.degree v) +
        ∑ w ∈ (Finset.univ.erase u).erase v, f (G.degree w) := by
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ f (G.degree w)) (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) (fun w ↦ f (G.degree w))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
    ring
  have hsplit2 : ∑ w, f ((mergeCompVertices G u v).degree w) =
      f ((mergeCompVertices G u v).degree u) + f ((mergeCompVertices G u v).degree v) +
        ∑ w ∈ (Finset.univ.erase u).erase v, f ((mergeCompVertices G u v).degree w) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun w ↦ f ((mergeCompVertices G u v).degree w)) (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u)
        (fun w ↦ f ((mergeCompVertices G u v).degree w))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
    ring
  have hlt : f (G.degree u) + f (G.degree v) <
      f 0 + f (G.degree u + G.degree v) := by
    refine strictConvexOn_sum_lt_of_spread hf (le_refl 0) ?_ ?_ ?_
    · exact Nat.cast_pos.mpr hu
    · exact Nat.cast_pos.mpr hv
    · ring
  rw [hsplit1, hsplit2, ← hsum_eq, degree_mergeCompVertices_left huv,
    degree_mergeCompVertices_right G u v]
  push_cast
  linarith

end FiniteMergeCompVertices

/-- If a nonempty finite graph maximizes the sum of a strictly convex function on `[0, ∞)` over
vertex degrees among all graphs on `V` with the same number of edges, then the induced subgraph on
its non-isolated vertices is connected. -/
theorem connected_induce_support_of_maximizes_degreeSum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : 0 < #G.edgeFinset)
    (hmax : ∀ G' : SimpleGraph V, [DecidableRel G'.Adj] →
      #G'.edgeFinset = #G.edgeFinset → ∑ w, f (G'.degree w) ≤ ∑ w, f (G.degree w)) :
    (G.induce G.support).Connected := by
  classical
  have hnonempty : Nonempty G.support := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hm
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, G.mem_edgeSet] at he
    exact ⟨⟨a, (G.mem_support).mpr ⟨b, he⟩⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  by_contra hnot
  have hne : u ≠ v := fun h ↦ hnot (by subst h; rfl)
  have hnreach : ¬ G.Reachable u v := by
    rintro ⟨p⟩
    have hp : ¬ p.Nil := Walk.not_nil_of_ne hne
    have hsupp : ∀ z ∈ p.support, z ∈ G.support :=
      fun z hz ↦ mem_support_of_mem_walk_support p hp hz
    exact hnot ⟨p.induce G.support hsupp⟩
  have hcomp : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
    fun h ↦ hnreach (ConnectedComponent.exact h)
  have hu_pos : 0 < G.degree u := (G.degree_pos_iff_mem_support u).mpr hu
  have hv_pos : 0 < G.degree v := (G.degree_pos_iff_mem_support v).mpr hv
  have hlt := sum_degree_lt_mergeCompVertices hf hu_pos hv_pos hcomp
  have hedge := card_edgeFinset_mergeCompVertices hcomp
  have hle := hmax (mergeCompVertices G u v) hedge
  linarith

end MergeCompVertices

/-! ### Connected single-edge swap (`edgeSwap`) and universal-vertex existence -/

section EdgeSwap

variable {V : Type*}

/-- In any connected graph, every non-universal vertex `u` starts a 2-step path `u — x — w` with
`u ≠ w` and `¬ G.Adj u w`. -/
theorem exists_adj_adj_not_adj_of_not_isUniversal {G : SimpleGraph V} (hconn : G.Connected)
    {u : V} (hu : ¬ G.IsUniversal u) :
    ∃ x w : V, G.Adj u x ∧ G.Adj x w ∧ ¬ G.Adj u w ∧ u ≠ w := by
  simp only [IsUniversal, not_forall] at hu
  obtain ⟨z, hne, hnadj⟩ := hu
  have hl : 1 < G.dist u z := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u z
  have hnp : ¬ p.Nil := by grind [Walk.Nil.length_eq_zero]
  have hlen1 : p.tail.length < p.length := by
    rw [← p.length_tail_add_one hnp]
    omega
  have hlen2 : p.tail.tail.length < p.tail.length := by
    have hnt : ¬ p.tail.Nil := by
      simp only [Walk.not_nil_iff_lt_length, ← p.length_tail_add_one hnp] at hp ⊢
      omega
    rw [← p.tail.length_tail_add_one hnt]
    omega
  refine ⟨p.getVert 1, p.getVert 2, p.adj_snd hnp, p.adj_getVert_succ (hp ▸ hl), ?_, ?_⟩
  · intro hadj
    have hle : G.dist u z ≤ p.tail.tail.length + 1 :=
      dist_le <| p.tail.tail.cons <| p.getVert_tail ▸ hadj
    omega
  · intro heq
    have hle : G.dist u z ≤ p.tail.tail.length := by
      simpa [heq, p.getVert_tail] using dist_le p.tail.tail
    omega

/-- If `G` is connected, `G.Adj u x`, and `u ≠ w`, then `edgeSwap G u x w` remains connected. -/
theorem connected_edgeSwap {G : SimpleGraph V} {u x w : V} (hux : G.Adj u x) (huw : u ≠ w)
    (hconn : G.Connected) : (edgeSwap G u x w).Connected := by
  have hux' : (edgeSwap G u x w).Adj u x := by
    rw [edgeSwap_adj]
    refine Or.inl ⟨hux, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨huw', _⟩
    · exact hux.ne rfl
    · exact huw huw'
  have huw' : (edgeSwap G u x w).Adj u w := by
    rw [edgeSwap_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huw⟩
  have hxw_reach : (edgeSwap G u x w).Reachable x w :=
    hux'.symm.reachable.trans huw'.reachable
  refine { preconnected := fun a b ↦ ?_, nonempty := hconn.nonempty }
  obtain ⟨p⟩ := hconn a b
  induction p with
  | nil => exact .rfl
  | @cons c d e hcd _ ih =>
    refine .trans ?_ ih
    by_cases heq : s(c, d) = s(x, w)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxw_reach
      · exact hxw_reach.symm
    · exact Adj.reachable <| (edgeSwap_adj G u x w c d).mpr (Or.inl ⟨hcd, heq⟩)

section FiniteEdgeSwap

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Under `G.Adj x w`, `¬ G.Adj u w`, and `u ≠ w`, `edgeSwap G u x w` has the same number of edges
as `G`. -/
theorem card_edgeFinset_edgeSwap {u x w : V} [DecidableRel (edgeSwap G u x w).Adj]
    (hxw : G.Adj x w) (hnuw : ¬ G.Adj u w) (huw : u ≠ w) :
    #(edgeSwap G u x w).edgeFinset = #G.edgeFinset := by
  classical
  have hedge : (edgeSwap G u x w).edgeFinset =
      insert s(u, w) (G.edgeFinset.erase s(x, w)) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, edgeSwap_adj, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (⟨hab, hne⟩ | ⟨hcases, _⟩)
      · exact Or.inr ⟨hne, hab⟩
      · refine Or.inl ?_
        rw [Sym2.eq_iff]
        exact hcases
    · rintro (heq | ⟨hne, hab⟩)
      · refine Or.inr ⟨?_, ?_⟩
        · rw [Sym2.eq_iff] at heq
          exact heq
        · intro rfl
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huw rfl
      · exact Or.inl ⟨hab, hne⟩
  have hxw_mem : s(x, w) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr hxw
  have huw_notMem : s(u, w) ∉ G.edgeFinset.erase s(x, w) := fun h ↦
    hnuw ((G.mem_edgeFinset).mp (Finset.mem_of_mem_erase h))
  rw [hedge, Finset.card_insert_of_notMem huw_notMem, Finset.card_erase_of_mem hxw_mem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨s(x, w), hxw_mem⟩)

/-- Under `¬ G.Adj u w` and `u ≠ w`, the degree of `u` increases by `1` in `edgeSwap G u x w`. -/
theorem degree_edgeSwap_left {u x w : V} [DecidableRel (edgeSwap G u x w).Adj]
    (hnuw : ¬ G.Adj u w) (huw : u ≠ w) :
    (edgeSwap G u x w).degree u = G.degree u + 1 := by
  classical
  have hnf : (edgeSwap G u x w).neighborFinset u = insert w (G.neighborFinset u) := by
    ext t
    simp only [mem_neighborFinset, edgeSwap_adj, Finset.mem_insert]
    constructor
    · rintro (⟨hut, _⟩ | ⟨⟨_, rfl⟩ | ⟨huw', _⟩, _⟩)
      · exact Or.inr hut
      · exact Or.inl rfl
      · exact absurd huw' huw
    · rintro (rfl | hut)
      · exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, huw⟩
      · refine Or.inl ⟨hut, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨huw', _⟩
        · exact hnuw hut
        · exact huw huw'
  have hw_notMem : w ∉ G.neighborFinset u := (G.mem_neighborFinset u w).not.mpr hnuw
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hw_notMem,
    card_neighborFinset_eq_degree]

/-- Under `G.Adj u x` and `G.Adj x w`, the degree of `x` decreases by `1` in `edgeSwap G u x w`. -/
theorem degree_edgeSwap_mid {u x w : V} [DecidableRel (edgeSwap G u x w).Adj]
    (hux : G.Adj u x) (hxw : G.Adj x w) :
    (edgeSwap G u x w).degree x = G.degree x - 1 := by
  classical
  have hnf : (edgeSwap G u x w).neighborFinset x = (G.neighborFinset x).erase w := by
    ext t
    simp only [mem_neighborFinset, edgeSwap_adj, Finset.mem_erase]
    constructor
    · rintro (⟨hxt, hne⟩ | ⟨⟨hxu, _⟩ | ⟨hxw', _⟩, _⟩)
      · exact ⟨fun htw ↦ hne (htw ▸ rfl), hxt⟩
      · exact absurd hxu.symm hux.ne
      · exact absurd hxw' hxw.ne
    · rintro ⟨htw, hxt⟩
      refine Or.inl ⟨hxt, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨hxw', _⟩
      · exact htw rfl
      · exact hxw.ne hxw'
  have hw_mem : w ∈ G.neighborFinset x := (G.mem_neighborFinset x w).mpr hxw
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem hw_mem,
    card_neighborFinset_eq_degree]

/-- Every vertex `t` distinct from `u` and `x` keeps its degree in `edgeSwap G u x w`. -/
theorem degree_edgeSwap_of_ne {u x w t : V} [DecidableRel (edgeSwap G u x w).Adj]
    (hxw : G.Adj x w) (hnuw : ¬ G.Adj u w) (huw : u ≠ w) (htu : t ≠ u) (htx : t ≠ x) :
    (edgeSwap G u x w).degree t = G.degree t := by
  classical
  by_cases htw : t = w
  · subst htw
    have hnf : (edgeSwap G u x t).neighborFinset t =
        insert u ((G.neighborFinset t).erase x) := by
      ext s
      simp only [mem_neighborFinset, edgeSwap_adj, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (⟨hts, hne⟩ | ⟨⟨htu', _⟩ | ⟨_, rfl⟩, _⟩)
        · refine Or.inr ⟨fun hsx ↦ hne ?_, hts⟩
          rw [hsx, Sym2.eq_swap]
        · exact absurd htu' htu
        · exact Or.inl rfl
      · rintro (rfl | ⟨hsx, hts⟩)
        · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, huw.symm⟩
        · refine Or.inl ⟨hts, fun heq ↦ ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨htx', _⟩ | ⟨_, hsx'⟩
          · exact htx htx'
          · exact hsx hsx'
    have hx_mem : x ∈ G.neighborFinset t := (G.mem_neighborFinset t x).mpr hxw.symm
    have hu_notMem : u ∉ (G.neighborFinset t).erase x := fun hu ↦
      hnuw ((G.mem_neighborFinset t u).mp (Finset.mem_of_mem_erase hu)).symm
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hu_notMem,
      Finset.card_erase_of_mem hx_mem, card_neighborFinset_eq_degree]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx_mem⟩)
  · have hnf : (edgeSwap G u x w).neighborFinset t = G.neighborFinset t := by
      ext s
      simp only [mem_neighborFinset, edgeSwap_adj]
      constructor
      · rintro (⟨hts, _⟩ | ⟨⟨htu', _⟩ | ⟨htw', _⟩, _⟩)
        · exact hts
        · exact absurd htu' htu
        · exact absurd htw' htw
      · intro hts
        refine Or.inl ⟨hts, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨htx', _⟩ | ⟨htw', _⟩
        · exact htx htx'
        · exact htw htw'
    rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree]

end FiniteEdgeSwap

/-- Any connected finite graph maximizing the sum of a strictly convex function on `[0, ∞)`
evaluated at vertex degrees among connected graphs on `V` with the same number of edges has a
universal vertex. -/
theorem exists_isUniversal_of_maximizes_connected_degreeSum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hconn : G.Connected)
    (hmax : ∀ G' : SimpleGraph V, [DecidableRel G'.Adj] → G'.Connected →
      #G'.edgeFinset = #G.edgeFinset → ∑ w, f (G'.degree w) ≤ ∑ w, f (G.degree w)) :
    ∃ v : V, G.IsUniversal v := by
  classical
  have : Nonempty V := hconn.nonempty
  by_contra! hnot
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  obtain ⟨x, w, hux, hxw, hnuw, huw⟩ := exists_adj_adj_not_adj_of_not_isUniversal hconn (hnot u)
  let G' : SimpleGraph V := edgeSwap G u x w
  have hconn' : G'.Connected := connected_edgeSwap hux huw hconn
  have hedge' : #G'.edgeFinset = #G.edgeFinset := card_edgeFinset_edgeSwap hxw hnuw huw
  have hxu_le : G.degree x ≤ G.degree u := hu ▸ G.degree_le_maxDegree x
  have hx_pos : 1 ≤ G.degree x := hxw.degree_pos_left
  have hsum_eq : ∑ t ∈ (Finset.univ.erase u).erase x, f (G.degree t) =
      ∑ t ∈ (Finset.univ.erase u).erase x, f (G'.degree t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at ht
    rw [degree_edgeSwap_of_ne hxw hnuw huw ht.2.1 ht.1]
  have hsplit1 : ∑ t, f (G.degree t) =
      f (G.degree x) + f (G.degree u) +
        ∑ t ∈ (Finset.univ.erase u).erase x, f (G.degree t) := by
    rw [← Finset.add_sum_erase Finset.univ (fun t ↦ f (G.degree t)) (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) (fun t ↦ f (G.degree t))
        (Finset.mem_erase.mpr ⟨hux.ne.symm, Finset.mem_univ x⟩)]
    ring
  have hsplit2 : ∑ t, f (G'.degree t) =
      f (G'.degree x) + f (G'.degree u) +
        ∑ t ∈ (Finset.univ.erase u).erase x, f (G'.degree t) := by
    rw [← Finset.add_sum_erase Finset.univ (fun t ↦ f (G'.degree t)) (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) (fun t ↦ f (G'.degree t))
        (Finset.mem_erase.mpr ⟨hux.ne.symm, Finset.mem_univ x⟩)]
    ring
  have ha0 : (0 : ℝ) ≤ (G.degree x : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast hx_pos
    linarith
  have hlt : f (G.degree x) + f (G.degree u) <
      f ((G.degree x : ℝ) - 1) + f ((G.degree u : ℝ) + 1) := by
    refine strictConvexOn_sum_lt_of_spread hf ha0 (by linarith) ?_ (by ring)
    have : (G.degree x : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hxu_le
    linarith
  have hcast_sub : ((G.degree x - 1 : ℕ) : ℝ) = (G.degree x : ℝ) - 1 := by
    rw [Nat.cast_sub hx_pos, Nat.cast_one]
  have hle := hmax G' hconn' hedge'
  rw [hsplit1, hsplit2, ← hsum_eq, degree_edgeSwap_left hnuw huw, degree_edgeSwap_mid hux hxw,
    hcast_sub] at hle
  push_cast at hle
  linarith

end EdgeSwap

/-! ### Incident-edge deletion (`deleteIncidenceSet`) and degree bounds -/

section DeleteIncidenceBounds

variable {V : Type*}

/-- After deleting all edges incident to `v`, `v` has degree `0`. -/
theorem degree_deleteIncidenceSet_self [Fintype V] (G : SimpleGraph V) (v : V)
    [DecidableRel (G.deleteIncidenceSet v).Adj] :
    (G.deleteIncidenceSet v).degree v = 0 := by
  rw [degree_eq_zero]
  intro y hy
  rw [deleteIncidenceSet_adj] at hy
  exact hy.2.1 rfl

section FiniteDeleteIncidenceSet

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A neighbor `w` of `v` loses `1` in degree when all edges incident to `v` are deleted. -/
theorem degree_deleteIncidenceSet_of_adj {v w : V} [DecidableRel (G.deleteIncidenceSet v).Adj]
    (h : G.Adj v w) : (G.deleteIncidenceSet v).degree w = G.degree w - 1 := by
  classical
  have hnf : (G.deleteIncidenceSet v).neighborFinset w = (G.neighborFinset w).erase v := by
    ext y
    simp only [mem_neighborFinset, deleteIncidenceSet_adj, Finset.mem_erase]
    exact ⟨fun ⟨hwy, _, hyv⟩ ↦ ⟨hyv, hwy⟩, fun ⟨hyv, hwy⟩ ↦ ⟨hwy, h.ne.symm, hyv⟩⟩
  rw [← card_neighborFinset_eq_degree, hnf,
    Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr h.symm), card_neighborFinset_eq_degree]

/-- Any vertex `w ≠ v` not adjacent to `v` keeps its degree when all edges incident to `v` are
deleted. -/
theorem degree_deleteIncidenceSet_of_not_adj {v w : V}
    [DecidableRel (G.deleteIncidenceSet v).Adj] (hwv : w ≠ v) (h : ¬ G.Adj v w) :
    (G.deleteIncidenceSet v).degree w = G.degree w := by
  have hnf : (G.deleteIncidenceSet v).neighborFinset w = G.neighborFinset w := by
    ext y
    simp only [mem_neighborFinset, deleteIncidenceSet_adj]
    exact ⟨fun hy ↦ hy.1, fun hwy ↦ ⟨hwy, hwv, fun heq ↦ h (heq ▸ hwy.symm)⟩⟩
  rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree]

end FiniteDeleteIncidenceSet

/-- For any finite vertex subset `S`, the sum of degrees of vertices in `S` is at most
`#G.edgeFinset + (#S).choose 2`. -/
theorem sum_degree_finset_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ w ∈ S, G.degree w ≤ #G.edgeFinset + (#S).choose 2 := by
  classical
  let H := G.induce (S : Set V)
  have hsplit : ∑ w ∈ S, G.degree w =
      ∑ w ∈ S, #(G.neighborFinset w ∩ S) + ∑ w ∈ S, #(G.neighborFinset w \ S) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
  have h_in : ∑ w ∈ S, #(G.neighborFinset w ∩ S) = 2 * #H.edgeFinset := by
    have hdeg : ∀ w : (S : Set V), H.degree w = #(G.neighborFinset w.1 ∩ S) := fun w ↦ by
      have hm := congrArg Finset.card (G.map_neighborFinset_induce (s := (S : Set V)) w)
      rw [Finset.card_map, Finset.toFinset_coe, card_neighborFinset_eq_degree] at hm
      convert hm
    have hcoe : ∑ w ∈ S, #(G.neighborFinset w ∩ S) =
        ∑ w : (S : Set V), #(G.neighborFinset w.1 ∩ S) := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    calc
      ∑ w ∈ S, #(G.neighborFinset w ∩ S)
        = ∑ w : (S : Set V), #(G.neighborFinset w.1 ∩ S) := hcoe
      _ = ∑ w : (S : Set V), H.degree w := Finset.sum_congr rfl fun w _ ↦ (hdeg w).symm
      _ = 2 * #H.edgeFinset := by convert H.sum_degrees_eq_twice_card_edges
  have h_out : ∑ w ∈ S, #(G.neighborFinset w \ S) ≤ #G.edgeFinset - #H.edgeFinset := by
    have hsub : {e ∈ G.edgeFinset | e.toFinset ⊆ S} ⊆ G.edgeFinset := Finset.filter_subset _ _
    rw [← Finset.card_sigma, ← G.card_filter_edgeFinset_toFinset_subset S,
      ← Finset.card_sdiff_of_subset hsub]
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
    · rintro ⟨w, y⟩ hmem
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset] at hmem
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_filter,
        mem_edgeFinset, mem_edgeSet]
      refine ⟨hmem.2.1, fun ⟨_, hsub_e⟩ ↦ hmem.2.2 (hsub_e ?_)⟩
      simp
    · rintro ⟨w1, y1⟩ h1 ⟨w2, y2⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff] at h1 h2
      dsimp only at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h1.1 h2.2.2
  have h_choose : #H.edgeFinset ≤ (#S).choose 2 := by
    have hle := H.card_edgeFinset_le_card_choose_two
    have hcard : Fintype.card (S : Set V) = #S := by
      rw [← Set.toFinset_card, Finset.toFinset_coe]
    rwa [hcard] at hle
  have h_edge_le : #H.edgeFinset ≤ #G.edgeFinset := by
    rw [← G.card_filter_edgeFinset_toFinset_subset S]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- The sum of degrees of the neighbors of `v` is at most `#G.edgeFinset + (G.degree v).choose 2`.
-/
theorem sum_degree_neighborFinset_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    ∑ w ∈ G.neighborFinset v, G.degree w ≤ #G.edgeFinset + (G.degree v).choose 2 := by
  simpa only [card_neighborFinset_eq_degree] using sum_degree_finset_le G (G.neighborFinset v)

/-- If `G.degree v ≤ G.degree w` for every vertex `w` of positive degree, then
`(G.degree v + 1).choose 2 ≤ #G.edgeFinset`. -/
theorem choose_add_one_le_card_edgeFinset_of_minNonzeroDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hmin : ∀ w, 0 < G.degree w → G.degree v ≤ G.degree w) :
    (G.degree v + 1).choose 2 ≤ #G.edgeFinset := by
  classical
  let S : Finset V := insert v (G.neighborFinset v)
  have hcard : #S = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree]
  have hbound : ∑ _w ∈ S, G.degree v ≤ ∑ w ∈ S, G.degree w := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [Finset.mem_insert, mem_neighborFinset] at hw
    rcases hw with rfl | hvw
    · exact le_rfl
    · exact hmin w hvw.degree_pos_right
  have hsum_le : ∑ w ∈ S, G.degree w ≤ 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  rw [Finset.sum_const, smul_eq_mul, hcard] at hbound
  have h2 : 2 * (G.degree v + 1).choose 2 = (G.degree v + 1) * G.degree v := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (2 : ℕ)]
    calc
      (G.degree v + 1) * G.degree v / 2 * 2
        = G.degree v * (G.degree v + 1) / 2 * 2 := by rw [mul_comm (G.degree v + 1)]
      _ = G.degree v * (G.degree v + 1) :=
        Nat.div_mul_cancel (Nat.even_mul_succ_self (G.degree v)).two_dvd
      _ = (G.degree v + 1) * G.degree v := mul_comm _ _
  omega

end DeleteIncidenceBounds

end Papers.arxiv_2205_03357
