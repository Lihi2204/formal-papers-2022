module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08251.EntropyAndMajorization
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Threshold Characterization of Size-Extremal Graphs and Bounded-Degree Almost-Regulars

This module formalizes:
1. Lemma 8: graphs maximizing `degreeEntropySum` for a
   given size have nested neighborhoods
   (`neighborFinset_sdiff_subset_of_maximizes_degreeEntropySum`),
   are threshold graphs (`isThresholdGraph_of_maximizes_degreeEntropySum`,
   `isThresholdGraph_of_maximizes_degreeEntropySum_size`), admit a partition into a clique `K` and
   an independent set `S` with nested neighborhoods on `S`
   (`exists_clique_indepSet_nested_of_isThresholdGraph`,
   `exists_clique_indepSet_nested_of_maximizes_degreeEntropySum`), and are connected on their
   non-isolated vertices (`connected_of_isThresholdGraph_of_minDegree_pos`,
   `connected_of_maximizes_degreeEntropySum`,
   `connected_induce_pos_degree_of_maximizes_degreeEntropySum`).
2. Section 5 bounded maximum-degree extremality when `m > \binom{r + 1}{2}`: almost-`r`-regular
   graphs maximize `degreeEntropySum` (`degreeEntropySum_le_almostRegular_of_maxDegree_le`),
   minimize `degreeEntropy` (`degreeEntropy_almostRegular_le_of_maxDegree_le`), and exist beyond
   the clique threshold (`exists_almostRegular_graph_witness`).

## Main declarations

* `Papers.arxiv_2204_08251.neighborFinset_sdiff_subset_of_maximizes_degreeEntropySum`,
  `Papers.arxiv_2204_08251.isThresholdGraph_of_maximizes_degreeEntropySum`,
  `Papers.arxiv_2204_08251.isThresholdGraph_of_maximizes_degreeEntropySum_size`
* `Papers.arxiv_2204_08251.exists_clique_indepSet_nested_of_isThresholdGraph`,
  `Papers.arxiv_2204_08251.exists_clique_indepSet_nested_of_maximizes_degreeEntropySum`
* `Papers.arxiv_2204_08251.connected_of_isThresholdGraph_of_minDegree_pos`,
  `Papers.arxiv_2204_08251.connected_of_maximizes_degreeEntropySum`,
  `Papers.arxiv_2204_08251.connected_induce_pos_degree_of_maximizes_degreeEntropySum`
* `Papers.arxiv_2204_08251.degreeEntropySum_le_almostRegular_of_maxDegree_le`,
  `Papers.arxiv_2204_08251.degreeEntropy_almostRegular_le_of_maxDegree_le`,
  `Papers.arxiv_2204_08251.exists_almostRegular_graph_witness`

## Source correspondence

In `EntropyPaper1_update.tex` (`arXiv:2204.08251`):
* **Lemma 8 (, lines 155–165)**:
  `neighborFinset_sdiff_subset_of_maximizes_degreeEntropySum`,
  `isThresholdGraph_of_maximizes_degreeEntropySum`,
  `isThresholdGraph_of_maximizes_degreeEntropySum_size`,
  `exists_clique_indepSet_nested_of_isThresholdGraph`,
  `exists_clique_indepSet_nested_of_maximizes_degreeEntropySum`,
  `connected_of_isThresholdGraph_of_minDegree_pos`,
  `connected_of_maximizes_degreeEntropySum`,
  `connected_induce_pos_degree_of_maximizes_degreeEntropySum`.
* **Section 5 Concluding remarks (lines 407–409, bounded maximum degree `Δ(G) ≤ r`)**:
  `degreeEntropySum_le_almostRegular_of_maxDegree_le`,
  `degreeEntropy_almostRegular_le_of_maxDegree_le`,
  `exists_almostRegular_graph_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2204_08251

section ThresholdExtremals

private lemma sum_paddedDegreeTuple_eq_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {N : ℕ} (hN : Fintype.card V ≤ N) :
    ∑ i : Fin N, paddedDegreeTuple G N hN i = ((2 * #G.edgeFinset : ℕ) : ℝ) := by
  have h := sum_comp_paddedDegreeTuple G N hN id
  simp only [id_eq] at h
  rw [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma card_filter_fin_lt_red {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 < m) = m := by
  have h := Finset.card_bij
    (fun (i : Fin n) (hi : i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < m) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.isLt hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at h

private lemma card_filter_fin_ge_red {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < m) = n - m := by
  have hAB := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < m)
  rw [card_filter_fin_lt_red hm, Finset.card_univ, Fintype.card_fin] at hAB; omega

private lemma sum_eq_add_add_erase_two {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] {u v : V} (huv : u ≠ v) (f : V → M) :
    ∑ x : V, f x = f u + (f v + ∑ x ∈ (Finset.univ.erase u).erase v, f x) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) f
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]

/-- Neighborhood inclusion lemma for graphs maximizing `degreeEntropySum` among graphs on `V`
with the same number of edges: if `d(v) ≤ d(u)`, then `N(v) \ {u} ⊆ N(u)`. -/
theorem neighborFinset_sdiff_subset_of_maximizes_degreeEntropySum
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset → degreeEntropySum H ≤ degreeEntropySum G)
    {u v : V} (hdeg : G.degree v ≤ G.degree u) :
    G.neighborFinset v \ {u} ⊆ G.neighborFinset u := by
  by_contra hnot
  obtain ⟨w, hw, hw_not_u⟩ := Finset.not_subset.mp hnot
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hw).1
  have hwu : w ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw).2
  have hnuw : ¬ G.Adj u w := fun h ↦ hw_not_u ((G.mem_neighborFinset u w).mpr h)
  have huv : u ≠ v := fun h ↦ hnuw (h ▸ hvw)
  have hvw_ne : v ≠ w := hvw.ne
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ (G.Adj x y ∧ s(x, y) ≠ s(v, w)) ∨ s(x, y) = s(u, w)
      symm := ⟨fun x y h ↦ by
        rcases h with ⟨hG, hne⟩ | heq
        · exact Or.inl ⟨hG.symm, by rwa [Sym2.eq_swap]⟩
        · exact Or.inr (by rwa [Sym2.eq_swap])⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨hG, _⟩ | heq
        · exact G.loopless.irrefl x hG
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hwu rfl⟩ }
  let decH : DecidableRel H.Adj := fun x y ↦
    inferInstanceAs (Decidable ((G.Adj x y ∧ s(x, y) ≠ s(v, w)) ∨ s(x, y) = s(u, w)))
  have hNu : H.neighborFinset u = insert w (G.neighborFinset u) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, H, Finset.mem_insert, ne_eq, Sym2.eq_iff]
    tauto
  have hNv : H.neighborFinset v = (G.neighborFinset v).erase w := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, H, Finset.mem_erase, ne_eq, Sym2.eq_iff]
    tauto
  have hNw : H.neighborFinset w = insert u ((G.neighborFinset w).erase v) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, H, Finset.mem_insert, Finset.mem_erase, ne_eq,
      Sym2.eq_iff]
    tauto
  have hNx : ∀ x : V, x ≠ u → x ≠ v → x ≠ w → H.neighborFinset x = G.neighborFinset x := by
    intro x hxu hxv hxw; ext y
    simp only [SimpleGraph.mem_neighborFinset, H, ne_eq, Sym2.eq_iff]; tauto
  have hdeg_u : H.degree u = G.degree u + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu, Finset.card_insert_of_notMem hw_not_u,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_v : H.degree v = G.degree v - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv,
      Finset.card_erase_of_mem ((G.mem_neighborFinset v w).mpr hvw),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_w : H.degree w = G.degree w := by
    have hvw_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
    have hu_not_mem : u ∉ (G.neighborFinset w).erase v := fun h ↦
      hnuw ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp h).2).symm
    have hw_pos : 1 ≤ G.degree w :=
      G.card_neighborFinset_eq_degree w ▸ Finset.card_pos.mpr ⟨v, hvw_mem⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNw, Finset.card_insert_of_notMem hu_not_mem,
      Finset.card_erase_of_mem hvw_mem, SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hdeg_other : ∀ x : V, x ≠ u → x ≠ v → H.degree x = G.degree x := fun x hxu hxv ↦ by
    by_cases hxw : x = w
    · subst hxw; exact hdeg_w
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, hNx x hxu hxv hxw,
        SimpleGraph.card_neighborFinset_eq_degree]
  have hv_pos : 1 ≤ G.degree v :=
    G.card_neighborFinset_eq_degree v ▸ Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
  have hedge : #H.edgeFinset = #G.edgeFinset := by
    have hH2 := H.sum_degrees_eq_twice_card_edges; have hG2 := G.sum_degrees_eq_twice_card_edges
    rw [sum_eq_add_add_erase_two huv (fun x ↦ H.degree x)] at hH2
    rw [sum_eq_add_add_erase_two huv (fun x ↦ G.degree x)] at hG2
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, H.degree x =
        ∑ x ∈ (Finset.univ.erase u).erase v, G.degree x := Finset.sum_congr rfl fun x hx ↦
      hdeg_other x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    omega
  have hlt : degreeEntropySum G < degreeEntropySum H := by
    rw [degreeEntropySum_eq_sum, degreeEntropySum_eq_sum,
      sum_eq_add_add_erase_two huv (fun x ↦ entropyTerm (G.degree x)),
      sum_eq_add_add_erase_two huv (fun x ↦ entropyTerm (H.degree x))]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, entropyTerm (H.degree x) =
        ∑ x ∈ (Finset.univ.erase u).erase v, entropyTerm (G.degree x) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hdeg_other x
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)]
    rw [hrest, hdeg_u, hdeg_v, (by push_cast; ring : ((G.degree u + 1 : ℕ) : ℝ) = G.degree u + 1),
      (by rw [Nat.cast_sub hv_pos, Nat.cast_one] : ((G.degree v - 1 : ℕ) : ℝ) = G.degree v - 1)]
    linarith [entropyTerm_add_one_add_sub_lt hdeg hv_pos]
  exact hlt.not_ge (hmax H hedge)

private lemma not_nested_of_maximizes_degreeEntropySum
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset → degreeEntropySum H ≤ degreeEntropySum G)
    {u v x y : V} (hux : G.Adj u x) (hnvx : ¬ G.Adj v x) (hxv : x ≠ v)
    (hvy : G.Adj v y) (hnuy : ¬ G.Adj u y) (hyu : y ≠ u) : False := by
  classical
  rcases le_total (G.degree v) (G.degree u) with hvu | huv
  · exact hnuy ((G.mem_neighborFinset u y).mp
      (neighborFinset_sdiff_subset_of_maximizes_degreeEntropySum G hmax hvu
        (Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset v y).mpr hvy, Finset.notMem_singleton.mpr hyu⟩)))
  · exact hnvx ((G.mem_neighborFinset v x).mp
      (neighborFinset_sdiff_subset_of_maximizes_degreeEntropySum G hmax huv
        (Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset u x).mpr hux, Finset.notMem_singleton.mpr hxv⟩)))

/-- Any graph `G` maximizing `degreeEntropySum` among graphs on `V` with `#G.edgeFinset` edges is
a threshold graph. -/
theorem isThresholdGraph_of_maximizes_degreeEntropySum
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset → degreeEntropySum H ≤ degreeEntropySum G) :
    G.IsThresholdGraph := by
  rw [SimpleGraph.isThresholdGraph_iff_forbidden]
  refine ⟨⟨fun f ↦ not_nested_of_maximizes_degreeEntropySum G hmax
    (f.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 0 1))
    (fun h ↦ (by decide : ¬ (pathGraph 4).Adj 3 1) (f.map_rel_iff.mp h))
    (f.injective.ne (by decide))
    (f.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 3 2))
    (fun h ↦ (by decide : ¬ (pathGraph 4).Adj 0 2) (f.map_rel_iff.mp h))
    (f.injective.ne (by decide))⟩,
    ⟨fun f ↦ not_nested_of_maximizes_degreeEntropySum G hmax
      (f.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 0 3))
      (fun h ↦ (by decide : ¬ (cycleGraph 4).Adj 1 3) (f.map_rel_iff.mp h))
      (f.injective.ne (by decide))
      (f.map_rel_iff.mpr (by decide : (cycleGraph 4).Adj 1 2))
      (fun h ↦ (by decide : ¬ (cycleGraph 4).Adj 0 2) (f.map_rel_iff.mp h))
      (f.injective.ne (by decide))⟩,
    ⟨fun f ↦ not_nested_of_maximizes_degreeEntropySum G hmax
      (f.map_rel_iff.mpr (by simp : twoK2Graph.Adj (.inl 0) (.inl 1)))
      (fun h ↦ (by simp : ¬ twoK2Graph.Adj (.inr 0) (.inl 1)) (f.map_rel_iff.mp h))
      (f.injective.ne (by decide))
      (f.map_rel_iff.mpr (by simp : twoK2Graph.Adj (.inr 0) (.inr 1)))
      (fun h ↦ (by simp : ¬ twoK2Graph.Adj (.inl 0) (.inr 1)) (f.map_rel_iff.mp h))
      (f.injective.ne (by decide))⟩⟩

/-- Size-extremal version across all finite vertex types: if `G` maximizes `degreeEntropySum`
among all graphs on `Fin n` with `#G.edgeFinset` edges, then `G` is a threshold graph. -/
theorem isThresholdGraph_of_maximizes_degreeEntropySum_size
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset → degreeEntropySum H ≤ degreeEntropySum G) :
    G.IsThresholdGraph := by
  classical
  refine isThresholdGraph_of_maximizes_degreeEntropySum G fun H _ hedge ↦ ?_
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm H
  let iso : H ≃g H' := { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [H'] }
  have hedge' : #H'.edgeFinset = #G.edgeFinset := by
    have hH2 := H.sum_degrees_eq_twice_card_edges; have hH'2 := H'.sum_degrees_eq_twice_card_edges
    have hsum_eq : ∑ w : Fin (Fintype.card V), H'.degree w = ∑ v : V, H.degree v := by
      rw [← Equiv.sum_comp e (fun w ↦ H'.degree w)]
      exact Finset.sum_congr rfl fun v _ ↦ iso.degree_eq v
    omega
  rw [degreeEntropySum_congr_iso iso]; exact hmax (Fintype.card V) H' hedge'

/-- Every threshold graph on a nonempty vertex set with positive minimum degree is connected. -/
theorem connected_of_isThresholdGraph_of_minDegree_pos
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsThresholdGraph) (hmin : ∀ v : V, 0 < G.degree v) :
    G.Connected := by
  by_contra hnot
  have hnpre : ¬ G.Preconnected := fun hpre ↦ hnot ⟨hpre⟩
  rw [SimpleGraph.Preconnected] at hnpre; push Not at hnpre
  obtain ⟨u, v, hnreach⟩ := hnpre
  obtain ⟨u', hu'⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree u ▸ hmin u)
  obtain ⟨v', hv'⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ hmin v)
  have hadj_u : G.Adj u u' := (G.mem_neighborFinset u u').mp hu'
  have hadj_v : G.Adj v v' := (G.mem_neighborFinset v v').mp hv'
  exact hG.isEmpty_twoK2Graph_embedding.false (SimpleGraph.twoK2GraphEmbedding hadj_u hadj_v
    (fun h ↦ hnreach h.reachable) (fun h ↦ hnreach (h.reachable.trans hadj_v.symm.reachable))
    (fun h ↦ hnreach (hadj_u.reachable.trans h.reachable))
    (fun h ↦ hnreach ((hadj_u.reachable.trans h.reachable).trans hadj_v.symm.reachable)))

/-- Every threshold graph on a finite vertex set `V` admits a partition of `V` into a clique `K`
and an independent set `S` such that the neighborhoods of the vertices of `S` are nested. -/
theorem exists_clique_indepSet_nested_of_isThresholdGraph
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsThresholdGraph) :
    ∃ K S : Finset V, Disjoint K S ∧ K ∪ S = Finset.univ ∧
      G.IsClique (K : Set V) ∧ G.IsIndepSet (S : Set V) ∧
      ∀ u ∈ S, ∀ v ∈ S,
        G.neighborFinset u ⊆ G.neighborFinset v ∨
          G.neighborFinset v ⊆ G.neighborFinset u := by
  classical
  obtain ⟨w, t, hGt⟩ := SimpleGraph.isThresholdGraph_iff.mp hG
  let K : Finset V := Finset.univ.filter fun v ↦ t / 2 < w v
  let S : Finset V := Finset.univ.filter fun v ↦ ¬ t / 2 < w v
  have hS_indep : G.IsIndepSet (S : Set V) := by
    intro u hu v hv _ hadj
    have hwu : ¬ t / 2 < w u := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hwv : ¬ t / 2 < w v := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    rw [hGt, SimpleGraph.weightedThresholdGraph_adj] at hadj
    linarith [hadj.2]
  refine ⟨K, S, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1, ?_, ?_, hS_indep, ?_⟩
  · ext v
    simp only [K, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (t / 2 < w v)
  · intro u hu v hv huv
    have hwu : t / 2 < w u := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hwv : t / 2 < w v := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    rw [hGt, SimpleGraph.weightedThresholdGraph_adj]
    exact ⟨huv, by linarith⟩
  · intro u hu v hv
    have hnot_uv : ¬ G.Adj u v := fun hadj ↦
      hS_indep (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hadj.ne hadj
    rcases le_total (w u) (w v) with hw | hw
    · refine Or.inl fun z hz ↦ ?_
      have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
      have hvz : v ≠ z := fun h ↦ hnot_uv (h ▸ huz)
      rw [G.mem_neighborFinset, hGt]
      rw [hGt] at huz
      exact SimpleGraph.weightedThresholdGraph_neighbor_mono huz hw hvz
    · refine Or.inr fun z hz ↦ ?_
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
      have huz : u ≠ z := fun h ↦ hnot_uv (h ▸ hvz.symm)
      rw [G.mem_neighborFinset, hGt]
      rw [hGt] at hvz
      exact SimpleGraph.weightedThresholdGraph_neighbor_mono hvz hw huz

/-- Any graph `G` maximizing `degreeEntropySum` among graphs on `V` with `#G.edgeFinset` edges
admits a partition of `V` into a clique `K` and an independent set `S` with nested neighborhoods
on `S`. -/
theorem exists_clique_indepSet_nested_of_maximizes_degreeEntropySum
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset → degreeEntropySum H ≤ degreeEntropySum G) :
    ∃ K S : Finset V, Disjoint K S ∧ K ∪ S = Finset.univ ∧
      G.IsClique (K : Set V) ∧ G.IsIndepSet (S : Set V) ∧
      ∀ u ∈ S, ∀ v ∈ S,
        G.neighborFinset u ⊆ G.neighborFinset v ∨
          G.neighborFinset v ⊆ G.neighborFinset u :=
  exists_clique_indepSet_nested_of_isThresholdGraph G
    (isThresholdGraph_of_maximizes_degreeEntropySum G hmax)

/-- Any graph on a nonempty vertex set maximizing `degreeEntropySum` for its size and having
positive minimum degree is connected. -/
theorem connected_of_maximizes_degreeEntropySum
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset → degreeEntropySum H ≤ degreeEntropySum G)
    (hmin : ∀ v : V, 0 < G.degree v) :
    G.Connected :=
  connected_of_isThresholdGraph_of_minDegree_pos G
    (isThresholdGraph_of_maximizes_degreeEntropySum G hmax) hmin

/-- For any graph `G` with `0 < #G.edgeFinset` maximizing `degreeEntropySum` among graphs on `V`
with `#G.edgeFinset` edges, its positive-degree vertex set is nonempty and induces a connected
subgraph. -/
theorem connected_induce_pos_degree_of_maximizes_degreeEntropySum
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 0 < #G.edgeFinset)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset → degreeEntropySum H ≤ degreeEntropySum G) :
    Nonempty {v : V // 0 < G.degree v} ∧
      (G.induce {v : V | 0 < G.degree v}).Connected := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  rcases e with ⟨u₀, v₀⟩
  have hadj0 : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
  have hu₀_pos : 0 < G.degree u₀ := G.card_neighborFinset_eq_degree u₀ ▸
    Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset u₀ v₀).mpr hadj0⟩
  have hne : Nonempty {v : V // 0 < G.degree v} := ⟨⟨u₀, hu₀_pos⟩⟩
  refine ⟨hne, ?_⟩
  let G' : SimpleGraph {v : V | 0 < G.degree v} := G.induce {v : V | 0 < G.degree v}
  have hne' : Nonempty {v : V | 0 < G.degree v} := ⟨⟨u₀, hu₀_pos⟩⟩
  have hG' : G'.IsThresholdGraph :=
    (isThresholdGraph_of_maximizes_degreeEntropySum G hmax).induce {v : V | 0 < G.degree v}
  have hmin' : ∀ u : {v : V | 0 < G.degree v}, 0 < G'.degree u := fun u ↦ by
    have hu_pos : 0 < G.degree u.1 := u.2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree u.1 ▸ hu_pos)
    have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).mp hw
    have hw_pos : 0 < G.degree w := G.card_neighborFinset_eq_degree w ▸
      Finset.card_pos.mpr ⟨u.1, (G.mem_neighborFinset w u.1).mpr hadj.symm⟩
    exact G'.card_neighborFinset_eq_degree u ▸
      Finset.card_pos.mpr ⟨⟨w, hw_pos⟩, (G'.mem_neighborFinset u ⟨w, hw_pos⟩).mpr hadj⟩
  exact @connected_of_isThresholdGraph_of_minDegree_pos _ _ hne' G' _ hG' hmin'

end ThresholdExtremals

section AlmostRegularExtremals

/-- Among graphs of size `m` with maximum degree at most `r`, an almost-`r`-regular graph `H`
(at most one vertex of degree `≠ r`) maximizes `degreeEntropySum`. -/
theorem degreeEntropySum_le_almostRegular_of_maxDegree_le
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r m : ℕ)
    (hG_edges : #G.edgeFinset = m) (hH_edges : #H.edgeFinset = m)
    (hG_max : ∀ v : V, G.degree v ≤ r) (hH_max : ∀ w : W, H.degree w ≤ r)
    (hH_almost : (Finset.univ.filter fun w : W ↦ H.degree w ≠ r).card ≤ 1) :
    degreeEntropySum G ≤ degreeEntropySum H := by
  classical
  set N := max (Fintype.card V) (Fintype.card W)
  have hNV : Fintype.card V ≤ N := le_max_left _ _
  have hNW : Fintype.card W ≤ N := le_max_right _ _
  let x := paddedDegreeTuple G N hNV
  let y := paddedDegreeTuple H N hNW
  have hsum_x : ∑ i : Fin N, x i = ((2 * m : ℕ) : ℝ) := by
    dsimp only [x]; rw [sum_paddedDegreeTuple_eq_edges G hNV, hG_edges]
  have hsum_y : ∑ i : Fin N, y i = ((2 * m : ℕ) : ℝ) := by
    dsimp only [y]; rw [sum_paddedDegreeTuple_eq_edges H hNW, hH_edges]
  have hx_le_r : ∀ i : Fin N, x i ≤ (r : ℝ) := fun i ↦ by
    dsimp only [x]; rw [paddedDegreeTuple_def]
    split_ifs <;> [exact_mod_cast hG_max _; exact Nat.cast_nonneg r]
  have hdec_x_le_r : ∀ i : Fin N, TauCeti.decSort x i ≤ (r : ℝ) := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]; exact hx_le_r _
  have hdec_x_nonneg : 0 ≤ TauCeti.decSort x := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    exact paddedDegreeTuple_nonneg G N hNV _
  have hdec_y_nonneg : 0 ≤ TauCeti.decSort y := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    exact paddedDegreeTuple_nonneg H N hNW _
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hx0 : x = 0 := funext fun i ↦
      le_antisymm (by simpa using hx_le_r i) (paddedDegreeTuple_nonneg G N hNV i)
    have hy_le : ∀ i : Fin N, y i ≤ 0 := fun i ↦ by
      dsimp only [y]; rw [paddedDegreeTuple_def]
      split_ifs <;> [exact_mod_cast hH_max _; exact le_rfl]
    have hy0 : y = 0 := funext fun i ↦ le_antisymm (hy_le i) (paddedDegreeTuple_nonneg H N hNW i)
    have hmaj : TauCeti.MajorizedBy x y := by rw [hx0, hy0]; exact TauCeti.MajorizedBy.refl 0
    exact degreeEntropySum_le_of_majorizedBy hmaj
  · set A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ y i = (r : ℝ)
    set B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 0 < y i
    have hAB_sub : A ⊆ B := fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ Nat.cast_pos.mpr hr_pos⟩
    have hBA_le : (B \ A).card ≤ 1 := by
      by_cases hBA_ne : (B \ A).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hBA_ne
        set E : Finset W := Finset.univ.filter fun w : W ↦ H.degree w ≠ r
        have hi_lt_W : ∀ i ∈ B \ A, i.1 < Fintype.card W := fun i hi ↦ by
          have hy_pos : 0 < y i := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
          by_contra hge
          have hy0 : y i = 0 := by dsimp only [y]; rw [paddedDegreeTuple_def, dite_eq_right hge]
          linarith
        let w₀ : W := (Fintype.equivFin W).symm ⟨i₀.1, hi_lt_W i₀ hi₀⟩
        let f : Fin N → W := fun i ↦
          if hi : i.1 < Fintype.card W then (Fintype.equivFin W).symm ⟨i.1, hi⟩ else w₀
        have hf_maps : Set.MapsTo f (B \ A : Finset (Fin N)) (E : Finset W) := fun i hi ↦ by
          have hiW := hi_lt_W i hi
          have hfi : f i = (Fintype.equivFin W).symm ⟨i.1, hiW⟩ := dite_eq_left hiW
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hdeg_eq ↦ ?_⟩)
          have hy_eq : y i = (r : ℝ) := by
            dsimp only [y]; rw [paddedDegreeTuple_def, dite_eq_left hiW, ← hfi]
            exact_mod_cast hdeg_eq
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq⟩)
        have hf_inj : Set.InjOn f (B \ A : Finset (Fin N)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := hi_lt_W i₁ hi₁; have h2 := hi_lt_W i₂ hi₂
          change (if hi : i₁.1 < Fintype.card W then (Fintype.equivFin W).symm ⟨i₁.1, hi⟩ else w₀) =
            (if hi : i₂.1 < Fintype.card W then (Fintype.equivFin W).symm ⟨i₂.1, hi⟩ else w₀) at heq
          rw [dite_eq_left h1, dite_eq_left h2] at heq
          exact Fin.ext (Fin.mk.inj ((Fintype.equivFin W).symm.injective heq))
        exact (Finset.card_le_card_of_injOn f hf_maps hf_inj).trans hH_almost
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBA_ne, Finset.card_empty]; omega
    have hB_le : B.card ≤ A.card + 1 := by have := Finset.card_sdiff_of_subset hAB_sub; omega
    have hmaj : TauCeti.MajorizedBy x y := by
      rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
      refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_x.trans hsum_y.symm⟩
      rcases le_or_gt k A.card with hkA | hkA
      · obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hkA
        have hy_sum_A' : (k : ℝ) * (r : ℝ) = ∑ i ∈ A', y i := by
          have hc : ∑ i ∈ A', y i = ∑ _i ∈ A', (r : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hA'sub hi)).2
          rw [hc, Finset.sum_const, hA'card, nsmul_eq_mul]
        have hx_pref_le : TauCeti.prefixSum k (TauCeti.decSort x) ≤ (k : ℝ) * (r : ℝ) := by
          rw [← TauCeti.prefixSum_min k, TauCeti.prefixSum_def]
          have h1 := Finset.sum_le_card_nsmul (Finset.univ.filter fun i : Fin N ↦ i.1 < min k N)
            (TauCeti.decSort x) (r : ℝ) fun i _ ↦ hdec_x_le_r i
          rw [card_filter_fin_lt_red (min_le_right k N), nsmul_eq_mul] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left k N))
            (Nat.cast_nonneg r))
        exact hx_pref_le.trans
          (by rw [hy_sum_A', ← hA'card]; exact TauCeti.sum_le_prefixSum_decSort y A')
      · have hBk : B.card ≤ k := by omega
        have hy_sum_B : ∑ i : Fin N, y i = ∑ i ∈ B, y i := by
          have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin N ↦ 0 < y i) y).symm
          have hnot : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ 0 < y i), y i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ le_antisymm
              (not_lt.mp (Finset.mem_filter.mp hi).2) (paddedDegreeTuple_nonneg H N hNW i)
          rw [hnot, add_zero] at hsplit; exact hsplit
        have hy_pref_eq : ∑ i : Fin N, y i ≤ TauCeti.prefixSum k (TauCeti.decSort y) := by
          rw [hy_sum_B]; exact (TauCeti.sum_le_prefixSum_decSort y B).trans
            (TauCeti.monotone_prefixSum hdec_y_nonneg hBk)
        have hx_pref_le : TauCeti.prefixSum k (TauCeti.decSort x) ≤ ∑ i : Fin N, y i := by
          rw [← hsum_x.trans hsum_y.symm, ← TauCeti.sum_decSort x,
            ← TauCeti.prefixSum_of_le (le_refl N), ← TauCeti.prefixSum_min k]
          exact TauCeti.monotone_prefixSum hdec_x_nonneg (min_le_right k N)
        exact hx_pref_le.trans hy_pref_eq
    exact degreeEntropySum_le_of_majorizedBy hmaj

/-- Normalized degree-entropy version of `degreeEntropySum_le_almostRegular_of_maxDegree_le`:
among graphs of size `m > 0` with maximum degree at most `r`, an almost-`r`-regular graph `H`
minimizes `degreeEntropy`. -/
theorem degreeEntropy_almostRegular_le_of_maxDegree_le
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r m : ℕ)
    (hG_edges : #G.edgeFinset = m) (hH_edges : #H.edgeFinset = m) (hm : 0 < m)
    (hG_max : ∀ v : V, G.degree v ≤ r) (hH_max : ∀ w : W, H.degree w ≤ r)
    (hH_almost : (Finset.univ.filter fun w : W ↦ H.degree w ≠ r).card ≤ 1) :
    degreeEntropy H ≤ degreeEntropy G :=
  (degreeEntropy_le_iff_degreeEntropySum_le hH_edges hG_edges hm).mpr
    (degreeEntropySum_le_almostRegular_of_maxDegree_le G H r m hG_edges hH_edges
      hG_max hH_max hH_almost)

private def almostRegAdj (u v : Fin 5) : Bool :=
  u != v &&
    !((u.1 == 0 && v.1 == 4) || (u.1 == 4 && v.1 == 0) ||
      (u.1 == 1 && v.1 == 4) || (u.1 == 4 && v.1 == 1) ||
      (u.1 == 2 && v.1 == 3) || (u.1 == 3 && v.1 == 2))

private def almostRegWitness : SimpleGraph (Fin 5) where
  Adj u v := almostRegAdj u v = true
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

private instance instDecidableRelAlmostRegWitness : DecidableRel almostRegWitness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (almostRegAdj u v = true))

/-- Concrete witness at `r = 3`, `m = 7 > (3 + 1).choose 2` on `Fin 5` (degree sequence
`(3, 3, 3, 3, 2)`) proving joint satisfiability of the almost-regularity hypotheses beyond the
clique threshold `\binom{r + 1}{2}`. -/
theorem exists_almostRegular_graph_witness :
    ∃ (H : SimpleGraph (Fin 5)) (_ : DecidableRel H.Adj),
      (3 + 1).choose 2 < 7 ∧
      #H.edgeFinset = 7 ∧
      (∀ w : Fin 5, H.degree w ≤ 3) ∧
      (Finset.univ.filter fun w : Fin 5 ↦ H.degree w ≠ 3).card ≤ 1 := by
  refine ⟨almostRegWitness, instDecidableRelAlmostRegWitness, by decide, ?_, ?_, ?_⟩
  · have hsum2 := almostRegWitness.sum_degrees_eq_twice_card_edges
    have hdeg_sum : ∑ w : Fin 5, almostRegWitness.degree w = 14 := by decide
    omega
  · decide
  · decide

end AlmostRegularExtremals

end Papers.arxiv_2204_08251
