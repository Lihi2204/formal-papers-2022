module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenwei Huang, Yiao Ju, T. Karthick,
   "Coloring ($P_5$, kite)-free graphs", arXiv:2204.08631 (v1), https://arxiv.org/abs/2204.08631v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08631.Defs
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Observation `(O2)`: Non-Neighborhood Bipartiteness

This module formalizes Observation `(O2)` of `arXiv:2204.08631v1`:
for any `(2K_2, K_3 + K_1, C_5 + K_1)`-free graph `G` and vertex `v`, the non-neighborhood
`G[N̄(v)]` is `(2K_2, K_3, C_5)`-free and hence bipartite, so `G[{v} ∪ N̄(v)]` is bipartite
and `2`-colorable. It also proves the helper lemma `colorable_three_of_cliqueFree_three` from
`TwoK2Coloring` and `(2K_2, K_3, C_5)`-free bipartiteness cleanly inside `namespace
Papers.arxiv_2204_08631`.

## Main declarations

- `Papers.arxiv_2204_08631.nonNeighborSet`, `Papers.arxiv_2204_08631.mem_nonNeighborSet`
- `Papers.arxiv_2204_08631.isBipartite_of_twoK2_free_of_cliqueFree_three_of_c5_free`
- `Papers.arxiv_2204_08631.cliqueFree_three_induce_nonNeighborSet`
- `Papers.arxiv_2204_08631.c5_free_induce_nonNeighborSet`
- `Papers.arxiv_2204_08631.isBipartite_induce_nonNeighborSet`
- `Papers.arxiv_2204_08631.isBipartite_induce_insert_nonNeighborSet` (Observation `(O2)`)
- `Papers.arxiv_2204_08631.colorable_two_induce_insert_nonNeighborSet`
- `Papers.arxiv_2204_08631.colorable_three_of_twoK2_free_of_cliqueFree_three`

## Source correspondence

- `main.tex`, Section 1 (p. 4): Observation `(O2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section NonNeighborhood

variable {V : Type*}

/-- The non-neighborhood $\overline{N}_G(v) = V \setminus (N_G(v) \cup \{v\})$ of a vertex
`v` in `G`. -/
@[expose] def nonNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  {u : V | u ≠ v ∧ ¬ G.Adj v u}

lemma nonNeighborSet_def (G : SimpleGraph V) (v : V) :
    nonNeighborSet G v = {u : V | u ≠ v ∧ ¬ G.Adj v u} := rfl

@[simp, grind =]
theorem mem_nonNeighborSet {G : SimpleGraph V} {v u : V} :
    u ∈ nonNeighborSet G v ↔ u ≠ v ∧ ¬ G.Adj v u := Iff.rfl

/-- A `(2K_2, K_3, C_5)`-free graph is bipartite (under standard Lean axioms). -/
theorem isBipartite_of_twoK2_free_of_cliqueFree_three_of_c5_free {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3 : G.CliqueFree 3)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.IsBipartite := by
  classical
  rw [isBipartite_iff_not_exists_odd_isCycle]
  rintro ⟨u, c, hc, hodd⟩
  suffices hmin : ∀ m : ℕ,
      (∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ Odd w.length ∧ w.length = m) → False from
    hmin c.length ⟨u, c, hc, hodd, rfl⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rintro ⟨x, w, hw, hwodd, rfl⟩
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := by
      intro hlen
      have ha01 : G.Adj (w.getVert 0) (w.getVert 1) := Walk.adj_getVert_succ w (by omega)
      have ha12 : G.Adj (w.getVert 1) (w.getVert 2) := Walk.adj_getVert_succ w (by omega)
      have ha20 : G.Adj (w.getVert 2) (w.getVert 0) := by
        have h := Walk.adj_getVert_succ w (i := 2) (by omega)
        have h3' : w.getVert (2 + 1) = w.getVert 0 := by
          rw [show (2 + 1 : ℕ) = w.length by omega, Walk.getVert_length, Walk.getVert_zero]
        rwa [h3'] at h
      exact CliqueFree.not_three hK3 ha01 ha20.symm ha12
    have hge5 : 5 ≤ w.length := by
      rcases hwodd with ⟨k, hk⟩
      omega
    have hnochord : ∀ i j : ℕ, i + 1 < j → j < w.length → ¬ (i = 0 ∧ j = w.length - 1) →
        ¬ G.Adj (w.getVert i) (w.getVert j) := by
      intro i j hij hjl hwrap hadj
      have subwalk : ∀ a b : ℕ, a ≤ b → b ≤ w.length →
          ∃ p : G.Walk (w.getVert a) (w.getVert b), p.length = b - a := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base => exact ⟨.nil, by simp⟩
        | succ b' hle ihb =>
          obtain ⟨q, hq⟩ := ihb (by omega)
          exact ⟨q.concat (Walk.adj_getVert_succ w (by omega)), by simp [hq]; omega⟩
      obtain ⟨q₁, hq₁⟩ := subwalk i j (by omega) (by omega)
      obtain ⟨q₂, hq₂⟩ := subwalk 0 i (by omega) (by omega)
      obtain ⟨q₃, hq₃⟩ := subwalk j w.length (by omega) le_rfl
      let q₂' : G.Walk x (w.getVert i) := q₂.copy (Walk.getVert_zero w) rfl
      let q₃' : G.Walk (w.getVert j) x := q₃.copy rfl (Walk.getVert_length w)
      let c₁ : G.Walk (w.getVert i) (w.getVert i) := q₁.concat hadj.symm
      let c₂ : G.Walk (w.getVert j) (w.getVert j) := (q₃'.append q₂').concat hadj
      have hc₁_len : c₁.length = j - i + 1 := by simp [c₁, hq₁]
      have hq₃_len : q₃'.length = w.length - j := by simp [q₃', hq₃]
      have hq₂_len : q₂'.length = i := by simp [q₂', hq₂]
      have hc₂_len : c₂.length = w.length - j + i + 1 := by
        simp only [c₂, Walk.length_concat, Walk.length_append, hq₃_len, hq₂_len]
      have hlt₁ : c₁.length < w.length := by omega
      have hlt₂ : c₂.length < w.length := by omega
      have hsum : c₁.length + c₂.length = w.length + 2 := by omega
      have hodd_or : Odd c₁.length ∨ Odd c₂.length := by
        by_contra! hneven
        have hev := hneven.1.add hneven.2
        rw [hsum] at hev
        have hevw : Even w.length := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        exact Nat.not_even_iff_odd.mpr hwodd hevw
      rcases hodd_or with hc₁odd | hc₂odd
      · obtain ⟨v', cyc, hcyc, hcodd, hcle, _⟩ := c₁.exists_isCycle_odd_length_le hc₁odd
        exact ih cyc.length (by omega) ⟨v', cyc, hcyc, hcodd, rfl⟩
      · obtain ⟨v', cyc, hcyc, hcodd, hcle, _⟩ := c₂.exists_isCycle_odd_length_le hc₂odd
        exact ih cyc.length (by omega) ⟨v', cyc, hcyc, hcodd, rfl⟩
    have h01 : G.Adj (w.getVert 0) (w.getVert 1) := Walk.adj_getVert_succ w (by omega)
    have h12 : G.Adj (w.getVert 1) (w.getVert 2) := Walk.adj_getVert_succ w (by omega)
    have h23 : G.Adj (w.getVert 2) (w.getVert 3) := Walk.adj_getVert_succ w (by omega)
    have h34 : G.Adj (w.getVert 3) (w.getVert 4) := Walk.adj_getVert_succ w (by omega)
    rcases eq_or_lt_of_le hge5 with hlen5 | hge6
    · have h40 : G.Adj (w.getVert 4) (w.getVert 0) := by
        have h := Walk.adj_getVert_succ w (i := 4) (by omega)
        have h5 : w.getVert (4 + 1) = w.getVert 0 := by
          rw [show (4 + 1 : ℕ) = w.length by omega, Walk.getVert_length, Walk.getVert_zero]
        rwa [h5] at h
      have hn02 := hnochord 0 2 (by omega) (by omega) (by omega)
      have hn03 := hnochord 0 3 (by omega) (by omega) (by omega)
      have hn13 := hnochord 1 3 (by omega) (by omega) (by omega)
      have hn14 := hnochord 1 4 (by omega) (by omega) (by omega)
      have hn24 := hnochord 2 4 (by omega) (by omega) (by omega)
      exact not_c5_of_free hC5 h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24
    · have hge7 : 7 ≤ w.length := by rcases hwodd with ⟨k, hk⟩; omega
      have hn03 := hnochord 0 3 (by omega) (by omega) (by omega)
      have hn04 := hnochord 0 4 (by omega) (by omega) (by omega)
      have hn13 := hnochord 1 3 (by omega) (by omega) (by omega)
      have hn14 := hnochord 1 4 (by omega) (by omega) (by omega)
      exact ((isInducedSubgraphFree_iff _ _).mp h2K2).false
        (twoK2GraphEmbedding h01 h34 hn03 hn04 hn13 hn14)

/-- In a `(K_3 + K_1)`-free graph, the non-neighborhood `G[N̄(v)]` of any vertex `v` is
`K_3`-free. -/
theorem cliqueFree_three_induce_nonNeighborSet {G : SimpleGraph V}
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (v : V) :
    (G.induce (nonNeighborSet G v)).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (by rw [hs.2] : 3 ≤ s.card)
  rcases Finset.card_eq_three.mp ht3 with ⟨a, b, c, hab, hac, hbc, ht_eq⟩
  have ha1 : G.Adj a.1 b.1 := hs.1 (hts (by simp [ht_eq])) (hts (by simp [ht_eq])) hab
  have ha2 : G.Adj a.1 c.1 := hs.1 (hts (by simp [ht_eq])) (hts (by simp [ht_eq])) hac
  have ha3 : G.Adj b.1 c.1 := hs.1 (hts (by simp [ht_eq])) (hts (by simp [ht_eq])) hbc
  exact ((isInducedSubgraphFree_iff _ _).mp hK3P1).false
    (k3PlusP1GraphEmbedding ha1 ha2 ha3
      (fun h ↦ a.2.2 h.symm) (fun h ↦ b.2.2 h.symm) (fun h ↦ c.2.2 h.symm))

/-- In a `(C_5 + K_1)`-free graph, the non-neighborhood `G[N̄(v)]` of any vertex `v` is
`C_5`-free. -/
theorem c5_free_induce_nonNeighborSet {G : SimpleGraph V}
    (hC5K1 : G.IsInducedSubgraphFree c5PlusK1Graph) (v : V) :
    (G.induce (nonNeighborSet G v)).IsInducedSubgraphFree (cycleGraph 5) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let f' : cycleGraph 5 ↪g G := (Embedding.induce (nonNeighborSet G v)).comp f
  exact ((isInducedSubgraphFree_iff _ _).mp hC5K1).false
    (c5PlusK1GraphEmbedding f' fun i h ↦ (f i).2.2 h.symm)

/-- In a `(2K_2, K_3 + K_1, C_5 + K_1)`-free graph, the non-neighborhood `G[N̄(v)]` of any
vertex `v` is bipartite. -/
theorem isBipartite_induce_nonNeighborSet {G : SimpleGraph V}
    (hG : IsReducedP5KiteFree G) (v : V) :
    (G.induce (nonNeighborSet G v)).IsBipartite :=
  isBipartite_of_twoK2_free_of_cliqueFree_three_of_c5_free
    (hG.twoK2.induce _)
    (cliqueFree_three_induce_nonNeighborSet hG.k3PlusP1 v)
    (c5_free_induce_nonNeighborSet hG.c5PlusK1 v)

/-- Observation `(O2)`: in a `(2K_2, K_3 + K_1, C_5 + K_1)`-free graph
`G`, for every vertex `v`, the induced subgraph `G[{v} ∪ N̄(v)]` is bipartite. -/
theorem isBipartite_induce_insert_nonNeighborSet {G : SimpleGraph V}
    (hG : IsReducedP5KiteFree G) (v : V) :
    (G.induce (insert v (nonNeighborSet G v))).IsBipartite := by
  classical
  obtain ⟨col⟩ := isBipartite_induce_nonNeighborSet hG v
  refine ⟨Coloring.mk (fun u ↦
    if hu : u.1 = v then (0 : Fin 2)
    else col ⟨u.1, (u.2.resolve_left hu)⟩) ?_⟩
  intro x y hxy heq
  have hadj : G.Adj x.1 y.1 := hxy
  by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
  · exact hxy.ne (Subtype.ext (hx.trans hy.symm))
  · rw [hx] at hadj
    exact (y.2.resolve_left hy).2 hadj
  · rw [hy] at hadj
    exact (x.2.resolve_left hx).2 hadj.symm
  · simp only [hx, hy, ↓reduceDIte] at heq
    exact col.valid (by exact hadj : (G.induce (nonNeighborSet G v)).Adj
      ⟨x.1, x.2.resolve_left hx⟩ ⟨y.1, y.2.resolve_left hy⟩) heq

/-- Every `(2K_2, K_3 + K_1, C_5 + K_1)`-free graph satisfies that `G[{v} ∪ N̄(v)]` is
`2`-colorable for every vertex `v`. -/
theorem colorable_two_induce_insert_nonNeighborSet {G : SimpleGraph V}
    (hG : IsReducedP5KiteFree G) (v : V) :
    (G.induce (insert v (nonNeighborSet G v))).Colorable 2 :=
  isBipartite_induce_insert_nonNeighborSet hG v

/-- Every `(2K_2, K_3)`-free graph is `3`-colorable (under standard Lean axioms). -/
theorem colorable_three_of_twoK2_free_of_cliqueFree_three {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3 : G.CliqueFree 3) :
    G.Colorable 3 :=
  colorable_three_of_twoK2Graph_free_of_cliqueFree_three h2K2 hK3

end NonNeighborhood

end Papers.arxiv_2204_08631
