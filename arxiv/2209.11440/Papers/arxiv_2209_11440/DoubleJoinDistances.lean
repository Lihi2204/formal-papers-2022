module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha, "Distance
   spectra of some double join of graphs and some new families of distance equienergetic
   graphs", arXiv:2209.11440, https://arxiv.org/abs/2209.11440. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11440.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Shortest-Path Distances, Diameter 3, and Partitioned Distance Matrices of Double Joins

This module formalizes the graph-distance, connectivity, diameter-`3`, and partitioned distance
matrix identities of Rakshith B. R. and B. J. Manjunatha (`arXiv:2209.11440`, Sections 3 and 4):

1. **Connectivity and exact diameter `3`**: Whenever `V`, `V₁`, `V₂` are nonempty and every vertex
   of `G` is incident with at least one edge (`∀ v, ∃ e : G.edgeSet, v ∈ e`, in particular for
   any `r`-regular graph `G` with `1 ≤ r`), `Γ = doubleJoin G H₁ H₂ G₁ G₂` is connected and has
   `Γ.diam = 3` (`doubleJoin_connected`, `doubleJoin_diam_eq_three`).
2. **Block-partitioned distance matrix `D_Γ = 𝒫[A, B, C, D, M, 1, 2, 3]`**:
   - `reindex_distanceMatrix_doubleJoin_bot_bot` (`H₁ = ⊥, H₂ = ⊥`, `L258-264`),
   - `reindex_distanceMatrix_doubleJoin_compl` (`G.CliqueFree 3, H₂ = Gᶜ`, `L293-298`),
   - `reindex_distanceMatrix_doubleJoin_top_left` (`H₁ = ⊤`, `L330-335`),
   - `reindex_distanceMatrix_doubleJoin_top_right` (`H₂ = ⊤`, `L365-370`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2209_11440

/-! ### 1. General two-step and three-step distance helpers -/

private lemma dist_eq_of_edist_eq {α : Type*} (Γ : SimpleGraph α) {u v : α} {k : ℕ}
    (h : Γ.edist u v = k) : Γ.dist u v = k := by
  have hr : Γ.Reachable u v := SimpleGraph.reachable_of_edist_ne_top (by rw [h]; simp)
  have hd : (Γ.dist u v : ℕ∞) = k := by rw [hr.coe_dist_eq_edist, h]
  exact Nat.cast_injective hd

private lemma edist_eq_two_of_common {α : Type*} {Γ : SimpleGraph α} {u v w : α}
    (hne : u ≠ v) (hnadj : ¬Γ.Adj u v) (huw : Γ.Adj u w) (hwv : Γ.Adj w v) :
    Γ.edist u v = 2 := by
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨hne, hnadj, ⟨w, ?_⟩⟩
  rw [SimpleGraph.mem_commonNeighbors]
  exact ⟨huw, Γ.adj_symm hwv⟩

private lemma edist_eq_three_of_walk {α : Type*} {Γ : SimpleGraph α} {u v x y : α}
    (hne : u ≠ v) (hnadj : ¬Γ.Adj u v) (hno2 : ∀ z : α, ¬(Γ.Adj u z ∧ Γ.Adj z v))
    (hux : Γ.Adj u x) (hxy : Γ.Adj x y) (hyv : Γ.Adj y v) :
    Γ.edist u v = 3 := by
  have hgt2 : 2 < Γ.edist u v := by
    rw [SimpleGraph.two_lt_edist_iff]
    refine ⟨hne, hnadj, Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
    rw [SimpleGraph.mem_commonNeighbors] at hz
    exact hno2 z ⟨hz.1, Γ.adj_symm hz.2⟩
  have hge3 : (3 : ℕ∞) ≤ Γ.edist u v := by
    have h21 : (2 : ℕ∞) + 1 = 3 := by norm_num
    rw [← h21]
    exact Order.add_one_le_of_lt hgt2
  let w : Γ.Walk u v :=
    SimpleGraph.Walk.cons hux (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyv .nil))
  have hle3 : Γ.edist u v ≤ 3 := by
    simpa [w] using SimpleGraph.edist_le w
  exact le_antisymm hle3 hge3

/-! ### 2. Edge-endpoint and positive-degree witnesses -/

/-- Every edge `e : G.edgeSet` decomposes as `s(x, y)` with `G.Adj x y`. -/
theorem exists_endpoints_of_edge {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ x y : V, (e : Sym2 V) = s(x, y) ∧ G.Adj x y := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ x y => exact ⟨x, y, rfl, G.mem_edgeSet.mp hz⟩

/-- Every edge `e : G.edgeSet` has at least one incident vertex `v ∈ e`. -/
theorem exists_mem_of_edge {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ v : V, v ∈ (e : Sym2 V) := by
  obtain ⟨x, y, heq, _⟩ := exists_endpoints_of_edge e
  exact ⟨x, heq ▸ Sym2.mem_mk_left x y⟩

/-- In any `r`-regular finite simple graph `G` with `1 ≤ r`, every vertex is incident with at least
one edge of `G`. -/
theorem exists_incident_edge_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r) (v : V) :
    ∃ e : G.edgeSet, v ∈ (e : Sym2 V) := by
  classical
  have hcard : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hG v]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  rw [SimpleGraph.mem_neighborFinset] at hw
  exact ⟨⟨s(v, w), G.mem_edgeSet.mpr hw⟩, Sym2.mem_mk_left v w⟩

/-! ### 3. Universal block `edist` evaluations, connectivity, and diameter `3` -/

section UniversalDistances

/-- `edist` between `e ∈ E(G)` and `u₁ ∈ V(G₁)` is `1`. -/
theorem edist_doubleJoin_edge_g1 {V V₁ V₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (e : G.edgeSet) (u₁ : V₁) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inl (Sum.inl e)) (Sum.inr (Sum.inl u₁)) = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.mpr trivial

/-- `edist` between `v ∈ V(G)` and `u₂ ∈ V(G₂)` is `1`. -/
theorem edist_doubleJoin_vert_g2 {V V₁ V₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v : V) (u₂ : V₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inl (Sum.inr v)) (Sum.inr (Sum.inr u₂)) = 1 :=
  SimpleGraph.edist_eq_one_iff_adj.mpr trivial

/-- `edist` between `e ∈ E(G)` and `u₂ ∈ V(G₂)` is `2` via any endpoint of `e`. -/
theorem edist_doubleJoin_edge_g2 {V V₁ V₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (e : G.edgeSet) (u₂ : V₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inl (Sum.inl e)) (Sum.inr (Sum.inr u₂)) = 2 := by
  obtain ⟨v, hv⟩ := exists_mem_of_edge e
  exact edist_eq_two_of_common (by simp) (by simp) (w := Sum.inl (Sum.inr v)) hv trivial

/-- `edist` between `v ∈ V(G)` and `u₁ ∈ V(G₁)` is `2` when `v` has an incident edge. -/
theorem edist_doubleJoin_vert_g1 {V V₁ V₂ : Type*} {G : SimpleGraph V}
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V)) (v : V) (u₁ : V₁) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inl (Sum.inr v)) (Sum.inr (Sum.inl u₁)) = 2 := by
  obtain ⟨e, he⟩ := hdeg v
  exact edist_eq_two_of_common (by simp) (by simp) (w := Sum.inl (Sum.inl e)) he trivial

/-- `edist` between `u₁ ∈ V(G₁)` and `u₂ ∈ V(G₂)` is `3`. -/
theorem edist_doubleJoin_g1_g2 {V V₁ V₂ : Type*} [Nonempty V] {G : SimpleGraph V}
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V)) (u₁ : V₁) (u₂ : V₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inr (Sum.inl u₁)) (Sum.inr (Sum.inr u₂)) = 3 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨e₀, he₀⟩ := hdeg v₀
  refine edist_eq_three_of_walk (by simp) (by simp) ?_
    (x := Sum.inl (Sum.inl e₀)) (y := Sum.inl (Sum.inr v₀)) trivial he₀ trivial
  rintro ((e | v) | (w₁ | w₂)) <;> simp

/-- Non-adjacent distinct edge-vertices in `H₁` have `edist = 2` via `G₁`. -/
theorem edist_doubleJoin_edge_edge_of_ne_of_not_adj {V V₁ V₂ : Type*} [Nonempty V₁]
    (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hnadj : ¬H₁.Adj e₁ e₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inl (Sum.inl e₁)) (Sum.inl (Sum.inl e₂)) = 2 := by
  obtain ⟨u₁⟩ := ‹Nonempty V₁›
  exact edist_eq_two_of_common (by simp [hne]) (by simp [hnadj])
    (w := Sum.inr (Sum.inl u₁)) trivial trivial

/-- Non-adjacent distinct vertices in `H₂` have `edist = 2` via `G₂`. -/
theorem edist_doubleJoin_vert_vert_of_ne_of_not_adj {V V₁ V₂ : Type*} [Nonempty V₂]
    (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {v₁ v₂ : V}
    (hne : v₁ ≠ v₂) (hnadj : ¬H₂.Adj v₁ v₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inl (Sum.inr v₁)) (Sum.inl (Sum.inr v₂)) = 2 := by
  obtain ⟨u₂⟩ := ‹Nonempty V₂›
  exact edist_eq_two_of_common (by simp [hne]) (by simp [hnadj])
    (w := Sum.inr (Sum.inr u₂)) trivial trivial

/-- Non-adjacent distinct vertices in `G₁` have `edist = 2` via any edge-vertex `e ∈ E(G)`. -/
theorem edist_doubleJoin_g1_g1_of_ne_of_not_adj {V V₁ V₂ : Type*} [Nonempty V]
    {G : SimpleGraph V} (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V))
    {u₁ w₁ : V₁} (hne : u₁ ≠ w₁) (hnadj : ¬G₁.Adj u₁ w₁) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inr (Sum.inl u₁)) (Sum.inr (Sum.inl w₁)) = 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨e₀, _⟩ := hdeg v₀
  exact edist_eq_two_of_common (by simp [hne]) (by simp [hnadj])
    (w := Sum.inl (Sum.inl e₀)) trivial trivial

/-- Non-adjacent distinct vertices in `G₂` have `edist = 2` via any vertex `v ∈ V(G)`. -/
theorem edist_doubleJoin_g2_g2_of_ne_of_not_adj {V V₁ V₂ : Type*} [Nonempty V]
    (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u₂ w₂ : V₂} (hne : u₂ ≠ w₂) (hnadj : ¬G₂.Adj u₂ w₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inr (Sum.inr u₂)) (Sum.inr (Sum.inr w₂)) = 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact edist_eq_two_of_common (by simp [hne]) (by simp [hnadj])
    (w := Sum.inl (Sum.inr v₀)) trivial trivial

/-- Every pair `(e, v) ∈ E(G) × V(G)` has `edist ≤ 3` in `doubleJoin G H₁ H₂ G₁ G₂`. -/
theorem edist_doubleJoin_edge_vert_le_three {V V₁ V₂ : Type*} [Nonempty V₂]
    (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (e : G.edgeSet) (v : V) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) ≤ 3 := by
  obtain ⟨u₂⟩ := ‹Nonempty V₂›
  obtain ⟨x, hx⟩ := exists_mem_of_edge e
  let Γ := doubleJoin G H₁ H₂ G₁ G₂
  have h1 : Γ.Adj (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr x)) := hx
  have h2 : Γ.Adj (Sum.inl (Sum.inr x)) (Sum.inr (Sum.inr u₂)) := trivial
  have h3 : Γ.Adj (Sum.inr (Sum.inr u₂)) (Sum.inl (Sum.inr v)) := trivial
  let w : Γ.Walk (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) :=
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
  simpa [w] using SimpleGraph.edist_le w

/-- Every pair of vertices in `doubleJoin G H₁ H₂ G₁ G₂` has `edist ≤ 3`. -/
theorem edist_doubleJoin_le_three {V V₁ V₂ : Type*} [Nonempty V] [Nonempty V₁] [Nonempty V₂]
    {G : SimpleGraph V} (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V))
    (x y : (G.edgeSet ⊕ V) ⊕ (V₁ ⊕ V₂)) :
    (doubleJoin G H₁ H₂ G₁ G₂).edist x y ≤ 3 := by
  classical
  let Γ := doubleJoin G H₁ H₂ G₁ G₂
  rcases x with (e₁ | v₁) | (u₁ | u₂) <;> rcases y with (e₂ | v₂) | (w₁ | w₂)
  · by_cases heq : e₁ = e₂
    · subst heq; simp
    · by_cases hadj : H₁.Adj e₁ e₂
      · have h1 : Γ.edist (Sum.inl (Sum.inl e₁)) (Sum.inl (Sum.inl e₂)) = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj
        rw [h1]; norm_num
      · rw [edist_doubleJoin_edge_edge_of_ne_of_not_adj G H₁ H₂ G₁ G₂ heq hadj]; norm_num
  · exact edist_doubleJoin_edge_vert_le_three G H₁ H₂ G₁ G₂ e₁ v₂
  · rw [edist_doubleJoin_edge_g1]; norm_num
  · rw [edist_doubleJoin_edge_g2]; norm_num
  · rw [SimpleGraph.edist_comm]
    exact edist_doubleJoin_edge_vert_le_three G H₁ H₂ G₁ G₂ e₂ v₁
  · by_cases heq : v₁ = v₂
    · subst heq; simp
    · by_cases hadj : H₂.Adj v₁ v₂
      · have h1 : Γ.edist (Sum.inl (Sum.inr v₁)) (Sum.inl (Sum.inr v₂)) = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj
        rw [h1]; norm_num
      · rw [edist_doubleJoin_vert_vert_of_ne_of_not_adj G H₁ H₂ G₁ G₂ heq hadj]; norm_num
  · rw [edist_doubleJoin_vert_g1 H₁ H₂ G₁ G₂ hdeg]; norm_num
  · rw [edist_doubleJoin_vert_g2]; norm_num
  · rw [SimpleGraph.edist_comm, edist_doubleJoin_edge_g1]; norm_num
  · rw [SimpleGraph.edist_comm, edist_doubleJoin_vert_g1 H₁ H₂ G₁ G₂ hdeg]; norm_num
  · by_cases heq : u₁ = w₁
    · subst heq; simp
    · by_cases hadj : G₁.Adj u₁ w₁
      · have h1 : Γ.edist (Sum.inr (Sum.inl u₁)) (Sum.inr (Sum.inl w₁)) = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj
        rw [h1]; norm_num
      · rw [edist_doubleJoin_g1_g1_of_ne_of_not_adj H₁ H₂ G₁ G₂ hdeg heq hadj]; norm_num
  · rw [edist_doubleJoin_g1_g2 H₁ H₂ G₁ G₂ hdeg]
  · rw [SimpleGraph.edist_comm, edist_doubleJoin_edge_g2]; norm_num
  · rw [SimpleGraph.edist_comm, edist_doubleJoin_vert_g2]; norm_num
  · rw [SimpleGraph.edist_comm, edist_doubleJoin_g1_g2 H₁ H₂ G₁ G₂ hdeg]
  · by_cases heq : u₂ = w₂
    · subst heq; simp
    · by_cases hadj : G₂.Adj u₂ w₂
      · have h1 : Γ.edist (Sum.inr (Sum.inr u₂)) (Sum.inr (Sum.inr w₂)) = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj
        rw [h1]; norm_num
      · rw [edist_doubleJoin_g2_g2_of_ne_of_not_adj G H₁ H₂ G₁ G₂ heq hadj]; norm_num

/-- The extended diameter `ediam` of `doubleJoin G H₁ H₂ G₁ G₂` equals `3`. -/
theorem doubleJoin_ediam_eq_three {V V₁ V₂ : Type*} [Nonempty V] [Nonempty V₁] [Nonempty V₂]
    {G : SimpleGraph V} (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V)) :
    (doubleJoin G H₁ H₂ G₁ G₂).ediam = 3 := by
  obtain ⟨u₁⟩ := ‹Nonempty V₁›
  obtain ⟨u₂⟩ := ‹Nonempty V₂›
  apply le_antisymm
  · exact SimpleGraph.ediam_le_of_edist_le
      (edist_doubleJoin_le_three H₁ H₂ G₁ G₂ hdeg)
  · rw [← edist_doubleJoin_g1_g2 H₁ H₂ G₁ G₂ hdeg u₁ u₂]
    exact SimpleGraph.edist_le_ediam

/-- Connectivity of `doubleJoin G H₁ H₂ G₁ G₂` whenever `V`, `V₁`, `V₂` are nonempty and every
vertex of `G` has an incident edge. -/
theorem doubleJoin_connected {V V₁ V₂ : Type*} [Nonempty V] [Nonempty V₁] [Nonempty V₂]
    {G : SimpleGraph V} (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V)) :
    (doubleJoin G H₁ H₂ G₁ G₂).Connected := by
  have hne : Nonempty ((G.edgeSet ⊕ V) ⊕ (V₁ ⊕ V₂)) :=
    ⟨Sum.inl (Sum.inr ‹Nonempty V›.some)⟩
  apply SimpleGraph.connected_of_ediam_ne_top
  rw [doubleJoin_ediam_eq_three H₁ H₂ G₁ G₂ hdeg]
  simp

/-- Exact diameter `diam = 3` of `doubleJoin G H₁ H₂ G₁ G₂`
(`Distance_spectra_of_some_double_join.tex:388`). -/
theorem doubleJoin_diam_eq_three {V V₁ V₂ : Type*} [Nonempty V] [Nonempty V₁] [Nonempty V₂]
    {G : SimpleGraph V} (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V)) :
    (doubleJoin G H₁ H₂ G₁ G₂).diam = 3 := by
  have hed : (doubleJoin G H₁ H₂ G₁ G₂).ediam = 3 :=
    doubleJoin_ediam_eq_three H₁ H₂ G₁ G₂ hdeg
  have hnt : (doubleJoin G H₁ H₂ G₁ G₂).ediam ≠ ⊤ := by rw [hed]; simp
  have hcast : ((doubleJoin G H₁ H₂ G₁ G₂).diam : ℕ∞) = 3 := by
    rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr hnt, hed]
  exact Nat.cast_injective hcast

/-- Connectivity of `doubleJoin G H₁ H₂ G₁ G₂` for any `r`-regular graph `G` with `1 ≤ r`. -/
theorem doubleJoin_connected_of_regular {V V₁ V₂ : Type*} [Fintype V]
    [Nonempty V] [Nonempty V₁] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    (doubleJoin G H₁ H₂ G₁ G₂).Connected :=
  doubleJoin_connected H₁ H₂ G₁ G₂ (exists_incident_edge_of_isRegularOfDegree hG hr)

/-- Exact diameter `diam = 3` of `doubleJoin G H₁ H₂ G₁ G₂` for any `r`-regular graph `G` with
`1 ≤ r`. -/
theorem doubleJoin_diam_eq_three_of_regular {V V₁ V₂ : Type*} [Fintype V]
    [Nonempty V] [Nonempty V₁] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    (doubleJoin G H₁ H₂ G₁ G₂).diam = 3 :=
  doubleJoin_diam_eq_three H₁ H₂ G₁ G₂ (exists_incident_edge_of_isRegularOfDegree hG hr)

end UniversalDistances

/-! ### 4. Edge-to-vertex `(E, V)` distance evaluations in the four main cases -/

section EdgeVertCases

/-- If `v ∈ e`, then `dist(e, v) = 1` in `doubleJoin G H₁ H₂ G₁ G₂`. -/
theorem dist_doubleJoin_edge_vert_of_mem {V V₁ V₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {e : G.edgeSet} {v : V}
    (hv : v ∈ (e : Sym2 V)) :
    (doubleJoin G H₁ H₂ G₁ G₂).dist (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr hv

/-- **Case 1 (`H₁ = ⊥, H₂ = ⊥`)**: if `v ∉ e`, then `dist(e, v) = 3` (`L263`). -/
theorem dist_doubleJoin_edge_vert_bot_bot_of_notMem {V V₁ V₂ : Type*} [Nonempty V₂]
    (G : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {e : G.edgeSet} {v : V} (hv : v ∉ (e : Sym2 V)) :
    (doubleJoin G ⊥ ⊥ G₁ G₂).dist (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) = 3 := by
  obtain ⟨u₂⟩ := ‹Nonempty V₂›
  obtain ⟨x, hx⟩ := exists_mem_of_edge e
  apply dist_eq_of_edist_eq
  refine edist_eq_three_of_walk (by simp) hv ?_
    (x := Sum.inl (Sum.inr x)) (y := Sum.inr (Sum.inr u₂)) hx trivial trivial
  rintro ((f | w) | (w₁ | w₂))
  · rintro ⟨h, _⟩; exact h
  · rintro ⟨_, h⟩; exact h
  · simp
  · simp

/-- **Case 2 (`G.CliqueFree 3, H₂ = Gᶜ`)**: if `v ∉ e`, then `dist(e, v) = 2` (`L295-296`). -/
theorem dist_doubleJoin_edge_vert_compl_of_notMem {V V₁ V₂ : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (H₁ : SimpleGraph G.edgeSet)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {e : G.edgeSet} {v : V} (hv : v ∉ (e : Sym2 V)) :
    (doubleJoin G H₁ Gᶜ G₁ G₂).dist (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) = 2 := by
  obtain ⟨x, y, hxy_eq, hadj_xy⟩ := exists_endpoints_of_edge e
  have hv_xy : ¬(v = x ∨ v = y) := by rwa [hxy_eq, Sym2.mem_iff] at hv
  have hvx : x ≠ v := fun h ↦ hv_xy (Or.inl h.symm)
  have hvy : y ≠ v := fun h ↦ hv_xy (Or.inr h.symm)
  have hnonadj : ¬G.Adj x v ∨ ¬G.Adj y v := by
    by_contra hall
    push Not at hall
    classical
    exact hcf {x, y, v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj_xy, hall.1, hall.2⟩)
  apply dist_eq_of_edist_eq
  rcases hnonadj with hnx | hny
  · have hx_mem : x ∈ (e : Sym2 V) := hxy_eq ▸ Sym2.mem_mk_left x y
    exact edist_eq_two_of_common (by simp) hv
      (w := Sum.inl (Sum.inr x)) hx_mem ((G.compl_adj x v).mpr ⟨hvx, hnx⟩)
  · have hy_mem : y ∈ (e : Sym2 V) := hxy_eq ▸ Sym2.mem_mk_right x y
    exact edist_eq_two_of_common (by simp) hv
      (w := Sum.inl (Sum.inr y)) hy_mem ((G.compl_adj y v).mpr ⟨hvy, hny⟩)

/-- **Case 3 (`H₁ = ⊤`)**: if `v ∉ e` and `v` has an incident edge, then `dist(e, v) = 2`
(`L333`). -/
theorem dist_doubleJoin_edge_vert_top_left_of_notMem {V V₁ V₂ : Type*} {G : SimpleGraph V}
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hdeg : ∀ w : V, ∃ f : G.edgeSet, w ∈ (f : Sym2 V))
    {e : G.edgeSet} {v : V} (hv : v ∉ (e : Sym2 V)) :
    (doubleJoin G ⊤ H₂ G₁ G₂).dist (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) = 2 := by
  obtain ⟨f, hf⟩ := hdeg v
  have hef : e ≠ f := fun h ↦ hv (h ▸ hf)
  apply dist_eq_of_edist_eq
  exact edist_eq_two_of_common (by simp) hv
    (w := Sum.inl (Sum.inl f)) ((SimpleGraph.top_adj e f).mpr hef) hf

/-- **Case 4 (`H₂ = ⊤`)**: if `v ∉ e`, then `dist(e, v) = 2` (`L368`). -/
theorem dist_doubleJoin_edge_vert_top_right_of_notMem {V V₁ V₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph G.edgeSet) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {e : G.edgeSet} {v : V} (hv : v ∉ (e : Sym2 V)) :
    (doubleJoin G H₁ ⊤ G₁ G₂).dist (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) = 2 := by
  obtain ⟨x, hx⟩ := exists_mem_of_edge e
  have hxv : x ≠ v := fun h ↦ hv (h ▸ hx)
  apply dist_eq_of_edist_eq
  exact edist_eq_two_of_common (by simp) hv
    (w := Sum.inl (Sum.inr x)) hx ((SimpleGraph.top_adj x v).mpr hxv)

end EdgeVertCases

/-! ### 5. Reindexed distance matrices as `partitionedMatrix A B C D M 1 2 3` -/

section PartitionedDistanceMatrices

/-- Canonical vertex-block equivalence between `((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))` and the
vertex type `((G.edgeSet ⊕ V) ⊕ (V₁ ⊕ V₂))` of `doubleJoin`. -/
def doubleJoinEquiv {V V₁ V₂ : Type*} {G : SimpleGraph V} {m n p q : ℕ}
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V) (e₁ : Fin p ≃ V₁) (e₂ : Fin q ≃ V₂) :
    ((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ≃ ((G.edgeSet ⊕ V) ⊕ (V₁ ⊕ V₂)) :=
  (eE.sumCongr eV).sumCongr (e₁.sumCongr e₂)

/-- Master partitioned-matrix representation of `(doubleJoin G H₁ H₂ G₁ G₂).distanceMatrix ℝ`
whenever `dist(e, v) = cJ + cM * M(G)_{e, v}` holds on `E(G) × V(G)`. -/
theorem reindex_distanceMatrix_doubleJoin_of_edge_vert {V V₁ V₂ : Type*}
    [Nonempty V] [Nonempty V₁] [Nonempty V₂] [DecidableEq V]
    {G : SimpleGraph V} {H₁ : SimpleGraph G.edgeSet} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph V} [DecidableRel H₂.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V))
    {m n p q : ℕ}
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V) (e₁ : Fin p ≃ V₁) (e₂ : Fin q ≃ V₂)
    (cJ cM : ℝ)
    (hEV : ∀ (e : G.edgeSet) (v : V),
      ((doubleJoin G H₁ H₂ G₁ G₂).dist (Sum.inl (Sum.inl e)) (Sum.inl (Sum.inr v)) : ℝ) =
        cJ + cM * edgeVertexIncMatrix G ℝ e v) :
    ((doubleJoin G H₁ H₂ G₁ G₂).distanceMatrix ℝ).reindex
        (doubleJoinEquiv eE eV e₁ e₂).symm (doubleJoinEquiv eE eV e₁ e₂).symm =
      partitionedMatrix
        ((2 : ℝ) • (onesMatrix (Fin m) (Fin m) - 1) - (H₁.adjMatrix ℝ).reindex eE.symm eE.symm)
        ((2 : ℝ) • (onesMatrix (Fin n) (Fin n) - 1) - (H₂.adjMatrix ℝ).reindex eV.symm eV.symm)
        ((2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) - (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm)
        ((2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) - (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm)
        (cJ • onesMatrix (Fin m) (Fin n) + cM • (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm)
        1 2 3 := by
  ext x y
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    SimpleGraph.distanceMatrix_apply, partitionedMatrix_def, doubleJoinEquiv]
  rcases x with (iE | iV) | (i₁ | i₂) <;> rcases y with (jE | jV) | (j₁ | j₂)
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, Matrix.one_apply,
      Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases hij : iE = jE
    · subst hij; simp
    · have hne : eE iE ≠ eE jE := eE.injective.ne hij
      by_cases hadj : H₁.Adj (eE iE) (eE jE)
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inl (Sum.inl (eE iE))) (Sum.inl (Sum.inl (eE jE))) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inl (Sum.inl (eE iE))) (Sum.inl (Sum.inl (eE jE))) = 2 :=
          dist_eq_of_edist_eq _
            (edist_doubleJoin_edge_edge_of_ne_of_not_adj G H₁ H₂ G₁ G₂ hne hadj)
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
      Matrix.submatrix_apply, smul_eq_mul, mul_one]
    exact hEV (eE iE) (eV jV)
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inl (Sum.inl (eE iE))) (Sum.inr (Sum.inl (e₁ j₁))) = 1 :=
      dist_eq_of_edist_eq _ (edist_doubleJoin_edge_g1 G H₁ H₂ G₁ G₂ (eE iE) (e₁ j₁))
    simp [hd]
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inl (Sum.inl (eE iE))) (Sum.inr (Sum.inr (e₂ j₂))) = 2 :=
      dist_eq_of_edist_eq _ (edist_doubleJoin_edge_g2 G H₁ H₂ G₁ G₂ (eE iE) (e₂ j₂))
    simp [hd]
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      onesMatrix_apply, Matrix.submatrix_apply, smul_eq_mul, mul_one]
    rw [SimpleGraph.dist_comm]
    exact hEV (eE jE) (eV iV)
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply,
      Matrix.one_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases hij : iV = jV
    · subst hij; simp
    · have hne : eV iV ≠ eV jV := eV.injective.ne hij
      by_cases hadj : H₂.Adj (eV iV) (eV jV)
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inl (Sum.inr (eV iV))) (Sum.inl (Sum.inr (eV jV))) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inl (Sum.inr (eV iV))) (Sum.inl (Sum.inr (eV jV))) = 2 :=
          dist_eq_of_edist_eq _
            (edist_doubleJoin_vert_vert_of_ne_of_not_adj G H₁ H₂ G₁ G₂ hne hadj)
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inl (Sum.inr (eV iV))) (Sum.inr (Sum.inl (e₁ j₁))) = 2 :=
      dist_eq_of_edist_eq _ (edist_doubleJoin_vert_g1 H₁ H₂ G₁ G₂ hdeg (eV iV) (e₁ j₁))
    simp [hd]
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inl (Sum.inr (eV iV))) (Sum.inr (Sum.inr (e₂ j₂))) = 1 :=
      dist_eq_of_edist_eq _ (edist_doubleJoin_vert_g2 G H₁ H₂ G₁ G₂ (eV iV) (e₂ j₂))
    simp [hd]
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inr (Sum.inl (e₁ i₁))) (Sum.inl (Sum.inl (eE jE))) = 1 := by
      rw [SimpleGraph.dist_comm]
      exact dist_eq_of_edist_eq _ (edist_doubleJoin_edge_g1 G H₁ H₂ G₁ G₂ (eE jE) (e₁ i₁))
    simp [hd]
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inr (Sum.inl (e₁ i₁))) (Sum.inl (Sum.inr (eV jV))) = 2 := by
      rw [SimpleGraph.dist_comm]
      exact dist_eq_of_edist_eq _ (edist_doubleJoin_vert_g1 H₁ H₂ G₁ G₂ hdeg (eV jV) (e₁ i₁))
    simp [hd]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply,
      Matrix.one_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases hij : i₁ = j₁
    · subst hij; simp
    · have hne : e₁ i₁ ≠ e₁ j₁ := e₁.injective.ne hij
      by_cases hadj : G₁.Adj (e₁ i₁) (e₁ j₁)
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inr (Sum.inl (e₁ i₁))) (Sum.inr (Sum.inl (e₁ j₁))) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inr (Sum.inl (e₁ i₁))) (Sum.inr (Sum.inl (e₁ j₁))) = 2 :=
          dist_eq_of_edist_eq _
            (edist_doubleJoin_g1_g1_of_ne_of_not_adj H₁ H₂ G₁ G₂ hdeg hne hadj)
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inr (Sum.inl (e₁ i₁))) (Sum.inr (Sum.inr (e₂ j₂))) = 3 :=
      dist_eq_of_edist_eq _ (edist_doubleJoin_g1_g2 H₁ H₂ G₁ G₂ hdeg (e₁ i₁) (e₂ j₂))
    simp [hd]
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inr (Sum.inr (e₂ i₂))) (Sum.inl (Sum.inl (eE jE))) = 2 := by
      rw [SimpleGraph.dist_comm]
      exact dist_eq_of_edist_eq _ (edist_doubleJoin_edge_g2 G H₁ H₂ G₁ G₂ (eE jE) (e₂ i₂))
    simp [hd]
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inr (Sum.inr (e₂ i₂))) (Sum.inl (Sum.inr (eV jV))) = 1 := by
      rw [SimpleGraph.dist_comm]
      exact dist_eq_of_edist_eq _ (edist_doubleJoin_vert_g2 G H₁ H₂ G₁ G₂ (eV jV) (e₂ i₂))
    simp [hd]
  · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
        (Sum.inr (Sum.inr (e₂ i₂))) (Sum.inr (Sum.inl (e₁ j₁))) = 3 := by
      rw [SimpleGraph.dist_comm]
      exact dist_eq_of_edist_eq _ (edist_doubleJoin_g1_g2 H₁ H₂ G₁ G₂ hdeg (e₁ j₁) (e₂ i₂))
    simp [hd]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, Matrix.one_apply,
      Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases hij : i₂ = j₂
    · subst hij; simp
    · have hne : e₂ i₂ ≠ e₂ j₂ := e₂.injective.ne hij
      by_cases hadj : G₂.Adj (e₂ i₂) (e₂ j₂)
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inr (Sum.inr (e₂ i₂))) (Sum.inr (Sum.inr (e₂ j₂))) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num
      · have hd : (doubleJoin G H₁ H₂ G₁ G₂).dist
            (Sum.inr (Sum.inr (e₂ i₂))) (Sum.inr (Sum.inr (e₂ j₂))) = 2 :=
          dist_eq_of_edist_eq _
            (edist_doubleJoin_g2_g2_of_ne_of_not_adj G H₁ H₂ G₁ G₂ hne hadj)
        rw [hd]; simp only [hij, hadj, ↓reduceIte]; norm_num

/-- **Theorem 3.3 distance matrix (`H₁ = ⊥, H₂ = ⊥`)**
(`Distance_spectra_of_some_double_join.tex:258-264`). -/
theorem reindex_distanceMatrix_doubleJoin_bot_bot {V V₁ V₂ : Type*}
    [Nonempty V] [Nonempty V₁] [Nonempty V₂] [DecidableEq V]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V))
    {m n p q : ℕ}
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V) (e₁ : Fin p ≃ V₁) (e₂ : Fin q ≃ V₂) :
    ((doubleJoin G ⊥ ⊥ G₁ G₂).distanceMatrix ℝ).reindex
        (doubleJoinEquiv eE eV e₁ e₂).symm (doubleJoinEquiv eE eV e₁ e₂).symm =
      partitionedMatrix
        ((2 : ℝ) • (onesMatrix (Fin m) (Fin m) - 1) -
          ((⊥ : SimpleGraph G.edgeSet).adjMatrix ℝ).reindex eE.symm eE.symm)
        ((2 : ℝ) • (onesMatrix (Fin n) (Fin n) - 1) -
          ((⊥ : SimpleGraph V).adjMatrix ℝ).reindex eV.symm eV.symm)
        ((2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) - (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm)
        ((2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) - (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm)
        ((3 : ℝ) • onesMatrix (Fin m) (Fin n) +
          (-2 : ℝ) • (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm)
        1 2 3 := by
  refine reindex_distanceMatrix_doubleJoin_of_edge_vert hdeg eE eV e₁ e₂ 3 (-2) fun e v ↦ ?_
  by_cases hv : v ∈ (e : Sym2 V)
  · rw [dist_doubleJoin_edge_vert_of_mem G ⊥ ⊥ G₁ G₂ hv, edgeVertexIncMatrix_apply]
    simp [hv]; norm_num
  · rw [dist_doubleJoin_edge_vert_bot_bot_of_notMem G G₁ G₂ hv, edgeVertexIncMatrix_apply]
    simp [hv]

/-- **Theorem 3.4 distance matrix (`G.CliqueFree 3, H₂ = Gᶜ`)**
(`Distance_spectra_of_some_double_join.tex:293-298`). -/
theorem reindex_distanceMatrix_doubleJoin_compl {V V₁ V₂ : Type*}
    [Nonempty V] [Nonempty V₁] [Nonempty V₂] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (H₁ : SimpleGraph G.edgeSet) [DecidableRel H₁.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V))
    {m n p q : ℕ}
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V) (e₁ : Fin p ≃ V₁) (e₂ : Fin q ≃ V₂) :
    ((doubleJoin G H₁ Gᶜ G₁ G₂).distanceMatrix ℝ).reindex
        (doubleJoinEquiv eE eV e₁ e₂).symm (doubleJoinEquiv eE eV e₁ e₂).symm =
      partitionedMatrix
        ((2 : ℝ) • (onesMatrix (Fin m) (Fin m) - 1) - (H₁.adjMatrix ℝ).reindex eE.symm eE.symm)
        ((2 : ℝ) • (onesMatrix (Fin n) (Fin n) - 1) - (Gᶜ.adjMatrix ℝ).reindex eV.symm eV.symm)
        ((2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) - (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm)
        ((2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) - (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm)
        ((2 : ℝ) • onesMatrix (Fin m) (Fin n) +
          (-1 : ℝ) • (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm)
        1 2 3 := by
  refine reindex_distanceMatrix_doubleJoin_of_edge_vert hdeg eE eV e₁ e₂ 2 (-1) fun e v ↦ ?_
  by_cases hv : v ∈ (e : Sym2 V)
  · rw [dist_doubleJoin_edge_vert_of_mem G H₁ Gᶜ G₁ G₂ hv, edgeVertexIncMatrix_apply]
    simp [hv]; norm_num
  · rw [dist_doubleJoin_edge_vert_compl_of_notMem hcf H₁ G₁ G₂ hv, edgeVertexIncMatrix_apply]
    simp [hv]

/-- **Theorem 3.5 distance matrix (`H₁ = ⊤`)**
(`Distance_spectra_of_some_double_join.tex:330-335`). -/
theorem reindex_distanceMatrix_doubleJoin_top_left {V V₁ V₂ : Type*}
    [Nonempty V] [Nonempty V₁] [Nonempty V₂] [DecidableEq V]
    {G : SimpleGraph V} (H₂ : SimpleGraph V) [DecidableRel H₂.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V))
    {m n p q : ℕ}
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V) (e₁ : Fin p ≃ V₁) (e₂ : Fin q ≃ V₂) :
    ((doubleJoin G ⊤ H₂ G₁ G₂).distanceMatrix ℝ).reindex
        (doubleJoinEquiv eE eV e₁ e₂).symm (doubleJoinEquiv eE eV e₁ e₂).symm =
      partitionedMatrix
        ((2 : ℝ) • (onesMatrix (Fin m) (Fin m) - 1) -
          ((⊤ : SimpleGraph G.edgeSet).adjMatrix ℝ).reindex eE.symm eE.symm)
        ((2 : ℝ) • (onesMatrix (Fin n) (Fin n) - 1) - (H₂.adjMatrix ℝ).reindex eV.symm eV.symm)
        ((2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) - (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm)
        ((2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) - (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm)
        ((2 : ℝ) • onesMatrix (Fin m) (Fin n) +
          (-1 : ℝ) • (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm)
        1 2 3 := by
  refine reindex_distanceMatrix_doubleJoin_of_edge_vert hdeg eE eV e₁ e₂ 2 (-1) fun e v ↦ ?_
  by_cases hv : v ∈ (e : Sym2 V)
  · rw [dist_doubleJoin_edge_vert_of_mem G ⊤ H₂ G₁ G₂ hv, edgeVertexIncMatrix_apply]
    simp [hv]; norm_num
  · rw [dist_doubleJoin_edge_vert_top_left_of_notMem H₂ G₁ G₂ hdeg hv, edgeVertexIncMatrix_apply]
    simp [hv]

/-- **Theorem 3.6 distance matrix (`H₂ = ⊤`)**
(`Distance_spectra_of_some_double_join.tex:365-370`). -/
theorem reindex_distanceMatrix_doubleJoin_top_right {V V₁ V₂ : Type*}
    [Nonempty V] [Nonempty V₁] [Nonempty V₂] [DecidableEq V]
    {G : SimpleGraph V} (H₁ : SimpleGraph G.edgeSet) [DecidableRel H₁.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (hdeg : ∀ w : V, ∃ e : G.edgeSet, w ∈ (e : Sym2 V))
    {m n p q : ℕ}
    (eE : Fin m ≃ G.edgeSet) (eV : Fin n ≃ V) (e₁ : Fin p ≃ V₁) (e₂ : Fin q ≃ V₂) :
    ((doubleJoin G H₁ ⊤ G₁ G₂).distanceMatrix ℝ).reindex
        (doubleJoinEquiv eE eV e₁ e₂).symm (doubleJoinEquiv eE eV e₁ e₂).symm =
      partitionedMatrix
        ((2 : ℝ) • (onesMatrix (Fin m) (Fin m) - 1) - (H₁.adjMatrix ℝ).reindex eE.symm eE.symm)
        ((2 : ℝ) • (onesMatrix (Fin n) (Fin n) - 1) -
          ((⊤ : SimpleGraph V).adjMatrix ℝ).reindex eV.symm eV.symm)
        ((2 : ℝ) • (onesMatrix (Fin p) (Fin p) - 1) - (G₁.adjMatrix ℝ).reindex e₁.symm e₁.symm)
        ((2 : ℝ) • (onesMatrix (Fin q) (Fin q) - 1) - (G₂.adjMatrix ℝ).reindex e₂.symm e₂.symm)
        ((2 : ℝ) • onesMatrix (Fin m) (Fin n) +
          (-1 : ℝ) • (edgeVertexIncMatrix G ℝ).reindex eE.symm eV.symm)
        1 2 3 := by
  refine reindex_distanceMatrix_doubleJoin_of_edge_vert hdeg eE eV e₁ e₂ 2 (-1) fun e v ↦ ?_
  by_cases hv : v ∈ (e : Sym2 V)
  · rw [dist_doubleJoin_edge_vert_of_mem G H₁ ⊤ G₁ G₂ hv, edgeVertexIncMatrix_apply]
    simp [hv]; norm_num
  · rw [dist_doubleJoin_edge_vert_top_right_of_notMem G H₁ G₁ G₂ hv, edgeVertexIncMatrix_apply]
    simp [hv]

/-! ### 6. Linear combinations for diagonal distance blocks `2(J - I) - A(H)` -/

/-- For `H = ⊥`, `2(J - I) - A(⊥) = 2 J + (-2) I + 0 X`. -/
theorem two_ones_sub_adjMatrix_bot {α : Type*} {k : ℕ} (e : Fin k ≃ α)
    (X : Matrix (Fin k) (Fin k) ℝ) :
    (2 : ℝ) • (onesMatrix (Fin k) (Fin k) - 1) -
        ((⊥ : SimpleGraph α).adjMatrix ℝ).reindex e.symm e.symm =
      (2 : ℝ) • onesMatrix (Fin k) (Fin k) + (-2 : ℝ) • 1 + (0 : ℝ) • X := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- For `H = ⊤`, `2(J - I) - A(⊤) = 1 J + (-1) I + 0 X`. -/
theorem two_ones_sub_adjMatrix_top {α : Type*} [DecidableEq α] {k : ℕ} (e : Fin k ≃ α)
    (X : Matrix (Fin k) (Fin k) ℝ) :
    (2 : ℝ) • (onesMatrix (Fin k) (Fin k) - 1) -
        ((⊤ : SimpleGraph α).adjMatrix ℝ).reindex e.symm e.symm =
      (1 : ℝ) • onesMatrix (Fin k) (Fin k) + (-1 : ℝ) • 1 + (0 : ℝ) • X := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : e i ≠ e j := e.injective.ne hij
    simp [hij, hne]
    ring

/-- For `H` itself, `2(J - I) - A(H) = 2 J + (-2) I + (-1) A(H)`. -/
theorem two_ones_sub_adjMatrix_self {α : Type*} {H : SimpleGraph α} [DecidableRel H.Adj]
    {k : ℕ} (e : Fin k ≃ α) :
    (2 : ℝ) • (onesMatrix (Fin k) (Fin k) - 1) - (H.adjMatrix ℝ).reindex e.symm e.symm =
      (2 : ℝ) • onesMatrix (Fin k) (Fin k) + (-2 : ℝ) • 1 +
        (-1 : ℝ) • (H.adjMatrix ℝ).reindex e.symm e.symm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : H.Adj (e i) (e j)
    · simp [hij, hadj]; ring
    · simp [hij, hadj]

/-- For `Hᶜ`, `2(J - I) - A(Hᶜ) = 1 J + (-1) I + 1 A(H)`. -/
theorem two_ones_sub_adjMatrix_compl {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} [DecidableRel H.Adj] {k : ℕ} (e : Fin k ≃ α) :
    (2 : ℝ) • (onesMatrix (Fin k) (Fin k) - 1) - (Hᶜ.adjMatrix ℝ).reindex e.symm e.symm =
      (1 : ℝ) • onesMatrix (Fin k) (Fin k) + (-1 : ℝ) • 1 +
        (1 : ℝ) • (H.adjMatrix ℝ).reindex e.symm e.symm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : e i ≠ e j := e.injective.ne hij
    by_cases hadj : H.Adj (e i) (e j)
    · simp [hij, hne, hadj, SimpleGraph.compl_adj]; ring
    · simp [hij, hne, hadj, SimpleGraph.compl_adj]; ring

end PartitionedDistanceMatrices

end Papers.arxiv_2209_11440
