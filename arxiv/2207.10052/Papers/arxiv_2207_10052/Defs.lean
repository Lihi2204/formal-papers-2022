module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.DeCaen

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Foundational Definitions and Binomial–Jensen Lemmas for Disconnected Hypergraph Turán Numbers

This module formalizes the Section 1 and Section 2 hypergraph operations, dual Turán invariants,
component-constrained dual Turán invariants, disjoint two-clique hypergraphs, the binomial
convexity inequality, and the weighted power-sum Jensen inequality with
equality characterization of Raffaella Mulas and Jiaxi Nie,
*On Turán numbers for disconnected hypergraphs* (`arXiv:2207.10052v2`,
`Turan.tex`), inside `namespace Papers.arxiv_2207_10052`.

## Main declarations

- **Vertex deletion and non-edges**:
  `Papers.arxiv_2207_10052.eraseVertex`, `Papers.arxiv_2207_10052.mem_eraseVertex_edges_iff`,
  `Papers.arxiv_2207_10052.card_edges_eraseVertex_eq_card_induce_erase`,
  `Papers.arxiv_2207_10052.card_edges_eq_degree_add_card_edges_eraseVertex`,
  `Papers.arxiv_2207_10052.compl_eraseVertex`, `Papers.arxiv_2207_10052.degree_le_choose`,
  `Papers.arxiv_2207_10052.IsNonEdge`,
  `Papers.arxiv_2207_10052.isNonEdge_iff_mem_compl_edges`.
- **Connected components and isolated vertices**:
  `Papers.arxiv_2207_10052.componentCount`, `Papers.arxiv_2207_10052.IsConnected`,
  `Papers.arxiv_2207_10052.IsIsolated`,
  `Papers.arxiv_2207_10052.isIsolated_iff_singleton_mem_components`,
  `Papers.arxiv_2207_10052.compl_isIsolated_iff`,
  `Papers.arxiv_2207_10052.one_le_componentCount`,
  `Papers.arxiv_2207_10052.componentCount_le_card`.
- **Complement covering condition and dual Turán invariants**:
  `Papers.arxiv_2207_10052.IsSubsetEdgeCover`,
  `Papers.arxiv_2207_10052.isSubsetEdgeCover_compl_iff_not_embeds_complete`,
  `Papers.arxiv_2207_10052.isSubsetEdgeCover_iff_indepNum_lt`,
  `Papers.arxiv_2207_10052.dualTuranNumber`,
  `Papers.arxiv_2207_10052.dualTuranNumber_eq_choose_sub_singleTuranNumber`,
  `Papers.arxiv_2207_10052.dualTuranDensity`,
  `Papers.arxiv_2207_10052.dualTuranDensity_eq_one_sub_singleTuranDensity`,
  `Papers.arxiv_2207_10052.one_div_choose_le_dualTuranDensity`,
  `Papers.arxiv_2207_10052.dualTuranComp`, `Papers.arxiv_2207_10052.dualTuranCompDensity`,
  `Papers.arxiv_2207_10052.IsDisjointCompleteTwo`.
- **Binomial and weighted Jensen inequalities**:
  `Papers.arxiv_2207_10052.choose_add_choose_lt_of_le`,
  `Papers.arxiv_2207_10052.choose_add_choose_lt`,
  `Papers.arxiv_2207_10052.weighted_jensen_rpow_le`,
  `Papers.arxiv_2207_10052.weighted_jensen_rpow_eq_iff`.

## Source correspondence

All labels and line numbers below refer to `Turan.tex`
(`arXiv:2207.10052v2`):

- Section 1 (`\eqref{complement-condition}`, lines 85–110):
  `IsSubsetEdgeCover`, `dualTuranNumber`, `dualTuranDensity`, `dualTuranComp`,
  `dualTuranCompDensity`, and their complement-duality and de Caen density bounds.
- Section 2 (, lines 150–159, and Section 3 lines 295, 303):
  `eraseVertex`, `IsNonEdge`, `componentCount`, `IsConnected`, `IsIsolated`,
  `IsDisjointCompleteTwo`.
- : `choose_add_choose_lt`, `choose_add_choose_lt_of_le`.
-  (`\eqref{equation:weighted_Jensen}`):
  `weighted_jensen_rpow_le`, `weighted_jensen_rpow_eq_iff`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Vertex Deletion and Non-Edges -/

section EraseVertexAndNonEdge

variable {r : ℕ} {V : Type*}

private lemma map_val_subtype_ne_of_notMem [DecidableEq V] {v : V} {f : Finset V} (hv : v ∉ f) :
    (f.subtype (· ≠ v)).map ⟨Subtype.val, Subtype.val_injective⟩ = f := by
  ext x
  simp only [Finset.mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, fun hEq ↦ hv (hEq ▸ hx)⟩⟩

/-- **Vertex deletion** `H \ {v}` of an `r`-uniform hypergraph `H` at a vertex `v : V`, realized on
the complement subtype `{x : V // x ≠ v}` by retaining all hyperedges of `H` avoiding `v`. -/
def eraseVertex [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    UniformHypergraph r {x : V // x ≠ v} where
  edges := (H.edges.filter (v ∉ ·)).image (fun f ↦ f.subtype (· ≠ v))
  edge_card e he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_filter.mp hf with ⟨hfH, hvf⟩
    rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, map_val_subtype_ne_of_notMem hvf]
    exact H.edge_card f hfH

/-- Definitional unfolding of `Papers.arxiv_2207_10052.eraseVertex`. -/
lemma eraseVertex_def [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    eraseVertex H v =
      ⟨(H.edges.filter (v ∉ ·)).image (fun f ↦ f.subtype (· ≠ v)), fun e he ↦ by
        rcases mem_image.mp he with ⟨f, hf, rfl⟩
        rcases mem_filter.mp hf with ⟨hfH, hvf⟩
        rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, map_val_subtype_ne_of_notMem hvf]
        exact H.edge_card f hfH⟩ := by rfl

/-- The edge finset of `eraseVertex H v`. -/
lemma edges_eraseVertex [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    (eraseVertex H v).edges =
      (H.edges.filter (v ∉ ·)).image (fun f ↦ f.subtype (· ≠ v)) := by rfl

/-- Membership characterization for `(eraseVertex H v).edges`. -/
@[simp, grind =]
theorem mem_eraseVertex_edges_iff [DecidableEq V] {H : UniformHypergraph r V} {v : V}
    {e : Finset {x : V // x ≠ v}} :
    e ∈ (eraseVertex H v).edges ↔
      e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges := by
  rw [edges_eraseVertex, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rcases mem_filter.mp hf with ⟨hfH, hvf⟩
    rwa [map_val_subtype_ne_of_notMem hvf]
  · intro he
    have hve : v ∉ e.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hv
      rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩
      exact x.2 hxv
    refine ⟨e.map ⟨Subtype.val, Subtype.val_injective⟩, mem_filter.mpr ⟨he, hve⟩, ?_⟩
    ext x
    simp

/-- The number of hyperedges of `eraseVertex H v` equals `#(H.edges.filter (v ∉ ·))`. -/
theorem card_edges_eraseVertex [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    #(eraseVertex H v).edges = #(H.edges.filter (v ∉ ·)) := by
  rw [edges_eraseVertex]
  refine card_image_of_injOn fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_
  rw [← map_val_subtype_ne_of_notMem (mem_filter.mp hf₁).2,
    ← map_val_subtype_ne_of_notMem (mem_filter.mp hf₂).2, hEq]

/-- On a finite vertex type `V`, `#(eraseVertex H v).edges` equals the edge count of the induced
subhypergraph `H.induce (Finset.univ.erase v)`. -/
theorem card_edges_eraseVertex_eq_card_induce_erase [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    #(eraseVertex H v).edges = #(H.induce (Finset.univ.erase v)).edges := by
  rw [card_edges_eraseVertex H v, edges_induce]
  congr 1
  ext e
  simp only [mem_filter, subset_erase, subset_univ, true_and]

/-- Partitioning the hyperedges of `H` into those incident to `v` and those avoiding `v` yields
`#H.edges = H.degree v + #(eraseVertex H v).edges`. -/
theorem card_edges_eq_degree_add_card_edges_eraseVertex [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    #H.edges = H.degree v + #(eraseVertex H v).edges := by
  rw [H.degree_def, H.incEdges_def, card_edges_eraseVertex H v,
    Finset.card_filter_add_card_filter_not]

/-- Deleting `v` commutes with hypergraph complementation on any finite vertex type. -/
theorem compl_eraseVertex [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    (eraseVertex H v).compl = eraseVertex H.compl v := by
  ext e
  rw [mem_compl_edges_iff, mem_eraseVertex_edges_iff, mem_eraseVertex_edges_iff,
    mem_compl_edges_iff, card_map]

/-- On a finite vertex type `V`, every vertex `v : V` has degree at most
`(Fintype.card V - 1).choose (r - 1)`. -/
theorem degree_le_choose [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    H.degree v ≤ (Fintype.card V - 1).choose (r - 1) := by
  rw [H.degree_def]
  have hinj : Set.InjOn (fun e : Finset V ↦ e.erase v) (H.incEdges v) := by
    intro e₁ he₁ e₂ he₂ hEq
    change e₁.erase v = e₂.erase v at hEq
    rw [← insert_erase (mem_incEdges_iff.mp he₁).2,
      ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]
  have hsub : (H.incEdges v).image (·.erase v) ⊆ (univ.erase v).powersetCard (r - 1) := by
    intro f hf
    rcases mem_image.mp hf with ⟨e, he, rfl⟩
    rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
    refine mem_powersetCard.mpr ⟨erase_subset_erase v (subset_univ e), ?_⟩
    rw [card_erase_of_mem hve, H.edge_card e heH]
  calc
    #(H.incEdges v)
      = #((H.incEdges v).image (·.erase v)) := (card_image_of_injOn hinj).symm
    _ ≤ #((univ.erase v).powersetCard (r - 1)) := card_le_card hsub
    _ = (Fintype.card V - 1).choose (r - 1) := by
          rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_univ]

/-- A finset `e : Finset V` is a **non-edge** of an `r`-uniform hypergraph `H` if `#e = r` and
`e ∉ H.edges`. -/
def IsNonEdge (H : UniformHypergraph r V) (e : Finset V) : Prop :=
  #e = r ∧ e ∉ H.edges

/-- Definitional unfolding of `Papers.arxiv_2207_10052.IsNonEdge`. -/
lemma isNonEdge_def (H : UniformHypergraph r V) (e : Finset V) :
    IsNonEdge H e = (#e = r ∧ e ∉ H.edges) := by rfl

/-- Characterization of `IsNonEdge H e`. -/
@[simp, grind =]
theorem isNonEdge_iff {H : UniformHypergraph r V} {e : Finset V} :
    IsNonEdge H e ↔ #e = r ∧ e ∉ H.edges := by rfl

/-- On a finite vertex type, `e` is a non-edge of `H` if and only if `e ∈ H.compl.edges`. -/
theorem isNonEdge_iff_mem_compl_edges [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {e : Finset V} :
    IsNonEdge H e ↔ e ∈ H.compl.edges := by
  rw [isNonEdge_iff, mem_compl_edges_iff]

end EraseVertexAndNonEdge

/-! ### Connected Components and Isolated Vertices -/

section ComponentsAndIsolated

variable {r : ℕ} {U V : Type*}

/-- The **connected-component count** `C(H)` of an `r`-uniform hypergraph `H` on `V`, defined via
the spanning set-based carrier `H.toHypergraph.componentCount`. -/
noncomputable def componentCount (H : UniformHypergraph r V) : ℕ :=
  H.toHypergraph.componentCount

/-- Definitional unfolding of `Papers.arxiv_2207_10052.componentCount`. -/
lemma componentCount_def (H : UniformHypergraph r V) :
    componentCount H = H.toHypergraph.componentCount := by rfl

/-- An `r`-uniform hypergraph `H` is **connected** if its spanning set-based hypergraph
`H.toHypergraph` is connected. -/
def IsConnected (H : UniformHypergraph r V) : Prop :=
  H.toHypergraph.IsConnected

/-- Definitional unfolding of `Papers.arxiv_2207_10052.IsConnected`. -/
lemma isConnected_def (H : UniformHypergraph r V) :
    IsConnected H ↔ H.toHypergraph.IsConnected := by rfl

/-- An `r`-uniform hypergraph `H` is connected if and only if `componentCount H = 1`. -/
theorem isConnected_iff_componentCount_eq_one {H : UniformHypergraph r V} :
    IsConnected H ↔ componentCount H = 1 := by
  rw [isConnected_def, componentCount_def, H.toHypergraph.isConnected_iff_componentCount_eq_one]

/-- A vertex `v : V` is **isolated** in `H` if no hyperedge `e ∈ H.edges` contains `v`. -/
def IsIsolated (H : UniformHypergraph r V) (v : V) : Prop :=
  ∀ e ∈ H.edges, v ∉ e

/-- Definitional unfolding of `Papers.arxiv_2207_10052.IsIsolated`. -/
lemma isIsolated_def (H : UniformHypergraph r V) (v : V) :
    IsIsolated H v = ∀ e ∈ H.edges, v ∉ e := by rfl

/-- Characterization of `IsIsolated H v`. -/
@[simp, grind =]
theorem isIsolated_iff {H : UniformHypergraph r V} {v : V} :
    IsIsolated H v ↔ ∀ e ∈ H.edges, v ∉ e := by rfl

/-- Decidability of `IsIsolated H` on types with decidable equality. -/
instance instDecidablePredIsIsolated [DecidableEq V] (H : UniformHypergraph r V) :
    DecidablePred (IsIsolated H) :=
  fun _ ↦ decidable_of_iff' _ isIsolated_iff

/-- `IsIsolated H v` agrees with `H.toHypergraph.IsIsolated v`. -/
theorem isIsolated_iff_toHypergraph {H : UniformHypergraph r V} {v : V} :
    IsIsolated H v ↔ H.toHypergraph.IsIsolated v := by
  rw [isIsolated_iff, Hypergraph.IsIsolated, toHypergraph_edgeSet]
  constructor
  · rintro hv _ ⟨e, he, rfl⟩
    exact Finset.mem_coe.not.mpr (hv e he)
  · intro hv e he hve
    exact hv (e : Set V) ⟨e, he, rfl⟩ (Finset.mem_coe.mpr hve)

/-- A vertex `v` is isolated in `H` if and only if `H.degree v = 0`. -/
theorem isIsolated_iff_degree_eq_zero [DecidableEq V] {H : UniformHypergraph r V} {v : V} :
    IsIsolated H v ↔ H.degree v = 0 := by
  rw [isIsolated_iff, H.degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
  simp only [mem_incEdges_iff, not_and]

/-- In an `r`-uniform hypergraph with `2 ≤ r`, `v` is isolated in `H` if and only if `{v}` is a
connected component of `H.toHypergraph`. -/
theorem isIsolated_iff_singleton_mem_components {H : UniformHypergraph r V} (hr : 2 ≤ r) {v : V} :
    IsIsolated H v ↔ ({v} : Set V) ∈ H.toHypergraph.components :=
  isIsolated_iff_toHypergraph.trans
    (H.toHypergraph.singleton_mem_components_iff_isIsolated hr H.isUniform_toHypergraph
      (by simp)).symm

/-- On a finite vertex type, `v` is isolated in `H.compl` if and only if every `r`-element subset
of `V` containing `v` belongs to `H.edges`. -/
theorem compl_isIsolated_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} {v : V} :
    IsIsolated H.compl v ↔ ∀ e : Finset V, #e = r → v ∈ e → e ∈ H.edges := by
  rw [isIsolated_iff]
  constructor
  · intro h e her hve
    by_contra henot
    exact h e (mem_compl_edges_iff.mpr ⟨her, henot⟩) hve
  · intro h e hec hve
    rcases mem_compl_edges_iff.mp hec with ⟨her, henot⟩
    exact henot (h e her hve)

/-- On any finite nonempty vertex type `V`, `1 ≤ componentCount H`. -/
theorem one_le_componentCount [Finite V] [Nonempty V] (H : UniformHypergraph r V) :
    1 ≤ componentCount H := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [componentCount_def, Hypergraph.componentCount_def]
  exact (Set.ncard_pos (H.toHypergraph.finite_components (Set.toFinite _))).mpr
    ⟨H.toHypergraph.componentOf v, H.toHypergraph.componentOf_mem_components (by simp)⟩

/-- On any finite vertex type `V`, `componentCount H ≤ Fintype.card V`. -/
theorem componentCount_le_card [Fintype V] (H : UniformHypergraph r V) :
    componentCount H ≤ Fintype.card V := by
  rw [componentCount_def, Hypergraph.componentCount_def, Hypergraph.components_def,
    toHypergraph_vertexSet]
  calc
    (H.toHypergraph.componentOf '' (Set.univ : Set V)).ncard
      ≤ (Set.univ : Set V).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma iso_symm_apply_apply {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) (u : U) : φ.symm (φ u) = u := by
  rw [← Iso.coe_toEquiv, Iso.symm_toEquiv, ← Iso.coe_toEquiv]
  exact φ.toEquiv.symm_apply_apply u

private lemma iso_apply_symm_apply {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) (v : V) : φ (φ.symm v) = v := by
  rw [← Iso.coe_toEquiv, ← Iso.coe_toEquiv, Iso.symm_toEquiv]
  exact φ.toEquiv.apply_symm_apply v

private lemma iso_toHypergraph_adj {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) {x y : U} (hadj : F.toHypergraph.Adj x y) :
    H.toHypergraph.Adj (φ x) (φ y) := by
  rcases hadj with ⟨eS, heS, hxe, hye⟩
  rw [toHypergraph_edgeSet] at heS
  rcases heS with ⟨e, he, rfl⟩
  refine ⟨((e.map φ.toEquiv.toEmbedding : Finset V) : Set V), ?_, ?_, ?_⟩
  · rw [toHypergraph_edgeSet]
    exact ⟨e.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr he, rfl⟩
  · exact Finset.mem_coe.mpr (mem_map_of_mem _ (Finset.mem_coe.mp hxe))
  · exact Finset.mem_coe.mpr (mem_map_of_mem _ (Finset.mem_coe.mp hye))

private lemma iso_vertReachable_of {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) {x y : U} (h : F.toHypergraph.VertReachable x y) :
    H.toHypergraph.VertReachable (φ x) (φ y) := by
  rw [Hypergraph.vertReachable_def] at h ⊢
  rcases h with ⟨-, -, hrel⟩
  refine ⟨by simp, by simp, ?_⟩
  induction hrel with
  | refl => exact .refl
  | tail _ ha ih => exact ih.tail (iso_toHypergraph_adj φ ha)

private lemma iso_vertReachable_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) {x y : U} :
    F.toHypergraph.VertReachable x y ↔ H.toHypergraph.VertReachable (φ x) (φ y) := by
  refine ⟨iso_vertReachable_of φ, fun h ↦ ?_⟩
  have h' := iso_vertReachable_of φ.symm h
  rwa [iso_symm_apply_apply φ x, iso_symm_apply_apply φ y] at h'

private lemma iso_componentOf_image {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) (u : U) :
    H.toHypergraph.componentOf (φ u) = φ '' F.toHypergraph.componentOf u := by
  ext v
  simp only [Hypergraph.mem_componentOf_iff, Set.mem_image]
  refine ⟨fun h ↦ ⟨φ.symm v, ?_, iso_apply_symm_apply φ v⟩, ?_⟩
  · rw [iso_vertReachable_iff φ, iso_apply_symm_apply φ v]
    exact h
  · rintro ⟨w, hw, rfl⟩
    exact (iso_vertReachable_iff φ).mp hw

/-- Image description of `H.toHypergraph.components` along an isomorphism `φ : F.Iso H`. -/
theorem iso_components_eq_image {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) :
    H.toHypergraph.components = (Set.image φ) '' F.toHypergraph.components := by
  ext D
  simp only [Hypergraph.mem_components_iff, toHypergraph_vertexSet, Set.mem_univ, true_and,
    Set.mem_image]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨F.toHypergraph.componentOf (φ.symm v), ⟨φ.symm v, rfl⟩, ?_⟩
    have h := iso_componentOf_image φ (φ.symm v)
    rw [iso_apply_symm_apply φ v] at h
    exact h.symm
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨φ u, iso_componentOf_image φ u⟩

/-- Isomorphic `r`-uniform hypergraphs have equal connected-component counts. -/
theorem iso_componentCount_eq {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) :
    componentCount F = componentCount H := by
  rw [componentCount_def, componentCount_def, Hypergraph.componentCount_def,
    Hypergraph.componentCount_def, iso_components_eq_image φ,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr (EquivLike.injective φ))]

/-- Isomorphic `r`-uniform hypergraphs are simultaneously connected or disconnected. -/
theorem iso_isConnected_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) :
    IsConnected F ↔ IsConnected H := by
  rw [isConnected_iff_componentCount_eq_one, isConnected_iff_componentCount_eq_one,
    iso_componentCount_eq φ]

/-- An isomorphism `φ : F.Iso H` preserves and reflects isolated vertices. -/
theorem iso_isIsolated_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) {u : U} :
    IsIsolated H (φ u) ↔ IsIsolated F u := by
  rw [isIsolated_iff, isIsolated_iff]
  constructor
  · intro h e he hue
    exact h (e.map φ.toEquiv.toEmbedding) (φ.map_mem_edges_iff.mpr he)
      (Finset.mem_map.mpr ⟨u, hue, rfl⟩)
  · intro h e he hφu
    refine h (e.map φ.symm.toEquiv.toEmbedding) (φ.symm.map_mem_edges_iff.mpr he) ?_
    exact Finset.mem_map.mpr ⟨φ u, hφu, iso_symm_apply_apply φ u⟩

end ComponentsAndIsolated

/-! ### Complement Covering Condition -/

section ComplementCondition

variable {r : ℕ} {U V : Type*}

/-- An `r`-uniform hypergraph `G` on `V` is a **`k`-subset edge cover** (the dual Turán covering
condition `\eqref{complement-condition}`) if every `k`-element subset `s : Finset V` contains at
least one hyperedge `f ∈ G.edges`. -/
def IsSubsetEdgeCover (k : ℕ) (G : UniformHypergraph r V) : Prop :=
  ∀ s : Finset V, #s = k → ∃ f ∈ G.edges, f ⊆ s

/-- Definitional unfolding of `Papers.arxiv_2207_10052.IsSubsetEdgeCover`. -/
lemma isSubsetEdgeCover_def (k : ℕ) (G : UniformHypergraph r V) :
    IsSubsetEdgeCover k G = (∀ s : Finset V, #s = k → ∃ f ∈ G.edges, f ⊆ s) := by rfl

/-- Characterization of `IsSubsetEdgeCover k G`. -/
@[grind =]
theorem isSubsetEdgeCover_iff {k : ℕ} {G : UniformHypergraph r V} :
    IsSubsetEdgeCover k G ↔ ∀ s : Finset V, #s = k → ∃ f ∈ G.edges, f ⊆ s := by rfl

/-- Monotonicity of `IsSubsetEdgeCover` in the subset size `k`. -/
theorem IsSubsetEdgeCover.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {G : UniformHypergraph r V}
    (hG : IsSubsetEdgeCover k₁ G) :
    IsSubsetEdgeCover k₂ G := by
  rw [isSubsetEdgeCover_iff] at hG ⊢
  intro s hs
  obtain ⟨s', hs's, hs'card⟩ := exists_subset_card_eq (hs ▸ hk)
  obtain ⟨f, hf, hfs'⟩ := hG s' hs'card
  exact ⟨f, hf, hfs'.trans hs's⟩

/-- Monotonicity of `IsSubsetEdgeCover` under hyperedge inclusion `G₁.edges ⊆ G₂.edges`. -/
theorem IsSubsetEdgeCover.mono_edges {k : ℕ} {G₁ G₂ : UniformHypergraph r V}
    (hsub : G₁.edges ⊆ G₂.edges) (hG : IsSubsetEdgeCover k G₁) :
    IsSubsetEdgeCover k G₂ := by
  rw [isSubsetEdgeCover_iff] at hG ⊢
  intro s hs
  obtain ⟨f, hf, hfs⟩ := hG s hs
  exact ⟨f, hsub hf, hfs⟩

/-- On a finite vertex type, `H.compl` satisfies `IsSubsetEdgeCover k` if and only if
`complete r (Fin k)` does not embed into `H`. -/
theorem isSubsetEdgeCover_compl_iff_not_embeds_complete [Fintype V] [DecidableEq V]
    {k : ℕ} {H : UniformHypergraph r V} :
    IsSubsetEdgeCover k H.compl ↔ ¬ (complete r (Fin k)).Embeds H := by
  rw [isSubsetEdgeCover_iff, H.not_embeds_complete_iff_forall_card_eq_exists_subset_compl]

/-- On a finite vertex type, `G` satisfies `IsSubsetEdgeCover k` if and only if
`complete r (Fin k)` does not embed into `G.compl`. -/
theorem isSubsetEdgeCover_iff_not_embeds_complete_compl [Fintype V] [DecidableEq V]
    {k : ℕ} {G : UniformHypergraph r V} :
    IsSubsetEdgeCover k G ↔ ¬ (complete r (Fin k)).Embeds G.compl := by
  rw [← isSubsetEdgeCover_compl_iff_not_embeds_complete, UniformHypergraph.compl_compl]

/-- When `1 ≤ r`, `G` satisfies `IsSubsetEdgeCover k` if and only if `G.indepNum < k`. -/
theorem isSubsetEdgeCover_iff_indepNum_lt [Fintype V] [DecidableEq V] {k : ℕ}
    {G : UniformHypergraph r V} (hr : 1 ≤ r) :
    IsSubsetEdgeCover k G ↔ G.indepNum < k :=
  (G.indepNum_lt_iff hr).symm

/-- When `1 ≤ r` and `1 ≤ k`, `G` satisfies `IsSubsetEdgeCover k` if and only if
`G.indepNum ≤ k - 1`. -/
theorem isSubsetEdgeCover_iff_indepNum_le_sub_one [Fintype V] [DecidableEq V] {k : ℕ}
    {G : UniformHypergraph r V} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsSubsetEdgeCover k G ↔ G.indepNum ≤ k - 1 := by
  rw [isSubsetEdgeCover_iff_indepNum_lt hr]
  omega

/-- Whenever `r ≤ k`, the complete `r`-uniform hypergraph `complete r V` satisfies
`IsSubsetEdgeCover k`. -/
theorem isSubsetEdgeCover_complete [Fintype V] {k : ℕ} (hr : r ≤ k) :
    IsSubsetEdgeCover k (complete r V) := by
  rw [isSubsetEdgeCover_iff]
  intro s hs
  obtain ⟨f, hfs, hfcard⟩ := exists_subset_card_eq (hs ▸ hr)
  exact ⟨f, mem_edges_complete.mpr hfcard, hfs⟩

private lemma iso_isSubsetEdgeCover_of {k : ℕ} {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) (hF : IsSubsetEdgeCover k F) :
    IsSubsetEdgeCover k H := by
  rw [isSubsetEdgeCover_iff] at hF ⊢
  intro s hs
  have hcard : #(s.map φ.toEquiv.symm.toEmbedding) = k := by simpa using hs
  obtain ⟨f, hf, hfs⟩ := hF _ hcard
  refine ⟨f.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr hf, ?_⟩
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
  rcases Finset.mem_map.mp (hfs hu) with ⟨w, hws, rfl⟩
  simpa using hws

/-- Hypergraph isomorphism preserves and reflects `IsSubsetEdgeCover`. -/
theorem iso_isSubsetEdgeCover_iff {k : ℕ} {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) :
    IsSubsetEdgeCover k F ↔ IsSubsetEdgeCover k H :=
  ⟨iso_isSubsetEdgeCover_of φ, iso_isSubsetEdgeCover_of φ.symm⟩

/-- Deleting an isolated vertex `u` from a hypergraph `G` satisfying `IsSubsetEdgeCover (k + 1)`
yields a hypergraph satisfying `IsSubsetEdgeCover k`. -/
theorem IsSubsetEdgeCover.eraseVertex_of_isIsolated [DecidableEq V] {k : ℕ}
    {G : UniformHypergraph r V} {u : V} (hiso : IsIsolated G u)
    (hG : IsSubsetEdgeCover (k + 1) G) :
    IsSubsetEdgeCover k (eraseVertex G u) := by
  rw [isSubsetEdgeCover_iff] at hG ⊢
  intro s hs
  let emb : {x : V // x ≠ u} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hunot : u ∉ s.map emb := by
    intro hu
    rcases Finset.mem_map.mp hu with ⟨x, _, hxu⟩
    exact x.2 hxu
  have hcard : #(insert u (s.map emb)) = k + 1 := by
    rw [card_insert_of_notMem hunot, card_map, hs]
  obtain ⟨f, hfG, hfs⟩ := hG (insert u (s.map emb)) hcard
  have huf : u ∉ f := isIsolated_iff.mp hiso f hfG
  have hfsub : f ⊆ s.map emb := fun x hxf ↦ by
    rcases mem_insert.mp (hfs hxf) with rfl | hx
    · exact (huf hxf).elim
    · exact hx
  refine ⟨f.subtype (· ≠ u), ?_, ?_⟩
  · rw [mem_eraseVertex_edges_iff]
    exact (map_val_subtype_ne_of_notMem huf).symm ▸ hfG
  · intro x hx
    have hx' : emb x ∈ s.map emb := hfsub (mem_subtype.mp hx)
    exact (Finset.mem_map' emb).mp hx'

/-- If `u` is isolated in `H.compl` and `complete r (Fin (k + 1))` does not embed into `H`, then
`complete r (Fin k)` does not embed into `eraseVertex H u`. -/
theorem not_embeds_complete_eraseVertex_of_compl_isIsolated [Fintype V] [DecidableEq V] {k : ℕ}
    {H : UniformHypergraph r V} {u : V} (hiso : IsIsolated H.compl u)
    (hfree : ¬ (complete r (Fin (k + 1))).Embeds H) :
    ¬ (complete r (Fin k)).Embeds (eraseVertex H u) := by
  rw [← isSubsetEdgeCover_compl_iff_not_embeds_complete] at hfree ⊢
  rw [compl_eraseVertex]
  exact hfree.eraseVertex_of_isIsolated hiso

end ComplementCondition

/-! ### Dual Turán Number and Dual Turán Density -/

section DualTuran

/-- The **dual Turán number** `T(n, K_k^{(r)})`: the minimum number of hyperedges in an `r`-uniform
hypergraph on `Fin n` satisfying `IsSubsetEdgeCover k`. -/
noncomputable def dualTuranNumber (r n k : ℕ) : ℕ :=
  sInf {#G.edges | (G : UniformHypergraph r (Fin n)) (_ : IsSubsetEdgeCover k G)}

/-- Definitional unfolding of `Papers.arxiv_2207_10052.dualTuranNumber`. -/
lemma dualTuranNumber_def (r n k : ℕ) :
    dualTuranNumber r n k =
      sInf {#G.edges | (G : UniformHypergraph r (Fin n)) (_ : IsSubsetEdgeCover k G)} := by
  rfl

/-- When `r ≤ k`, `dualTuranNumber r n k` is the least element of the set of edge counts of
`r`-uniform hypergraphs on `Fin n` satisfying `IsSubsetEdgeCover k`. -/
theorem isLeast_dualTuranNumber {r n k : ℕ} (hr : r ≤ k) :
    IsLeast {#G.edges | (G : UniformHypergraph r (Fin n)) (_ : IsSubsetEdgeCover k G)}
      (dualTuranNumber r n k) := by
  rw [dualTuranNumber_def]
  have hne :
      {#G.edges | (G : UniformHypergraph r (Fin n)) (_ : IsSubsetEdgeCover k G)}.Nonempty :=
    ⟨#(complete r (Fin n)).edges, ⟨complete r (Fin n), isSubsetEdgeCover_complete hr, rfl⟩⟩
  exact ⟨Nat.sInf_mem hne, fun _ ht ↦ Nat.sInf_le ht⟩

/-- Every `r`-uniform hypergraph `G` on a finite vertex type `V` satisfying `IsSubsetEdgeCover k`
has at least `dualTuranNumber r (Fintype.card V) k` hyperedges. -/
theorem dualTuranNumber_le_card_edges {r k : ℕ} {V : Type*} [Fintype V]
    {G : UniformHypergraph r V} (hG : IsSubsetEdgeCover k G) :
    dualTuranNumber r (Fintype.card V) k ≤ #G.edges := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [dualTuranNumber_def, ← card_edges_mapEquiv φ G]
  exact Nat.sInf_le ⟨G.mapEquiv φ, (iso_isSubsetEdgeCover_iff (G.isoMapEquiv φ)).mp hG, rfl⟩

/-- When `r ≤ k`, there exists an `r`-uniform hypergraph `G` on `Fin n` satisfying
`IsSubsetEdgeCover k` with `#G.edges = dualTuranNumber r n k`. -/
theorem exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber {r n k : ℕ} (hr : r ≤ k) :
    ∃ G : UniformHypergraph r (Fin n),
      IsSubsetEdgeCover k G ∧ #G.edges = dualTuranNumber r n k := by
  have hmem := (isLeast_dualTuranNumber hr (n := n)).1
  simp only [Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨G, hG, hcard⟩
  exact ⟨G, hG, hcard⟩

private lemma not_embeds_complete_empty {r n k : ℕ} (hr : r ≤ k) :
    ¬ (complete r (Fin k)).Embeds (empty r (Fin n)) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hpos : 0 < #(complete r (Fin k)).edges := by
    rw [card_edges_complete, Fintype.card_fin]
    exact Nat.choose_pos hr
  obtain ⟨e, he⟩ := card_pos.mp hpos
  have hmem := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
  simp at hmem

/-- **Additive Turán–dual-Turán identity.** Whenever `r ≤ k`,
`dualTuranNumber r n k + singleTuranNumber (complete r (Fin k)) n = n.choose r`. -/
theorem dualTuranNumber_add_singleTuranNumber {r n k : ℕ} (hr : r ≤ k) :
    dualTuranNumber r n k + singleTuranNumber (complete r (Fin k)) n = n.choose r := by
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hHfree, hHcard⟩ :=
      exists_not_embeds_card_edges_eq_singleTuranNumber (not_embeds_complete_empty hr)
    have hcompl : IsSubsetEdgeCover k H.compl :=
      isSubsetEdgeCover_compl_iff_not_embeds_complete.mpr hHfree
    have hle : dualTuranNumber r n k ≤ #H.compl.edges := by
      simpa [Fintype.card_fin] using dualTuranNumber_le_card_edges hcompl
    have hsum := H.card_edges_add_card_edges_compl
    rw [Fintype.card_fin, hHcard] at hsum
    omega
  · obtain ⟨G, hG, hGcard⟩ := exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber hr
    have hfree : ¬ (complete r (Fin k)).Embeds G.compl :=
      isSubsetEdgeCover_iff_not_embeds_complete_compl.mp hG
    have hle : #G.compl.edges ≤ singleTuranNumber (complete r (Fin k)) n :=
      card_edges_le_singleTuranNumber hfree
    have hsum := G.card_edges_add_card_edges_compl
    rw [Fintype.card_fin, hGcard] at hsum
    omega

/-- **Complement duality for `T(n, K_k^{(r)})`.** Whenever `r ≤ k`,
`dualTuranNumber r n k = n.choose r - singleTuranNumber (complete r (Fin k)) n`. -/
theorem dualTuranNumber_eq_choose_sub_singleTuranNumber {r n k : ℕ} (hr : r ≤ k) :
    dualTuranNumber r n k = n.choose r - singleTuranNumber (complete r (Fin k)) n :=
  Nat.eq_sub_of_add_eq (dualTuranNumber_add_singleTuranNumber hr)

/-- Whenever `1 ≤ r ≤ k ≤ n`, the dual Turán number `dualTuranNumber r n k` is strictly positive.
-/
theorem dualTuranNumber_pos {r n k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) :
    0 < dualTuranNumber r n k := by
  obtain ⟨G, hG, hGcard⟩ := exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber hrk
  have hlt : G.indepNum < k := (isSubsetEdgeCover_iff_indepNum_lt hr).mp hG
  rw [← hGcard]
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hGeq : G = empty r (Fin n) :=
    UniformHypergraph.ext ((card_eq_zero.mp h0).trans edges_empty.symm)
  rw [hGeq, indepNum_empty, Fintype.card_fin] at hlt
  omega

/-- Antitonicity of `dualTuranNumber r n k` in `k` for `r ≤ k₁ ≤ k₂`. -/
theorem dualTuranNumber_anti_right {r n k₁ k₂ : ℕ} (hr : r ≤ k₁) (hk : k₁ ≤ k₂) :
    dualTuranNumber r n k₂ ≤ dualTuranNumber r n k₁ := by
  obtain ⟨G, hG, hGcard⟩ := exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber hr
  rw [← hGcard]
  simpa [Fintype.card_fin] using dualTuranNumber_le_card_edges (hG.mono hk)

/-- The **dual Turán density** `t_{r,k}`: the limit of `(dualTuranNumber r n k : ℝ) / n.choose r`
as `n → ∞`. -/
noncomputable def dualTuranDensity (r k : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ (dualTuranNumber r n k : ℝ) / (n.choose r : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2207_10052.dualTuranDensity`. -/
lemma dualTuranDensity_def (r k : ℕ) :
    dualTuranDensity r k =
      Filter.limUnder Filter.atTop fun n : ℕ ↦ (dualTuranNumber r n k : ℝ) / (n.choose r : ℝ) := by
  rfl

private lemma tendsto_dualTuranNumber_div_choose_one_sub {r k : ℕ} (hr : r ≤ k) :
    Tendsto (fun n : ℕ ↦ (dualTuranNumber r n k : ℝ) / (n.choose r : ℝ))
      atTop (nhds (1 - singleTuranDensity (complete r (Fin k)))) := by
  have hlim := tendsto_const_nhds (x := (1 : ℝ)).sub
    (tendsto_singleTuranNumber_div_choose (complete r (Fin k)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hc0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hadd : (dualTuranNumber r n k : ℝ) + (singleTuranNumber (complete r (Fin k)) n : ℝ) =
      (n.choose r : ℝ) := by exact_mod_cast dualTuranNumber_add_singleTuranNumber hr
  rw [sub_div' hc0, one_mul]
  congr 1
  linarith

/-- **Asymptotic duality `t_{r,k} = 1 - π_{r,k}`.** Whenever `r ≤ k`,
`dualTuranDensity r k = 1 - singleTuranDensity (complete r (Fin k))`. -/
theorem dualTuranDensity_eq_one_sub_singleTuranDensity {r k : ℕ} (hr : r ≤ k) :
    dualTuranDensity r k = 1 - singleTuranDensity (complete r (Fin k)) := by
  rw [dualTuranDensity_def]
  exact (tendsto_dualTuranNumber_div_choose_one_sub hr).limUnder_eq

/-- Whenever `r ≤ k`, `(dualTuranNumber r n k : ℝ) / (n.choose r : ℝ)` converges to
`dualTuranDensity r k` as `n → ∞`. -/
theorem tendsto_dualTuranNumber_div_choose {r k : ℕ} (hr : r ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (dualTuranNumber r n k : ℝ) / (n.choose r : ℝ))
      Filter.atTop (nhds (dualTuranDensity r k)) := by
  rw [dualTuranDensity_eq_one_sub_singleTuranDensity hr]
  exact tendsto_dualTuranNumber_div_choose_one_sub hr

/-- **De Caen lower bound for `t_{r,k}`.** Whenever `2 ≤ r < k`,
`1 / ((k - 1).choose (r - 1) : ℝ) ≤ dualTuranDensity r k`. -/
theorem one_div_choose_le_dualTuranDensity {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k) :
    1 / ((k - 1).choose (r - 1) : ℝ) ≤ dualTuranDensity r k := by
  rw [dualTuranDensity_eq_one_sub_singleTuranDensity hrk.le]
  linarith [singleTuranDensity_complete_le_one_sub_inv_choose hr hrk]

/-- Whenever `1 ≤ r`, `dualTuranDensity r r = 1`. -/
theorem dualTuranDensity_self {r : ℕ} (hr : 1 ≤ r) :
    dualTuranDensity r r = 1 := by
  have hev : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (dualTuranNumber r n r : ℝ) / (n.choose r : ℝ) := by
    filter_upwards [eventually_ge_atTop r] with n hn
    obtain ⟨G, hG, hGcard⟩ :=
      exists_isSubsetEdgeCover_card_edges_eq_dualTuranNumber (le_refl r) (n := n)
    have hlt : G.indepNum < r := (isSubsetEdgeCover_iff_indepNum_lt hr).mp hG
    have hGeq : G = complete r (Fin n) := by
      ext e
      rw [mem_edges_complete]
      refine ⟨fun he ↦ G.edge_card e he, fun her ↦ ?_⟩
      by_contra henot
      have hI : G.IsStrongIndep e := by
        rw [isStrongIndep_iff]
        intro f hf hfe
        have hEq : f = e := eq_of_subset_of_card_le hfe (by rw [G.edge_card f hf, her])
        exact henot (hEq ▸ hf)
      have hle : r ≤ G.indepNum := her ▸ G.card_le_indepNum_of_isStrongIndep hI
      omega
    have hcard : dualTuranNumber r n r = n.choose r := by
      rw [← hGcard, hGeq, card_edges_complete, Fintype.card_fin]
    have hc0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    rw [hcard, div_self hc0]
  rw [dualTuranDensity_def]
  exact (tendsto_const_nhds.congr' hev).limUnder_eq

/-- Whenever `2 ≤ r ≤ k`, the dual Turán density `dualTuranDensity r k` is strictly positive. -/
theorem dualTuranDensity_pos {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    0 < dualTuranDensity r k := by
  rcases eq_or_lt_of_le hrk with rfl | hlt
  · rw [dualTuranDensity_self (by omega)]
    exact zero_lt_one
  · refine lt_of_lt_of_le ?_ (one_div_choose_le_dualTuranDensity hr hlt)
    have hpos : 0 < (k - 1).choose (r - 1) := Nat.choose_pos (by omega)
    positivity

/-- Antitonicity of `dualTuranDensity r k` in `k` for `r ≤ k₁ ≤ k₂`. -/
theorem dualTuranDensity_anti_right {r k₁ k₂ : ℕ} (hr : r ≤ k₁) (hk : k₁ ≤ k₂) :
    dualTuranDensity r k₂ ≤ dualTuranDensity r k₁ := by
  refine le_of_tendsto_of_tendsto (tendsto_dualTuranNumber_div_choose (hr.trans hk))
    (tendsto_dualTuranNumber_div_choose hr) ?_
  filter_upwards with n
  exact div_le_div_of_nonneg_right (by exact_mod_cast dualTuranNumber_anti_right hr hk)
    (by positivity)

end DualTuran

/-! ### Component-Constrained Dual Turán Number, Density, and Disjoint Two-Clique Hypergraphs -/

section ComponentDualTuran

variable {r : ℕ} {U V : Type*}

/-- The **component-constrained dual Turán number** `T(n, K_k^{(r)}; m)`: the minimum number of
hyperedges in an `r`-uniform hypergraph on `Fin n` with `m` connected components satisfying
`IsSubsetEdgeCover k` (defaulting to `0` if no such hypergraph exists). -/
noncomputable def dualTuranComp (r n k m : ℕ) : ℕ :=
  sInf {#G.edges | (G : UniformHypergraph r (Fin n))
    (_ : componentCount G = m ∧ IsSubsetEdgeCover k G)}

/-- Definitional unfolding of `Papers.arxiv_2207_10052.dualTuranComp`. -/
lemma dualTuranComp_def (r n k m : ℕ) :
    dualTuranComp r n k m =
      sInf {#G.edges | (G : UniformHypergraph r (Fin n))
        (_ : componentCount G = m ∧ IsSubsetEdgeCover k G)} := by rfl

/-- Any `r`-uniform hypergraph `G` on a finite vertex type `V` with `m` connected components
satisfying `IsSubsetEdgeCover k` has at least `dualTuranComp r (Fintype.card V) k m` hyperedges. -/
theorem dualTuranComp_le_card_edges {r k m : ℕ} [Fintype V]
    {G : UniformHypergraph r V} (hm : componentCount G = m) (hG : IsSubsetEdgeCover k G) :
    dualTuranComp r (Fintype.card V) k m ≤ #G.edges := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [dualTuranComp_def, ← card_edges_mapEquiv φ G]
  refine Nat.sInf_le ⟨G.mapEquiv φ, ⟨?_, ?_⟩, rfl⟩
  · exact (iso_componentCount_eq (G.isoMapEquiv φ)).symm.trans hm
  · exact (iso_isSubsetEdgeCover_iff (G.isoMapEquiv φ)).mp hG

/-- Whenever at least one `m`-component `r`-uniform hypergraph on `Fin n` satisfies
`IsSubsetEdgeCover k`, some such hypergraph attains `dualTuranComp r n k m` hyperedges. -/
theorem exists_card_edges_eq_dualTuranComp {r n k m : ℕ}
    (hex : ∃ G : UniformHypergraph r (Fin n), componentCount G = m ∧ IsSubsetEdgeCover k G) :
    ∃ G : UniformHypergraph r (Fin n),
      componentCount G = m ∧ IsSubsetEdgeCover k G ∧ #G.edges = dualTuranComp r n k m := by
  rcases hex with ⟨G₀, hm₀, hG₀⟩
  rw [dualTuranComp_def]
  have hne : {#G.edges | (G : UniformHypergraph r (Fin n))
      (_ : componentCount G = m ∧ IsSubsetEdgeCover k G)}.Nonempty :=
    ⟨#G₀.edges, ⟨G₀, ⟨hm₀, hG₀⟩, rfl⟩⟩
  have hmem := Nat.sInf_mem hne
  simp only [Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨G, ⟨hm, hG⟩, hcard⟩
  exact ⟨G, hm, hG, hcard⟩

/-- Whenever `T(n, K_k^{(r)}; m)` is realizable on `Fin n`,
`dualTuranNumber r n k ≤ dualTuranComp r n k m`. -/
theorem dualTuranNumber_le_dualTuranComp {r n k m : ℕ}
    (hex : ∃ G : UniformHypergraph r (Fin n), componentCount G = m ∧ IsSubsetEdgeCover k G) :
    dualTuranNumber r n k ≤ dualTuranComp r n k m := by
  obtain ⟨G, _, hG, hcard⟩ := exists_card_edges_eq_dualTuranComp hex
  rw [← hcard]
  simpa [Fintype.card_fin] using dualTuranNumber_le_card_edges hG

/-- For `1 ≤ r < k ≤ n`, if `dualTuranNumber r n k = dualTuranComp r n k m`, then the
component-constrained infimum is non-vacuously attained by an `m`-component hypergraph on `Fin n`
with `dualTuranNumber r n k` hyperedges. -/
theorem exists_card_edges_eq_of_dualTuranNumber_eq_dualTuranComp {r n k m : ℕ}
    (hr : 1 ≤ r) (hrk : r < k) (hkn : k ≤ n) (hEq : dualTuranNumber r n k = dualTuranComp r n k m) :
    ∃ G : UniformHypergraph r (Fin n),
      componentCount G = m ∧ IsSubsetEdgeCover k G ∧ #G.edges = dualTuranNumber r n k := by
  have hpos : 0 < dualTuranComp r n k m := hEq ▸ dualTuranNumber_pos hr hrk.le hkn
  have hex :
      ∃ G : UniformHypergraph r (Fin n), componentCount G = m ∧ IsSubsetEdgeCover k G := by
    by_contra hno
    have hemp : {#G.edges | (G : UniformHypergraph r (Fin n))
        (_ : componentCount G = m ∧ IsSubsetEdgeCover k G)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨G, ⟨hm, hG⟩, _⟩
      exact hno ⟨G, hm, hG⟩
    rw [dualTuranComp_def, hemp, Nat.sInf_empty] at hpos
    omega
  obtain ⟨G, hm, hG, hcard⟩ := exists_card_edges_eq_dualTuranComp hex
  exact ⟨G, hm, hG, hcard.trans hEq.symm⟩

/-- The **component-constrained dual Turán density** `t_{r,k}(m)`: the limit of
`(dualTuranComp r n k m : ℝ) / n.choose r` as `n → ∞`. -/
noncomputable def dualTuranCompDensity (r k m : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ (dualTuranComp r n k m : ℝ) / (n.choose r : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2207_10052.dualTuranCompDensity`. -/
lemma dualTuranCompDensity_def (r k m : ℕ) :
    dualTuranCompDensity r k m =
      Filter.limUnder Filter.atTop fun n : ℕ ↦ (dualTuranComp r n k m : ℝ) / (n.choose r : ℝ) := by
  rfl

/-- Evaluation of `dualTuranCompDensity r k m` from convergence of the normalized edge counts. -/
theorem dualTuranCompDensity_eq_of_tendsto {r k m : ℕ} {L : ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ (dualTuranComp r n k m : ℝ) / (n.choose r : ℝ))
      Filter.atTop (nhds L)) :
    dualTuranCompDensity r k m = L := by
  rw [dualTuranCompDensity_def]
  exact h.limUnder_eq

/-- An `r`-uniform hypergraph `H` on a finite vertex type `V` is the **disjoint union of
`K_a^{(r)}` and `K_b^{(r)}`** if `V` partitions into disjoint finsets `A` and `B` of cardinalities
`a` and `b` such that `H.edges = A.powersetCard r ∪ B.powersetCard r`. -/
def IsDisjointCompleteTwo [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (a b : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ #A = a ∧ #B = b ∧
    H.edges = A.powersetCard r ∪ B.powersetCard r

/-- Definitional unfolding of `Papers.arxiv_2207_10052.IsDisjointCompleteTwo`. -/
lemma isDisjointCompleteTwo_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (a b : ℕ) :
    IsDisjointCompleteTwo H a b =
      (∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ #A = a ∧ #B = b ∧
        H.edges = A.powersetCard r ∪ B.powersetCard r) := by rfl

/-- Characterization of `IsDisjointCompleteTwo H a b`. -/
@[simp, grind =]
theorem isDisjointCompleteTwo_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {a b : ℕ} :
    IsDisjointCompleteTwo H a b ↔
      ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ #A = a ∧ #B = b ∧
        H.edges = A.powersetCard r ∪ B.powersetCard r := by rfl

/-- Symmetry of `IsDisjointCompleteTwo` in the part sizes `a` and `b`. -/
theorem IsDisjointCompleteTwo.symm [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {a b : ℕ} (h : IsDisjointCompleteTwo H a b) :
    IsDisjointCompleteTwo H b a := by
  rcases isDisjointCompleteTwo_iff.mp h with ⟨A, B, hdisj, hunion, hA, hB, hedges⟩
  exact isDisjointCompleteTwo_iff.mpr
    ⟨B, A, hdisj.symm, union_comm A B ▸ hunion, hB, hA,
      union_comm (A.powersetCard r) (B.powersetCard r) ▸ hedges⟩

/-- If `IsDisjointCompleteTwo H a b`, then `a + b = Fintype.card V`. -/
theorem IsDisjointCompleteTwo.add_eq_card [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {a b : ℕ} (h : IsDisjointCompleteTwo H a b) :
    a + b = Fintype.card V := by
  rcases isDisjointCompleteTwo_iff.mp h with ⟨A, B, hdisj, hunion, rfl, rfl, _⟩
  rw [← card_union_of_disjoint hdisj, hunion, card_univ]

/-- When `1 ≤ r`, any hypergraph `H` satisfying `IsDisjointCompleteTwo H a b` has exactly
`a.choose r + b.choose r` hyperedges. -/
theorem IsDisjointCompleteTwo.card_edges [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {a b : ℕ} (hr : 1 ≤ r) (h : IsDisjointCompleteTwo H a b) :
    #H.edges = a.choose r + b.choose r := by
  rcases isDisjointCompleteTwo_iff.mp h with ⟨A, B, hdisj, _, rfl, rfl, hedges⟩
  have hdisj_edges : Disjoint (A.powersetCard r) (B.powersetCard r) := by
    refine disjoint_left.mpr fun e heA heB ↦ ?_
    rcases mem_powersetCard.mp heA with ⟨heA_sub, her⟩
    rcases mem_powersetCard.mp heB with ⟨heB_sub, _⟩
    obtain ⟨v, hve⟩ := card_pos.mp (show 0 < #e by omega)
    exact disjoint_left.mp hdisj (heA_sub hve) (heB_sub hve)
  rw [hedges, card_union_of_disjoint hdisj_edges, card_powersetCard, card_powersetCard]

private lemma iso_isDisjointCompleteTwo_of [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) {a b : ℕ}
    (hF : IsDisjointCompleteTwo F a b) :
    IsDisjointCompleteTwo H a b := by
  rcases isDisjointCompleteTwo_iff.mp hF with ⟨A, B, hdisj, hunion, hA, hB, hedges⟩
  let emb := φ.toEquiv.toEmbedding
  have hdisj' : Disjoint (A.map emb) (B.map emb) := by
    refine disjoint_left.mpr fun v hvA hvB ↦ ?_
    rcases Finset.mem_map.mp hvA with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hvB with ⟨u₂, hu₂, hEq⟩
    exact disjoint_left.mp hdisj hu₁ (emb.injective hEq ▸ hu₂)
  refine isDisjointCompleteTwo_iff.mpr ⟨A.map emb, B.map emb, hdisj', ?_,
    (card_map emb).trans hA, (card_map emb).trans hB, ?_⟩
  · ext v
    simp only [mem_union, Finset.mem_map, mem_univ, iff_true]
    have hmem : φ.toEquiv.symm v ∈ A ∪ B := by rw [hunion]; exact mem_univ _
    rcases mem_union.mp hmem with hvA | hvB
    · exact Or.inl ⟨φ.toEquiv.symm v, hvA, φ.toEquiv.apply_symm_apply v⟩
    · exact Or.inr ⟨φ.toEquiv.symm v, hvB, φ.toEquiv.apply_symm_apply v⟩
  · ext e
    rw [← φ.symm.map_mem_edges_iff, hedges]
    simp only [mem_union, mem_powersetCard]
    have hcard : #(e.map φ.symm.toEquiv.toEmbedding) = #e := card_map _
    have hsub : ∀ S : Finset U,
        e.map φ.symm.toEquiv.toEmbedding ⊆ S ↔ e ⊆ S.map emb := fun S ↦ by
      constructor
      · intro h v hv
        have hvS : φ.symm v ∈ S := h (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
        exact Finset.mem_map.mpr ⟨φ.symm v, hvS, iso_apply_symm_apply φ v⟩
      · intro h u hu
        rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
        rcases Finset.mem_map.mp (h hv) with ⟨w, hwS, hwEq⟩
        have hw : φ.symm v = w := by
          have h' : φ w = v := hwEq
          rw [← h', iso_symm_apply_apply φ w]
        exact hw ▸ hwS
    rw [hcard, hsub A, hsub B]

/-- Hypergraph isomorphism preserves and reflects `IsDisjointCompleteTwo a b`. -/
theorem iso_isDisjointCompleteTwo_iff [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) {a b : ℕ} :
    IsDisjointCompleteTwo F a b ↔ IsDisjointCompleteTwo H a b :=
  ⟨iso_isDisjointCompleteTwo_of φ, iso_isDisjointCompleteTwo_of φ.symm⟩

end ComponentDualTuran

/-! ### Binomial Convexity Inequality and Weighted Power-Sum Jensen Inequality -/

section BinomialAndJensen

/-- **Strict binomial convexity inequality (general `r ≤ a` form).** For natural numbers
`1 < r ≤ a ≤ b`, `a.choose r + b.choose r < (a - 1).choose r + (b + 1).choose r`. -/
theorem choose_add_choose_lt_of_le {r a b : ℕ} (hr : 1 < r) (ha : r ≤ a) (hab : a ≤ b) :
    a.choose r + b.choose r < (a - 1).choose r + (b + 1).choose r := by
  have ha1 : (a - 1) + 1 = a := by omega
  have hr1 : (r - 1) + 1 = r := by omega
  have hr2 : (r - 2) + 1 = r - 1 := by omega
  have ha_id : a.choose r = (a - 1).choose (r - 1) + (a - 1).choose r := by
    simpa only [Nat.succ_eq_add_one, ha1, hr1] using Nat.choose_succ_succ (a - 1) (r - 1)
  have hb_id : (b + 1).choose r = b.choose (r - 1) + b.choose r := by
    simpa only [Nat.succ_eq_add_one, hr1] using Nat.choose_succ_succ b (r - 1)
  have ha_step :
      a.choose (r - 1) = (a - 1).choose (r - 2) + (a - 1).choose (r - 1) := by
    simpa only [Nat.succ_eq_add_one, ha1, hr2] using Nat.choose_succ_succ (a - 1) (r - 2)
  have hpos : 0 < (a - 1).choose (r - 2) := Nat.choose_pos (by omega)
  have hmono : a.choose (r - 1) ≤ b.choose (r - 1) := Nat.choose_mono (r - 1) hab
  omega

/-- **Strict binomial convexity inequality.** For natural numbers `1 < r < a ≤ b`,
`a.choose r + b.choose r < (a - 1).choose r + (b + 1).choose r`. -/
theorem choose_add_choose_lt {r a b : ℕ} (hr : 1 < r) (ha : r < a) (hab : a ≤ b) :
    a.choose r + b.choose r < (a - 1).choose r + (b + 1).choose r :=
  choose_add_choose_lt_of_le hr ha.le hab

private lemma mul_pow_eq_rpow_mul_div_pow {r : ℕ} (hr : 2 ≤ r) {t p : ℝ} (ht : 0 < t) :
    t * p ^ r =
      t ^ (-(1 : ℝ) / ((r : ℝ) - 1)) * (p / t ^ (-(1 : ℝ) / ((r : ℝ) - 1))) ^ r := by
  let c : ℝ := t ^ (-(1 : ℝ) / ((r : ℝ) - 1))
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have htc : c ^ (-(r : ℝ) + 1) = t := by
    dsimp only [c]
    rw [← Real.rpow_mul ht.le]
    have hexp : (-(1 : ℝ) / ((r : ℝ) - 1)) * (-(r : ℝ) + 1) = 1 := by
      field_simp [hr1]
      ring
    rw [hexp, Real.rpow_one]
  have hmul : t * c ^ r = c := by
    rw [← htc, ← Real.rpow_natCast c r, ← Real.rpow_add hc]
    have hexp : (-(r : ℝ) + 1) + (r : ℝ) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hc_pow : c ^ r ≠ 0 := pow_ne_zero r hc.ne'
  change t * p ^ r = c * (p / c) ^ r
  rw [div_pow]
  field_simp [hc_pow]
  calc
    t * p ^ r * c ^ r = p ^ r * (t * c ^ r) := by ring
    _ = p ^ r * c := by rw [hmul]

private lemma rpow_neg_add_one_eq_mul_one_div_pow {r : ℕ} {C : ℝ} (hC : 0 < C) :
    C ^ (-(r : ℝ) + 1) = C * (1 / C) ^ r := by
  have hmul : C ^ (-(r : ℝ) + 1) * C ^ r = C := by
    rw [← Real.rpow_natCast C r, ← Real.rpow_add hC]
    have hexp : (-(r : ℝ) + 1) + (r : ℝ) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hC_pow : C ^ r ≠ 0 := pow_ne_zero r hC.ne'
  rw [one_div_pow]
  field_simp [hC_pow]
  exact hmul

/-- **Weighted power-sum Jensen inequality.** For `2 ≤ r`, positive weights `t i > 0`, and
probabilities `p i ∈ (0, 1]` summing to `1` over `Fin m`,
`(∑ i, (t i) ^ (-1 / (r - 1))) ^ (-r + 1) ≤ ∑ i, t i * (p i) ^ r`. -/
theorem weighted_jensen_rpow_le {m r : ℕ} (hr : 2 ≤ r) {t p : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i ≤ 1) (hsum : ∑ i, p i = 1) :
    (∑ i, (t i) ^ (-(1 : ℝ) / ((r : ℝ) - 1))) ^ (-(r : ℝ) + 1) ≤ ∑ i, t i * (p i) ^ r := by
  let c : Fin m → ℝ := fun i ↦ (t i) ^ (-(1 : ℝ) / ((r : ℝ) - 1))
  let C : ℝ := ∑ i, c i
  let M : ℝ := ∑ j : Fin m, 1 / c j
  have hc : ∀ i, 0 < c i := fun i ↦ Real.rpow_pos_of_pos (ht i) _
  have hm : (univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hsum
    exact zero_ne_one hsum
  have hC : 0 < C := sum_pos (fun i _ ↦ hc i) hm
  let w : Fin m → ℝ := fun i ↦ c i / C
  let x : Fin m → ℝ := fun i ↦ p i / c i
  have hw_nonneg : ∀ i ∈ (univ : Finset (Fin m)), 0 ≤ w i :=
    fun i _ ↦ div_nonneg (hc i).le hC.le
  have hw_sum : ∑ i ∈ univ, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hC.ne'
  have hx_mem : ∀ i ∈ (univ : Finset (Fin m)), x i ∈ Set.Icc 0 M := fun i _ ↦
    ⟨div_nonneg (hp₀ i).le (hc i).le,
      (div_le_div_of_nonneg_right (hp₁ i) (hc i).le).trans
        (single_le_sum (f := fun j : Fin m ↦ 1 / c j)
          (fun j _ ↦ by have := hc j; positivity) (mem_univ i))⟩
  have hconv : ConvexOn ℝ (Set.Icc 0 M) (fun y : ℝ ↦ y ^ r) :=
    (strictConvexOn_pow hr).convexOn.subset Set.Icc_subset_Ici_self (convex_Icc 0 M)
  have hjensen := hconv.map_sum_le hw_nonneg hw_sum hx_mem
  have hwx : ∑ i ∈ univ, w i • x i = 1 / C := by
    have hterm : ∀ i : Fin m, w i • x i = p i / C := fun i ↦ by
      dsimp only [w, x, smul_eq_mul]
      field_simp [(hc i).ne', hC.ne']
    simp_rw [hterm, ← Finset.sum_div, hsum]
  rw [hwx] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hC.le
  calc
    C ^ (-(r : ℝ) + 1)
      = C * (1 / C) ^ r := rpow_neg_add_one_eq_mul_one_div_pow hC
    _ ≤ C * ∑ i ∈ univ, w i • (x i) ^ r := hmul
    _ = ∑ i, c i * (x i) ^ r := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          dsimp only [w, smul_eq_mul]
          field_simp [hC.ne']
    _ = ∑ i, t i * (p i) ^ r :=
          sum_congr rfl fun i _ ↦ (mul_pow_eq_rpow_mul_div_pow hr (ht i)).symm

/-- **Equality characterization for the weighted power-sum Jensen inequality.** Under the
hypotheses of `weighted_jensen_rpow_le`, equality holds if and only if
`p i = (t i) ^ (-1 / (r - 1)) / ∑ j, (t j) ^ (-1 / (r - 1))` for every `i`. -/
theorem weighted_jensen_rpow_eq_iff {m r : ℕ} (hr : 2 ≤ r) {t p : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i ≤ 1) (hsum : ∑ i, p i = 1) :
    ∑ i, t i * (p i) ^ r = (∑ i, (t i) ^ (-(1 : ℝ) / ((r : ℝ) - 1))) ^ (-(r : ℝ) + 1) ↔
      ∀ i, p i = (t i) ^ (-(1 : ℝ) / ((r : ℝ) - 1)) /
        ∑ j, (t j) ^ (-(1 : ℝ) / ((r : ℝ) - 1)) := by
  let c : Fin m → ℝ := fun i ↦ (t i) ^ (-(1 : ℝ) / ((r : ℝ) - 1))
  let C : ℝ := ∑ i, c i
  let M : ℝ := ∑ j : Fin m, 1 / c j
  have hc : ∀ i, 0 < c i := fun i ↦ Real.rpow_pos_of_pos (ht i) _
  have hm : (univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hsum
    exact zero_ne_one hsum
  have hC : 0 < C := sum_pos (fun i _ ↦ hc i) hm
  let w : Fin m → ℝ := fun i ↦ c i / C
  let x : Fin m → ℝ := fun i ↦ p i / c i
  have hw_pos : ∀ i ∈ (univ : Finset (Fin m)), 0 < w i := fun i _ ↦ div_pos (hc i) hC
  have hw_sum : ∑ i ∈ univ, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hC.ne'
  have hx_mem : ∀ i ∈ (univ : Finset (Fin m)), x i ∈ Set.Icc 0 M := fun i _ ↦
    ⟨div_nonneg (hp₀ i).le (hc i).le,
      (div_le_div_of_nonneg_right (hp₁ i) (hc i).le).trans
        (single_le_sum (f := fun j : Fin m ↦ 1 / c j)
          (fun j _ ↦ by have := hc j; positivity) (mem_univ i))⟩
  have hstrict : StrictConvexOn ℝ (Set.Icc 0 M) (fun y : ℝ ↦ y ^ r) :=
    (strictConvexOn_pow hr).subset Set.Icc_subset_Ici_self (convex_Icc 0 M)
  have hwx : ∑ i ∈ univ, w i • x i = 1 / C := by
    have hterm : ∀ i : Fin m, w i • x i = p i / C := fun i ↦ by
      dsimp only [w, x, smul_eq_mul]
      field_simp [(hc i).ne', hC.ne']
    simp_rw [hterm, ← Finset.sum_div, hsum]
  have hsum_rw : ∑ i, t i * (p i) ^ r = C * ∑ i ∈ univ, w i • (x i) ^ r := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow_eq_rpow_mul_div_pow hr (ht i)]
    dsimp only [c, w, x, smul_eq_mul]
    field_simp [hC.ne']
  have hjensen_eq := hstrict.map_sum_eq_iff hw_pos hw_sum hx_mem
  change ∑ i, t i * (p i) ^ r = C ^ (-(r : ℝ) + 1) ↔ ∀ i, p i = c i / C
  rw [hsum_rw, rpow_neg_add_one_eq_mul_one_div_pow hC, eq_comm, mul_right_inj' hC.ne', ← hwx,
    hjensen_eq, hwx]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (mem_univ i)
    dsimp only [x] at hi
    rw [div_eq_iff (hc i).ne'] at hi
    linarith [show 1 / C * c i = c i / C by ring]
  · dsimp only [x]
    rw [h i, div_div, mul_comm C (c i), ← div_div, div_self (hc i).ne']

end BinomialAndJensen

end Papers.arxiv_2207_10052
