module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. H. Molena, "Take-Away Impartial
   Combinatorial Games on Hypergraphs and Other Related Geometric and Discrete Structures",
   arXiv:2203.09696, https://arxiv.org/abs/2203.09696. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.HypergraphTakeAway

import Mathlib.Tactic.FinCases

/-!
# Special Hypergraphs, Subcategories, Groups, and Move Transitions for Take-Away Games

This module formalizes all definitions, partition identities, double-counting equations, and
Take-Away move-transition lemmas from Section 1 of T. H. Molena's
*Take-Away Impartial Combinatorial Games on Hypergraphs and Other Related Geometric and Discrete
Structures* (`arXiv:2203.09696`).

## Main declarations

- `Papers.arxiv_2203_09696.catXEdges`, `catYEdges`, `catXVerts`, `catYVerts`, `catYIncEdges`,
  `catYDegree`: Category X (single even-cardinality hyperedge) and Category Y (`3`-uniform
  hyperedges) hyperedge/vertex sets and Category Y incidence degrees.
- `Papers.arxiv_2203_09696.IsSpecialHypergraph`: the complete Section 1 specification for
  hypergraphs with `|E(CatX)| = 1` and `|E(CatY)| > 0`, including the `catYDegree ≤ 2` constraint,
  the `2`-of-`3` incidence condition, and existence of the special vertex `S`.
- `Papers.arxiv_2203_09696.IsSpecialHypergraph.catXEdge`, `specialVertex`,
  `existsUnique_specialVertex`: canonical Category X edge and unique special vertex `S`.
- `Papers.arxiv_2203_09696.subcatA`, `subcatB`, `subcatC`: Subcategories A, B, and C of
  `V(CatX)`, together with `subcatA_ncard_add_two_mul_subcatB_ncard` (`|A| + 2|B| = 2|E(CatY)|`).
- `Papers.arxiv_2203_09696.IsGroupI` .. `IsGroupVI`: all six disjoint groups of special
  hypergraphs (including Group VI `{B, C}` omitted in the source paper).
- `Papers.arxiv_2203_09696.groupVIWitnessFinFive`: concrete `Fin 5` witness inhabiting
  `IsSpecialHypergraph` and `IsGroupVI`.
- Move-transition formulas for deleting `S`, deleting `v ∈ V(CatX)`, deleting the Category X edge,
  and deleting a Category Y edge.

## Source correspondence

- `research.tex`: Section 1 ("The special requirements.", lines
  78–248) and Section 2 Group definitions (lines 364–371).

## Formalization Notes

- Section 2 omits Group VI (`A = ∅`, `B ≠ ∅`, `C ≠ ∅`), which is inhabited by
  `groupVIWitnessFinFive` on `Fin 5`; see `README.md#formalization-notes`.
-/

public section

open Set

namespace Papers.arxiv_2203_09696

open scoped Hypergraph

section Categories

variable {V : Type*}

/-- Category X hyperedges of a hypergraph `H`: finite hyperedges of `H` having even cardinality. -/
def catXEdges (H : Hypergraph V) : Set (Set V) :=
  {e ∈ E(H) | e.Finite ∧ Even e.ncard}

/-- Definitional unfolding of `catXEdges`. -/
lemma catXEdges_def (H : Hypergraph V) :
    catXEdges H = {e ∈ E(H) | e.Finite ∧ Even e.ncard} := by rfl

/-- Membership characterization for `catXEdges`. -/
@[simp, grind =]
theorem mem_catXEdges_iff {H : Hypergraph V} {e : Set V} :
    e ∈ catXEdges H ↔ e ∈ E(H) ∧ e.Finite ∧ Even e.ncard := Iff.rfl

/-- Category Y hyperedges of a hypergraph `H`: finite hyperedges of `H` of cardinality `3`. -/
def catYEdges (H : Hypergraph V) : Set (Set V) :=
  {e ∈ E(H) | e.Finite ∧ e.ncard = 3}

/-- Definitional unfolding of `catYEdges`. -/
lemma catYEdges_def (H : Hypergraph V) :
    catYEdges H = {e ∈ E(H) | e.Finite ∧ e.ncard = 3} := by rfl

/-- Membership characterization for `catYEdges`. -/
@[simp, grind =]
theorem mem_catYEdges_iff {H : Hypergraph V} {e : Set V} :
    e ∈ catYEdges H ↔ e ∈ E(H) ∧ e.Finite ∧ e.ncard = 3 := Iff.rfl

/-- Every hyperedge in `catXEdges` belongs to `E(H)`. -/
theorem catXEdges_subset_edgeSet (H : Hypergraph V) : catXEdges H ⊆ E(H) :=
  fun _ he ↦ he.1

/-- Every hyperedge in `catYEdges` belongs to `E(H)`. -/
theorem catYEdges_subset_edgeSet (H : Hypergraph V) : catYEdges H ⊆ E(H) :=
  fun _ he ↦ he.1

/-- `catXEdges` and `catYEdges` are always disjoint because `3` is not even. -/
theorem disjoint_catXEdges_catYEdges (H : Hypergraph V) :
    Disjoint (catXEdges H) (catYEdges H) := by
  refine Set.disjoint_left.mpr fun e heX heY ↦ ?_
  obtain ⟨k, hk⟩ := heX.2.2
  have h3 : e.ncard = 3 := heY.2.2
  omega

/-- Vertex set of Category X in `H`: the union of all hyperedges in `catXEdges`. -/
def catXVerts (H : Hypergraph V) : Set V :=
  ⋃ e ∈ catXEdges H, e

/-- Definitional unfolding of `catXVerts`. -/
lemma catXVerts_def (H : Hypergraph V) : catXVerts H = ⋃ e ∈ catXEdges H, e := by rfl

/-- Membership characterization for `catXVerts`. -/
@[simp, grind =]
theorem mem_catXVerts_iff {H : Hypergraph V} {v : V} :
    v ∈ catXVerts H ↔ ∃ e ∈ catXEdges H, v ∈ e := by
  simp [catXVerts_def]

/-- Vertex set of Category Y in `H`: the union of all hyperedges in `catYEdges`. -/
def catYVerts (H : Hypergraph V) : Set V :=
  ⋃ e ∈ catYEdges H, e

/-- Definitional unfolding of `catYVerts`. -/
lemma catYVerts_def (H : Hypergraph V) : catYVerts H = ⋃ e ∈ catYEdges H, e := by rfl

/-- Membership characterization for `catYVerts`. -/
@[simp, grind =]
theorem mem_catYVerts_iff {H : Hypergraph V} {v : V} :
    v ∈ catYVerts H ↔ ∃ e ∈ catYEdges H, v ∈ e := by
  simp [catYVerts_def]

/-- Every vertex in `catXVerts` lies in `V(H)`. -/
theorem catXVerts_subset_vertexSet (H : Hypergraph V) : catXVerts H ⊆ V(H) := by
  rintro v hv
  obtain ⟨e, he, hve⟩ := mem_catXVerts_iff.mp hv
  exact H.mem_vertexSet_of_mem_edgeSet he.1 hve

/-- Every vertex in `catYVerts` lies in `V(H)`. -/
theorem catYVerts_subset_vertexSet (H : Hypergraph V) : catYVerts H ⊆ V(H) := by
  rintro v hv
  obtain ⟨e, he, hve⟩ := mem_catYVerts_iff.mp hv
  exact H.mem_vertexSet_of_mem_edgeSet he.1 hve

/-- Hyperedges in `catYEdges` incident to `v`. -/
def catYIncEdges (H : Hypergraph V) (v : V) : Set (Set V) :=
  {e ∈ catYEdges H | v ∈ e}

/-- Definitional unfolding of `catYIncEdges`. -/
lemma catYIncEdges_def (H : Hypergraph V) (v : V) :
    catYIncEdges H v = {e ∈ catYEdges H | v ∈ e} := by rfl

/-- Membership characterization for `catYIncEdges`. -/
@[simp, grind =]
theorem mem_catYIncEdges_iff {H : Hypergraph V} {v : V} {e : Set V} :
    e ∈ catYIncEdges H v ↔ e ∈ catYEdges H ∧ v ∈ e := Iff.rfl

/-- Every hyperedge in `catYIncEdges H v` belongs to `catYEdges H`. -/
theorem catYIncEdges_subset_catYEdges (H : Hypergraph V) (v : V) :
    catYIncEdges H v ⊆ catYEdges H :=
  fun _ h ↦ h.1

/-- Number of Category Y hyperedges containing `v`. -/
noncomputable def catYDegree (H : Hypergraph V) (v : V) : ℕ :=
  (catYIncEdges H v).ncard

/-- Definitional unfolding of `catYDegree`. -/
lemma catYDegree_def (H : Hypergraph V) (v : V) :
    catYDegree H v = (catYIncEdges H v).ncard := by rfl

/-- Subcategory A: vertices in `V(CatX)` appearing in exactly `1` hyperedge of `E(CatY)`. -/
def subcatA (H : Hypergraph V) : Set V :=
  {v ∈ catXVerts H | catYDegree H v = 1}

/-- Subcategory B: vertices in `V(CatX)` appearing in exactly `2` hyperedges of `E(CatY)`. -/
def subcatB (H : Hypergraph V) : Set V :=
  {v ∈ catXVerts H | catYDegree H v = 2}

/-- Subcategory C: vertices in `V(CatX)` appearing in `0` hyperedges of `E(CatY)`. -/
def subcatC (H : Hypergraph V) : Set V :=
  {v ∈ catXVerts H | catYDegree H v = 0}

/-- Membership characterization for `subcatA`. -/
@[simp, grind =]
theorem mem_subcatA_iff {H : Hypergraph V} {v : V} :
    v ∈ subcatA H ↔ v ∈ catXVerts H ∧ catYDegree H v = 1 := Iff.rfl

/-- Membership characterization for `subcatB`. -/
@[simp, grind =]
theorem mem_subcatB_iff {H : Hypergraph V} {v : V} :
    v ∈ subcatB H ↔ v ∈ catXVerts H ∧ catYDegree H v = 2 := Iff.rfl

/-- Membership characterization for `subcatC`. -/
@[simp, grind =]
theorem mem_subcatC_iff {H : Hypergraph V} {v : V} :
    v ∈ subcatC H ↔ v ∈ catXVerts H ∧ catYDegree H v = 0 := Iff.rfl

/-- `subcatA` is contained in `catXVerts`. -/
theorem subcatA_subset_catXVerts (H : Hypergraph V) : subcatA H ⊆ catXVerts H :=
  fun _ h ↦ h.1

/-- `subcatB` is contained in `catXVerts`. -/
theorem subcatB_subset_catXVerts (H : Hypergraph V) : subcatB H ⊆ catXVerts H :=
  fun _ h ↦ h.1

/-- `subcatC` is contained in `catXVerts`. -/
theorem subcatC_subset_catXVerts (H : Hypergraph V) : subcatC H ⊆ catXVerts H :=
  fun _ h ↦ h.1

/-- `subcatA`, `subcatB`, and `subcatC` are pairwise disjoint. -/
theorem subcat_pairwise_disjoint (H : Hypergraph V) :
    Disjoint (subcatA H) (subcatB H) ∧ Disjoint (subcatA H) (subcatC H) ∧
      Disjoint (subcatB H) (subcatC H) := by
  refine ⟨Set.disjoint_left.mpr fun v hA hB ↦ ?_, Set.disjoint_left.mpr fun v hA hC ↦ ?_,
    Set.disjoint_left.mpr fun v hB hC ↦ ?_⟩
  · have h1 := hA.2; have h2 := hB.2; omega
  · have h1 := hA.2; have h0 := hC.2; omega
  · have h2 := hB.2; have h0 := hC.2; omega

end Categories

section SpecialRequirements

variable {V : Type*}

/-- Section 1 special requirements for hypergraphs `H` with `|E(CatX)| = 1` and `|E(CatY)| > 0`:
1. `V(H)` is finite and every vertex lies in some hyperedge of size at least `2`;
2. Every hyperedge lies in `catXEdges` (even cardinality) or `catYEdges` (cardinality `3`);
3. `|E(CatX)| = 1` and `|E(CatY)| > 0`;
4. Each vertex of `V(CatX)` lies in at most `2` hyperedges of `E(CatY)`;
5. Each hyperedge of `E(CatY)` meets `V(CatX)` in exactly `2` vertices;
6. There exists a special vertex `S ∉ V(CatX)` contained in every hyperedge of `E(CatY)`. -/
structure IsSpecialHypergraph (H : Hypergraph V) : Prop where
  finite_vertexSet : V(H).Finite
  mem_edge_two_le_ncard : ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e ∧ 2 ≤ e.ncard
  edge_mem_catX_or_catY : ∀ e ∈ E(H), e ∈ catXEdges H ∨ e ∈ catYEdges H
  catXEdges_ncard_eq_one : (catXEdges H).ncard = 1
  catYEdges_ncard_pos : 0 < (catYEdges H).ncard
  catYDegree_le_two : ∀ v ∈ catXVerts H, catYDegree H v ≤ 2
  catY_inter_catXVerts_ncard : ∀ e ∈ catYEdges H, (e ∩ catXVerts H).ncard = 2
  exists_specialVertex : ∃ S : V, S ∉ catXVerts H ∧ ∀ e ∈ catYEdges H, S ∈ e

namespace IsSpecialHypergraph

/-- In a special hypergraph, `E(H)` is finite. -/
theorem finite_edgeSet {H : Hypergraph V} (hH : IsSpecialHypergraph H) : E(H).Finite :=
  H.finite_edgeSet_of_finite_vertexSet hH.finite_vertexSet

/-- In a special hypergraph, `catXEdges H` is finite. -/
theorem finite_catXEdges {H : Hypergraph V} (hH : IsSpecialHypergraph H) : (catXEdges H).Finite :=
  hH.finite_edgeSet.subset (catXEdges_subset_edgeSet H)

/-- In a special hypergraph, `catYEdges H` is finite. -/
theorem finite_catYEdges {H : Hypergraph V} (hH : IsSpecialHypergraph H) : (catYEdges H).Finite :=
  hH.finite_edgeSet.subset (catYEdges_subset_edgeSet H)

/-- In a special hypergraph, `catXVerts H` is finite. -/
theorem finite_catXVerts {H : Hypergraph V} (hH : IsSpecialHypergraph H) : (catXVerts H).Finite :=
  hH.finite_vertexSet.subset (catXVerts_subset_vertexSet H)

/-- In a special hypergraph, `catYVerts H` is finite. -/
theorem finite_catYVerts {H : Hypergraph V} (hH : IsSpecialHypergraph H) : (catYVerts H).Finite :=
  hH.finite_vertexSet.subset (catYVerts_subset_vertexSet H)

/-- In a special hypergraph, `catYIncEdges H v` is finite. -/
theorem finite_catYIncEdges {H : Hypergraph V} (hH : IsSpecialHypergraph H) (v : V) :
    (catYIncEdges H v).Finite :=
  hH.finite_catYEdges.subset (catYIncEdges_subset_catYEdges H v)

/-- In a special hypergraph, `catYEdges H` is nonempty. -/
theorem catYEdges_nonempty {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    (catYEdges H).Nonempty :=
  (Set.ncard_pos hH.finite_catYEdges).mp hH.catYEdges_ncard_pos

/-- Canonical unique Category X hyperedge of a special hypergraph `H`. -/
noncomputable def catXEdge {H : Hypergraph V} (_hH : IsSpecialHypergraph H) : Set V :=
  Classical.epsilon fun e ↦ e ∈ catXEdges H

/-- `catXEdge` belongs to `catXEdges H`. -/
theorem catXEdge_mem_catXEdges {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    hH.catXEdge ∈ catXEdges H := by
  have hne : (catXEdges H).Nonempty := (Set.ncard_pos hH.finite_catXEdges).mp (by
    rw [hH.catXEdges_ncard_eq_one]; omega)
  exact Classical.epsilon_spec hne

/-- `catXEdge` belongs to `E(H)`. -/
theorem catXEdge_mem_edgeSet {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    hH.catXEdge ∈ E(H) :=
  hH.catXEdge_mem_catXEdges.1

/-- `catXEdges H` is the singleton `{hH.catXEdge}`. -/
theorem catXEdges_eq_singleton {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    catXEdges H = {hH.catXEdge} := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hH.catXEdges_ncard_eq_one
  have hmem : hH.catXEdge ∈ catXEdges H := hH.catXEdge_mem_catXEdges
  rw [he, Set.mem_singleton_iff] at hmem
  rw [he, hmem]

/-- `E(H)` decomposes as `insert hH.catXEdge (catYEdges H)`. -/
theorem edgeSet_eq_insert_catXEdge {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    E(H) = insert hH.catXEdge (catYEdges H) := by
  ext e
  constructor
  · intro he
    rcases hH.edge_mem_catX_or_catY e he with hX | hY
    · rw [hH.catXEdges_eq_singleton] at hX
      exact Or.inl hX
    · exact Or.inr hY
  · rintro (rfl | hY)
    · exact hH.catXEdge_mem_edgeSet
    · exact hY.1

/-- `hH.catXEdge` does not belong to `catYEdges H`. -/
theorem catXEdge_notMem_catYEdges {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    hH.catXEdge ∉ catYEdges H :=
  Set.disjoint_left.mp (disjoint_catXEdges_catYEdges H) hH.catXEdge_mem_catXEdges

/-- In a special hypergraph, `catXVerts H` coincides with `hH.catXEdge`. -/
theorem catXVerts_eq_catXEdge {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    catXVerts H = hH.catXEdge := by
  ext v
  simp [hH.catXEdges_eq_singleton]

/-- In a special hypergraph, `|V(CatX)|` is even. -/
theorem even_catXVerts_ncard {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    Even (catXVerts H).ncard := by
  rw [hH.catXVerts_eq_catXEdge]
  exact hH.catXEdge_mem_catXEdges.2.2

/-- In a special hypergraph, `|V(CatX)| ≥ 2` (since every `catY` edge meets `V(CatX)` in `2`). -/
theorem two_le_catXVerts_ncard {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    2 ≤ (catXVerts H).ncard := by
  obtain ⟨e, he⟩ := hH.catYEdges_nonempty
  have hsub : e ∩ catXVerts H ⊆ catXVerts H := Set.inter_subset_right
  calc
    2 = (e ∩ catXVerts H).ncard := (hH.catY_inter_catXVerts_ncard e he).symm
    _ ≤ (catXVerts H).ncard := Set.ncard_le_ncard hsub hH.finite_catXVerts

/-- Canonical special vertex `S` of a special hypergraph `H`. -/
noncomputable def specialVertex {H : Hypergraph V} (hH : IsSpecialHypergraph H) : V :=
  Classical.choose hH.exists_specialVertex

/-- `hH.specialVertex` does not lie in `catXVerts H`. -/
theorem specialVertex_notMem_catXVerts {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    hH.specialVertex ∉ catXVerts H :=
  (Classical.choose_spec hH.exists_specialVertex).1

/-- `hH.specialVertex` belongs to every hyperedge of `catYEdges H`. -/
theorem specialVertex_mem_catYEdge {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    {e : Set V} (he : e ∈ catYEdges H) : hH.specialVertex ∈ e :=
  (Classical.choose_spec hH.exists_specialVertex).2 e he

/-- `hH.specialVertex` belongs to `catYVerts H`. -/
theorem specialVertex_mem_catYVerts {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    hH.specialVertex ∈ catYVerts H := by
  obtain ⟨e, he⟩ := hH.catYEdges_nonempty
  exact mem_catYVerts_iff.mpr ⟨e, he, hH.specialVertex_mem_catYEdge he⟩

/-- `hH.specialVertex` belongs to `V(H)`. -/
theorem specialVertex_mem_vertexSet {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    hH.specialVertex ∈ V(H) :=
  catYVerts_subset_vertexSet H hH.specialVertex_mem_catYVerts

/-- Uniqueness of the special vertex `S`: every `e ∈ catYEdges H` has `e \ V(CatX) = {S}`. -/
theorem catYEdge_sdiff_catXVerts_eq_singleton {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    {e : Set V} (he : e ∈ catYEdges H) :
    e \ catXVerts H = {hH.specialVertex} := by
  have hefin : e.Finite := he.2.1
  have hnc : (e \ catXVerts H).ncard = 1 := by
    have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard e (catXVerts H) hefin
    rw [hH.catY_inter_catXVerts_ncard e he, he.2.2] at hadd
    omega
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
  have hS : hH.specialVertex ∈ e \ catXVerts H :=
    ⟨hH.specialVertex_mem_catYEdge he, hH.specialVertex_notMem_catXVerts⟩
  rw [hx, Set.mem_singleton_iff] at hS
  rw [hx, hS]

/-- There is a unique special vertex `S ∈ V(CatY) \ V(CatX)` lying in every Category Y edge. -/
theorem existsUnique_specialVertex {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    ∃! S : V, S ∈ catYVerts H ∧ S ∉ catXVerts H ∧ ∀ e ∈ catYEdges H, S ∈ e := by
  refine ⟨hH.specialVertex,
    ⟨hH.specialVertex_mem_catYVerts, hH.specialVertex_notMem_catXVerts,
      fun _ he ↦ hH.specialVertex_mem_catYEdge he⟩, ?_⟩
  rintro S ⟨-, hSnX, hSe⟩
  obtain ⟨e, he⟩ := hH.catYEdges_nonempty
  have hmem : S ∈ e \ catXVerts H := ⟨hSe e he, hSnX⟩
  rw [hH.catYEdge_sdiff_catXVerts_eq_singleton he, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Every vertex of `V(H)` is either `hH.specialVertex` or in `catXVerts H`. -/
theorem vertexSet_eq_insert_specialVertex {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    V(H) = insert hH.specialVertex (catXVerts H) := by
  ext v
  constructor
  · intro hv
    by_cases hvX : v ∈ catXVerts H
    · exact Or.inr hvX
    · obtain ⟨e, he, hve, -⟩ := hH.mem_edge_two_le_ncard v hv
      rcases hH.edge_mem_catX_or_catY e he with hX | hY
      · exact False.elim (hvX (mem_catXVerts_iff.mpr ⟨e, hX, hve⟩))
      · have hmem : v ∈ e \ catXVerts H := ⟨hve, hvX⟩
        rw [hH.catYEdge_sdiff_catXVerts_eq_singleton hY, Set.mem_singleton_iff] at hmem
        exact Or.inl hmem
  · rintro (rfl | hvX)
    · exact hH.specialVertex_mem_vertexSet
    · exact catXVerts_subset_vertexSet H hvX

/-- Every vertex of `V(CatY)` is either `hH.specialVertex` or in `V(CatX)`. -/
theorem catYVerts_subset_insert_catXVerts {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    catYVerts H ⊆ insert hH.specialVertex (catXVerts H) := by
  rw [← hH.vertexSet_eq_insert_specialVertex]
  exact catYVerts_subset_vertexSet H

/-- Every vertex of `V(CatY)` lies in `{S} ∪ subcatA H ∪ subcatB H`. -/
theorem catYVerts_eq_insert_subcatA_union_subcatB {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    catYVerts H = insert hH.specialVertex (subcatA H ∪ subcatB H) := by
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := mem_catYVerts_iff.mp hv
    by_cases hvX : v ∈ catXVerts H
    · refine Or.inr ?_
      have hpos : 0 < catYDegree H v :=
        (Set.ncard_pos (hH.finite_catYIncEdges v)).mpr ⟨e, he, hve⟩
      have hle : catYDegree H v ≤ 2 := hH.catYDegree_le_two v hvX
      rcases (show catYDegree H v = 1 ∨ catYDegree H v = 2 by omega) with h1 | h2
      · exact Or.inl ⟨hvX, h1⟩
      · exact Or.inr ⟨hvX, h2⟩
    · have hmem : v ∈ e \ catXVerts H := ⟨hve, hvX⟩
      rw [hH.catYEdge_sdiff_catXVerts_eq_singleton he, Set.mem_singleton_iff] at hmem
      exact Or.inl hmem
  · rintro (rfl | ⟨hvX, h1⟩ | ⟨hvX, h2⟩)
    · exact hH.specialVertex_mem_catYVerts
    · have hpos : 0 < (catYIncEdges H v).ncard := by rw [← catYDegree_def, h1]; omega
      obtain ⟨e, he, hve⟩ := (Set.ncard_pos (hH.finite_catYIncEdges v)).mp hpos
      exact mem_catYVerts_iff.mpr ⟨e, he, hve⟩
    · have hpos : 0 < (catYIncEdges H v).ncard := by rw [← catYDegree_def, h2]; omega
      obtain ⟨e, he, hve⟩ := (Set.ncard_pos (hH.finite_catYIncEdges v)).mp hpos
      exact mem_catYVerts_iff.mpr ⟨e, he, hve⟩

/-- `H.order = (catXVerts H).ncard + 1`. -/
theorem order_eq_catXVerts_ncard_add_one {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    H.order = (catXVerts H).ncard + 1 := by
  rw [Hypergraph.order_def, hH.vertexSet_eq_insert_specialVertex,
    Set.ncard_insert_of_notMem hH.specialVertex_notMem_catXVerts hH.finite_catXVerts]

/-- Every special hypergraph has odd vertex order. -/
theorem odd_order {H : Hypergraph V} (hH : IsSpecialHypergraph H) : Odd H.order := by
  rw [hH.order_eq_catXVerts_ncard_add_one]
  exact hH.even_catXVerts_ncard.add_one

/-- `H.size = (catYEdges H).ncard + 1`. -/
theorem size_eq_catYEdges_ncard_add_one {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    H.size = (catYEdges H).ncard + 1 := by
  rw [Hypergraph.size_def, hH.edgeSet_eq_insert_catXEdge,
    Set.ncard_insert_of_notMem hH.catXEdge_notMem_catYEdges hH.finite_catYEdges]

/-- For every `v ∈ V(CatX)`, `H.degree v = catYDegree H v + 1`. -/
theorem degree_eq_catYDegree_add_one {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    {v : V} (hv : v ∈ catXVerts H) :
    H.degree v = catYDegree H v + 1 := by
  have heqv : H.incEdges v = insert hH.catXEdge (catYIncEdges H v) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, hH.edgeSet_eq_insert_catXEdge,
      Set.mem_insert_iff, mem_catYIncEdges_iff]
    constructor
    · rintro ⟨rfl | hY, hve⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hY, hve⟩
    · rintro (rfl | ⟨hY, hve⟩)
      · refine ⟨Or.inl rfl, ?_⟩
        rw [← hH.catXVerts_eq_catXEdge]
        exact hv
      · exact ⟨Or.inr hY, hve⟩
  have hnot : hH.catXEdge ∉ catYIncEdges H v :=
    fun h ↦ hH.catXEdge_notMem_catYEdges h.1
  rw [Hypergraph.degree_def, heqv,
    Set.ncard_insert_of_notMem hnot (hH.finite_catYIncEdges v), catYDegree_def]

/-- `V(CatX)` is the disjoint union of subcategories `A`, `B`, and `C`. -/
theorem catXVerts_eq_subcatA_union_subcatB_union_subcatC {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) :
    catXVerts H = subcatA H ∪ subcatB H ∪ subcatC H := by
  ext v
  constructor
  · intro hv
    have hle : catYDegree H v ≤ 2 := hH.catYDegree_le_two v hv
    rcases (show catYDegree H v = 1 ∨ catYDegree H v = 2 ∨ catYDegree H v = 0 by omega) with
      h1 | h2 | h0
    · exact Or.inl (Or.inl ⟨hv, h1⟩)
    · exact Or.inl (Or.inr ⟨hv, h2⟩)
    · exact Or.inr ⟨hv, h0⟩
  · rintro ((⟨hv, -⟩ | ⟨hv, -⟩) | ⟨hv, -⟩) <;> exact hv

/-- Cardinality of `V(CatX)` equals `|A| + |B| + |C|`. -/
theorem catXVerts_ncard_eq_subcat_sum {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    (catXVerts H).ncard = (subcatA H).ncard + (subcatB H).ncard + (subcatC H).ncard := by
  have hA : (subcatA H).Finite := hH.finite_catXVerts.subset (subcatA_subset_catXVerts H)
  have hB : (subcatB H).Finite := hH.finite_catXVerts.subset (subcatB_subset_catXVerts H)
  have hC : (subcatC H).Finite := hH.finite_catXVerts.subset (subcatC_subset_catXVerts H)
  have hdisj := subcat_pairwise_disjoint H
  have hdisjAB_C : Disjoint (subcatA H ∪ subcatB H) (subcatC H) :=
    Set.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2⟩
  rw [hH.catXVerts_eq_subcatA_union_subcatB_union_subcatC,
    Set.ncard_union_eq hdisjAB_C (hA.union hB) hC,
    Set.ncard_union_eq hdisj.1 hA hB]

/-- **Double-counting identity** for special hypergraphs:
`|A| + 2|B| = 2|E(CatY)|`. -/
theorem subcatA_ncard_add_two_mul_subcatB_ncard {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) :
    (subcatA H).ncard + 2 * (subcatB H).ncard = 2 * (catYEdges H).ncard := by
  classical
  let sX := hH.finite_catXVerts.toFinset
  let sY := hH.finite_catYEdges.toFinset
  have hswap :
      (∑ v ∈ sX, ∑ e ∈ sY, if v ∈ e then (1 : ℕ) else 0) =
        ∑ e ∈ sY, ∑ v ∈ sX, if v ∈ e then (1 : ℕ) else 0 :=
    Finset.sum_comm
  have hlhs_deg :
      (∑ v ∈ sX, ∑ e ∈ sY, if v ∈ e then (1 : ℕ) else 0) =
        ∑ v ∈ sX, catYDegree H v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [catYDegree_def, Set.ncard_eq_toFinset_card _ (hH.finite_catYIncEdges v)]
    have hfilt : (hH.finite_catYIncEdges v).toFinset = sY.filter (v ∈ ·) := by
      ext e
      simp [sY, mem_catYIncEdges_iff]
    rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hrhs_edges :
      (∑ e ∈ sY, ∑ v ∈ sX, if v ∈ e then (1 : ℕ) else 0) = 2 * (catYEdges H).ncard := by
    have hterm : ∀ e ∈ sY, (∑ v ∈ sX, if v ∈ e then (1 : ℕ) else 0) = 2 := by
      intro e he
      have heY : e ∈ catYEdges H := (Set.Finite.mem_toFinset hH.finite_catYEdges).mp he
      have hfin_int : (e ∩ catXVerts H).Finite := heY.2.1.inter_of_left _
      have hfilt : hfin_int.toFinset = sX.filter (· ∈ e) := by
        ext v
        simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_filter, sX]
        exact and_comm
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← hfilt,
        ← Set.ncard_eq_toFinset_card _ hfin_int, hH.catY_inter_catXVerts_ncard e heY]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hH.finite_catYEdges, mul_comm]
  have hpoint :
      (∑ v ∈ sX, catYDegree H v) = (subcatA H).ncard + 2 * (subcatB H).ncard := by
    have hsummand : ∀ v ∈ sX,
        catYDegree H v =
          (if catYDegree H v = 1 then 1 else 0) + 2 * (if catYDegree H v = 2 then 1 else 0) := by
      intro v hv
      have hvX : v ∈ catXVerts H := (Set.Finite.mem_toFinset hH.finite_catXVerts).mp hv
      have hle := hH.catYDegree_le_two v hvX
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hsummand, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA_fin : (subcatA H).Finite := hH.finite_catXVerts.subset (subcatA_subset_catXVerts H)
    have hB_fin : (subcatB H).Finite := hH.finite_catXVerts.subset (subcatB_subset_catXVerts H)
    have hA_eq :
        (∑ v ∈ sX, if catYDegree H v = 1 then (1 : ℕ) else 0) = (subcatA H).ncard := by
      have hfilt : hA_fin.toFinset = sX.filter (catYDegree H · = 1) := by
        ext v
        simp [sX, mem_subcatA_iff]
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← hfilt,
        Set.ncard_eq_toFinset_card _ hA_fin]
    have hB_eq :
        (∑ v ∈ sX, if catYDegree H v = 2 then (1 : ℕ) else 0) = (subcatB H).ncard := by
      have hfilt : hB_fin.toFinset = sX.filter (catYDegree H · = 2) := by
        ext v
        simp [sX, mem_subcatB_iff]
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← hfilt,
        Set.ncard_eq_toFinset_card _ hB_fin]
    rw [hA_eq, hB_eq]
  omega

/-- For every special hypergraph, `|subcatA H|` is even. -/
theorem even_subcatA_ncard {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    Even (subcatA H).ncard := by
  have h := hH.subcatA_ncard_add_two_mul_subcatB_ncard
  refine ⟨(catYEdges H).ncard - (subcatB H).ncard, ?_⟩
  omega

/-- For every special hypergraph, `subcatA H` and `subcatB H` cannot both be empty. -/
theorem subcatA_nonempty_or_subcatB_nonempty {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    (subcatA H).Nonempty ∨ (subcatB H).Nonempty := by
  by_contra hboth
  push Not at hboth
  have hA0 : (subcatA H).ncard = 0 := by rw [hboth.1, Set.ncard_empty]
  have hB0 : (subcatB H).ncard = 0 := by rw [hboth.2, Set.ncard_empty]
  have hdc := hH.subcatA_ncard_add_two_mul_subcatB_ncard
  have hpos := hH.catYEdges_ncard_pos
  omega

end IsSpecialHypergraph

end SpecialRequirements

section Groups

variable {V : Type*}

/-- Group I: special hypergraphs whose `V(CatX)` vertices all lie in subcategory `A`
(`A ≠ ∅`, `B = ∅`, `C = ∅`). -/
def IsGroupI (H : Hypergraph V) : Prop :=
  (subcatA H).Nonempty ∧ subcatB H = ∅ ∧ subcatC H = ∅

/-- Group II: special hypergraphs whose `V(CatX)` vertices all lie in subcategory `B`
(`A = ∅`, `B ≠ ∅`, `C = ∅`). -/
def IsGroupII (H : Hypergraph V) : Prop :=
  subcatA H = ∅ ∧ (subcatB H).Nonempty ∧ subcatC H = ∅

/-- Group III: special hypergraphs with nonempty subcategories `A` and `B`, and `C = ∅`. -/
def IsGroupIII (H : Hypergraph V) : Prop :=
  (subcatA H).Nonempty ∧ (subcatB H).Nonempty ∧ subcatC H = ∅

/-- Group IV: special hypergraphs with nonempty subcategories `A` and `C`, and `B = ∅`. -/
def IsGroupIV (H : Hypergraph V) : Prop :=
  (subcatA H).Nonempty ∧ subcatB H = ∅ ∧ (subcatC H).Nonempty

/-- Group V: special hypergraphs where all three subcategories `A`, `B`, and `C` are nonempty. -/
def IsGroupV (H : Hypergraph V) : Prop :=
  (subcatA H).Nonempty ∧ (subcatB H).Nonempty ∧ (subcatC H).Nonempty

/-- Group VI (omitted in Section 2 of the source paper): special hypergraphs with `A = ∅` and
both `B` and `C` nonempty. -/
def IsGroupVI (H : Hypergraph V) : Prop :=
  subcatA H = ∅ ∧ (subcatB H).Nonempty ∧ (subcatC H).Nonempty

/-- Definitional unfolding of `IsGroupI`. -/
lemma isGroupI_def (H : Hypergraph V) :
    IsGroupI H ↔ (subcatA H).Nonempty ∧ subcatB H = ∅ ∧ subcatC H = ∅ := Iff.rfl

/-- Definitional unfolding of `IsGroupII`. -/
lemma isGroupII_def (H : Hypergraph V) :
    IsGroupII H ↔ subcatA H = ∅ ∧ (subcatB H).Nonempty ∧ subcatC H = ∅ := Iff.rfl

/-- Definitional unfolding of `IsGroupIII`. -/
lemma isGroupIII_def (H : Hypergraph V) :
    IsGroupIII H ↔ (subcatA H).Nonempty ∧ (subcatB H).Nonempty ∧ subcatC H = ∅ := Iff.rfl

/-- Definitional unfolding of `IsGroupIV`. -/
lemma isGroupIV_def (H : Hypergraph V) :
    IsGroupIV H ↔ (subcatA H).Nonempty ∧ subcatB H = ∅ ∧ (subcatC H).Nonempty := Iff.rfl

/-- Definitional unfolding of `IsGroupV`. -/
lemma isGroupV_def (H : Hypergraph V) :
    IsGroupV H ↔ (subcatA H).Nonempty ∧ (subcatB H).Nonempty ∧ (subcatC H).Nonempty := Iff.rfl

/-- Definitional unfolding of `IsGroupVI`. -/
lemma isGroupVI_def (H : Hypergraph V) :
    IsGroupVI H ↔ subcatA H = ∅ ∧ (subcatB H).Nonempty ∧ (subcatC H).Nonempty := Iff.rfl

/-- Equivalence between `IsGroupI H` and `catXVerts H ⊆ subcatA H` for special hypergraphs. -/
theorem isGroupI_iff_catXVerts_subset_subcatA {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    IsGroupI H ↔ catXVerts H ⊆ subcatA H := by
  constructor
  · rintro ⟨-, hB, hC⟩ v hv
    rw [hH.catXVerts_eq_subcatA_union_subcatB_union_subcatC, hB, hC,
      Set.union_empty, Set.union_empty] at hv
    exact hv
  · intro hsub
    have hdisj := subcat_pairwise_disjoint H
    have hne : (subcatA H).Nonempty := by
      have hpos : 0 < (catXVerts H).ncard := by have := hH.two_le_catXVerts_ncard; omega
      obtain ⟨v, hv⟩ := (Set.ncard_pos hH.finite_catXVerts).mp hpos
      exact ⟨v, hsub hv⟩
    refine ⟨hne, Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_⟩
    · exact Set.disjoint_left.mp hdisj.1 (hsub (subcatB_subset_catXVerts H hv)) hv
    · exact Set.disjoint_left.mp hdisj.2.1 (hsub (subcatC_subset_catXVerts H hv)) hv

/-- Equivalence between `IsGroupII H` and `catXVerts H ⊆ subcatB H` for special hypergraphs. -/
theorem isGroupII_iff_catXVerts_subset_subcatB {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    IsGroupII H ↔ catXVerts H ⊆ subcatB H := by
  constructor
  · rintro ⟨hA, -, hC⟩ v hv
    rw [hH.catXVerts_eq_subcatA_union_subcatB_union_subcatC, hA, hC,
      Set.empty_union, Set.union_empty] at hv
    exact hv
  · intro hsub
    have hdisj := subcat_pairwise_disjoint H
    have hne : (subcatB H).Nonempty := by
      have hpos : 0 < (catXVerts H).ncard := by have := hH.two_le_catXVerts_ncard; omega
      obtain ⟨v, hv⟩ := (Set.ncard_pos hH.finite_catXVerts).mp hpos
      exact ⟨v, hsub hv⟩
    refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_, hne,
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_⟩
    · exact Set.disjoint_left.mp hdisj.1 hv (hsub (subcatA_subset_catXVerts H hv))
    · exact Set.disjoint_left.mp hdisj.2.2 (hsub (subcatC_subset_catXVerts H hv)) hv

/-- Any special hypergraph belongs to one of the six groups `IsGroupI` .. `IsGroupVI`. -/
theorem isSpecialHypergraph_mem_six_groups {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    IsGroupI H ∨ IsGroupII H ∨ IsGroupIII H ∨ IsGroupIV H ∨ IsGroupV H ∨ IsGroupVI H := by
  by_cases hA : (subcatA H).Nonempty <;>
    by_cases hB : (subcatB H).Nonempty <;>
    by_cases hC : (subcatC H).Nonempty
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, hB, hC⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨hA, hB, Set.not_nonempty_iff_eq_empty.mp hC⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, Set.not_nonempty_iff_eq_empty.mp hB, hC⟩)))
  · exact Or.inl ⟨hA, Set.not_nonempty_iff_eq_empty.mp hB, Set.not_nonempty_iff_eq_empty.mp hC⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨Set.not_nonempty_iff_eq_empty.mp hA, hB, hC⟩))))
  · exact Or.inr (Or.inl
      ⟨Set.not_nonempty_iff_eq_empty.mp hA, hB, Set.not_nonempty_iff_eq_empty.mp hC⟩)
  · exfalso
    rcases hH.subcatA_nonempty_or_subcatB_nonempty with h | h <;> contradiction
  · exfalso
    rcases hH.subcatA_nonempty_or_subcatB_nonempty with h | h <;> contradiction

end Groups

section MoveTransitions

variable {V : Type*}

/-- Deleting the special vertex `S` removes all Category Y edges and leaves `{hH.catXEdge}`. -/
theorem induce_sdiff_specialVertex_edgeSet {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    E(H.induce (V(H) \ {hH.specialVertex})) = {hH.catXEdge} := by
  ext e
  simp only [Hypergraph.mem_induce_edgeSet_iff, hH.edgeSet_eq_insert_catXEdge,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | hY, hsub⟩
    · rfl
    · exact False.elim ((hsub (hH.specialVertex_mem_catYEdge hY)).2 rfl)
  · rintro rfl
    refine ⟨Or.inl rfl, fun v hv ↦ ⟨?_, fun heq ↦ ?_⟩⟩
    · exact H.mem_vertexSet_of_mem_edgeSet hH.catXEdge_mem_edgeSet hv
    · have hvX : v ∈ catXVerts H := by rw [hH.catXVerts_eq_catXEdge]; exact hv
      exact hH.specialVertex_notMem_catXVerts (heq ▸ hvX)

/-- Deleting the special vertex `S` always yields Take-Away Grundy value `2`. -/
theorem induce_sdiff_specialVertex_takeAwayGrundy {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    (H.induce (V(H) \ {hH.specialVertex})).takeAwayGrundy = 2 := by
  have hV' : V(H.induce (V(H) \ {hH.specialVertex})).Finite := by
    simpa [Hypergraph.induce_vertexSet] using hH.finite_vertexSet.sdiff
  have hne : hH.catXEdge.Nonempty := by
    obtain ⟨v, hv⟩ := (Set.ncard_pos hH.finite_catXVerts).mp
      (by have := hH.two_le_catXVerts_ncard; omega)
    rw [hH.catXVerts_eq_catXEdge] at hv
    exact ⟨v, hv⟩
  have heven_edge : Even hH.catXEdge.ncard := hH.catXEdge_mem_catXEdges.2.2
  have hord : (H.induce (V(H) \ {hH.specialVertex})).order = (catXVerts H).ncard := by
    rw [Hypergraph.order_def, Hypergraph.induce_vertexSet, Set.inter_eq_right.mpr Set.sdiff_subset,
      Set.ncard_sdiff_singleton_of_mem hH.specialVertex_mem_vertexSet,
      ← Hypergraph.order_def, hH.order_eq_catXVerts_ncard_add_one]
    omega
  have heven_ord : Even (H.induce (V(H) \ {hH.specialVertex})).order := by
    rw [hord]
    exact hH.even_catXVerts_ncard
  exact Hypergraph.takeAwayGrundy_singleton_even_even hV' hne
    (induce_sdiff_specialVertex_edgeSet hH) heven_edge heven_ord

/-- Deleting any vertex `v ∈ V(CatX)` leaves an oddly uniform hypergraph (`3`-edges only) of
even order and size `(catYEdges H).ncard - catYDegree H v`. -/
theorem induce_sdiff_catXVert_takeAwayGrundy {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    {v : V} (hv : v ∈ catXVerts H) :
    (H.induce (V(H) \ {v})).takeAwayGrundy =
      2 * (((catYEdges H).ncard - catYDegree H v) % 2) +
        ((catXVerts H).ncard + ((catYEdges H).ncard - catYDegree H v)) % 2 := by
  have hvV : v ∈ V(H) := catXVerts_subset_vertexSet H hv
  have hV' : V(H.induce (V(H) \ {v})).Finite := by
    simpa [Hypergraph.induce_vertexSet] using hH.finite_vertexSet.sdiff
  have hodd' : ∀ e ∈ E(H.induce (V(H) \ {v})), Odd e.ncard := by
    intro e he
    rw [Hypergraph.mem_induce_edgeSet_iff, hH.edgeSet_eq_insert_catXEdge] at he
    rcases he with ⟨rfl | hY, hsub⟩
    · have hvv : v ∈ hH.catXEdge := by rw [← hH.catXVerts_eq_catXEdge]; exact hv
      exact False.elim ((hsub hvv).2 rfl)
    · rw [hY.2.2]
      exact ⟨1, rfl⟩
  have hord : (H.induce (V(H) \ {v})).order = (catXVerts H).ncard := by
    rw [Hypergraph.order_def, Hypergraph.induce_vertexSet, Set.inter_eq_right.mpr Set.sdiff_subset,
      Set.ncard_sdiff_singleton_of_mem hvV, ← Hypergraph.order_def,
      hH.order_eq_catXVerts_ncard_add_one]
    omega
  have hE' : E(H.induce (V(H) \ {v})) = catYEdges H \ catYIncEdges H v := by
    ext e
    simp only [Hypergraph.mem_induce_edgeSet_iff, hH.edgeSet_eq_insert_catXEdge,
      Set.mem_insert_iff, Set.mem_sdiff, mem_catYIncEdges_iff]
    constructor
    · rintro ⟨rfl | hY, hsub⟩
      · have hvv : v ∈ hH.catXEdge := by rw [← hH.catXVerts_eq_catXEdge]; exact hv
        exact False.elim ((hsub hvv).2 rfl)
      · exact ⟨hY, fun ⟨_, hve⟩ ↦ (hsub hve).2 rfl⟩
    · rintro ⟨hY, hnot⟩
      refine ⟨Or.inr hY, fun x hx ↦ ⟨H.mem_vertexSet_of_mem_edgeSet hY.1 hx, fun hxv ↦ ?_⟩⟩
      exact hnot ⟨hY, hxv ▸ hx⟩
  have hsize : (H.induce (V(H) \ {v})).size = (catYEdges H).ncard - catYDegree H v := by
    rw [Hypergraph.size_def, hE',
      Set.ncard_sdiff (catYIncEdges_subset_catYEdges H v) (hH.finite_catYIncEdges v),
      catYDegree_def]
  rw [Hypergraph.takeAwayGrundy_of_forall_odd_ncard hV' hodd', hord, hsize]

/-- Deleting the Category X hyperedge leaves `(V(H), catYEdges H)`, an oddly uniform hypergraph
of odd order `H.order` and size `(catYEdges H).ncard`. -/
theorem spanningSub_sdiff_catXEdge_takeAwayGrundy {H : Hypergraph V} (hH : IsSpecialHypergraph H) :
    (H.spanningSub (E(H) \ {hH.catXEdge})).takeAwayGrundy =
      2 * ((catYEdges H).ncard % 2) + (H.order + (catYEdges H).ncard) % 2 := by
  have hV' : V(H.spanningSub (E(H) \ {hH.catXEdge})).Finite := by
    simpa [Hypergraph.spanningSub_vertexSet] using hH.finite_vertexSet
  have hE' : E(H.spanningSub (E(H) \ {hH.catXEdge})) = catYEdges H := by
    ext e
    simp only [Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      hH.edgeSet_eq_insert_catXEdge, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨-, hne⟩, rfl | hY⟩
      · exact False.elim (hne rfl)
      · exact hY
    · intro hY
      refine ⟨⟨Or.inr hY, fun heq ↦ ?_⟩, Or.inr hY⟩
      exact hH.catXEdge_notMem_catYEdges (heq ▸ hY)
  have hodd' : ∀ e ∈ E(H.spanningSub (E(H) \ {hH.catXEdge})), Odd e.ncard := by
    intro e he
    rw [hE'] at he
    rw [he.2.2]
    exact ⟨1, rfl⟩
  have hord : (H.spanningSub (E(H) \ {hH.catXEdge})).order = H.order := rfl
  have hsize : (H.spanningSub (E(H) \ {hH.catXEdge})).size = (catYEdges H).ncard := by
    rw [Hypergraph.size_def, hE']
  rw [Hypergraph.takeAwayGrundy_of_forall_odd_ncard hV' hodd', hord, hsize]

/-- When `H` has a single Category Y hyperedge `eY`, deleting `eY` leaves `{hH.catXEdge}` on
`V(H)` (odd order), giving Take-Away Grundy value `3`. -/
theorem spanningSub_sdiff_catYEdge_singleton_takeAwayGrundy {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) (h1 : (catYEdges H).ncard = 1) {eY : Set V}
    (heY : eY ∈ catYEdges H) :
    (H.spanningSub (E(H) \ {eY})).takeAwayGrundy = 3 := by
  obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp h1
  have hYsing : catYEdges H = {eY} := by
    have hmem : eY ∈ catYEdges H := heY
    rw [he₀, Set.mem_singleton_iff] at hmem
    rw [he₀, hmem]
  have hV' : V(H.spanningSub (E(H) \ {eY})).Finite := by
    simpa [Hypergraph.spanningSub_vertexSet] using hH.finite_vertexSet
  have hne : hH.catXEdge.Nonempty := by
    obtain ⟨v, hv⟩ := (Set.ncard_pos hH.finite_catXVerts).mp
      (by have := hH.two_le_catXVerts_ncard; omega)
    rw [hH.catXVerts_eq_catXEdge] at hv
    exact ⟨v, hv⟩
  have hE' : E(H.spanningSub (E(H) \ {eY})) = {hH.catXEdge} := by
    ext e
    simp only [Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      hH.edgeSet_eq_insert_catXEdge, Set.mem_insert_iff, hYsing]
    constructor
    · rintro ⟨⟨-, hne'⟩, rfl | rfl⟩
      · rfl
      · exact False.elim (hne' rfl)
    · rintro rfl
      refine ⟨⟨Or.inl rfl, fun heq ↦ ?_⟩, Or.inl rfl⟩
      exact hH.catXEdge_notMem_catYEdges (heq ▸ heY)
  have heven_edge : Even hH.catXEdge.ncard := hH.catXEdge_mem_catXEdges.2.2
  have hodd_ord : Odd (H.spanningSub (E(H) \ {eY})).order := hH.odd_order
  exact Hypergraph.takeAwayGrundy_singleton_even_odd hV' hne hE' heven_edge hodd_ord

section CatYEdgeDeletion

/-- Deleting a Category Y edge preserves `catXEdges`. -/
theorem spanningSub_sdiff_catYEdge_catXEdges {H : Hypergraph V}
    {eY : Set V} (heY : eY ∈ catYEdges H) :
    catXEdges (H.spanningSub (E(H) \ {eY})) = catXEdges H := by
  ext e
  simp only [mem_catXEdges_iff, Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, he⟩, hfin, hev⟩
    exact ⟨he, hfin, hev⟩
  · rintro ⟨he, hfin, hev⟩
    refine ⟨⟨⟨he, fun heq ↦ ?_⟩, he⟩, hfin, hev⟩
    subst heq
    obtain ⟨k, hk⟩ := hev
    have h3 : e.ncard = 3 := heY.2.2
    omega

/-- Deleting a Category Y edge removes exactly that edge from `catYEdges`. -/
theorem spanningSub_sdiff_catYEdge_catYEdges {H : Hypergraph V}
    {eY : Set V} :
    catYEdges (H.spanningSub (E(H) \ {eY})) = catYEdges H \ {eY} := by
  ext e
  simp only [mem_catYEdges_iff, Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  tauto

/-- Deleting a Category Y edge preserves `catXVerts`. -/
theorem spanningSub_sdiff_catYEdge_catXVerts {H : Hypergraph V}
    {eY : Set V} (heY : eY ∈ catYEdges H) :
    catXVerts (H.spanningSub (E(H) \ {eY})) = catXVerts H := by
  simp [catXVerts_def, spanningSub_sdiff_catYEdge_catXEdges heY]

/-- Deleting a Category Y hyperedge `eY` when `|E(CatY)| ≥ 2` preserves `IsSpecialHypergraph`. -/
theorem spanningSub_sdiff_catYEdge_isSpecial {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    (hge : 2 ≤ (catYEdges H).ncard) {eY : Set V} (heY : eY ∈ catYEdges H) :
    IsSpecialHypergraph (H.spanningSub (E(H) \ {eY})) := by
  let H' := H.spanningSub (E(H) \ {eY})
  have hXeq : catXEdges H' = catXEdges H := spanningSub_sdiff_catYEdge_catXEdges heY
  have hYeq : catYEdges H' = catYEdges H \ {eY} := spanningSub_sdiff_catYEdge_catYEdges
  have hXVeq : catXVerts H' = catXVerts H := spanningSub_sdiff_catYEdge_catXVerts heY
  have hYpos : 0 < (catYEdges H').ncard := by
    rw [hYeq, Set.ncard_sdiff_singleton_of_mem heY]
    omega
  obtain ⟨e₁, he₁⟩ := (Set.ncard_pos (hH.finite_catYEdges.subset
    (by rw [hYeq]; exact Set.sdiff_subset))).mp hYpos
  refine
    { finite_vertexSet := by simpa [Hypergraph.spanningSub_vertexSet] using hH.finite_vertexSet
      mem_edge_two_le_ncard := fun v hv ↦ ?_
      edge_mem_catX_or_catY := fun e he ↦ ?_
      catXEdges_ncard_eq_one := by rw [hXeq]; exact hH.catXEdges_ncard_eq_one
      catYEdges_ncard_pos := hYpos
      catYDegree_le_two := fun v hv ↦ ?_
      catY_inter_catXVerts_ncard := fun e he ↦ ?_
      exists_specialVertex := ?_ }
  · by_cases hvX : v ∈ catXVerts H
    · refine ⟨hH.catXEdge, ?_, ?_, ?_⟩
      · simp only [Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨⟨hH.catXEdge_mem_edgeSet, fun heq ↦ hH.catXEdge_notMem_catYEdges (heq ▸ heY)⟩,
          hH.catXEdge_mem_edgeSet⟩
      · rw [← hH.catXVerts_eq_catXEdge]; exact hvX
      · rw [← hH.catXVerts_eq_catXEdge]; exact hH.two_le_catXVerts_ncard
    · rw [Hypergraph.spanningSub_vertexSet, hH.vertexSet_eq_insert_specialVertex,
        Set.mem_insert_iff] at hv
      rcases hv with rfl | hvX'
      · have he₁Y : e₁ ∈ catYEdges H := (hYeq ▸ he₁).1
        refine ⟨e₁, ?_, hH.specialVertex_mem_catYEdge he₁Y, by rw [he₁Y.2.2]; omega⟩
        rw [hYeq] at he₁
        exact ⟨⟨he₁.1.1, he₁.2⟩, he₁.1.1⟩
      · exact False.elim (hvX hvX')
  · rw [Hypergraph.mem_spanningSub_edgeSet_iff] at he
    rcases hH.edge_mem_catX_or_catY e he.2 with hX | hY
    · exact Or.inl (hXeq ▸ hX)
    · rw [hYeq]
      exact Or.inr ⟨hY, he.1.2⟩
  · rw [hXVeq] at hv
    have hsub : catYIncEdges H' v ⊆ catYIncEdges H v := by
      intro e he
      rw [mem_catYIncEdges_iff, hYeq] at he
      exact ⟨he.1.1, he.2⟩
    calc
      catYDegree H' v = (catYIncEdges H' v).ncard := rfl
      _ ≤ (catYIncEdges H v).ncard := Set.ncard_le_ncard hsub (hH.finite_catYIncEdges v)
      _ ≤ 2 := hH.catYDegree_le_two v hv
  · rw [hYeq] at he
    rw [hXVeq]
    exact hH.catY_inter_catXVerts_ncard e he.1
  · refine ⟨hH.specialVertex, ?_, fun e he ↦ ?_⟩
    · rw [hXVeq]; exact hH.specialVertex_notMem_catXVerts
    · rw [hYeq] at he
      exact hH.specialVertex_mem_catYEdge he.1

/-- Deleting `eY ∈ catYEdges H` decreases `|(catYEdges H)|` by `1`. -/
theorem spanningSub_sdiff_catYEdge_catYEdges_ncard
    {H : Hypergraph V} {eY : Set V} (heY : eY ∈ catYEdges H) :
    (catYEdges (H.spanningSub (E(H) \ {eY}))).ncard = (catYEdges H).ncard - 1 := by
  rw [spanningSub_sdiff_catYEdge_catYEdges, Set.ncard_sdiff_singleton_of_mem heY]

/-- Deleting `eY ∈ catYEdges H` reduces the Category Y degree of every `v ∈ eY` by `1`. -/
theorem spanningSub_sdiff_catYEdge_catYDegree_of_mem {H : Hypergraph V}
    {eY : Set V} (heY : eY ∈ catYEdges H) {v : V} (hv : v ∈ eY) :
    catYDegree (H.spanningSub (E(H) \ {eY})) v = catYDegree H v - 1 := by
  have heqv : catYIncEdges (H.spanningSub (E(H) \ {eY})) v = catYIncEdges H v \ {eY} := by
    ext e
    simp only [mem_catYIncEdges_iff, spanningSub_sdiff_catYEdge_catYEdges, Set.mem_sdiff,
      Set.mem_singleton_iff]
    tauto
  rw [catYDegree_def, heqv,
    Set.ncard_sdiff_singleton_of_mem (mem_catYIncEdges_iff.mpr ⟨heY, hv⟩), catYDegree_def]

/-- When `H` has `subcatA H = ∅`, deleting any Category Y edge `eY` creates a nonempty
subcategory `A` in the resulting hypergraph. -/
theorem spanningSub_sdiff_catYEdge_subcatA_nonempty_of_subcatA_eq_empty {H : Hypergraph V}
    (hH : IsSpecialHypergraph H) {eY : Set V} (heY : eY ∈ catYEdges H)
    (hA0 : subcatA H = ∅) :
    (subcatA (H.spanningSub (E(H) \ {eY}))).Nonempty := by
  have hfin : (eY ∩ catXVerts H).Finite := heY.2.1.inter_of_left _
  have hpos : 0 < (eY ∩ catXVerts H).ncard := by
    rw [hH.catY_inter_catXVerts_ncard eY heY]; omega
  obtain ⟨u, huY, huX⟩ := (Set.ncard_pos hfin).mp hpos
  have hdeg_pos : 0 < catYDegree H u :=
    (Set.ncard_pos (hH.finite_catYIncEdges u)).mpr ⟨eY, heY, huY⟩
  have hdeg_le : catYDegree H u ≤ 2 := hH.catYDegree_le_two u huX
  have hdeg_ne1 : catYDegree H u ≠ 1 := fun h1 ↦ by
    have hmem : u ∈ subcatA H := ⟨huX, h1⟩
    rw [hA0] at hmem
    exact hmem
  have hdeg2 : catYDegree H u = 2 := by omega
  have huX' : u ∈ catXVerts (H.spanningSub (E(H) \ {eY})) := by
    rw [spanningSub_sdiff_catYEdge_catXVerts heY]; exact huX
  refine ⟨u, huX', ?_⟩
  rw [spanningSub_sdiff_catYEdge_catYDegree_of_mem heY huY, hdeg2]

/-- Deleting a Category Y edge `eY` cannot grow subcategory `B`. -/
theorem spanningSub_sdiff_catYEdge_subcatB_subset {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    {eY : Set V} (heY : eY ∈ catYEdges H) :
    subcatB (H.spanningSub (E(H) \ {eY})) ⊆ subcatB H := by
  intro v ⟨hvX', hdeg2⟩
  have hvX : v ∈ catXVerts H := by
    rw [← spanningSub_sdiff_catYEdge_catXVerts heY]; exact hvX'
  have hsub : catYIncEdges (H.spanningSub (E(H) \ {eY})) v ⊆ catYIncEdges H v := by
    intro e he
    rw [mem_catYIncEdges_iff, spanningSub_sdiff_catYEdge_catYEdges] at he
    exact ⟨he.1.1, he.2⟩
  have hle1 : 2 ≤ catYDegree H v := by
    rw [← hdeg2, catYDegree_def, catYDegree_def]
    exact Set.ncard_le_ncard hsub (hH.finite_catYIncEdges v)
  have hle2 : catYDegree H v ≤ 2 := hH.catYDegree_le_two v hvX
  exact ⟨hvX, by omega⟩

/-- Deleting a Category Y edge `eY` cannot shrink subcategory `C`. -/
theorem spanningSub_sdiff_catYEdge_subcatC_subset {H : Hypergraph V} (hH : IsSpecialHypergraph H)
    {eY : Set V} (heY : eY ∈ catYEdges H) :
    subcatC H ⊆ subcatC (H.spanningSub (E(H) \ {eY})) := by
  intro v ⟨hvX, hdeg0⟩
  have hvX' : v ∈ catXVerts (H.spanningSub (E(H) \ {eY})) := by
    rw [spanningSub_sdiff_catYEdge_catXVerts heY]; exact hvX
  have hsub : catYIncEdges (H.spanningSub (E(H) \ {eY})) v ⊆ catYIncEdges H v := by
    intro e he
    rw [mem_catYIncEdges_iff, spanningSub_sdiff_catYEdge_catYEdges] at he
    exact ⟨he.1.1, he.2⟩
  have hle : catYDegree (H.spanningSub (E(H) \ {eY})) v ≤ catYDegree H v :=
    Set.ncard_le_ncard hsub (hH.finite_catYIncEdges v)
  exact ⟨hvX', by omega⟩

end CatYEdgeDeletion

end MoveTransitions

section GroupVIWitness

/-- Minimal `Fin 5` Group VI hypergraph: `V = {0, 1, 2, 3, 4}` with special vertex `4`,
`catXEdges = {{0, 1, 2, 3}}`, and `catYEdges = {{4, 0, 1}, {4, 1, 2}, {4, 2, 0}}`.
Here `subcatA = ∅`, `subcatB = {0, 1, 2}`, and `subcatC = {3}`. -/
def groupVIWitnessFinFive : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {({0, 1, 2, 3} : Set (Fin 5)), ({4, 0, 1} : Set (Fin 5)),
    ({4, 1, 2} : Set (Fin 5)), ({4, 2, 0} : Set (Fin 5))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma card_four_fin_five : ({0, 1, 2, 3} : Set (Fin 5)).ncard = 4 := by
  have h3 : ({1, 2, 3} : Set (Fin 5)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  rw [Set.ncard_insert_of_notMem (by simp), h3]

private lemma card_triple_fin_five {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin 5)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by rintro (rfl | rfl) <;> contradiction), Set.ncard_pair hbc]

private lemma groupVIWitnessFinFive_catXEdges :
    catXEdges groupVIWitnessFinFive = {({0, 1, 2, 3} : Set (Fin 5))} := by
  ext e
  simp only [mem_catXEdges_iff, groupVIWitnessFinFive, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, -, hev⟩
    · rfl
    · rw [card_triple_fin_five (by decide) (by decide) (by decide)] at hev
      obtain ⟨k, hk⟩ := hev; omega
    · rw [card_triple_fin_five (by decide) (by decide) (by decide)] at hev
      obtain ⟨k, hk⟩ := hev; omega
    · rw [card_triple_fin_five (by decide) (by decide) (by decide)] at hev
      obtain ⟨k, hk⟩ := hev; omega
  · rintro rfl
    exact ⟨Or.inl rfl, Set.toFinite _, 2, by rw [card_four_fin_five]⟩

private lemma groupVIWitnessFinFive_catYEdges :
    catYEdges groupVIWitnessFinFive = {({4, 0, 1} : Set (Fin 5)),
      ({4, 1, 2} : Set (Fin 5)), ({4, 2, 0} : Set (Fin 5))} := by
  ext e
  simp only [mem_catYEdges_iff, groupVIWitnessFinFive, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, -, hc⟩
    · rw [card_four_fin_five] at hc; omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), Set.toFinite _,
        card_triple_fin_five (by decide) (by decide) (by decide)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Set.toFinite _,
        card_triple_fin_five (by decide) (by decide) (by decide)⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Set.toFinite _,
        card_triple_fin_five (by decide) (by decide) (by decide)⟩

private lemma groupVIWitnessFinFive_catXVerts :
    catXVerts groupVIWitnessFinFive = ({0, 1, 2, 3} : Set (Fin 5)) := by
  ext x
  simp [groupVIWitnessFinFive_catXEdges]

private lemma ne_edges_fin_five :
    ({4, 0, 1} : Set (Fin 5)) ≠ {4, 1, 2} ∧
      ({4, 0, 1} : Set (Fin 5)) ≠ {4, 2, 0} ∧
      ({4, 1, 2} : Set (Fin 5)) ≠ {4, 2, 0} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (0 : Fin 5) ∈ ({4, 1, 2} : Set (Fin 5)) :=
      h ▸ (by simp : (0 : Fin 5) ∈ ({4, 0, 1} : Set _))
    simp at this
  · have : (1 : Fin 5) ∈ ({4, 2, 0} : Set (Fin 5)) :=
      h ▸ (by simp : (1 : Fin 5) ∈ ({4, 0, 1} : Set _))
    simp at this
  · have : (1 : Fin 5) ∈ ({4, 2, 0} : Set (Fin 5)) :=
      h ▸ (by simp : (1 : Fin 5) ∈ ({4, 1, 2} : Set _))
    simp at this

private lemma groupVIWitnessFinFive_catYDegree (v : Fin 5) :
    (v = 0 → catYDegree groupVIWitnessFinFive v = 2) ∧
    (v = 1 → catYDegree groupVIWitnessFinFive v = 2) ∧
    (v = 2 → catYDegree groupVIWitnessFinFive v = 2) ∧
    (v = 3 → catYDegree groupVIWitnessFinFive v = 0) ∧
    (v = 4 → catYDegree groupVIWitnessFinFive v = 3) := by
  have hne := ne_edges_fin_five
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    have heq : catYIncEdges groupVIWitnessFinFive 0 =
        {({4, 0, 1} : Set (Fin 5)), ({4, 2, 0} : Set (Fin 5))} := by
      ext e
      simp only [mem_catYIncEdges_iff, groupVIWitnessFinFive_catYEdges,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hmem⟩
        · exact Or.inl rfl
        · simp at hmem
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp⟩
    rw [catYDegree_def, heq, Set.ncard_pair hne.2.1]
  · rintro rfl
    have heq : catYIncEdges groupVIWitnessFinFive 1 =
        {({4, 0, 1} : Set (Fin 5)), ({4, 1, 2} : Set (Fin 5))} := by
      ext e
      simp only [mem_catYIncEdges_iff, groupVIWitnessFinFive_catYEdges,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hmem⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at hmem
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp⟩
    rw [catYDegree_def, heq, Set.ncard_pair hne.1]
  · rintro rfl
    have heq : catYIncEdges groupVIWitnessFinFive 2 =
        {({4, 1, 2} : Set (Fin 5)), ({4, 2, 0} : Set (Fin 5))} := by
      ext e
      simp only [mem_catYIncEdges_iff, groupVIWitnessFinFive_catYEdges,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hmem⟩
        · simp at hmem
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp⟩
    rw [catYDegree_def, heq, Set.ncard_pair hne.2.2]
  · rintro rfl
    have heq : catYIncEdges groupVIWitnessFinFive 3 = ∅ := by
      ext e
      simp only [mem_catYIncEdges_iff, groupVIWitnessFinFive_catYEdges,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl | rfl) <;> simp
    rw [catYDegree_def, heq, Set.ncard_empty]
  · rintro rfl
    have heq : catYIncEdges groupVIWitnessFinFive 4 =
        {({4, 0, 1} : Set (Fin 5)), ({4, 1, 2} : Set (Fin 5)), ({4, 2, 0} : Set (Fin 5))} := by
      ext e
      simp only [mem_catYIncEdges_iff, groupVIWitnessFinFive_catYEdges,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact And.left
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp⟩
    have hni : ({4, 0, 1} : Set (Fin 5)) ∉
        ({({4, 1, 2} : Set (Fin 5)), ({4, 2, 0} : Set (Fin 5))} : Set (Set (Fin 5))) := by
      rintro (h | h)
      · exact hne.1 h
      · exact hne.2.1 h
    rw [catYDegree_def, heq, Set.ncard_insert_of_notMem hni, Set.ncard_pair hne.2.2]

/-- `groupVIWitnessFinFive` satisfies all Section 1 special requirements. -/
theorem groupVIWitnessFinFive_isSpecial : IsSpecialHypergraph groupVIWitnessFinFive := by
  refine
    { finite_vertexSet := Set.toFinite _
      mem_edge_two_le_ncard := fun v _ ↦ ?_
      edge_mem_catX_or_catY := fun e he ↦ ?_
      catXEdges_ncard_eq_one := ?_
      catYEdges_ncard_pos := ?_
      catYDegree_le_two := fun v hv ↦ ?_
      catY_inter_catXVerts_ncard := fun e he ↦ ?_
      exists_specialVertex := ?_ }
  · fin_cases v
    · exact ⟨{0, 1, 2, 3}, Or.inl rfl, by simp, by rw [card_four_fin_five]; omega⟩
    · exact ⟨{0, 1, 2, 3}, Or.inl rfl, by simp, by rw [card_four_fin_five]; omega⟩
    · exact ⟨{0, 1, 2, 3}, Or.inl rfl, by simp, by rw [card_four_fin_five]; omega⟩
    · exact ⟨{0, 1, 2, 3}, Or.inl rfl, by simp, by rw [card_four_fin_five]; omega⟩
    · exact ⟨{4, 0, 1}, Or.inr (Or.inl rfl), by simp,
        by rw [card_triple_fin_five (by decide) (by decide) (by decide)]; omega⟩
  · rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [groupVIWitnessFinFive_catXEdges]; rfl)
    · exact Or.inr (by rw [groupVIWitnessFinFive_catYEdges]; exact Or.inl rfl)
    · exact Or.inr (by rw [groupVIWitnessFinFive_catYEdges]; exact Or.inr (Or.inl rfl))
    · exact Or.inr (by rw [groupVIWitnessFinFive_catYEdges]; exact Or.inr (Or.inr rfl))
  · rw [groupVIWitnessFinFive_catXEdges, Set.ncard_singleton]
  · rw [groupVIWitnessFinFive_catYEdges]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨{4, 0, 1}, Or.inl rfl⟩
  · rw [groupVIWitnessFinFive_catXVerts] at hv
    have hdeg := groupVIWitnessFinFive_catYDegree v
    rcases hv with rfl | rfl | rfl | rfl
    · rw [hdeg.1 rfl]
    · rw [hdeg.2.1 rfl]
    · rw [hdeg.2.2.1 rfl]
    · rw [hdeg.2.2.2.1 rfl]; omega
  · rw [groupVIWitnessFinFive_catYEdges] at he
    rw [groupVIWitnessFinFive_catXVerts]
    rcases he with rfl | rfl | rfl
    · have : ({4, 0, 1} : Set (Fin 5)) ∩ {0, 1, 2, 3} = {0, 1} := by
        ext x; fin_cases x <;> simp
      rw [this, Set.ncard_pair (by decide)]
    · have : ({4, 1, 2} : Set (Fin 5)) ∩ {0, 1, 2, 3} = {1, 2} := by
        ext x; fin_cases x <;> simp
      rw [this, Set.ncard_pair (by decide)]
    · have : ({4, 2, 0} : Set (Fin 5)) ∩ {0, 1, 2, 3} = {2, 0} := by
        ext x; fin_cases x <;> simp
      rw [this, Set.ncard_pair (by decide)]
  · refine ⟨4, ?_, fun e he ↦ ?_⟩
    · rw [groupVIWitnessFinFive_catXVerts]; simp
    · rw [groupVIWitnessFinFive_catYEdges] at he
      rcases he with rfl | rfl | rfl <;> simp

/-- `groupVIWitnessFinFive` has `|E(CatY)| = 3` (odd). -/
theorem groupVIWitnessFinFive_catYEdges_ncard :
    (catYEdges groupVIWitnessFinFive).ncard = 3 := by
  have hne := ne_edges_fin_five
  have hni : ({4, 0, 1} : Set (Fin 5)) ∉
      ({({4, 1, 2} : Set (Fin 5)), ({4, 2, 0} : Set (Fin 5))} : Set (Set (Fin 5))) := by
    rintro (h | h)
    · exact hne.1 h
    · exact hne.2.1 h
  rw [groupVIWitnessFinFive_catYEdges, Set.ncard_insert_of_notMem hni, Set.ncard_pair hne.2.2]

/-- `groupVIWitnessFinFive` belongs to Group VI (`subcatA = ∅`, `subcatB = {0,1,2}`,
`subcatC = {3}`). -/
theorem groupVIWitnessFinFive_isGroupVI : IsGroupVI groupVIWitnessFinFive := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hvX, hdeg⟩ ↦ ?_, ⟨0, ?_⟩, ⟨3, ?_⟩⟩
  · rw [groupVIWitnessFinFive_catXVerts] at hvX
    have h := groupVIWitnessFinFive_catYDegree v
    rcases hvX with rfl | rfl | rfl | rfl
    · have := h.1 rfl; omega
    · have := h.2.1 rfl; omega
    · have := h.2.2.1 rfl; omega
    · have := h.2.2.2.1 rfl; omega
  · exact ⟨by rw [groupVIWitnessFinFive_catXVerts]; simp,
      (groupVIWitnessFinFive_catYDegree 0).1 rfl⟩
  · exact ⟨by rw [groupVIWitnessFinFive_catXVerts]; simp,
      (groupVIWitnessFinFive_catYDegree 3).2.2.2.1 rfl⟩

end GroupVIWitness

end Papers.arxiv_2203_09696
