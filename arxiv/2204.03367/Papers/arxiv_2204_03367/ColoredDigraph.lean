module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Tactic
import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Colored Digraphs, Colored Walks, and Path Matrices

This module develops the foundational combinatorics and matrix algebra for $k$-colored digraphs
following Sudip Bera, *A matrix for counting paths in acyclic colored digraphs*
(`arXiv:2204.03367`), building on the core carriers in `Papers.arxiv_2204_03367.Defs`:

1. **Acyclicity and topological orderings**: Definitional lemmas and structural properties of
   `toDigraph`, `IsAcyclic`, and `IsTopologicallyOrdered`, yielding universal linear-order
   extensions (`IsAcyclic.exists_linearOrder`), finite topological numberings
   (`IsAcyclic.exists_equiv_fin`), and topological vertex permutations
   (`IsAcyclic.exists_perm_isTopologicallyOrdered`).
2. **Colored walks and path weights**: The color-forgetting prefunctor `forgetPrefunctor`,
   uncolored walk projection `toUncoloredWalk`, finiteness of colored walks (`pathsFinset`), and
   multiplicative/additive identities for `pathPrefixWeight` and `pathWeight`.
3. **Colored path matrices and Stanley specialization**: Entry formulas for `coloredPathMatrix`
   and `adjWeightMatrix`, the rank-one plus upper-unitriangular decomposition
   `coloredPathMatrix_eq_one_sub_add`, and the specialization `ofDigraph` to Stanley's uncolored
   digraph matrix `stanleyMatrix` (`coloredPathMatrix_ofDigraph_eq_stanleyMatrix`).
4. **Concrete witness**: `figureOneDigraph` formalizes the 4-vertex, 3-color acyclic colored
   digraph example from the paper, verifying topological ordering, acyclicity, and all 16 entries
   of `figureOneDigraph.coloredPathMatrix x`.

## Main declarations

- `ColoredDigraph.toDigraph_def`, `ColoredDigraph.isAcyclic_def`,
  `ColoredDigraph.ofColor_le_toDigraph`, `ColoredDigraph.IsAcyclic.ofColor`,
  `ColoredDigraph.isAcyclic_of_isEmpty`, `ColoredDigraph.isTopologicallyOrdered_def`,
  `ColoredDigraph.isTopologicallyOrdered_iff_toDigraph`,
  `ColoredDigraph.IsTopologicallyOrdered.isAcyclic`, `ColoredDigraph.IsAcyclic.exists_linearOrder`,
  `ColoredDigraph.IsAcyclic.exists_equiv_fin`,
  `ColoredDigraph.IsAcyclic.exists_perm_isTopologicallyOrdered`
- `ColoredDigraph.nonempty_adjHom_iff`, `ColoredDigraph.instFiniteAdjHom`,
  `ColoredDigraph.forgetPrefunctor`, `ColoredDigraph.toUncoloredWalk`,
  `ColoredDigraph.length_toUncoloredWalk`, `ColoredDigraph.vertices_toUncoloredWalk`,
  `ColoredDigraph.IsAcyclic.quiverIsAcyclic`, `ColoredDigraph.IsAcyclic.vertices_nodup`,
  `ColoredDigraph.IsAcyclic.length_lt_card`, `ColoredDigraph.IsAcyclic.finite_coloredPath`,
  `ColoredDigraph.pathsFinset`, `ColoredDigraph.pathsFinset_def`, `ColoredDigraph.mem_pathsFinset`
- `ColoredDigraph.pathPrefixWeight_def`, `ColoredDigraph.pathPrefixWeight_nil`,
  `ColoredDigraph.pathPrefixWeight_cons`, `ColoredDigraph.pathPrefixWeight_comp`,
  `ColoredDigraph.pathWeight_def`, `ColoredDigraph.pathWeight_mk`,
  `ColoredDigraph.pathWeight_eq_sum`, `ColoredDigraph.pathWeight_nil`
- `ColoredDigraph.coloredPathMatrix_def`, `ColoredDigraph.coloredPathMatrix_apply_diag`,
  `ColoredDigraph.coloredPathMatrix_apply_of_lt`, `ColoredDigraph.coloredPathMatrix_apply_of_gt`,
  `ColoredDigraph.coloredPathMatrix_apply_of_lt_eq_sub`,
  `ColoredDigraph.coloredPathMatrix_apply_of_lt_eq_zero`, `ColoredDigraph.rowWeightSum_def`,
  `ColoredDigraph.adjWeightMatrix_def`, `ColoredDigraph.adjWeightMatrix_apply_of_le`,
  `ColoredDigraph.adjWeightMatrix_apply_of_lt`,
  `ColoredDigraph.adjWeightMatrix_apply_eq_sum_adjHom`,
  `ColoredDigraph.IsTopologicallyOrdered.adjWeightMatrix_apply_eq_sum_adjHom`,
  `ColoredDigraph.coloredPathMatrix_eq_one_sub_add`
- `ColoredDigraph.toDigraph_ofDigraph`, `ColoredDigraph.isAcyclic_ofDigraph_iff`,
  `ColoredDigraph.stanleyMatrix_def`, `ColoredDigraph.stanleyMatrix_apply_diag`,
  `ColoredDigraph.stanleyMatrix_apply_of_lt_of_adj`,
  `ColoredDigraph.stanleyMatrix_apply_of_lt_of_not_adj`, `ColoredDigraph.stanleyMatrix_apply_of_gt`,
  `ColoredDigraph.coloredPathMatrix_ofDigraph_eq_stanleyMatrix`
- `ColoredDigraph.figureOneDigraph`, `ColoredDigraph.figureOneDigraph_isTopologicallyOrdered`,
  `ColoredDigraph.figureOneDigraph_isAcyclic`,
  `ColoredDigraph.figureOneDigraph_coloredPathMatrix_eq`

## Source correspondence

- `GEN_OF_STANLEY_THM_5__R1_7_4_22_.tex`:
  - : `ColoredDigraph.IsAcyclic.exists_linearOrder`,
    `ColoredDigraph.IsAcyclic.exists_equiv_fin`,
    `ColoredDigraph.IsAcyclic.exists_perm_isTopologicallyOrdered`,
    `ColoredDigraph.pathsFinset`, `ColoredDigraph.pathPrefixWeight_nil`,
    `ColoredDigraph.pathPrefixWeight_cons`, `ColoredDigraph.pathWeight_eq_sum`.
  - `\eqref{def:matrix stanely gen}`: `ColoredDigraph.coloredPathMatrix_apply_diag`,
    `ColoredDigraph.coloredPathMatrix_apply_of_lt`, `ColoredDigraph.coloredPathMatrix_apply_of_gt`,
    `ColoredDigraph.coloredPathMatrix_eq_one_sub_add`.
  - `\eqref{def:matrix stanely}` and :
    `ColoredDigraph.toDigraph_ofDigraph`, `ColoredDigraph.isAcyclic_ofDigraph_iff`,
    `ColoredDigraph.coloredPathMatrix_ofDigraph_eq_stanleyMatrix`.
  - : `ColoredDigraph.figureOneDigraph`,
    `ColoredDigraph.figureOneDigraph_isTopologicallyOrdered`,
    `ColoredDigraph.figureOneDigraph_isAcyclic`,
    `ColoredDigraph.figureOneDigraph_coloredPathMatrix_eq`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

@[expose] public section

open Finset Relation

section AcyclicityAndOrder

variable {V C : Type*}

/-- Definitional unfolding of `ColoredDigraph.toDigraph`. -/
lemma toDigraph_def (G : ColoredDigraph V C) :
    G.toDigraph = ⟨fun u v ↦ ∃ c : C, (G.ofColor c).Adj u v⟩ := rfl

/-- Definitional unfolding of `ColoredDigraph.IsAcyclic`. -/
lemma isAcyclic_def (G : ColoredDigraph V C) : G.IsAcyclic = G.toDigraph.IsAcyclic := rfl

/-- Every single-color layer `G.ofColor c` is a spanning subdigraph of `G.toDigraph`. -/
theorem ofColor_le_toDigraph (G : ColoredDigraph V C) (c : C) :
    G.ofColor c ≤ G.toDigraph :=
  fun _ _ hadj ↦ ⟨c, hadj⟩

/-- Every monochromatic layer of an acyclic colored digraph is acyclic. -/
theorem IsAcyclic.ofColor {G : ColoredDigraph V C} (h : G.IsAcyclic) (c : C) :
    (G.ofColor c).IsAcyclic :=
  h.anti (G.ofColor_le_toDigraph c)

/-- Every colored digraph on an empty vertex type is acyclic. -/
theorem isAcyclic_of_isEmpty [IsEmpty V] (G : ColoredDigraph V C) : G.IsAcyclic :=
  Digraph.isAcyclic_of_isEmpty G.toDigraph

/-- Definitional unfolding of `ColoredDigraph.IsTopologicallyOrdered`. -/
lemma isTopologicallyOrdered_def [LT V] (G : ColoredDigraph V C) :
    G.IsTopologicallyOrdered = (∀ ⦃c : C⦄ ⦃u v : V⦄, (G.ofColor c).Adj u v → u < v) := rfl

/-- A colored digraph is topologically ordered iff every arc of `G.toDigraph` is strictly
increasing. -/
theorem isTopologicallyOrdered_iff_toDigraph [LT V] {G : ColoredDigraph V C} :
    G.IsTopologicallyOrdered ↔ ∀ ⦃u v : V⦄, G.toDigraph.Adj u v → u < v :=
  ⟨fun h _ _ ⟨_, hc⟩ ↦ h hc, fun h _ _ _ hc ↦ h ⟨_, hc⟩⟩

/-- Any colored digraph that is topologically ordered with respect to a preorder on `V` is acyclic.
-/
theorem IsTopologicallyOrdered.isAcyclic [Preorder V] {G : ColoredDigraph V C}
    (h : G.IsTopologicallyOrdered) : G.IsAcyclic := by
  rw [isAcyclic_iff, Digraph.isAcyclic_iff]
  have hlt : ∀ {u v : V}, TransGen G.toDigraph.Adj u v → u < v := by
    intro u v ht
    induction ht with
    | single huv => exact isTopologicallyOrdered_iff_toDigraph.mp h huv
    | tail _ hxy ih => exact ih.trans (isTopologicallyOrdered_iff_toDigraph.mp h hxy)
  exact fun v hv ↦ lt_irrefl v (hlt hv)

/-- Every acyclic colored digraph on an arbitrary vertex type admits a linear order making it
topologically ordered. -/
theorem IsAcyclic.exists_linearOrder {G : ColoredDigraph V C} (h : G.IsAcyclic) :
    ∃ l : LinearOrder V, @IsTopologicallyOrdered V C l.toLT G := by
  obtain ⟨l, hl⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp h
  exact ⟨l, fun c u v hc ↦ hl ⟨c, hc⟩⟩

/-- Every acyclic colored digraph on a finite vertex type admits a topological bijection onto
`Fin (Fintype.card V)`. -/
theorem IsAcyclic.exists_equiv_fin [Fintype V] {G : ColoredDigraph V C} (h : G.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃c : C⦄ ⦃u v : V⦄, (G.ofColor c).Adj u v → σ u < σ v := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp h
  exact ⟨σ, fun c _ _ hc ↦ hσ ⟨c, hc⟩⟩

/-- Every acyclic colored digraph on a finite linearly ordered vertex type admits a vertex
permutation making its reindexing topologically ordered. -/
theorem IsAcyclic.exists_perm_isTopologicallyOrdered [Finite V] [LinearOrder V]
    {G : ColoredDigraph V C} (hG : G.IsAcyclic) :
    ∃ σ : Equiv.Perm V, (G.reindex σ).IsTopologicallyOrdered := by
  have := Fintype.ofFinite V
  obtain ⟨τ, hτ⟩ := hG.exists_equiv_fin
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  refine ⟨τ.trans e.toEquiv, fun c i j hij ↦ ?_⟩
  have hadj : (G.ofColor c).Adj (τ.symm (e.symm i)) (τ.symm (e.symm j)) :=
    (G.reindex_ofColor_adj (τ.trans e.toEquiv) c i j).mp hij
  have hlt : e.symm i < e.symm j := by
    simpa using hτ hadj
  exact e.symm.lt_iff_lt.mp hlt

end AcyclicityAndOrder

section ColoredPaths

variable {V C : Type*}

/-- There exists a colored arrow from `u` to `v` iff `u` and `v` are adjacent in `G.toDigraph`. -/
theorem nonempty_adjHom_iff {G : ColoredDigraph V C} {u v : V} :
    Nonempty (G.AdjHom u v) ↔ G.toDigraph.Adj u v :=
  ⟨fun ⟨⟨c, hc⟩⟩ ↦ ⟨c, hc.down⟩, fun ⟨c, hc⟩ ↦ ⟨⟨c, ⟨hc⟩⟩⟩⟩

/-- When the color type `C` is finite, there are only finitely many colored arrows between any
two vertices. -/
instance instFiniteAdjHom {G : ColoredDigraph V C} [Finite C] (u v : V) : Finite (G.AdjHom u v) :=
  inferInstance

/-- The color-forgetting quiver prefunctor from `G.AdjHom` to the uncolored adjacency arrow family
`G.toDigraph.AdjHom`. -/
def forgetPrefunctor (G : ColoredDigraph V C) :
    @Prefunctor V ⟨G.AdjHom⟩ V ⟨G.toDigraph.AdjHom⟩ :=
  @Prefunctor.mk V ⟨G.AdjHom⟩ V ⟨G.toDigraph.AdjHom⟩ id fun e ↦ ⟨⟨e.1, e.2.down⟩⟩

/-- Push a colored walk along `G.forgetPrefunctor` to an uncolored walk in `G.toDigraph`. -/
def toUncoloredWalk (G : ColoredDigraph V C) {u v : V} (p : TauCeti.ArrowWalk G.AdjHom u v) :
    TauCeti.ArrowWalk G.toDigraph.AdjHom u v :=
  @Prefunctor.mapPath V ⟨G.AdjHom⟩ V ⟨G.toDigraph.AdjHom⟩ G.forgetPrefunctor u v p

@[simp]
theorem length_toUncoloredWalk (G : ColoredDigraph V C) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    (G.toUncoloredWalk p).length = p.length :=
  @Prefunctor.length_mapPath V V ⟨G.AdjHom⟩ ⟨G.toDigraph.AdjHom⟩ G.forgetPrefunctor u v p

@[simp]
theorem vertices_toUncoloredWalk (G : ColoredDigraph V C) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    (G.toUncoloredWalk p).vertices = p.vertices :=
  TauCeti.ArrowWalk.vertices_mapPath_of_obj_eq_id G.forgetPrefunctor rfl p

/-- Acyclicity of `G` implies quiver acyclicity of `⟨G.AdjHom⟩`. -/
theorem IsAcyclic.quiverIsAcyclic {G : ColoredDigraph V C} (h : G.IsAcyclic) :
    @TauCeti.Quiver.IsAcyclic V ⟨G.AdjHom⟩ :=
  @Prefunctor.isAcyclic_of_codomain V ⟨G.AdjHom⟩ V ⟨G.toDigraph.AdjHom⟩ G.forgetPrefunctor
    (Digraph.isAcyclic_iff_quiverIsAcyclic.mp h)

/-- Every colored walk in an acyclic colored digraph visits no vertex twice. -/
theorem IsAcyclic.vertices_nodup {G : ColoredDigraph V C} (h : G.IsAcyclic) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) : p.vertices.Nodup :=
  @TauCeti.Quiver.IsAcyclic.vertices_nodup V ⟨G.AdjHom⟩ h.quiverIsAcyclic u v p

/-- Every colored walk in a finite acyclic colored digraph has length strictly less than the number
of vertices. -/
theorem IsAcyclic.length_lt_card [Fintype V] {G : ColoredDigraph V C} (h : G.IsAcyclic) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) : p.length < Fintype.card V :=
  @TauCeti.Quiver.IsAcyclic.length_lt_card V ⟨G.AdjHom⟩ h.quiverIsAcyclic _ u v p

/-- An acyclic colored digraph with finitely many vertices and colors has finitely many colored
paths. -/
theorem IsAcyclic.finite_coloredPath [Finite V] [Finite C] {G : ColoredDigraph V C}
    (h : G.IsAcyclic) : Finite G.ColoredPath :=
  @TauCeti.finite_paths_of_isAcyclic V ⟨G.AdjHom⟩ _ (fun u v ↦ instFiniteAdjHom u v)
    h.quiverIsAcyclic

/-- The finite set of all colored paths in a finite acyclic colored digraph. -/
noncomputable def pathsFinset (G : ColoredDigraph V C) [Finite V] [Finite C]
    (hG : G.IsAcyclic) : Finset G.ColoredPath :=
  have := hG.finite_coloredPath
  (Set.finite_univ : (Set.univ : Set G.ColoredPath).Finite).toFinset

/-- Characterization of `pathsFinset` as the finset whose underlying set is `Set.univ`. -/
lemma pathsFinset_def (G : ColoredDigraph V C) [Finite V] [Finite C] (hG : G.IsAcyclic) :
    (G.pathsFinset hG : Set G.ColoredPath) = Set.univ := by
  simp [pathsFinset]

@[simp]
theorem mem_pathsFinset (G : ColoredDigraph V C) [Finite V] [Finite C] (hG : G.IsAcyclic)
    (p : G.ColoredPath) : p ∈ G.pathsFinset hG := by
  simp [pathsFinset]

section PathWeights

variable {R : Type*}

/-- Definitional unfolding of `ColoredDigraph.pathPrefixWeight`. -/
lemma pathPrefixWeight_def [CommMonoid R] {G : ColoredDigraph V C} (x : V → C → R) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    pathPrefixWeight x p = (p.arrows.map fun a ↦ x a.1 a.2.2.1).prod := rfl

@[simp]
theorem pathPrefixWeight_nil [CommMonoid R] {G : ColoredDigraph V C} (x : V → C → R) (u : V) :
    pathPrefixWeight x (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk G.AdjHom u u) = 1 := by
  simp [pathPrefixWeight_def]

@[simp]
theorem pathPrefixWeight_cons [CommMonoid R] {G : ColoredDigraph V C} (x : V → C → R) {u v w : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (e : G.AdjHom v w) :
    pathPrefixWeight x (p.cons e) = pathPrefixWeight x p * x v e.1 := by
  simp [pathPrefixWeight_def]

@[simp]
theorem pathPrefixWeight_comp [CommMonoid R] {G : ColoredDigraph V C} (x : V → C → R) {u v w : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (q : TauCeti.ArrowWalk G.AdjHom v w) :
    pathPrefixWeight x (p.comp q) = pathPrefixWeight x p * pathPrefixWeight x q := by
  simp [pathPrefixWeight_def]

/-- Definitional unfolding of `ColoredDigraph.pathWeight`. -/
lemma pathWeight_def [Fintype C] [CommSemiring R] {G : ColoredDigraph V C} (x : V → C → R)
    (p : G.ColoredPath) :
    pathWeight x p = pathPrefixWeight x p.2.2 * ∑ c : C, x p.2.1 c := rfl

@[simp]
theorem pathWeight_mk [Fintype C] [CommSemiring R] {G : ColoredDigraph V C} (x : V → C → R)
    {u v : V} (p : TauCeti.ArrowWalk G.AdjHom u v) :
    pathWeight x (⟨u, v, p⟩ : G.ColoredPath) = pathPrefixWeight x p * ∑ c : C, x v c := rfl

/-- Expanded color-by-color sum form of `pathWeight`. -/
theorem pathWeight_eq_sum [Fintype C] [CommSemiring R] {G : ColoredDigraph V C} (x : V → C → R)
    (p : G.ColoredPath) :
    pathWeight x p = ∑ c : C, pathPrefixWeight x p.2.2 * x p.2.1 c := by
  rw [pathWeight_def, Finset.mul_sum]

/-- The weight of a single-vertex (zero-edge) path at `u` is `∑ c : C, x u c`. -/
theorem pathWeight_nil [Fintype C] [CommSemiring R] {G : ColoredDigraph V C} (x : V → C → R)
    (u : V) :
    pathWeight x (⟨u, u, TauCeti.ArrowWalk.nil u⟩ : G.ColoredPath) = ∑ c : C, x u c := by
  simp

end PathWeights

end ColoredPaths

section Matrices

variable {V C R : Type*}

/-- Definitional characterization of `ColoredDigraph.coloredPathMatrix`. -/
lemma coloredPathMatrix_def [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    G.coloredPathMatrix x =
      Matrix.of fun i j ↦
        if i = j then 1 + ∑ c : C, x i c
        else if i < j then
          ∑ c ∈ @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj i j) (Classical.decPred _)
            Finset.univ, x i c
        else ∑ c : C, x i c := rfl

@[simp]
theorem coloredPathMatrix_apply_diag [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) (i : V) :
    (G.coloredPathMatrix x) i i = 1 + ∑ c : C, x i c := by
  simp [coloredPathMatrix_def]

@[simp]
theorem coloredPathMatrix_apply_of_lt [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) {i j : V} (hij : i < j) :
    (G.coloredPathMatrix x) i j =
      ∑ c ∈ @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj i j) (Classical.decPred _)
        Finset.univ, x i c := by
  simp [coloredPathMatrix_def, hij.ne, hij]

@[simp]
theorem coloredPathMatrix_apply_of_gt [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) {i j : V} (hji : j < i) :
    (G.coloredPathMatrix x) i j = ∑ c : C, x i c := by
  simp [coloredPathMatrix_def, hji.ne', hji.not_gt]

/-- For `i < j`, the `(i, j)` entry of `coloredPathMatrix` equals the full color sum at `i` minus
the sum over colors having an arc `i → j`. -/
theorem coloredPathMatrix_apply_of_lt_eq_sub [Fintype C] [LinearOrder V] [CommRing R]
    (G : ColoredDigraph V C) (x : V → C → R) {i j : V} (hij : i < j) :
    (G.coloredPathMatrix x) i j =
      (∑ c : C, x i c) -
        ∑ c ∈ @Finset.filter C (fun c ↦ (G.ofColor c).Adj i j) (Classical.decPred _)
          Finset.univ, x i c := by
  rw [coloredPathMatrix_apply_of_lt G x hij]
  have hsplit :=
    @Finset.sum_filter_add_sum_filter_not C R _ Finset.univ (fun c ↦ (G.ofColor c).Adj i j)
      (Classical.decPred _) (Classical.decPred _) (fun c ↦ x i c)
  exact eq_sub_of_add_eq' hsplit

/-- When `i < j` and `G` has arcs from `i` to `j` in every color `c : C`, the `(i, j)` entry of
`coloredPathMatrix` is `0`. -/
theorem coloredPathMatrix_apply_of_lt_eq_zero [Fintype C] [LinearOrder V] [CommSemiring R]
    {G : ColoredDigraph V C} (x : V → C → R) {i j : V} (hij : i < j)
    (hadj : ∀ c : C, (G.ofColor c).Adj i j) :
    (G.coloredPathMatrix x) i j = 0 := by
  rw [coloredPathMatrix_apply_of_lt G x hij]
  have hfilt :
      @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj i j) (Classical.decPred _) Finset.univ =
        ∅ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    exact hadj c
  rw [hfilt, Finset.sum_empty]

/-- Definitional unfolding of `ColoredDigraph.rowWeightSum`. -/
lemma rowWeightSum_def [Fintype C] [CommSemiring R] (x : V → C → R) (v : V) :
    rowWeightSum x v = ∑ c : C, x v c := rfl

/-- Definitional characterization of `ColoredDigraph.adjWeightMatrix`. -/
lemma adjWeightMatrix_def [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    G.adjWeightMatrix x =
      Matrix.of fun i j ↦
        if i < j then
          ∑ c ∈ @Finset.filter C (fun c ↦ (G.ofColor c).Adj i j) (Classical.decPred _)
            Finset.univ, x i c
        else 0 := rfl

@[simp]
theorem adjWeightMatrix_apply_of_le [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) {i j : V} (hij : j ≤ i) :
    (G.adjWeightMatrix x) i j = 0 := by
  simp [adjWeightMatrix_def, hij.not_gt]

@[simp]
theorem adjWeightMatrix_apply_of_lt [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) {i j : V} (hij : i < j) :
    (G.adjWeightMatrix x) i j =
      ∑ c ∈ @Finset.filter C (fun c ↦ (G.ofColor c).Adj i j) (Classical.decPred _)
        Finset.univ, x i c := by
  simp [adjWeightMatrix_def, hij]

/-- For `i < j`, the `(i, j)` entry of `G.adjWeightMatrix x` equals the sum of `x i e.1` over
all colored arrows `e : G.AdjHom i j`. -/
theorem adjWeightMatrix_apply_eq_sum_adjHom [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) {i j : V} (hij : i < j)
    [Fintype (G.AdjHom i j)] :
    (G.adjWeightMatrix x) i j = ∑ e : G.AdjHom i j, x i e.1 := by
  classical
  rw [adjWeightMatrix_apply_of_lt G x hij]
  symm
  refine Finset.sum_bij (fun e _ ↦ e.1)
    (fun e _ ↦ by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, e.2.down⟩)
    (by
      rintro ⟨c₁, h₁⟩ _ ⟨c₂, h₂⟩ _ (rfl : c₁ = c₂)
      cases h₁; cases h₂; rfl)
    (fun c hc ↦ by
      rw [Finset.mem_filter] at hc
      exact ⟨⟨c, ⟨hc.2⟩⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- In a topologically ordered colored digraph, every `(i, j)` entry of `G.adjWeightMatrix x`
equals the sum of `x i e.1` over all colored arrows `e : G.AdjHom i j`. -/
theorem IsTopologicallyOrdered.adjWeightMatrix_apply_eq_sum_adjHom [Fintype C] [LinearOrder V]
    [CommSemiring R] {G : ColoredDigraph V C} (hG : G.IsTopologicallyOrdered) (x : V → C → R)
    (i j : V) [Fintype (G.AdjHom i j)] :
    (G.adjWeightMatrix x) i j = ∑ e : G.AdjHom i j, x i e.1 := by
  by_cases hij : i < j
  · exact ColoredDigraph.adjWeightMatrix_apply_eq_sum_adjHom G x hij
  · rw [adjWeightMatrix_apply_of_le G x (not_lt.mp hij)]
    symm
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    exact (hij (hG e.2.down)).elim

/-- Rank-one perturbation decomposition of `G.coloredPathMatrix x`: over any commutative ring,
`A_{G} = (1 - W) + r ⬝ 1ᵀ`, where `W = G.adjWeightMatrix x` and `r = rowWeightSum x`. -/
theorem coloredPathMatrix_eq_one_sub_add [Fintype C] [LinearOrder V] [CommRing R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    G.coloredPathMatrix x =
      (1 - G.adjWeightMatrix x) +
        Matrix.replicateCol Unit (rowWeightSum x) * Matrix.replicateRow Unit (fun _ ↦ (1 : R)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Fintype.sum_unique, Matrix.replicateCol_apply, Matrix.replicateRow_apply, mul_one,
    rowWeightSum_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [coloredPathMatrix_apply_of_lt_eq_sub G x hij, adjWeightMatrix_apply_of_lt G x hij]
    simp only [hij.ne, ↓reduceIte, zero_sub, neg_add_eq_sub]
  · simp [add_comm]
  · simp [hji, hji.ne', adjWeightMatrix_apply_of_le G x hji.le]

@[simp]
theorem toDigraph_ofDigraph (D : Digraph V) : (ofDigraph D).toDigraph = D := by
  ext u v
  simp

/-- The `1`-colored digraph `ofDigraph D` is acyclic iff `D` is acyclic. -/
theorem isAcyclic_ofDigraph_iff (D : Digraph V) : (ofDigraph D).IsAcyclic ↔ D.IsAcyclic := by
  simp

/-- Definitional characterization of `ColoredDigraph.stanleyMatrix`. -/
lemma stanleyMatrix_def [LinearOrder V] [CommSemiring R] (D : Digraph V) (x : V → R) :
    stanleyMatrix D x =
      Matrix.of fun i j ↦
        if i = j then 1 + x i
        else if i < j then @ite R (D.Adj i j) (Classical.dec _) 0 (x i)
        else x i := rfl

@[simp]
theorem stanleyMatrix_apply_diag [LinearOrder V] [CommSemiring R] (D : Digraph V) (x : V → R)
    (i : V) : stanleyMatrix D x i i = 1 + x i := by
  simp [stanleyMatrix_def]

@[simp]
theorem stanleyMatrix_apply_of_lt_of_adj [LinearOrder V] [CommSemiring R] (D : Digraph V)
    (x : V → R) {i j : V} (hij : i < j) (hadj : D.Adj i j) :
    stanleyMatrix D x i j = 0 := by
  simp [stanleyMatrix_def, hij.ne, hij, hadj]

@[simp]
theorem stanleyMatrix_apply_of_lt_of_not_adj [LinearOrder V] [CommSemiring R] (D : Digraph V)
    (x : V → R) {i j : V} (hij : i < j) (hadj : ¬ D.Adj i j) :
    stanleyMatrix D x i j = x i := by
  simp [stanleyMatrix_def, hij.ne, hij, hadj]

@[simp]
theorem stanleyMatrix_apply_of_gt [LinearOrder V] [CommSemiring R] (D : Digraph V) (x : V → R)
    {i j : V} (hji : j < i) : stanleyMatrix D x i j = x i := by
  simp [stanleyMatrix_def, hji.ne', hji.not_gt]

/-- For an uncolored digraph `D`, the colored path matrix of `ofDigraph D` with constant color
weights `x i` recovers Stanley's matrix `stanleyMatrix D x`. -/
theorem coloredPathMatrix_ofDigraph_eq_stanleyMatrix [LinearOrder V] [CommSemiring R]
    (D : Digraph V) (x : V → R) :
    (ofDigraph D).coloredPathMatrix (fun i _ ↦ x i) = stanleyMatrix D x := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hadj : D.Adj i j
    · rw [coloredPathMatrix_apply_of_lt_eq_zero _ hij (fun _ ↦ hadj),
        stanleyMatrix_apply_of_lt_of_adj D x hij hadj]
    · rw [coloredPathMatrix_apply_of_lt _ _ hij, stanleyMatrix_apply_of_lt_of_not_adj D x hij hadj]
      have hfilt :
          @Finset.filter (Fin 1) (fun c ↦ ¬ ((ofDigraph D).ofColor c).Adj i j)
            (Classical.decPred _) Finset.univ = Finset.univ := by
        ext c
        simp [hadj]
      rw [hfilt]
      simp
  · simp
  · simp [hji]

end Matrices

section FigureOneWitness

/-- Concrete 4-vertex, 3-color acyclic colored digraph witness from the paper, with colors
`0` (black), `1` (blue), `2` (red), two arcs `0 → 1` (black and blue), and black arcs `1 → 2`
and `1 → 3`. -/
def figureOneDigraph : ColoredDigraph (Fin 4) (Fin 3) where
  ofColor c :=
    ⟨fun u v ↦
      (c = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3))) ∨
        (c = 1 ∧ u = 0 ∧ v = 1)⟩

/-- `figureOneDigraph` is topologically ordered under the standard order on `Fin 4`. -/
theorem figureOneDigraph_isTopologicallyOrdered : figureOneDigraph.IsTopologicallyOrdered := by
  intro c u v h
  rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, rfl, rfl⟩ <;> omega

/-- `figureOneDigraph` is an acyclic `3`-colored digraph on `4` vertices. -/
theorem figureOneDigraph_isAcyclic : figureOneDigraph.IsAcyclic :=
  figureOneDigraph_isTopologicallyOrdered.isAcyclic

/-- Entry-by-entry verification of all 16 entries of `figureOneDigraph.coloredPathMatrix x`
against the explicit matrix in the paper. -/
theorem figureOneDigraph_coloredPathMatrix_eq {R : Type*} [CommSemiring R]
    (x : Fin 4 → Fin 3 → R) :
    figureOneDigraph.coloredPathMatrix x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 + (x 0 0 + x 0 1 + x 0 2)
        | 0, 1 => x 0 2
        | 0, 2 => x 0 0 + x 0 1 + x 0 2
        | 0, 3 => x 0 0 + x 0 1 + x 0 2
        | 1, 0 => x 1 0 + x 1 1 + x 1 2
        | 1, 1 => 1 + (x 1 0 + x 1 1 + x 1 2)
        | 1, 2 => x 1 1 + x 1 2
        | 1, 3 => x 1 1 + x 1 2
        | 2, 0 => x 2 0 + x 2 1 + x 2 2
        | 2, 1 => x 2 0 + x 2 1 + x 2 2
        | 2, 2 => 1 + (x 2 0 + x 2 1 + x 2 2)
        | 2, 3 => x 2 0 + x 2 1 + x 2 2
        | 3, 0 => x 3 0 + x 3 1 + x 3 2
        | 3, 1 => x 3 0 + x 3 1 + x 3 2
        | 3, 2 => x 3 0 + x 3 1 + x 3 2
        | 3, 3 => 1 + (x 3 0 + x 3 1 + x 3 2) := by
  ext i j
  simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [figureOneDigraph, Finset.sum_filter, Fin.sum_univ_three]

end FigureOneWitness

end

end ColoredDigraph

end Papers.arxiv_2204_03367
