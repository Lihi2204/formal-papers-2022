module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import Mathlib.Data.Set.Card

/-!
# Weighted Oriented Graphs, Strong Vertex Covers, Pruning Lemmas, and Path Families

Foundational combinatorial definitions, vertex cover partitions, strong vertex cover pruning
lemmas, and common-sink oriented path families on `Digraph`, building on `Digraph.IsOriented`,
`Digraph.IsSource`, `Digraph.IsSink`, `Digraph.induce`, and `Digraph.orientedPath`.

## Main declarations

- **Weighted oriented graphs**: `IsWeightedOrientedGraph`, `nontrivialWeightVertices`,
  `undirectedNeighborSet`, `closedUndirectedNeighborSet`, `undirectedDegree`,
  `isSource_iff_undirectedNeighborSet_eq_outNeighborSet`,
  `isSink_iff_undirectedNeighborSet_eq_inNeighborSet`, `inducedWeight`,
  `IsWeightedOrientedGraph.induce`.
- **Vertex covers and partitions**: `IsVertexCover`, `IsMinimalVertexCover`, `coverL1`, `coverL2`,
  `coverL3`, `coverL3_eq`, `IsVertexCover.sdiff_singleton_of_mem_coverL3`, `IsSVCSupported`,
  `IsStrongVertexCover`, `isStrongVertexCover_iff_nonempty`,
  `IsMinimalVertexCover.isStrongVertexCover`, `IsMaximalStrongVertexCover`,
  `IsStrongVertexCover.exists_subset_isMaximalStrongVertexCover`.
- **Strong vertex cover pruning**: `IsSVCSupported.mono_cover`,
  `IsVertexCover.exists_maximal_isStrongVertexCover_subset_full`,
  `IsVertexCover.exists_maximal_isStrongVertexCover_subset`,
  `IsVertexCover.exists_isStrongVertexCover_subset_notMem_coverL1`,
  `IsVertexCover.exists_isStrongVertexCover_subset_mem`,
  `IsVertexCover.exists_isStrongVertexCover_subset_mem_of_not_subset`,
  `not_forall_exists_isStrongVertexCover_subset_mem_of_notMem_coverL3`.
- **Oriented path families**: `IsNaturallyOrientedPath`, `commonSinkPathOne`,
  `commonSinkPathTwo`.

## Source correspondence

Formalizes Section 2 combinatorial definitions, Section 3 pruning lemmas, and Section 5 path
notations of Mousumi Mandal and Dipak Kumar Pradhan, *Properties of symbolic powers of edge ideals
of weighted oriented graphs*, `arXiv:2205.03765v1`: `\label{L3}`, and `\label{notation2}`.

## Source formalization notes

- Section 3 (`\label{svc3}` in `arXiv:2205.03765v1`): the compiled statement omits `x_i ∈ C`
  (equivalently `N_D(x_i) ⊈ C`); any vertex `x_i ∉ C` satisfies `x_i ∉ L_3^D(C)` yet belongs to no
  subset `C' ⊆ C`, refuted on `Digraph.orientedPath 2` by
  `not_forall_exists_isStrongVertexCover_subset_mem_of_notMem_coverL3` and repaired in
  `IsVertexCover.exists_isStrongVertexCover_subset_mem`.
-/

public section

namespace Papers.arxiv_2205_03765

/-! ### 1. Weighted oriented graph conventions and induced weights -/

section WeightedConventions
variable {V : Type*}

/-- A digraph `D` with weights `w : V → ℕ` is a weighted oriented graph if `D` is asymmetric,
`1 ≤ w v` for all `v`, and `w v = 1` at every source `v`. -/
def IsWeightedOrientedGraph (D : Digraph V) (w : V → ℕ) : Prop :=
  D.IsOriented ∧ (∀ v : V, 1 ≤ w v) ∧ ∀ v : V, D.IsSource v → w v = 1

lemma isWeightedOrientedGraph_def (D : Digraph V) (w : V → ℕ) :
    IsWeightedOrientedGraph D w =
      (D.IsOriented ∧ (∀ v : V, 1 ≤ w v) ∧ ∀ v : V, D.IsSource v → w v = 1) := Eq.refl _

@[simp, grind =] theorem isWeightedOrientedGraph_iff {D : Digraph V} {w : V → ℕ} :
    IsWeightedOrientedGraph D w ↔
      D.IsOriented ∧ (∀ v : V, 1 ≤ w v) ∧ ∀ v : V, D.IsSource v → w v = 1 := .rfl

theorem IsWeightedOrientedGraph.isOriented {D : Digraph V} {w : V → ℕ}
    (h : IsWeightedOrientedGraph D w) : D.IsOriented := h.1

theorem IsWeightedOrientedGraph.isLoopless {D : Digraph V} {w : V → ℕ}
    (h : IsWeightedOrientedGraph D w) : D.IsLoopless := h.1.isLoopless

theorem IsWeightedOrientedGraph.one_le_weight {D : Digraph V} {w : V → ℕ}
    (h : IsWeightedOrientedGraph D w) (v : V) : 1 ≤ w v := h.2.1 v

theorem IsWeightedOrientedGraph.weight_eq_one_of_isSource {D : Digraph V} {w : V → ℕ}
    (h : IsWeightedOrientedGraph D w) {v : V} (hv : D.IsSource v) : w v = 1 := h.2.2 v hv

/-- The set `V^+(D)` of vertices with nontrivial weight `2 ≤ w v`. -/
def nontrivialWeightVertices (w : V → ℕ) : Set V := {v : V | 2 ≤ w v}

lemma nontrivialWeightVertices_def (w : V → ℕ) :
    nontrivialWeightVertices w = {v : V | 2 ≤ w v} := Eq.refl _

@[simp, grind =] theorem mem_nontrivialWeightVertices_iff {w : V → ℕ} {v : V} :
    v ∈ nontrivialWeightVertices w ↔ 2 ≤ w v := .rfl

theorem mem_nontrivialWeightVertices_iff_ne_one {w : V → ℕ} {v : V} (hw : 1 ≤ w v) :
    v ∈ nontrivialWeightVertices w ↔ w v ≠ 1 := by
  rw [mem_nontrivialWeightVertices_iff]; omega

/-- The undirected neighborhood `N_D(x) = N_D^+(x) ∪ N_D^-(x)` of `x` in `D`. -/
def undirectedNeighborSet (D : Digraph V) (x : V) : Set V :=
  D.outNeighborSet x ∪ D.inNeighborSet x

lemma undirectedNeighborSet_def (D : Digraph V) (x : V) :
    undirectedNeighborSet D x = D.outNeighborSet x ∪ D.inNeighborSet x := Eq.refl _

@[simp, grind =] theorem mem_undirectedNeighborSet_iff {D : Digraph V} {x y : V} :
    y ∈ undirectedNeighborSet D x ↔ D.Adj x y ∨ D.Adj y x := .rfl

/-- For loopless `D`, `undirectedNeighborSet D x = D.toSimpleGraphInclusive.neighborSet x`. -/
theorem undirectedNeighborSet_eq_neighborSet_toSimpleGraphInclusive {D : Digraph V}
    (hloop : D.IsLoopless) (x : V) :
    undirectedNeighborSet D x = D.toSimpleGraphInclusive.neighborSet x := by
  ext y
  rw [mem_undirectedNeighborSet_iff, SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive,
    SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ ⟨h.elim hloop.ne_of_adj fun h' ↦ (hloop.ne_of_adj h').symm, h⟩, fun h ↦ h.2⟩

/-- On an oriented digraph, `x` is a source iff `N_D(x) = N_D^+(x)`. -/
theorem isSource_iff_undirectedNeighborSet_eq_outNeighborSet {D : Digraph V} (hor : D.IsOriented)
    {x : V} : D.IsSource x ↔ undirectedNeighborSet D x = D.outNeighborSet x := by
  rw [Digraph.isSource_iff, undirectedNeighborSet_def]
  refine ⟨fun hx ↦ Set.ext fun y ↦ ⟨fun h ↦ h.elim id fun hyx ↦ (hx y hyx).elim, .inl⟩,
    fun heq y hyx ↦ ?_⟩
  have hy : y ∈ D.outNeighborSet x := heq ▸ .inr hyx
  exact hor hy hyx

/-- On an oriented digraph, `x` is a sink iff `N_D(x) = N_D^-(x)`. -/
theorem isSink_iff_undirectedNeighborSet_eq_inNeighborSet {D : Digraph V} (hor : D.IsOriented)
    {x : V} : D.IsSink x ↔ undirectedNeighborSet D x = D.inNeighborSet x := by
  rw [Digraph.isSink_iff, undirectedNeighborSet_def]
  refine ⟨fun hx ↦ Set.ext fun y ↦ ⟨fun h ↦ h.elim (fun hxy ↦ (hx y hxy).elim) id, .inr⟩,
    fun heq y hxy ↦ ?_⟩
  have hy : y ∈ D.inNeighborSet x := heq ▸ .inl hxy
  exact hor hxy hy

/-- The closed undirected neighborhood `N_D[x] = N_D(x) ∪ {x}` of `x` in `D`. -/
def closedUndirectedNeighborSet (D : Digraph V) (x : V) : Set V :=
  undirectedNeighborSet D x ∪ {x}

lemma closedUndirectedNeighborSet_def (D : Digraph V) (x : V) :
    closedUndirectedNeighborSet D x = undirectedNeighborSet D x ∪ {x} := Eq.refl _

@[simp, grind =] theorem mem_closedUndirectedNeighborSet_iff {D : Digraph V} {x y : V} :
    y ∈ closedUndirectedNeighborSet D x ↔ D.Adj x y ∨ D.Adj y x ∨ y = x := by
  rw [closedUndirectedNeighborSet_def, Set.mem_union, mem_undirectedNeighborSet_iff,
    Set.mem_singleton_iff, or_assoc]

/-- The undirected degree `deg_D(x) = |N_D(x)|` of a vertex `x` on a finite vertex type `V`. -/
noncomputable def undirectedDegree [Fintype V] (D : Digraph V) (x : V) : ℕ := by
  classical exact (Finset.univ.filter fun y : V ↦ D.Adj x y ∨ D.Adj y x).card

lemma undirectedDegree_def [Fintype V] (D : Digraph V) (x : V) :
    undirectedDegree D x = (undirectedNeighborSet D x).ncard := by
  classical
  rw [undirectedDegree, ← Set.ncard_coe_finset]; congr 1; ext y; simp

/-- On an oriented digraph over `[Fintype V]`, `undirectedDegree D x = outDegree + inDegree`. -/
theorem undirectedDegree_eq_outDegree_add_inDegree [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (x : V) :
    undirectedDegree D x = D.outDegree x + D.inDegree x := by
  rw [undirectedDegree_def, undirectedNeighborSet_def, Digraph.outDegree_eq_ncard,
    Digraph.inDegree_eq_ncard]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun y hxy hyx ↦ hor hxy hyx)
    (Set.toFinite _) (Set.toFinite _)

/-- Induced vertex weights on `D.induce T`: sources in `D.induce T` get `1`, others keep `w u.1`. -/
noncomputable def inducedWeight (D : Digraph V) (w : V → ℕ) (T : Set V) : T → ℕ :=
  fun u ↦ @ite ℕ ((D.induce T).IsSource u) (Classical.dec _) 1 (w u.1)

lemma inducedWeight_def (D : Digraph V) (w : V → ℕ) (T : Set V) :
    inducedWeight D w T =
      fun u ↦ @ite ℕ ((D.induce T).IsSource u) (Classical.dec _) 1 (w u.1) := Eq.refl _

@[simp] theorem inducedWeight_of_isSource {D : Digraph V} {w : V → ℕ} {T : Set V} {u : T}
    (hu : (D.induce T).IsSource u) : inducedWeight D w T u = 1 :=
  ite_eq_left hu

@[simp] theorem inducedWeight_of_not_isSource {D : Digraph V} {w : V → ℕ} {T : Set V} {u : T}
    (hu : ¬ (D.induce T).IsSource u) : inducedWeight D w T u = w u.1 :=
  ite_eq_right hu

/-- Inducing a weighted oriented graph on `T` with `inducedWeight D w T` yields a weighted oriented
graph. -/
theorem IsWeightedOrientedGraph.induce {D : Digraph V} {w : V → ℕ}
    (h : IsWeightedOrientedGraph D w) (T : Set V) :
    IsWeightedOrientedGraph (D.induce T) (inducedWeight D w T) := by
  refine ⟨h.isOriented.induce T, fun u ↦ ?_, fun u hu ↦ inducedWeight_of_isSource hu⟩
  by_cases hu : (D.induce T).IsSource u <;> simp [hu, h.one_le_weight u.1]

end WeightedConventions

/-! ### 2. Vertex covers, L₁ / L₂ / L₃ partition, and strong vertex covers -/

section VertexCovers
variable {V : Type*}

/-- A subset `C : Set V` is a vertex cover of `D` if every arc `(u, v)` has `u ∈ C` or `v ∈ C`. -/
def IsVertexCover (D : Digraph V) (C : Set V) : Prop := ∀ ⦃u v : V⦄, D.Adj u v → u ∈ C ∨ v ∈ C

lemma isVertexCover_def (D : Digraph V) (C : Set V) :
    IsVertexCover D C = ∀ ⦃u v : V⦄, D.Adj u v → u ∈ C ∨ v ∈ C := Eq.refl _

@[grind =] theorem isVertexCover_iff {D : Digraph V} {C : Set V} :
    IsVertexCover D C ↔ ∀ ⦃u v : V⦄, D.Adj u v → u ∈ C ∨ v ∈ C := .rfl

theorem IsVertexCover.mem_or_mem {D : Digraph V} {C : Set V} (hC : IsVertexCover D C) {u v : V}
    (huv : D.Adj u v) : u ∈ C ∨ v ∈ C := hC huv

/-- `C` is a vertex cover of `D` iff every vertex outside `C` has its undirected neighborhood in
`C`. -/
theorem isVertexCover_iff_undirectedNeighborSet_subset {D : Digraph V} {C : Set V} :
    IsVertexCover D C ↔ ∀ x ∉ C, undirectedNeighborSet D x ⊆ C := by
  refine ⟨fun hC x hx y hy ↦ ?_, fun h u v huv ↦ ?_⟩
  · rcases mem_undirectedNeighborSet_iff.mp hy with hxy | hyx
    exacts [(hC hxy).resolve_left hx, (hC hyx).resolve_right hx]
  · by_cases hu : u ∈ C
    · exact .inl hu
    · exact .inr (h u hu (mem_undirectedNeighborSet_iff.mpr (.inl huv)))

/-- On a loopless digraph, `IsVertexCover D C ↔ D.toSimpleGraphInclusive.IsVertexCover C`. -/
theorem isVertexCover_iff_toSimpleGraphInclusive {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set V} : IsVertexCover D C ↔ D.toSimpleGraphInclusive.IsVertexCover C := by
  rw [isVertexCover_iff, SimpleGraph.IsVertexCover]
  refine ⟨fun hC u v huv ↦ ?_, fun hC u v huv ↦ ?_⟩
  · rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with huv' | hvu'
    exacts [hC huv', (hC hvu').symm]
  · refine hC ?_
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨hloop.ne_of_adj huv, .inl huv⟩

/-- If `C` is a vertex cover of `D`, then `Subtype.val ⁻¹' C` is a vertex cover of `D.induce T`. -/
theorem IsVertexCover.induce {D : Digraph V} {C : Set V} (hC : IsVertexCover D C) (T : Set V) :
    IsVertexCover (D.induce T) (Subtype.val ⁻¹' C) :=
  fun _ _ huv ↦ hC (Digraph.induce_adj.mp huv)

/-- A vertex cover `C` is minimal if no proper subset of `C` is a vertex cover of `D`. -/
def IsMinimalVertexCover (D : Digraph V) (C : Set V) : Prop := Minimal (IsVertexCover D) C

lemma isMinimalVertexCover_def (D : Digraph V) (C : Set V) :
    IsMinimalVertexCover D C = Minimal (IsVertexCover D) C := Eq.refl _

@[simp, grind =] theorem isMinimalVertexCover_iff {D : Digraph V} {C : Set V} :
    IsMinimalVertexCover D C ↔
      IsVertexCover D C ∧ ∀ ⦃C' : Set V⦄, IsVertexCover D C' → C' ⊆ C → C ⊆ C' := .rfl

theorem IsMinimalVertexCover.isVertexCover {D : Digraph V} {C : Set V}
    (h : IsMinimalVertexCover D C) : IsVertexCover D C := h.1

/-- On a loopless digraph,
`IsMinimalVertexCover D C ↔ D.toSimpleGraphInclusive.IsMinimalVertexCover C`. -/
theorem isMinimalVertexCover_iff_toSimpleGraphInclusive {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set V} :
    IsMinimalVertexCover D C ↔ D.toSimpleGraphInclusive.IsMinimalVertexCover C := by
  simp only [isMinimalVertexCover_iff, SimpleGraph.isMinimalVertexCover_iff,
    isVertexCover_iff_toSimpleGraphInclusive hloop]

/-- First partition piece `L₁^D(C)`: vertices in `C` with an out-neighbor outside `C`. -/
def coverL1 (D : Digraph V) (C : Set V) : Set V := {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty}

lemma coverL1_def (D : Digraph V) (C : Set V) :
    coverL1 D C = {x ∈ C | (D.outNeighborSet x ∩ Cᶜ).Nonempty} := Eq.refl _

@[simp, grind =] theorem mem_coverL1_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverL1 D C ↔ x ∈ C ∧ ∃ y, D.Adj x y ∧ y ∉ C := .rfl

/-- Second partition piece `L₂^D(C)`: vertices in `C \ L₁^D(C)` with an in-neighbor outside `C`. -/
def coverL2 (D : Digraph V) (C : Set V) : Set V :=
  {x ∈ C | x ∉ coverL1 D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty}

lemma coverL2_def (D : Digraph V) (C : Set V) :
    coverL2 D C = {x ∈ C | x ∉ coverL1 D C ∧ (D.inNeighborSet x ∩ Cᶜ).Nonempty} := Eq.refl _

@[simp, grind =] theorem mem_coverL2_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverL2 D C ↔ x ∈ C ∧ (∀ y, D.Adj x y → y ∈ C) ∧ ∃ y, D.Adj y x ∧ y ∉ C := by
  rw [coverL2_def, Set.mem_sep_iff, mem_coverL1_iff]
  refine and_congr_right fun hxC ↦ and_congr_left ?_; simp [hxC]

/-- Third partition piece `L₃^D(C) = C \ (L₁^D(C) ∪ L₂^D(C))`. -/
def coverL3 (D : Digraph V) (C : Set V) : Set V := C \ (coverL1 D C ∪ coverL2 D C)

lemma coverL3_def (D : Digraph V) (C : Set V) :
    coverL3 D C = C \ (coverL1 D C ∪ coverL2 D C) := Eq.refl _

@[simp, grind =] theorem mem_coverL3_iff {D : Digraph V} {C : Set V} {x : V} :
    x ∈ coverL3 D C ↔ x ∈ C ∧ (∀ y, D.Adj x y → y ∈ C) ∧ ∀ y, D.Adj y x → y ∈ C := by
  rw [coverL3_def, Set.mem_sdiff, Set.mem_union, mem_coverL1_iff, mem_coverL2_iff]
  refine and_congr_right fun hxC ↦ ?_
  simp only [hxC, true_and, not_or, not_exists, not_and, not_not]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂ h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ ↦ h₂⟩⟩

theorem coverL1_subset (D : Digraph V) (C : Set V) : coverL1 D C ⊆ C := fun _ h ↦ h.1
theorem coverL2_subset (D : Digraph V) (C : Set V) : coverL2 D C ⊆ C := fun _ h ↦ h.1
theorem coverL3_subset (D : Digraph V) (C : Set V) : coverL3 D C ⊆ C := fun _ h ↦ h.1

theorem disjoint_coverL1_coverL2 (D : Digraph V) (C : Set V) :
    Disjoint (coverL1 D C) (coverL2 D C) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.1 h₁

theorem disjoint_coverL1_coverL3 (D : Digraph V) (C : Set V) :
    Disjoint (coverL1 D C) (coverL3 D C) := Set.disjoint_left.mpr fun _ h₁ h₃ ↦ h₃.2 (.inl h₁)

theorem disjoint_coverL2_coverL3 (D : Digraph V) (C : Set V) :
    Disjoint (coverL2 D C) (coverL3 D C) := Set.disjoint_left.mpr fun _ h₂ h₃ ↦ h₃.2 (.inr h₂)

/-- The sets `L₁^D(C)`, `L₂^D(C)`, and `L₃^D(C)` partition `C`. -/
theorem coverL1_union_coverL2_union_coverL3 (D : Digraph V) (C : Set V) :
    coverL1 D C ∪ coverL2 D C ∪ coverL3 D C = C := by
  ext x; simp only [Set.mem_union, coverL3_def, Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun h₁₂ ↦ h₁₂.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1)) (fun h₃ ↦ h₃.1),
    fun hx ↦ by by_cases h₁₂ : x ∈ coverL1 D C ∪ coverL2 D C <;>
      [exact .inl h₁₂; exact .inr ⟨hx, h₁₂⟩]⟩

/-- `L₂^D(C) ∪ L₃^D(C) = C \ L₁^D(C)`. -/
theorem coverL2_union_coverL3_eq (D : Digraph V) (C : Set V) :
    coverL2 D C ∪ coverL3 D C = C \ coverL1 D C := by
  ext x; simp only [Set.mem_union, Set.mem_sdiff, mem_coverL1_iff, mem_coverL2_iff,
    mem_coverL3_iff, not_and, not_exists, not_not]
  refine ⟨fun h ↦ h.elim (fun ⟨hx, h₁, _⟩ ↦ ⟨hx, fun _ ↦ h₁⟩)
      (fun ⟨hx, h₁, _⟩ ↦ ⟨hx, fun _ ↦ h₁⟩), fun ⟨hx, h₁⟩ ↦ ?_⟩
  by_cases h₂ : ∃ y, D.Adj y x ∧ y ∉ C
  · exact .inl ⟨hx, h₁ hx, h₂⟩
  · exact .inr ⟨hx, h₁ hx, fun y hy ↦ by_contra fun hyC ↦ h₂ ⟨y, hy, hyC⟩⟩

/-- Characterization of `L₃^D(C)`: `coverL3 D C = {x ∈ C | undirectedNeighborSet D x ⊆ C}`. -/
theorem coverL3_eq (D : Digraph V) (C : Set V) :
    coverL3 D C = {x ∈ C | undirectedNeighborSet D x ⊆ C} := by
  ext x; rw [mem_coverL3_iff, Set.mem_sep_iff, Set.subset_def]
  simp only [mem_undirectedNeighborSet_iff, or_imp, forall_and]

/-- Removing `x ∈ coverL3 D C` from a vertex cover `C` of a loopless digraph leaves a vertex cover.
-/
theorem IsVertexCover.sdiff_singleton_of_mem_coverL3 {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set V} (hC : IsVertexCover D C) {x : V} (hx : x ∈ coverL3 D C) :
    IsVertexCover D (C \ {x}) := by
  rw [mem_coverL3_iff] at hx; intro u v huv; have hne := hloop.ne_of_adj huv
  rcases hC huv with hu | hv
  · by_cases hux : u = x
    · exact .inr ⟨hx.2.1 v (hux ▸ huv), fun hvx ↦ hne (hux.trans hvx.symm)⟩
    · exact .inl ⟨hu, hux⟩
  · by_cases hvx : v = x
    · exact .inl ⟨hx.2.2 u (hvx ▸ huv), fun hux ↦ hne (hux.trans hvx.symm)⟩
    · exact .inr ⟨hv, hvx⟩

/-- Removing an independent set `Z ⊆ coverL3 D C` from a vertex cover `C` leaves a vertex cover. -/
theorem IsVertexCover.sdiff_of_subset_coverL3_of_indep {D : Digraph V}
    {C Z : Set V} (hC : IsVertexCover D C) (hZ : Z ⊆ coverL3 D C)
    (hind : ∀ ⦃u v : V⦄, u ∈ Z → v ∈ Z → ¬ D.Adj u v) :
    IsVertexCover D (C \ Z) := by
  intro u v huv
  rcases hC huv with hu | hv
  · by_cases huZ : u ∈ Z
    · exact .inr ⟨(mem_coverL3_iff.mp (hZ huZ)).2.1 v huv, fun hvZ ↦ hind huZ hvZ huv⟩
    · exact .inl ⟨hu, huZ⟩
  · by_cases hvZ : v ∈ Z
    · exact .inl ⟨(mem_coverL3_iff.mp (hZ hvZ)).2.2 u huv, fun huZ ↦ hind huZ hvZ huv⟩
    · exact .inr ⟨hv, hvZ⟩

/-- A vertex `x` satisfies the strong vertex cover (SVC) condition on `C` if some in-neighbor `y`
of `x` lies in `L₂^D(C) ∪ L₃^D(C)` and has weight `2 ≤ w y`. -/
def IsSVCSupported (D : Digraph V) (w : V → ℕ) (C : Set V) (x : V) : Prop :=
  ∃ y, D.Adj y x ∧ y ∈ coverL2 D C ∪ coverL3 D C ∧ 2 ≤ w y

lemma isSVCSupported_def (D : Digraph V) (w : V → ℕ) (C : Set V) (x : V) :
    IsSVCSupported D w C x =
      ∃ y, D.Adj y x ∧ y ∈ coverL2 D C ∪ coverL3 D C ∧ 2 ≤ w y := Eq.refl _

@[simp, grind =] theorem isSVCSupported_iff {D : Digraph V} {w : V → ℕ} {C : Set V} {x : V} :
    IsSVCSupported D w C x ↔ ∃ y, D.Adj y x ∧ y ∈ coverL2 D C ∪ coverL3 D C ∧ 2 ≤ w y := .rfl

/-- Intersection characterization of `IsSVCSupported`:
`(D.inNeighborSet x ∩ nontrivialWeightVertices w ∩ (C \ coverL1 D C)).Nonempty`. -/
theorem isSVCSupported_iff_nonempty {D : Digraph V} {w : V → ℕ} {C : Set V} {x : V} :
    IsSVCSupported D w C x ↔
      (D.inNeighborSet x ∩ nontrivialWeightVertices w ∩ (C \ coverL1 D C)).Nonempty := by
  rw [← coverL2_union_coverL3_eq, isSVCSupported_iff]
  exact ⟨fun ⟨y, hyx, hyC, hwy⟩ ↦ ⟨y, ⟨⟨hyx, hwy⟩, hyC⟩⟩,
    fun ⟨y, ⟨⟨hyx, hwy⟩, hyC⟩⟩ ↦ ⟨y, hyx, hyC, hwy⟩⟩

/-- A vertex cover `C` of `D` is strong if every `x ∈ L₃^D(C)` satisfies `IsSVCSupported D w C x`.
-/
def IsStrongVertexCover (D : Digraph V) (w : V → ℕ) (C : Set V) : Prop :=
  IsVertexCover D C ∧ ∀ ⦃x : V⦄, x ∈ coverL3 D C → IsSVCSupported D w C x

lemma isStrongVertexCover_def (D : Digraph V) (w : V → ℕ) (C : Set V) :
    IsStrongVertexCover D w C =
      (IsVertexCover D C ∧ ∀ ⦃x : V⦄, x ∈ coverL3 D C → IsSVCSupported D w C x) := Eq.refl _

@[simp, grind =] theorem isStrongVertexCover_iff {D : Digraph V} {w : V → ℕ} {C : Set V} :
    IsStrongVertexCover D w C ↔
      IsVertexCover D C ∧ ∀ ⦃x : V⦄, x ∈ coverL3 D C → IsSVCSupported D w C x := .rfl

theorem IsStrongVertexCover.isVertexCover {D : Digraph V} {w : V → ℕ} {C : Set V}
    (h : IsStrongVertexCover D w C) : IsVertexCover D C := h.1

theorem IsStrongVertexCover.isSVCSupported {D : Digraph V} {w : V → ℕ} {C : Set V}
    (h : IsStrongVertexCover D w C) {x : V} (hx : x ∈ coverL3 D C) : IsSVCSupported D w C x :=
  h.2 hx

/-- Intersection characterization of strong vertex covers. -/
theorem isStrongVertexCover_iff_nonempty {D : Digraph V} {w : V → ℕ} {C : Set V} :
    IsStrongVertexCover D w C ↔ IsVertexCover D C ∧ ∀ ⦃x : V⦄, x ∈ coverL3 D C →
      (D.inNeighborSet x ∩ nontrivialWeightVertices w ∩ (C \ coverL1 D C)).Nonempty := by
  simp only [isStrongVertexCover_iff, isSVCSupported_iff_nonempty]

/-- Every minimal vertex cover of a loopless digraph is a strong vertex cover. -/
theorem IsMinimalVertexCover.isStrongVertexCover {D : Digraph V} (hloop : D.IsLoopless)
    (w : V → ℕ) {C : Set V} (hC : IsMinimalVertexCover D C) : IsStrongVertexCover D w C := by
  refine ⟨hC.isVertexCover, fun x hx ↦ ?_⟩
  have hsub := hC.2 (hC.isVertexCover.sdiff_singleton_of_mem_coverL3 hloop hx) Set.sdiff_subset
  exact False.elim ((hsub (coverL3_subset D C hx)).2 rfl)

/-- A strong vertex cover `C` is maximal if no strictly larger strong vertex cover exists. -/
def IsMaximalStrongVertexCover (D : Digraph V) (w : V → ℕ) (C : Set V) : Prop :=
  Maximal (IsStrongVertexCover D w) C

lemma isMaximalStrongVertexCover_def (D : Digraph V) (w : V → ℕ) (C : Set V) :
    IsMaximalStrongVertexCover D w C = Maximal (IsStrongVertexCover D w) C := Eq.refl _

@[simp, grind =] theorem isMaximalStrongVertexCover_iff {D : Digraph V} {w : V → ℕ} {C : Set V} :
    IsMaximalStrongVertexCover D w C ↔ IsStrongVertexCover D w C ∧
      ∀ ⦃C' : Set V⦄, IsStrongVertexCover D w C' → C ⊆ C' → C' ⊆ C := .rfl

theorem IsMaximalStrongVertexCover.isStrongVertexCover {D : Digraph V} {w : V → ℕ} {C : Set V}
    (h : IsMaximalStrongVertexCover D w C) : IsStrongVertexCover D w C := h.1

theorem IsMaximalStrongVertexCover.isVertexCover {D : Digraph V} {w : V → ℕ} {C : Set V}
    (h : IsMaximalStrongVertexCover D w C) : IsVertexCover D C := h.1.1

theorem IsMaximalStrongVertexCover.subset_of_subset {D : Digraph V} {w : V → ℕ} {C C' : Set V}
    (h : IsMaximalStrongVertexCover D w C) (hC' : IsStrongVertexCover D w C') (hsub : C ⊆ C') :
    C' ⊆ C := h.2 hC' hsub

theorem IsMaximalStrongVertexCover.eq_of_subset {D : Digraph V} {w : V → ℕ} {C C' : Set V}
    (h : IsMaximalStrongVertexCover D w C) (hC' : IsStrongVertexCover D w C') (hsub : C ⊆ C') :
    C' = C := Set.Subset.antisymm (h.2 hC' hsub) hsub

/-- On finite `V`, every strong vertex cover `C'` is contained in a maximal strong vertex cover. -/
theorem IsStrongVertexCover.exists_subset_isMaximalStrongVertexCover [Finite V] {D : Digraph V}
    {w : V → ℕ} {C' : Set V} (hC' : IsStrongVertexCover D w C') :
    ∃ C : Set V, C' ⊆ C ∧ IsMaximalStrongVertexCover D w C := by
  let S : Set (Set V) := {C : Set V | C' ⊆ C ∧ IsStrongVertexCover D w C}
  obtain ⟨C, hCS, hCmax⟩ := (Set.toFinite S).exists_maximal ⟨C', Set.Subset.rfl, hC'⟩
  exact ⟨C, hCS.1, hCS.2, fun C'' hC'' hsub ↦ hCmax ⟨hCS.1.trans hsub, hC''⟩ hsub⟩

end VertexCovers

/-! ### 3. Strong vertex cover pruning lemmas -/

section PruningLemmas
variable {V : Type*}

/-- Monotonicity of `IsSVCSupported` along vertex cover inclusions `C₁ ⊆ C₂`. -/
theorem IsSVCSupported.mono_cover {D : Digraph V} {w : V → ℕ} {C₁ C₂ : Set V} (hsub : C₁ ⊆ C₂)
    {x : V} (hx₃ : x ∈ coverL3 D C₁) (hsvc : IsSVCSupported D w C₁ x) :
    x ∈ coverL3 D C₂ ∧ IsSVCSupported D w C₂ x := by
  rw [coverL3_eq, Set.mem_sep_iff] at hx₃ ⊢; refine ⟨⟨hsub hx₃.1, hx₃.2.trans hsub⟩, ?_⟩
  obtain ⟨y, hyx, hy₁, hwy⟩ := hsvc; rw [coverL2_union_coverL3_eq] at hy₁
  refine ⟨y, hyx, ?_, hwy⟩; rw [coverL2_union_coverL3_eq]
  refine ⟨hsub hy₁.1, fun hyC₂ ↦ hy₁.2 ?_⟩; rw [mem_coverL1_iff] at hyC₂ ⊢
  exact ⟨hy₁.1, hyC₂.2.imp fun z hz ↦ ⟨hz.1, fun hz₁ ↦ hz.2 (hsub hz₁)⟩⟩

private lemma exists_maximal_isStrongVertexCover_subset_aux [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) {w : V → ℕ} {C : Set V} :
    ∀ n : ℕ, ∀ C₀ : Set V, C₀ ⊆ C → IsVertexCover D C₀ →
      C \ C₀ ⊆ {z ∈ coverL3 D C | ¬ IsSVCSupported D w C z} →
      (C₀ ∩ {z ∈ coverL3 D C | ¬ IsSVCSupported D w C z}).ncard = n →
      ∃ C' : Set V, C' ⊆ C ∧ IsStrongVertexCover D w C' ∧
        (∀ C'' : Set V, IsStrongVertexCover D w C'' → C'' ⊆ C → ¬ C' ⊂ C'') ∧
        C \ C' ⊆ {z ∈ coverL3 D C | ¬ IsSVCSupported D w C z} ∧
        ∀ x : V, x ∉ coverL1 D C → 2 ≤ w x → x ∉ coverL1 D C' := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C₀ hC₀sub hC₀ hdiff hcard
    set J : Set V := {z ∈ coverL3 D C | ¬ IsSVCSupported D w C z}
    by_cases hex : (coverL3 D C₀ ∩ J).Nonempty
    · obtain ⟨z, hz₃, hzJ⟩ := hex; have hzC₀ := coverL3_subset D C₀ hz₃
      have hsub_lt : (C₀ \ {z}) ∩ J ⊂ C₀ ∩ J :=
        ⟨fun _ hu ↦ ⟨hu.1.1, hu.2⟩, fun hsub ↦ (hsub ⟨hzC₀, hzJ⟩).1.2 rfl⟩
      refine ih _ (hcard ▸ Set.ncard_lt_ncard hsub_lt (Set.toFinite _)) (C₀ \ {z})
        (Set.sdiff_subset.trans hC₀sub) (hC₀.sdiff_singleton_of_mem_coverL3 hloop hz₃)
        (fun u hu ↦ if huz : u = z then huz ▸ hzJ
          else hdiff ⟨hu.1, fun huC₀ ↦ hu.2 ⟨huC₀, huz⟩⟩) rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hex
      have hstrong : IsStrongVertexCover D w C₀ := by
        refine ⟨hC₀, fun x hx₃ ↦ ?_⟩
        have hxC : x ∈ coverL3 D C := by
          rw [coverL3_eq, Set.mem_sep_iff] at hx₃ ⊢; exact ⟨hC₀sub hx₃.1, hx₃.2.trans hC₀sub⟩
        have hxJ : x ∉ J := fun hmem ↦ by have : x ∈ (∅ : Set V) := hex ▸ ⟨hx₃, hmem⟩; exact this
        obtain ⟨y, hyx, hy₁, hwy⟩ := by_contra fun hnot ↦ hxJ ⟨hxC, hnot⟩
        have hyC₀ : y ∈ C₀ := by
          rw [coverL3_eq, Set.mem_sep_iff] at hx₃
          exact hx₃.2 (mem_undirectedNeighborSet_iff.mpr (.inr hyx))
        refine ⟨y, hyx, ?_, hwy⟩; rw [coverL2_union_coverL3_eq] at hy₁ ⊢
        refine ⟨hyC₀, fun hyL₁ ↦ ?_⟩; obtain ⟨_, z, hyz, hzC₀⟩ := mem_coverL1_iff.mp hyL₁
        have hzC : z ∈ C := by_contra fun hznot ↦ hy₁.2 (mem_coverL1_iff.mpr ⟨hy₁.1, z, hyz, hznot⟩)
        exact (hdiff ⟨hzC, hzC₀⟩).2 ⟨y, hyz, coverL2_union_coverL3_eq D C ▸ hy₁, hwy⟩
      refine ⟨C₀, hC₀sub, hstrong, fun C'' hC'' hC''sub hssub ↦ ?_, hdiff,
        fun x hxL₁ hwx hxL₁' ↦ ?_⟩
      · obtain ⟨z, hzC'', hzC₀⟩ := Set.exists_of_ssubset hssub
        have hz₃'' : z ∈ coverL3 D C'' := by
          rw [coverL3_eq, Set.mem_sep_iff]
          exact ⟨hzC'', ((isVertexCover_iff_undirectedNeighborSet_subset.mp hC₀) z hzC₀).trans
            hssub.subset⟩
        exact (hdiff ⟨hC''sub hzC'', hzC₀⟩).2
          (IsSVCSupported.mono_cover hC''sub hz₃'' (hC''.2 hz₃'')).2
      · obtain ⟨hxC₀, z, hxz, hzC₀⟩ := mem_coverL1_iff.mp hxL₁'; have hxC := hC₀sub hxC₀
        have hzC : z ∈ C := by_contra fun hznot ↦ hxL₁ (mem_coverL1_iff.mpr ⟨hxC, z, hxz, hznot⟩)
        exact (hdiff ⟨hzC, hzC₀⟩).2
          ⟨x, hxz, (coverL2_union_coverL3_eq D C).symm ▸ ⟨hxC, hxL₁⟩, hwx⟩

/-- Combined pruning theorem on finite loopless digraphs: any vertex cover `C` contains a strong
vertex cover `C' ⊆ C` maximal among strong vertex covers in `C`, removing only non-SVC-supported
elements of `L₃^D(C)` and keeping non-`L₁^D(C)` vertices of weight `≥ 2` outside `L₁^D(C')`. -/
theorem IsVertexCover.exists_maximal_isStrongVertexCover_subset_full [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) {w : V → ℕ} {C : Set V} (hC : IsVertexCover D C) :
    ∃ C' : Set V, C' ⊆ C ∧ IsStrongVertexCover D w C' ∧
      (∀ C'' : Set V, IsStrongVertexCover D w C'' → C'' ⊆ C → ¬ C' ⊂ C'') ∧
      C \ C' ⊆ {z ∈ coverL3 D C | ¬ IsSVCSupported D w C z} ∧
      ∀ x : V, x ∉ coverL1 D C → 2 ≤ w x → x ∉ coverL1 D C' :=
  exists_maximal_isStrongVertexCover_subset_aux hloop _ C Set.Subset.rfl hC
    (by rw [Set.sdiff_self]; exact Set.empty_subset _) rfl

/-- Every vertex cover `C` of a finite loopless digraph contains an inclusion-maximal strong vertex
cover inside `C`. -/
theorem IsVertexCover.exists_maximal_isStrongVertexCover_subset [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) {w : V → ℕ} {C : Set V} (hC : IsVertexCover D C) :
    ∃ C' : Set V, C' ⊆ C ∧ IsStrongVertexCover D w C' ∧
      ∀ C'' : Set V, IsStrongVertexCover D w C'' → C'' ⊆ C → ¬ C' ⊂ C'' := by
  obtain ⟨C', h₁, h₂, h₃, _⟩ := hC.exists_maximal_isStrongVertexCover_subset_full hloop (w := w)
  exact ⟨C', h₁, h₂, h₃⟩

/-- Every vertex cover `C` of a finite loopless digraph contains a strong vertex cover `C' ⊆ C`
keeping every `x ∉ L₁^D(C)` with `2 ≤ w x` outside `L₁^D(C')`. -/
theorem IsVertexCover.exists_isStrongVertexCover_subset_notMem_coverL1 [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) {w : V → ℕ} {C : Set V} (hC : IsVertexCover D C) :
    ∃ C' : Set V, C' ⊆ C ∧ IsStrongVertexCover D w C' ∧
      ∀ x : V, x ∉ coverL1 D C → 2 ≤ w x → x ∉ coverL1 D C' := by
  obtain ⟨C', h₁, h₂, _, _, h₅⟩ := hC.exists_maximal_isStrongVertexCover_subset_full hloop (w := w)
  exact ⟨C', h₁, h₂, h₅⟩

/-- If `C` is a vertex cover of a finite loopless digraph and `¬ undirectedNeighborSet D x ⊆ C`,
then some strong vertex cover `C' ⊆ C` contains `x`. -/
theorem IsVertexCover.exists_isStrongVertexCover_subset_mem_of_not_subset [Finite V]
    {D : Digraph V} (hloop : D.IsLoopless) (w : V → ℕ) {C : Set V} (hC : IsVertexCover D C)
    {x : V} (hx : ¬ undirectedNeighborSet D x ⊆ C) :
    ∃ C' : Set V, C' ⊆ C ∧ IsStrongVertexCover D w C' ∧ x ∈ C' := by
  obtain ⟨C', hsub, hstrong, _⟩ := hC.exists_maximal_isStrongVertexCover_subset hloop (w := w)
  obtain ⟨y, hyN, hyC⟩ := Set.not_subset.mp hx; refine ⟨C', hsub, hstrong, ?_⟩
  rcases mem_undirectedNeighborSet_iff.mp hyN with hxy | hyx
  exacts [(hstrong.isVertexCover hxy).resolve_right (fun hy ↦ hyC (hsub hy)),
    (hstrong.isVertexCover hyx).resolve_left (fun hy ↦ hyC (hsub hy))]

/-- If `C` is a vertex cover of a finite loopless digraph and `x ∈ C \ coverL3 D C`, then some
strong vertex cover `C' ⊆ C` contains `x`. -/
theorem IsVertexCover.exists_isStrongVertexCover_subset_mem [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (w : V → ℕ) {C : Set V} (hC : IsVertexCover D C) {x : V}
    (hxC : x ∈ C) (hx : x ∉ coverL3 D C) :
    ∃ C' : Set V, C' ⊆ C ∧ IsStrongVertexCover D w C' ∧ x ∈ C' :=
  hC.exists_isStrongVertexCover_subset_mem_of_not_subset hloop w fun hsub ↦
    hx (coverL3_eq D C ▸ ⟨hxC, hsub⟩)

/-- On the connected weighted oriented path `0 → 1`, `C = {1}` is a vertex cover and
`0 ∉ coverL3 D C`, yet no subset `C' ⊆ C` contains `0` (refuting the unamended omission of
`x ∈ C`). -/
theorem not_forall_exists_isStrongVertexCover_subset_mem_of_notMem_coverL3 :
    ∃ (w : Fin 2 → ℕ) (C : Set (Fin 2)) (x : Fin 2),
      IsWeightedOrientedGraph (Digraph.orientedPath 2) w ∧
      (Digraph.orientedPath 2).toSimpleGraphInclusive.Connected ∧
      IsVertexCover (Digraph.orientedPath 2) C ∧
      x ∉ coverL3 (Digraph.orientedPath 2) C ∧
      ¬ ∃ C' : Set (Fin 2), C' ⊆ C ∧
        IsStrongVertexCover (Digraph.orientedPath 2) w C' ∧ x ∈ C' := by
  refine ⟨fun _ ↦ 1, {(1 : Fin 2)}, (0 : Fin 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Digraph.isOriented_orientedPath 2, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  · have hrt := Digraph.isRootedTree_orientedPath (n := 2) (by omega)
    exact hrt.isOrientedTree.connected_toSimpleGraphInclusive
  · intro u v huv; rw [Digraph.orientedPath_adj] at huv
    exact .inr (Fin.ext (by have := u.isLt; have := v.isLt; omega))
  · intro h0; have hmem := coverL3_subset _ _ h0; simp at hmem
  · rintro ⟨C', hsub, _, h0⟩; have h1 := hsub h0; simp at h1

end PruningLemmas

/-! ### 4. Naturally oriented paths and common-sink path families -/

section PathFamilies

/-- A digraph `D` on `V` is a naturally oriented path of order `n` if `D` is isomorphic to
`Digraph.orientedPath n`. -/
def IsNaturallyOrientedPath {V : Type*} (D : Digraph V) (n : ℕ) : Prop :=
  Nonempty (D.Iso (Digraph.orientedPath n))

lemma isNaturallyOrientedPath_def {V : Type*} (D : Digraph V) (n : ℕ) :
    IsNaturallyOrientedPath D n = Nonempty (D.Iso (Digraph.orientedPath n)) := Eq.refl _

@[simp] theorem isNaturallyOrientedPath_orientedPath (n : ℕ) :
    IsNaturallyOrientedPath (Digraph.orientedPath n) n :=
  ⟨RelIso.refl _⟩

/-- Left-arm vertex `y_{i+1}` (`0 ≤ i < m`) in `commonSinkPathOne m n` on `Fin (m + 1 + n)`. -/
def yVertexOne (m n : ℕ) (i : Fin m) : Fin (m + 1 + n) := ⟨i.val, by omega⟩

/-- Common sink vertex `z_1` in `commonSinkPathOne m n` on `Fin (m + 1 + n)`. -/
def sinkVertexOne (m n : ℕ) : Fin (m + 1 + n) := ⟨m, by omega⟩

/-- Right-arm vertex `x_{j+1}` (`0 ≤ j < n`) in `commonSinkPathOne m n` on `Fin (m + 1 + n)`,
ordered so `x_1 = m + n` down to `x_n = m + 1` along the path. -/
def xVertexOne (m n : ℕ) (j : Fin n) : Fin (m + 1 + n) := ⟨m + n - j.val, by omega⟩

@[simp] theorem val_yVertexOne (m n : ℕ) (i : Fin m) : (yVertexOne m n i).val = i.val := Eq.refl _
@[simp] theorem val_sinkVertexOne (m n : ℕ) : (sinkVertexOne m n).val = m := Eq.refl _
@[simp] theorem val_xVertexOne (m n : ℕ) (j : Fin n) :
    (xVertexOne m n j).val = m + n - j.val := Eq.refl _

/-- Union of two naturally oriented paths `y_1 → ⋯ → y_m → z_1 ← x_n ← ⋯ ← x_1` meeting at a single
common sink `z_1` on `Fin (m + 1 + n)`. -/
def commonSinkPathOne (m n : ℕ) : Digraph (Fin (m + 1 + n)) where
  Adj u v := (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val)

lemma commonSinkPathOne_def (m n : ℕ) :
    commonSinkPathOne m n =
      ⟨fun u v ↦ (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val)⟩ := Eq.refl _

@[simp, grind =] theorem commonSinkPathOne_adj (m n : ℕ) (u v : Fin (m + 1 + n)) :
    (commonSinkPathOne m n).Adj u v ↔
      (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val) := .rfl

/-- `commonSinkPathOne m n` is an orientation of `SimpleGraph.pathGraph (m + 1 + n)`. -/
theorem isOrientationOf_commonSinkPathOne (m n : ℕ) :
    (commonSinkPathOne m n).IsOrientationOf (SimpleGraph.pathGraph (m + 1 + n)) := by
  refine ⟨fun u v huv hvu ↦ by simp only [commonSinkPathOne_adj] at huv hvu; omega, ?_⟩
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, commonSinkPathOne_adj,
    SimpleGraph.pathGraph_adj]
  refine ⟨fun h ↦ by omega, fun h ↦ ⟨fun heq ↦ by subst heq; omega, by omega⟩⟩

theorem isOriented_commonSinkPathOne (m n : ℕ) : (commonSinkPathOne m n).IsOriented :=
  (isOrientationOf_commonSinkPathOne m n).isOriented

@[simp] theorem isSink_sinkVertexOne (m n : ℕ) :
    (commonSinkPathOne m n).IsSink (sinkVertexOne m n) := by
  intro v hv; simp only [commonSinkPathOne_adj, val_sinkVertexOne] at hv; omega

/-- Left-arm vertex `y_{i+1}` (`0 ≤ i < m`) in `commonSinkPathTwo m n` on `Fin (m + 2 + n)`. -/
def yVertexTwo (m n : ℕ) (i : Fin m) : Fin (m + 2 + n) := ⟨i.val, by omega⟩

/-- Intermediate vertex `z_1` in `commonSinkPathTwo m n` on `Fin (m + 2 + n)`. -/
def zOneVertexTwo (m n : ℕ) : Fin (m + 2 + n) := ⟨m, by omega⟩

/-- Common sink vertex `z_2` in `commonSinkPathTwo m n` on `Fin (m + 2 + n)`. -/
def sinkVertexTwo (m n : ℕ) : Fin (m + 2 + n) := ⟨m + 1, by omega⟩

/-- Right-arm vertex `x_{j+1}` (`0 ≤ j < n`) in `commonSinkPathTwo m n` on `Fin (m + 2 + n)`. -/
def xVertexTwo (m n : ℕ) (j : Fin n) : Fin (m + 2 + n) := ⟨m + 1 + n - j.val, by omega⟩

@[simp] theorem val_yVertexTwo (m n : ℕ) (i : Fin m) : (yVertexTwo m n i).val = i.val := Eq.refl _
@[simp] theorem val_zOneVertexTwo (m n : ℕ) : (zOneVertexTwo m n).val = m := Eq.refl _
@[simp] theorem val_sinkVertexTwo (m n : ℕ) : (sinkVertexTwo m n).val = m + 1 := Eq.refl _
@[simp] theorem val_xVertexTwo (m n : ℕ) (j : Fin n) :
    (xVertexTwo m n j).val = m + 1 + n - j.val := Eq.refl _

/-- Union of two naturally oriented paths `y_1 → ⋯ → y_m → z_1 → z_2 ← x_n ← ⋯ ← x_1` meeting at
common sink `z_2` on `Fin (m + 2 + n)`. -/
def commonSinkPathTwo (m n : ℕ) : Digraph (Fin (m + 2 + n)) where
  Adj u v := (u.val < m + 1 ∧ u.val + 1 = v.val) ∨ (m + 1 ≤ v.val ∧ v.val + 1 = u.val)

lemma commonSinkPathTwo_def (m n : ℕ) :
    commonSinkPathTwo m n =
      ⟨fun u v ↦ (u.val < m + 1 ∧ u.val + 1 = v.val) ∨ (m + 1 ≤ v.val ∧ v.val + 1 = u.val)⟩ :=
  Eq.refl _

@[simp, grind =] theorem commonSinkPathTwo_adj (m n : ℕ) (u v : Fin (m + 2 + n)) :
    (commonSinkPathTwo m n).Adj u v ↔
      (u.val < m + 1 ∧ u.val + 1 = v.val) ∨ (m + 1 ≤ v.val ∧ v.val + 1 = u.val) := .rfl

/-- `commonSinkPathTwo m n` is an orientation of `SimpleGraph.pathGraph (m + 2 + n)`. -/
theorem isOrientationOf_commonSinkPathTwo (m n : ℕ) :
    (commonSinkPathTwo m n).IsOrientationOf (SimpleGraph.pathGraph (m + 2 + n)) := by
  refine ⟨fun u v huv hvu ↦ by simp only [commonSinkPathTwo_adj] at huv hvu; omega, ?_⟩
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, commonSinkPathTwo_adj,
    SimpleGraph.pathGraph_adj]
  refine ⟨fun h ↦ by omega, fun h ↦ ⟨fun heq ↦ by subst heq; omega, by omega⟩⟩

theorem isOriented_commonSinkPathTwo (m n : ℕ) : (commonSinkPathTwo m n).IsOriented :=
  (isOrientationOf_commonSinkPathTwo m n).isOriented

@[simp] theorem isSink_sinkVertexTwo (m n : ℕ) :
    (commonSinkPathTwo m n).IsSink (sinkVertexTwo m n) := by
  intro v hv; simp only [commonSinkPathTwo_adj, val_sinkVertexTwo] at hv; omega

/-- Digraph isomorphism identifying `commonSinkPathTwo m n` with `commonSinkPathOne (m + 1) n`. -/
def commonSinkPathTwoIsoOne (m n : ℕ) :
    (commonSinkPathTwo m n).Iso (commonSinkPathOne (m + 1) n) where
  toFun u := ⟨u.val, by omega⟩
  invFun v := ⟨v.val, by omega⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl
  map_rel_iff' := .rfl

end PathFamilies

end Papers.arxiv_2205_03765
