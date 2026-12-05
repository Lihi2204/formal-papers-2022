module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Topology.Path.Arc
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents

/-!
# Straight-Line Cycle Drawings, Enclosed Regions, and Splitters

Defines straight-line edge arcs and unordered edge segments in `ℂ`, straight-line drawings of
`SimpleGraph.cycleGraph N`, bounded enclosed regions (`enclosedRegionSet`, `enclosedRegionCount`),
the maximal enclosed region count `maxCycleRegions`, and the splitter / one-off splitter predicates
from Adam Dunajski, "Maximising the number of regions when embedding a N-cycle graph"
(`arXiv:2208.02324`).

## Main declarations

- Straight-line edge arcs and unordered edge segments:
  `straightLineArc`, `straightLineArc_def`, `straightLineArc_eq`, `straightLineArc_apply`,
  `straightLineArc_range`, `straightLineArc_image_Ioo`, `edgeSegment`, `edgeSegment_def`,
  `edgeSegment_mk`, `openEdgeSegment`, `openEdgeSegment_def`, `openEdgeSegment_mk`,
  `edgeSegment_eq_range`, `openEdgeSegment_eq_image_Ioo`, `openEdgeSegment_subset_edgeSegment`,
  `isCompact_edgeSegment`, `isClosed_edgeSegment`, `convex_edgeSegment`, `edgeSegment_nonempty`,
  `left_mem_edgeSegment`, `right_mem_edgeSegment`, `mem_edgeSegment_of_mem`,
  `mem_edgeSegment_iff_endpoints_or_openEdgeSegment`, `planarDrawingSet_straightLineArc`.
- Straight-line cycle drawings and basic incidence lemmas:
  `IsStraightLineCycleDrawing`, `isStraightLineCycleDrawing_def`,
  `isStraightLineCycleDrawing_iff`, `IsStraightLineCycleDrawing.three_le`,
  `IsStraightLineCycleDrawing.isGoodDrawing`, `IsStraightLineCycleDrawing.injective_vertex`,
  `IsStraightLineCycleDrawing.vertex_notMem_openSegment`,
  `IsStraightLineCycleDrawing.disjoint_openSegment_of_incident`,
  `IsStraightLineCycleDrawing.vertex_notMem_edgeSegment`,
  `IsStraightLineCycleDrawing.mem_edgeSegment_corner_iff`,
  `IsStraightLineCycleDrawing.inter_edgeSegment_eq_of_mem`,
  `IsStraightLineCycleDrawing.inter_edgeSegment_subset_open`.
- Enclosed regions and maximal region count:
  `enclosedRegionSet`, `enclosedRegionSet_def`, `mem_enclosedRegionSet_iff`,
  `enclosedRegionCount`, `enclosedRegionCount_def`, `maxCycleRegions`, `maxCycleRegions_def`,
  `enclosedRegionCount_congr_drawingSet`, `enclosedRegionCount_add_one`.
- Splitters and one-off splitters:
  `IsSplitter`, `isSplitter_def`, `isSplitter_iff`, `IsSplitter.mem_edgeSet`,
  `IsSplitter.inter_nonempty`, `IsOneOffSplitter`, `isOneOffSplitter_def`,
  `isOneOffSplitter_iff`, `IsOneOffSplitter.mem_edgeSet`, `IsSplitter.not_isOneOffSplitter`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Section "The Problem." (lines 45–59): `straightLineArc`, `edgeSegment`, `openEdgeSegment`,
  `IsStraightLineCycleDrawing`, `enclosedRegionSet`, `enclosedRegionCount`, and `maxCycleRegions`.
- Equation  (lines 70–75): `enclosedRegionCount_add_one` (relating bounded enclosed
  regions to total complementary faces by excluding the unique unbounded outer region).
- Definition (lines 78–80) and line 81: `IsSplitter`, `IsOneOffSplitter`, and
  `IsSplitter.not_isOneOffSplitter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Straight-Line Edge Arcs and Unordered Edge Segments -/

section StraightLineEdges

variable {V : Type*}

/-- Straight-line path along `_root_.Path.segment (ν u) (ν v)` for each edge `u ~ v` of `G` under
a vertex placement `ν : V → ℂ`. -/
noncomputable def straightLineArc {G : SimpleGraph V} (ν : V → ℂ) :
    ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
  fun u v _ ↦ _root_.Path.segment (ν u) (ν v)

/-- Definitional expansion of `straightLineArc`. -/
theorem straightLineArc_def (G : SimpleGraph V) (ν : V → ℂ) :
    straightLineArc (G := G) ν = fun u v _ ↦ _root_.Path.segment (ν u) (ν v) := by
  rfl

/-- Evaluation of `straightLineArc ν` as a bundled path `_root_.Path.segment (ν u) (ν v)`. -/
theorem straightLineArc_eq {G : SimpleGraph V} (ν : V → ℂ) {u v : V} (h : G.Adj u v) :
    straightLineArc ν h = _root_.Path.segment (ν u) (ν v) := by
  rfl

/-- Pointwise evaluation of `straightLineArc` at `t : unitInterval`. -/
@[simp, grind =]
theorem straightLineArc_apply {G : SimpleGraph V} (ν : V → ℂ) {u v : V} (h : G.Adj u v)
    (t : I) :
    straightLineArc ν h t = _root_.Path.segment (ν u) (ν v) t := by
  rfl

/-- The closed trace of `straightLineArc ν h` is the real line segment
`segment ℝ (ν u) (ν v)`. -/
@[simp]
theorem straightLineArc_range {G : SimpleGraph V} (ν : V → ℂ) {u v : V} (h : G.Adj u v) :
    range (straightLineArc ν h) = segment ℝ (ν u) (ν v) :=
  _root_.Path.range_segment (ν u) (ν v)

private lemma segment_image_Ioo_eq_openSegment (p q : ℂ) :
    _root_.Path.segment p q '' Ioo (0 : I) 1 = openSegment ℝ p q := by
  ext z
  rw [openSegment_eq_image_lineMap, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t : ℝ), ⟨ht.1, ht.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl⟩

/-- The open interior of `straightLineArc ν h` is `openSegment ℝ (ν u) (ν v)`. -/
theorem straightLineArc_image_Ioo {G : SimpleGraph V} (ν : V → ℂ) {u v : V} (h : G.Adj u v) :
    straightLineArc ν h '' Ioo (0 : I) 1 = openSegment ℝ (ν u) (ν v) :=
  segment_image_Ioo_eq_openSegment (ν u) (ν v)

/-- Closed straight-line segment in `ℂ` associated to an unordered vertex pair `e : Sym2 V`. -/
noncomputable def edgeSegment (ν : V → ℂ) (e : Sym2 V) : Set ℂ :=
  Sym2.lift ⟨fun u v ↦ segment ℝ (ν u) (ν v), fun _ _ ↦ segment_symm ℝ _ _⟩ e

/-- Definitional expansion of `edgeSegment`. -/
theorem edgeSegment_def (ν : V → ℂ) (e : Sym2 V) :
    edgeSegment ν e =
      Sym2.lift ⟨fun u v ↦ segment ℝ (ν u) (ν v), fun _ _ ↦ segment_symm ℝ _ _⟩ e := by
  rfl

/-- Evaluation of `edgeSegment` on an ordered pair `s(u, v)`. -/
@[simp, grind =]
theorem edgeSegment_mk (ν : V → ℂ) (u v : V) :
    edgeSegment ν s(u, v) = segment ℝ (ν u) (ν v) := by
  rfl

/-- Open straight-line segment in `ℂ` associated to an unordered vertex pair `e : Sym2 V`. -/
noncomputable def openEdgeSegment (ν : V → ℂ) (e : Sym2 V) : Set ℂ :=
  Sym2.lift ⟨fun u v ↦ openSegment ℝ (ν u) (ν v), fun _ _ ↦ openSegment_symm ℝ _ _⟩ e

/-- Definitional expansion of `openEdgeSegment`. -/
theorem openEdgeSegment_def (ν : V → ℂ) (e : Sym2 V) :
    openEdgeSegment ν e =
      Sym2.lift ⟨fun u v ↦ openSegment ℝ (ν u) (ν v), fun _ _ ↦ openSegment_symm ℝ _ _⟩ e := by
  rfl

/-- Evaluation of `openEdgeSegment` on an ordered pair `s(u, v)`. -/
@[simp, grind =]
theorem openEdgeSegment_mk (ν : V → ℂ) (u v : V) :
    openEdgeSegment ν s(u, v) = openSegment ℝ (ν u) (ν v) := by
  rfl

/-- `edgeSegment ν s(u, v)` equals the closed range of `straightLineArc ν h`. -/
theorem edgeSegment_eq_range {G : SimpleGraph V} (ν : V → ℂ) {u v : V} (h : G.Adj u v) :
    edgeSegment ν s(u, v) = range (straightLineArc ν h) := by
  simp

/-- `openEdgeSegment ν s(u, v)` equals the open interior image of `straightLineArc ν h`. -/
theorem openEdgeSegment_eq_image_Ioo {G : SimpleGraph V} (ν : V → ℂ) {u v : V} (h : G.Adj u v) :
    openEdgeSegment ν s(u, v) = straightLineArc ν h '' Ioo (0 : I) 1 := by
  rw [openEdgeSegment_mk, straightLineArc_image_Ioo]

/-- The open edge segment lies inside the closed edge segment. -/
theorem openEdgeSegment_subset_edgeSegment (ν : V → ℂ) (e : Sym2 V) :
    openEdgeSegment ν e ⊆ edgeSegment ν e := by
  induction e using Sym2.ind with | _ u v =>
  exact openSegment_subset_segment ℝ (ν u) (ν v)

/-- Every closed edge segment in `ℂ` is compact. -/
theorem isCompact_edgeSegment (ν : V → ℂ) (e : Sym2 V) : IsCompact (edgeSegment ν e) := by
  induction e using Sym2.ind with | _ u v =>
  simpa [← _root_.Path.range_segment] using
    isCompact_range (_root_.Path.segment (ν u) (ν v)).continuous

/-- Every closed edge segment in `ℂ` is closed. -/
theorem isClosed_edgeSegment (ν : V → ℂ) (e : Sym2 V) : IsClosed (edgeSegment ν e) :=
  (isCompact_edgeSegment ν e).isClosed

/-- Every closed edge segment in `ℂ` is convex over `ℝ`. -/
theorem convex_edgeSegment (ν : V → ℂ) (e : Sym2 V) : Convex ℝ (edgeSegment ν e) := by
  induction e using Sym2.ind with | _ u v =>
  exact convex_segment (ν u) (ν v)

/-- Every closed edge segment is nonempty. -/
theorem edgeSegment_nonempty (ν : V → ℂ) (e : Sym2 V) : (edgeSegment ν e).Nonempty := by
  induction e using Sym2.ind with | _ u v =>
  exact ⟨ν u, left_mem_segment ℝ (ν u) (ν v)⟩

/-- The left endpoint `ν u` lies in `edgeSegment ν s(u, v)`. -/
theorem left_mem_edgeSegment (ν : V → ℂ) (u v : V) : ν u ∈ edgeSegment ν s(u, v) :=
  left_mem_segment ℝ (ν u) (ν v)

/-- The right endpoint `ν v` lies in `edgeSegment ν s(u, v)`. -/
theorem right_mem_edgeSegment (ν : V → ℂ) (u v : V) : ν v ∈ edgeSegment ν s(u, v) :=
  right_mem_segment ℝ (ν u) (ν v)

/-- Any vertex belonging to an unordered pair `e` has its image inside `edgeSegment ν e`. -/
theorem mem_edgeSegment_of_mem {ν : V → ℂ} {e : Sym2 V} {x : V} (hx : x ∈ e) :
    ν x ∈ edgeSegment ν e := by
  induction e using Sym2.ind with | _ u v =>
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact left_mem_edgeSegment ν x v
  · exact right_mem_edgeSegment ν u x

/-- Decomposition of a closed edge segment `edgeSegment ν s(u, v)` into its two endpoints and its
open interior `openSegment ℝ (ν u) (ν v)`. -/
theorem mem_edgeSegment_iff_endpoints_or_openEdgeSegment (ν : V → ℂ) (u v : V) (z : ℂ) :
    z ∈ edgeSegment ν s(u, v) ↔ z = ν u ∨ z = ν v ∨ z ∈ openSegment ℝ (ν u) (ν v) := by
  rw [edgeSegment_mk, ← insert_endpoints_openSegment ℝ (ν u) (ν v), mem_insert_iff, mem_insert_iff]

/-- The planar drawing trace of `(G, ν, straightLineArc ν)` is the union of all placed vertices and
all closed edge segments. -/
theorem planarDrawingSet_straightLineArc (G : SimpleGraph V) (ν : V → ℂ) :
    planarDrawingSet G ν (straightLineArc ν) = range ν ∪ ⋃ e ∈ G.edgeSet, edgeSegment ν e := by
  ext z
  rw [mem_planarDrawingSet_iff]
  simp only [mem_union, mem_range, mem_iUnion, exists_prop]
  constructor
  · rintro (h | ⟨u, v, huv, hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s(u, v), huv, by rw [edgeSegment_eq_range ν huv]; exact hz⟩
  · rintro (h | ⟨e, he, hz⟩)
    · exact Or.inl h
    · induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := he
      refine Or.inr ⟨u, v, hadj, ?_⟩
      change z ∈ range (straightLineArc ν hadj)
      rwa [← edgeSegment_eq_range ν hadj]

end StraightLineEdges

/-! ### 2. Straight-Line Cycle Drawings and Basic Incidence Properties -/

section StraightLineCycleDrawings

/-- A **straight-line cycle drawing** of order `N` consists of `3 ≤ N` and a vertex placement
`ν : Fin N → ℂ` for which `straightLineArc ν` is a good topological drawing of `cycleGraph N`. -/
def IsStraightLineCycleDrawing (N : ℕ) (ν : Fin N → ℂ) : Prop :=
  3 ≤ N ∧ (cycleGraph N).IsGoodDrawing ν (straightLineArc ν)

/-- Definitional expansion of `IsStraightLineCycleDrawing`. -/
theorem isStraightLineCycleDrawing_def (N : ℕ) (ν : Fin N → ℂ) :
    IsStraightLineCycleDrawing N ν =
      (3 ≤ N ∧ (cycleGraph N).IsGoodDrawing ν (straightLineArc ν)) := by
  rfl

/-- Logical characterization of `IsStraightLineCycleDrawing`. -/
@[simp, grind =]
theorem isStraightLineCycleDrawing_iff {N : ℕ} {ν : Fin N → ℂ} :
    IsStraightLineCycleDrawing N ν ↔
      3 ≤ N ∧ (cycleGraph N).IsGoodDrawing ν (straightLineArc ν) :=
  Iff.rfl

namespace IsStraightLineCycleDrawing

variable {N : ℕ} {ν : Fin N → ℂ}

/-- Any straight-line cycle drawing has at least `3` corners. -/
theorem three_le (hD : IsStraightLineCycleDrawing N ν) : 3 ≤ N :=
  hD.1

/-- The underlying good topological drawing of `cycleGraph N`. -/
theorem isGoodDrawing (hD : IsStraightLineCycleDrawing N ν) :
    (cycleGraph N).IsGoodDrawing ν (straightLineArc ν) :=
  hD.2

/-- Corner placement injectivity in a straight-line cycle drawing. -/
theorem injective_vertex (hD : IsStraightLineCycleDrawing N ν) : Injective ν :=
  hD.isGoodDrawing.injective_vertex

/-- No corner `ν w` lies in the open interior of any edge of `cycleGraph N`. -/
theorem vertex_notMem_openSegment (hD : IsStraightLineCycleDrawing N ν) {u v : Fin N}
    (h : (cycleGraph N).Adj u v) (w : Fin N) : ν w ∉ openSegment ℝ (ν u) (ν v) := by
  simpa only [straightLineArc_image_Ioo] using hD.isGoodDrawing.vertex_notMem_image_Ioo h w

/-- Distinct incident edges of `cycleGraph N` have disjoint open interiors. -/
theorem disjoint_openSegment_of_incident (hD : IsStraightLineCycleDrawing N ν)
    {u v u' v' : Fin N} (h : (cycleGraph N).Adj u v) (h' : (cycleGraph N).Adj u' v')
    (hne : s(u, v) ≠ s(u', v')) (hinc : ∃ w : Fin N, w ∈ s(u, v) ∧ w ∈ s(u', v')) :
    Disjoint (openSegment ℝ (ν u) (ν v)) (openSegment ℝ (ν u') (ν v')) := by
  simpa only [straightLineArc_image_Ioo] using
    hD.isGoodDrawing.disjoint_image_Ioo_of_incident h h' hne hinc

/-- A corner `ν w` not incident to a cycle edge `e` does not lie on `edgeSegment ν e`. -/
theorem vertex_notMem_edgeSegment (hD : IsStraightLineCycleDrawing N ν) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) {w : Fin N} (hw : w ∉ e) :
    ν w ∉ edgeSegment ν e := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSegment_iff_endpoints_or_openEdgeSegment]
  rintro (heq | heq | hioo)
  · exact hw (by rw [hD.injective_vertex heq]; exact Sym2.mem_mk_left u v)
  · exact hw (by rw [hD.injective_vertex heq]; exact Sym2.mem_mk_right u v)
  · exact hD.vertex_notMem_openSegment he w hioo

/-- A corner `ν w` lies on the closed segment of a cycle edge `e` iff `w ∈ e`. -/
theorem mem_edgeSegment_corner_iff (hD : IsStraightLineCycleDrawing N ν) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) (w : Fin N) :
    ν w ∈ edgeSegment ν e ↔ w ∈ e :=
  ⟨fun hmem ↦ by_contra fun hw ↦ hD.vertex_notMem_edgeSegment he hw hmem, mem_edgeSegment_of_mem⟩

/-- Two distinct cycle edges sharing a corner `w` intersect exclusively at `{ν w}`. -/
theorem inter_edgeSegment_eq_of_mem (hD : IsStraightLineCycleDrawing N ν)
    {e₁ e₂ : Sym2 (Fin N)} (he₁ : e₁ ∈ (cycleGraph N).edgeSet) (he₂ : e₂ ∈ (cycleGraph N).edgeSet)
    (hne : e₁ ≠ e₂) {w : Fin N} (hw₁ : w ∈ e₁) (hw₂ : w ∈ e₂) :
    edgeSegment ν e₁ ∩ edgeSegment ν e₂ = {ν w} := by
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hw₁
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hw₂
  subst ha; subst hb
  have hadj₁ : (cycleGraph N).Adj w a := he₁
  have hadj₂ : (cycleGraph N).Adj w b := he₂
  have hab : a ≠ b := fun h ↦ hne (by rw [h])
  refine Subset.antisymm ?_ ?_
  · intro z ⟨hz₁, hz₂⟩
    rw [mem_edgeSegment_iff_endpoints_or_openEdgeSegment] at hz₁ hz₂
    rcases hz₁ with rfl | rfl | hioo₁
    · exact rfl
    · rcases hz₂ with heq | heq | hioo₂
      · exact (hadj₁.ne (hD.injective_vertex heq).symm).elim
      · exact (hab (hD.injective_vertex heq)).elim
      · exact (hD.vertex_notMem_openSegment hadj₂ a hioo₂).elim
    · rcases hz₂ with rfl | rfl | hioo₂
      · exact (hD.vertex_notMem_openSegment hadj₁ w hioo₁).elim
      · exact (hD.vertex_notMem_openSegment hadj₁ b hioo₁).elim
      · exact (Set.disjoint_left.mp (hD.disjoint_openSegment_of_incident hadj₁ hadj₂ hne
          ⟨w, Sym2.mem_mk_left w a, Sym2.mem_mk_left w b⟩) hioo₁ hioo₂).elim
  · rintro z rfl
    exact ⟨left_mem_edgeSegment ν w a, left_mem_edgeSegment ν w b⟩

/-- Non-incident cycle edges can only intersect inside their open interiors. -/
theorem inter_edgeSegment_subset_open (hD : IsStraightLineCycleDrawing N ν)
    {e₁ e₂ : Sym2 (Fin N)} (he₁ : e₁ ∈ (cycleGraph N).edgeSet) (he₂ : e₂ ∈ (cycleGraph N).edgeSet)
    (hdisj : ∀ w : Fin N, ¬ (w ∈ e₁ ∧ w ∈ e₂)) :
    edgeSegment ν e₁ ∩ edgeSegment ν e₂ ⊆ openEdgeSegment ν e₁ ∩ openEdgeSegment ν e₂ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  intro z ⟨hz₁, hz₂⟩
  rw [mem_edgeSegment_iff_endpoints_or_openEdgeSegment] at hz₁
  rcases hz₁ with rfl | rfl | hioo₁
  · exact (hD.vertex_notMem_edgeSegment he₂
      (fun hm ↦ hdisj u₁ ⟨Sym2.mem_mk_left u₁ v₁, hm⟩) hz₂).elim
  · exact (hD.vertex_notMem_edgeSegment he₂
      (fun hm ↦ hdisj v₁ ⟨Sym2.mem_mk_right u₁ v₁, hm⟩) hz₂).elim
  · rw [mem_edgeSegment_iff_endpoints_or_openEdgeSegment] at hz₂
    rcases hz₂ with rfl | rfl | hioo₂
    · exact (hD.vertex_notMem_openSegment he₁ u₂ hioo₁).elim
    · exact (hD.vertex_notMem_openSegment he₁ v₂ hioo₁).elim
    · exact ⟨hioo₁, hioo₂⟩

end IsStraightLineCycleDrawing

end StraightLineCycleDrawings

/-! ### 3. Enclosed Regions and Maximal Cycle Region Count -/

section EnclosedRegions

/-- The bounded complementary connected components (enclosed regions) of a topological graph drawing
`(G, ν, γ)` in `ℂ`. -/
noncomputable def enclosedRegionSet {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    Set (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) :=
  {f | Bornology.IsBounded (faceSet (planarDrawingSet G ν γ) f)}

/-- Definitional expansion of `enclosedRegionSet`. -/
theorem enclosedRegionSet_def {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    enclosedRegionSet G ν γ =
      {f | Bornology.IsBounded (faceSet (planarDrawingSet G ν γ) f)} := by
  rfl

/-- Membership characterization for `enclosedRegionSet`. -/
@[simp, grind =]
theorem mem_enclosedRegionSet_iff {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {f : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ} :
    f ∈ enclosedRegionSet G ν γ ↔ Bornology.IsBounded (faceSet (planarDrawingSet G ν γ) f) :=
  Iff.rfl

/-- Number of bounded complementary connected components (enclosed regions) of a topological graph
drawing `(G, ν, γ)` in `ℂ`. -/
noncomputable def enclosedRegionCount {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  Nat.card (enclosedRegionSet G ν γ)

/-- Definitional expansion of `enclosedRegionCount`. -/
theorem enclosedRegionCount_def {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    enclosedRegionCount G ν γ = Nat.card (enclosedRegionSet G ν γ) := by
  rfl

/-- Maximal number of bounded regions enclosed by a straight-line drawing of `cycleGraph N` in
`ℂ`. -/
noncomputable def maxCycleRegions (N : ℕ) : ℕ :=
  sSup {F : ℕ | ∃ ν : Fin N → ℂ,
    IsStraightLineCycleDrawing N ν ∧ enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = F}

/-- Definitional expansion of `maxCycleRegions`. -/
theorem maxCycleRegions_def (N : ℕ) :
    maxCycleRegions N = sSup {F : ℕ | ∃ ν : Fin N → ℂ,
      IsStraightLineCycleDrawing N ν ∧
        enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = F} := by
  rfl

private def boundedFacesEquivOfDrawingSetEq {D₁ D₂ : Set ℂ} (h : D₁ = D₂) :
    {f : ConnectedComponents ↥D₁ᶜ | Bornology.IsBounded (faceSet D₁ f)} ≃
      {f : ConnectedComponents ↥D₂ᶜ | Bornology.IsBounded (faceSet D₂ f)} := by
  subst h
  exact Equiv.refl _

/-- Two topological graph drawings (possibly on different vertex types) with identical planar
drawing traces in `ℂ` enclose the same number of bounded regions. -/
theorem enclosedRegionCount_congr_drawingSet {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {ν₁ : V₁ → ℂ} {ν₂ : V₂ → ℂ}
    {γ₁ : ∀ ⦃u v : V₁⦄, G₁.Adj u v → _root_.Path (ν₁ u) (ν₁ v)}
    {γ₂ : ∀ ⦃u v : V₂⦄, G₂.Adj u v → _root_.Path (ν₂ u) (ν₂ v)}
    (h : planarDrawingSet G₁ ν₁ γ₁ = planarDrawingSet G₂ ν₂ γ₂) :
    enclosedRegionCount G₁ ν₁ γ₁ = enclosedRegionCount G₂ ν₂ γ₂ :=
  Nat.card_congr (boundedFacesEquivOfDrawingSetEq h)

/-- For any topological planar drawing of a finite simple graph in `ℂ`, adding `1` (for the unique
unbounded outer region) to `enclosedRegionCount G ν γ` gives the total number of complementary
faces `Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ)`. -/
theorem enclosedRegionCount_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) :
    enclosedRegionCount G ν γ + 1 =
      Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) := by
  classical
  let D : Set ℂ := planarDrawingSet G ν γ
  have hD_bdd : Bornology.IsBounded D := isCompact_planarDrawingSet.isBounded
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  obtain ⟨x₀, hx₀_hull⟩ := TauCeti.nonempty_compl_filledHull hD_bdd
  have hx₀ : x₀ ∈ Dᶜ := fun hmem ↦ hx₀_hull (TauCeti.subset_filledHull hmem)
  let f₀ : ConnectedComponents ↥Dᶜ := ConnectedComponents.mk ⟨x₀, hx₀⟩
  have hcompl_eq : (TauCeti.filledHull D)ᶜ = connectedComponentIn Dᶜ x₀ :=
    TauCeti.compl_filledHull_eq_connectedComponentIn hrank hD_bdd hx₀_hull
  have hbounded_iff : ∀ f : ConnectedComponents ↥Dᶜ,
      Bornology.IsBounded (faceSet D f) ↔ f ≠ f₀ := by
    intro f
    obtain ⟨x, hx, rfl, hface⟩ := exists_faceSet_eq_connectedComponentIn f
    rw [hface]
    constructor
    · intro hbdd heq
      have hcomp_eq : connectedComponentIn Dᶜ x = connectedComponentIn Dᶜ x₀ :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx hx₀).mp heq
      have hx_mem : x ∈ (TauCeti.filledHull D)ᶜ := by
        rw [hcompl_eq, ← hcomp_eq]
        exact mem_connectedComponentIn hx
      exact hx_mem (TauCeti.mem_filledHull_iff.mpr hbdd)
    · intro hne
      by_contra hunbdd
      have hx_not_hull : x ∉ TauCeti.filledHull D := by
        rw [TauCeti.mem_filledHull_iff]
        exact hunbdd
      have hx_in_c0 : x ∈ connectedComponentIn Dᶜ x₀ := hcompl_eq ▸ hx_not_hull
      exact hne ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx hx₀).mpr
        (connectedComponentIn_eq hx_in_c0).symm)
  have hset_eq : enclosedRegionSet G ν γ = {f : ConnectedComponents ↥Dᶜ | f ≠ f₀} := by
    ext f
    exact hbounded_iff f
  have hfin_all : Finite (ConnectedComponents ↥Dᶜ) := hD.finite_connectedComponents_compl
  have hfin_sub : Finite {f : ConnectedComponents ↥Dᶜ // f ≠ f₀} := Subtype.finite
  rw [enclosedRegionCount, hset_eq]
  change Nat.card {f : ConnectedComponents ↥Dᶜ // f ≠ f₀} + 1 = Nat.card (ConnectedComponents ↥Dᶜ)
  rw [← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe f₀)

end EnclosedRegions

/-! ### 4. Splitters and One-Off Splitters -/

section Splitters

/-- A cycle edge `e` is a **splitter** under placement `ν` if `edgeSegment ν e` intersects
`edgeSegment ν e'` for every other edge `e'` of `cycleGraph N` (possibly at a corner). -/
def IsSplitter {N : ℕ} (ν : Fin N → ℂ) (e : Sym2 (Fin N)) : Prop :=
  e ∈ (cycleGraph N).edgeSet ∧
    ∀ e' ∈ (cycleGraph N).edgeSet, e' ≠ e → (edgeSegment ν e ∩ edgeSegment ν e').Nonempty

/-- Definitional expansion of `IsSplitter`. -/
theorem isSplitter_def {N : ℕ} (ν : Fin N → ℂ) (e : Sym2 (Fin N)) :
    IsSplitter ν e = (e ∈ (cycleGraph N).edgeSet ∧
      ∀ e' ∈ (cycleGraph N).edgeSet, e' ≠ e → (edgeSegment ν e ∩ edgeSegment ν e').Nonempty) := by
  rfl

/-- Logical characterization of `IsSplitter`. -/
@[simp, grind =]
theorem isSplitter_iff {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)} :
    IsSplitter ν e ↔ e ∈ (cycleGraph N).edgeSet ∧
      ∀ e' ∈ (cycleGraph N).edgeSet, e' ≠ e → (edgeSegment ν e ∩ edgeSegment ν e').Nonempty :=
  Iff.rfl

/-- Every splitter belongs to the edge set of `cycleGraph N`. -/
theorem IsSplitter.mem_edgeSet {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (hs : IsSplitter ν e) : e ∈ (cycleGraph N).edgeSet :=
  hs.1

/-- A splitter intersects every other cycle edge. -/
theorem IsSplitter.inter_nonempty {N : ℕ} {ν : Fin N → ℂ} {e e' : Sym2 (Fin N)}
    (hs : IsSplitter ν e) (he' : e' ∈ (cycleGraph N).edgeSet) (hne : e' ≠ e) :
    (edgeSegment ν e ∩ edgeSegment ν e').Nonempty :=
  hs.2 e' he' hne

/-- A cycle edge `e` is a **one-off splitter** under placement `ν` if `edgeSegment ν e` is
disjoint from `edgeSegment ν e'` for a unique other edge `e'` of `cycleGraph N`. -/
def IsOneOffSplitter {N : ℕ} (ν : Fin N → ℂ) (e : Sym2 (Fin N)) : Prop :=
  e ∈ (cycleGraph N).edgeSet ∧
    ∃! e' ∈ (cycleGraph N).edgeSet, e' ≠ e ∧ Disjoint (edgeSegment ν e) (edgeSegment ν e')

/-- Definitional expansion of `IsOneOffSplitter`. -/
theorem isOneOffSplitter_def {N : ℕ} (ν : Fin N → ℂ) (e : Sym2 (Fin N)) :
    IsOneOffSplitter ν e = (e ∈ (cycleGraph N).edgeSet ∧
      ∃! e' ∈ (cycleGraph N).edgeSet, e' ≠ e ∧ Disjoint (edgeSegment ν e) (edgeSegment ν e')) := by
  rfl

/-- Logical characterization of `IsOneOffSplitter`. -/
@[simp, grind =]
theorem isOneOffSplitter_iff {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)} :
    IsOneOffSplitter ν e ↔ e ∈ (cycleGraph N).edgeSet ∧
      ∃! e' ∈ (cycleGraph N).edgeSet, e' ≠ e ∧ Disjoint (edgeSegment ν e) (edgeSegment ν e') :=
  Iff.rfl

/-- Every one-off splitter belongs to the edge set of `cycleGraph N`. -/
theorem IsOneOffSplitter.mem_edgeSet {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (ho : IsOneOffSplitter ν e) : e ∈ (cycleGraph N).edgeSet :=
  ho.1

/-- A splitter cannot be a one-off splitter. -/
theorem IsSplitter.not_isOneOffSplitter {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (hs : IsSplitter ν e) : ¬ IsOneOffSplitter ν e := by
  rintro ⟨-, e', ⟨he', hne, hdisj⟩, -⟩
  exact Set.not_disjoint_iff_nonempty_inter.mpr (hs.inter_nonempty he' hne) hdisj

end Splitters

end Papers.arxiv_2208_02324

end
