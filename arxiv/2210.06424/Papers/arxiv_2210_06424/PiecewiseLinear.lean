module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Computing Persistence
   Diagram Bundles", arXiv:2210.06424 (arXiv:2210.06424v2), https://arxiv.org/abs/2210.06424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Piecewise-Linear Functions and Simplex Zero-Locus Geometry on Geometric Realizations

This module develops the geometric face calculus, simplexwise-affine (piecewise-linear)
real-valued functions, and hyperplane zero-locus geometry on the geometric realization
`B.Realization` of an abstract simplicial complex `B` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_06424.faceRealization`, `faceInterior`, `faceBoundary`: closed geometric
  faces, open simplex interiors, and topological simplex boundaries in `B.Realization`.
* `Papers.arxiv_2210_06424.realizationLineMap`, `realizationSegment`, `realizationOpenSegment`:
  affine convex combinations and closed/open line segments inside `B.Realization`.
* `Papers.arxiv_2210_06424.barycentricExtend`, `IsSimplicialPiecewiseLinear`: barycentric linear
  interpolation from vertices of `B` and the predicate that a function on `B.Realization` is
  affine on every simplex, together with continuity (`continuous_barycentricExtend`,
  `IsSimplicialPiecewiseLinear.continuous`) and the fundamental characterization
  `isSimplicialPiecewiseLinear_iff_eq_barycentricExtend`.
* `Papers.arxiv_2210_06424.simplexZeroLocus`, `edgeZeroPoint`: the zero locus of a function on a
  closed simplex, edge intersection uniqueness and interiority under strict sign change, convex
  polyhedrality in simplex coordinates (`isConvexPolyhedron_simplexZeroLocusCoords`), the
  edge-intersection convex-hull theorem (`simplexZeroLocus_eq_convexHull_edge_intersections`), the
  boundary facet decomposition (`simplexZeroLocus_inter_faceBoundary_eq_biUnion_facets`), the
  four-way triangle classification (`simplexZeroLocus_triangle_classification`), and the generic
  non-vertex chord theorem (`simplexZeroLocus_triangle_of_vertex_ne_zero`).

## Source correspondence

* `arXiv:2210.06424v2`, `background.tex` L67–86: piecewise-linear functions on a simplicial base
  space `B` via linear
  interpolation on each simplex `Δ ∈ B`, and hyperplane intersections with `n`-simplices.
* `arXiv:2210.06424v2`, `computing.tex` L19 and L47–51: four-way classification
  of `I(σ, τ) ∩ Δ` on a triangle `Δ ∈ B`, and the generic chord dichotomy when vertex values do
  not vanish.
* `arXiv:2210.06424v2`, `computing.tex` L127–145: polyhedrality of simplex
  hyperplane slices, boundary face decomposition, and determination of `P_{σ, τ, Δ}` as the convex
  hull of its intersections with the edges of `Δ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_06424

open Set

section FacesAndSegments

variable {W : Type*} {B : AbstractSimplicialComplex W}

/-- Closed geometric face in `B.Realization` spanned by a vertex set `Δ`. -/
def faceRealization (B : AbstractSimplicialComplex W) (Δ : Finset W) : Set B.Realization :=
  {p : B.Realization | p.1.support ⊆ Δ}

theorem faceRealization_def (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    faceRealization B Δ = {p : B.Realization | p.1.support ⊆ Δ} := by rfl

@[simp]
theorem mem_faceRealization_iff {Δ : Finset W} {p : B.Realization} :
    p ∈ faceRealization B Δ ↔ p.1.support ⊆ Δ := by rfl

theorem mem_faceRealization_iff_forall_eq_zero {Δ : Finset W} {p : B.Realization} :
    p ∈ faceRealization B Δ ↔ ∀ v ∉ Δ, p.1 v = 0 := by
  rw [mem_faceRealization_iff]
  exact ⟨fun h v hv ↦ Finsupp.notMem_support_iff.mp fun hm ↦ hv (h hm),
    fun h v hv ↦ by by_contra hn; exact Finsupp.mem_support_iff.mp hv (h v hn)⟩

theorem sum_faceRealization_eq_one {Δ : Finset W} {p : B.Realization}
    (hp : p ∈ faceRealization B Δ) : ∑ v ∈ Δ, p.1 v = 1 := by
  have h1 := AbstractSimplicialComplex.Realization.sum_eq_one B p
  rw [Finsupp.sum] at h1
  rw [← Finset.sum_subset hp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv), h1]

theorem vertex_mem_faceRealization_iff {Δ : Finset W} {v : W} :
    B.vertex v ∈ faceRealization B Δ ↔ v ∈ Δ := by simp [faceRealization]

theorem vertex_mem_faceRealization {Δ : Finset W} {v : W} (hv : v ∈ Δ) :
    B.vertex v ∈ faceRealization B Δ :=
  vertex_mem_faceRealization_iff.mpr hv

theorem faceRealization_mono {Δ₁ Δ₂ : Finset W} (h : Δ₁ ⊆ Δ₂) :
    faceRealization B Δ₁ ⊆ faceRealization B Δ₂ := fun _ hp ↦ hp.trans h

@[simp]
theorem faceRealization_empty (B : AbstractSimplicialComplex W) : faceRealization B ∅ = ∅ := by
  ext p
  simp only [mem_faceRealization_iff, Finset.subset_empty, mem_empty_iff_false, iff_false]
  intro hsupp
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one B p
  simp [Finsupp.sum, hsupp] at hsum

@[simp]
theorem faceRealization_singleton (B : AbstractSimplicialComplex W) (v : W) :
    faceRealization B {v} = {B.vertex v} := by
  ext p
  simp only [mem_faceRealization_iff, mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp ↦ by simp [hp]⟩
  have hne : p.1.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hsupp ↦ by
    have hsum := AbstractSimplicialComplex.Realization.sum_eq_one B p
    simp [Finsupp.sum, hsupp] at hsum
  obtain ⟨w, hw⟩ := hne
  rw [Finset.mem_singleton.mp (hp hw)] at hw
  exact AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq B p
    (Finset.Subset.antisymm hp (Finset.singleton_subset_iff.mpr hw))

/-- Intersection of two geometric faces equals the geometric face of their vertex intersection. -/
theorem faceRealization_inter [DecidableEq W] (B : AbstractSimplicialComplex W)
    (Δ₁ Δ₂ : Finset W) :
    faceRealization B Δ₁ ∩ faceRealization B Δ₂ = faceRealization B (Δ₁ ∩ Δ₂) := by
  ext p; simp [Finset.subset_inter_iff]

/-- The image of the canonical inclusion of a face `Δ ∈ B` is `faceRealization B Δ`. -/
theorem range_faceInclusion_eq_faceRealization {Δ : Finset W} (hΔ : Δ ∈ B) :
    Set.range (B.faceInclusion ⟨Δ, hΔ⟩) = faceRealization B Δ := by
  classical
  ext p
  simp only [mem_range, mem_faceRealization_iff]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    simpa using AbstractSimplicialComplex.StandardSimplex.support_subset x
  · have hmem : p.1 ∈ convexHull ℝ
        (Δ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (W →₀ ℝ)) := by
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      exact ⟨AbstractSimplicialComplex.Realization.nonneg B p,
        AbstractSimplicialComplex.Realization.sum_eq_one B p, hp⟩
    exact ⟨⟨p.1, hmem⟩, Subtype.ext (B.faceInclusion_val ⟨Δ, hΔ⟩ ⟨p.1, hmem⟩)⟩

/-- Open geometric simplex interior in `B.Realization` consisting of points with exact support
`Δ`. -/
def faceInterior (B : AbstractSimplicialComplex W) (Δ : Finset W) : Set B.Realization :=
  {p : B.Realization | p.1.support = Δ}

theorem faceInterior_def (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    faceInterior B Δ = {p : B.Realization | p.1.support = Δ} := by rfl

@[simp]
theorem mem_faceInterior_iff {Δ : Finset W} {p : B.Realization} :
    p ∈ faceInterior B Δ ↔ p.1.support = Δ := by rfl

/-- Membership in `faceInterior B Δ` holds iff barycentric coordinates are strictly positive on
`Δ` and vanish outside `Δ`. -/
theorem mem_faceInterior_iff_forall_pos {Δ : Finset W} {p : B.Realization} :
    p ∈ faceInterior B Δ ↔ (∀ v ∈ Δ, 0 < p.1 v) ∧ ∀ v ∉ Δ, p.1 v = 0 := by
  rw [mem_faceInterior_iff]
  refine ⟨fun h ↦ h ▸ ⟨fun v hv ↦ AbstractSimplicialComplex.Realization.pos_of_mem_support B p hv,
    fun _ hv ↦ Finsupp.notMem_support_iff.mp hv⟩, fun ⟨hpos, hzero⟩ ↦ ?_⟩
  ext v; simp only [Finsupp.mem_support_iff]
  exact ⟨fun hv ↦ by by_contra hn; exact hv (hzero v hn), fun hv ↦ (hpos v hv).ne'⟩

theorem faceInterior_subset_faceRealization {Δ : Finset W} :
    faceInterior B Δ ⊆ faceRealization B Δ := fun _ hp ↦ hp.subset

/-- The barycenter of any face `Δ ∈ B` lies in `faceInterior B Δ`. -/
theorem faceBarycenter_mem_faceInterior {Δ : Finset W} (hΔ : Δ ∈ B) :
    B.faceInclusion ⟨Δ, hΔ⟩ ⟨B.faceBarycenter ⟨Δ, hΔ⟩, B.faceBarycenter_mem ⟨Δ, hΔ⟩⟩ ∈
      faceInterior B Δ := by
  rw [mem_faceInterior_iff_forall_pos]
  have hpos : 0 < (Δ.card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (B.isRelLowerSet_faces.prop_of_mem hΔ).card_pos)
  exact ⟨fun v hv ↦ by simp [hv, hpos], fun v hv ↦ by simp [hv]⟩

/-- Distinct vertex sets have disjoint open simplex interiors in `B.Realization`. -/
theorem disjoint_faceInterior_of_ne {Δ₁ Δ₂ : Finset W} (hne : Δ₁ ≠ Δ₂) :
    Disjoint (faceInterior B Δ₁) (faceInterior B Δ₂) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

theorem ne_vertex_of_mem_faceInterior {Δ : Finset W} (hcard : 2 ≤ Δ.card) {p : B.Realization}
    (hp : p ∈ faceInterior B Δ) (v : W) : p ≠ B.vertex v := by
  rintro rfl
  rw [mem_faceInterior_iff, AbstractSimplicialComplex.support_vertex] at hp
  subst hp; simp at hcard

/-- Topological boundary of a geometric simplex in `B.Realization`, consisting of points supported
on a proper subset of `Δ`. -/
def faceBoundary (B : AbstractSimplicialComplex W) (Δ : Finset W) : Set B.Realization :=
  {p : B.Realization | p.1.support ⊂ Δ}

theorem faceBoundary_def (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    faceBoundary B Δ = {p : B.Realization | p.1.support ⊂ Δ} := by rfl

@[simp]
theorem mem_faceBoundary_iff {Δ : Finset W} {p : B.Realization} :
    p ∈ faceBoundary B Δ ↔ p.1.support ⊂ Δ := by rfl

theorem faceBoundary_subset_faceRealization {Δ : Finset W} :
    faceBoundary B Δ ⊆ faceRealization B Δ := fun _ hp ↦ (Finset.ssubset_iff_subset_ne.mp hp).1

/-- The boundary of a face is its closed realization minus its open interior. -/
theorem faceBoundary_eq_diff (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    faceBoundary B Δ = faceRealization B Δ \ faceInterior B Δ := by
  ext p; simp [Finset.ssubset_iff_subset_ne]

/-- Every closed face decomposes into its open interior and its boundary. -/
theorem faceRealization_eq_faceInterior_union_faceBoundary (B : AbstractSimplicialComplex W)
    (Δ : Finset W) : faceRealization B Δ = faceInterior B Δ ∪ faceBoundary B Δ := by
  ext p
  simp only [mem_faceRealization_iff, mem_union, mem_faceInterior_iff, mem_faceBoundary_iff]
  exact ⟨eq_or_ssubset_of_subset, fun h ↦ h.elim Eq.subset fun hs ↦
    (Finset.ssubset_iff_subset_ne.mp hs).1⟩

/-- The boundary of `Δ` is the union of `faceRealization B τ` over proper faces `τ ∈ B` of `Δ`. -/
theorem faceBoundary_eq_biUnion_proper_faces (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    faceBoundary B Δ = ⋃ (τ ∈ B) (_ : τ ⊂ Δ), faceRealization B τ := by
  ext p
  simp only [mem_faceBoundary_iff, mem_iUnion, mem_faceRealization_iff]
  exact ⟨fun hp ↦ ⟨p.1.support, B.support_mem p, hp, Finset.Subset.refl _⟩,
    fun ⟨_, _, hτ, hp⟩ ↦ hp.trans_ssubset hτ⟩

/-- The boundary of `Δ` equals the union of `faceRealization B τ` over codimension-one subsets
`τ ∈ Δ.powersetCard (Δ.card - 1)`. -/
theorem faceBoundary_eq_biUnion_facets (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    faceBoundary B Δ = ⋃ τ ∈ Δ.powersetCard (Δ.card - 1), faceRealization B τ := by
  classical
  ext p
  simp only [mem_faceBoundary_iff, mem_iUnion, Finset.mem_powersetCard, mem_faceRealization_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨τ, ⟨hτΔ, hcard⟩, hpτ⟩ ↦ ?_⟩
  · obtain ⟨w, hwΔ, hwp⟩ := Finset.exists_of_ssubset hp
    exact ⟨Δ.erase w, ⟨Finset.erase_subset w Δ, Finset.card_erase_of_mem hwΔ⟩, fun v hv ↦
      Finset.mem_erase.mpr ⟨fun hvw ↦ hwp (hvw ▸ hv), (Finset.ssubset_iff_subset_ne.mp hp).1 hv⟩⟩
  · have hΔpos : 0 < Δ.card := by
      by_contra h0
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)] at hτΔ
      exact (faceRealization_empty B ▸ hpτ.trans hτΔ : p ∈ (∅ : Set B.Realization)).elim
    exact hpτ.trans_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hτΔ, fun hEq ↦ by subst hEq; omega⟩)

private lemma support_add_smul_subset {Δ : Finset W} {f g : W →₀ ℝ} (hf : f.support ⊆ Δ)
    (hg : g.support ⊆ Δ) (a b : ℝ) : (a • f + b • g).support ⊆ Δ := fun v hv ↦ by
  by_contra hvΔ
  have hfv : f v = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hvΔ (hf h)
  have hgv : g v = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hvΔ (hg h)
  exact Finsupp.mem_support_iff.mp hv (by simp [hfv, hgv])

private lemma affineComb_mem_space {Δ : Finset W} (hΔ : Δ ∈ B) {p q : B.Realization}
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    (1 - t) • p.1 + t • q.1 ∈ (AbstractSimplicialComplex.standardGeometricComplex B).space := by
  classical
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨Δ, hΔ, ?_⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  have hsupp := support_add_smul_subset hp hq (1 - t) t
  refine ⟨fun v ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁)
    (AbstractSimplicialComplex.Realization.nonneg B p v))
    (mul_nonneg ht₀ (AbstractSimplicialComplex.Realization.nonneg B q v)), ?_, hsupp⟩
  rw [Finsupp.sum, Finset.sum_subset hsupp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv)]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_faceRealization_eq_one hp, sum_faceRealization_eq_one hq]
  ring

/-- Convex combination `(1 - t) • p + t • q` inside a common geometric face `Δ ∈ B`. -/
noncomputable def realizationLineMap {Δ : Finset W} (hΔ : Δ ∈ B) {p q : B.Realization}
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : B.Realization :=
  ⟨(1 - t) • p.1 + t • q.1, affineComb_mem_space hΔ hp hq ht₀ ht₁⟩

@[simp]
theorem realizationLineMap_val {Δ : Finset W} (hΔ : Δ ∈ B) {p q : B.Realization}
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    (realizationLineMap hΔ hp hq ht₀ ht₁ : W →₀ ℝ) = (1 - t) • p.1 + t • q.1 := by rfl

theorem realizationLineMap_apply {Δ : Finset W} (hΔ : Δ ∈ B) {p q : B.Realization}
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (v : W) :
    (realizationLineMap hΔ hp hq ht₀ ht₁).1 v = (1 - t) * p.1 v + t * q.1 v := by rfl

theorem realizationLineMap_mem_faceRealization {Δ : Finset W} (hΔ : Δ ∈ B) {p q : B.Realization}
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : realizationLineMap hΔ hp hq ht₀ ht₁ ∈ faceRealization B Δ :=
  support_add_smul_subset hp hq (1 - t) t

@[simp]
theorem realizationLineMap_zero {Δ : Finset W} (hΔ : Δ ∈ B) {p q : B.Realization}
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ) :
    realizationLineMap hΔ hp hq le_rfl zero_le_one = p := by apply Subtype.ext; ext v; simp

@[simp]
theorem realizationLineMap_one {Δ : Finset W} (hΔ : Δ ∈ B) {p q : B.Realization}
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ) :
    realizationLineMap hΔ hp hq zero_le_one le_rfl = q := by apply Subtype.ext; ext v; simp

/-- Closed line segment between two points `x, y : B.Realization` in ambient coordinates. -/
def realizationSegment (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    Set B.Realization := {p : B.Realization | p.1 ∈ segment ℝ x.1 y.1}

theorem realizationSegment_def (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    realizationSegment B x y = {p : B.Realization | p.1 ∈ segment ℝ x.1 y.1} := by rfl

@[simp]
theorem mem_realizationSegment_iff {x y p : B.Realization} :
    p ∈ realizationSegment B x y ↔ p.1 ∈ segment ℝ x.1 y.1 := by rfl

/-- Open line segment between two points `x, y : B.Realization` in ambient coordinates. -/
def realizationOpenSegment (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    Set B.Realization := {p : B.Realization | p.1 ∈ openSegment ℝ x.1 y.1}

theorem realizationOpenSegment_def (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    realizationOpenSegment B x y = {p : B.Realization | p.1 ∈ openSegment ℝ x.1 y.1} := by rfl

@[simp]
theorem mem_realizationOpenSegment_iff {x y p : B.Realization} :
    p ∈ realizationOpenSegment B x y ↔ p.1 ∈ openSegment ℝ x.1 y.1 := by rfl

theorem realizationSegment_comm (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    realizationSegment B x y = realizationSegment B y x := by ext p; simp [segment_symm ℝ x.1 y.1]

theorem realizationOpenSegment_comm (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    realizationOpenSegment B x y = realizationOpenSegment B y x := by
  ext p; simp [openSegment_symm ℝ x.1 y.1]

theorem left_mem_realizationSegment (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    x ∈ realizationSegment B x y := left_mem_segment ℝ x.1 y.1

theorem right_mem_realizationSegment (B : AbstractSimplicialComplex W) (x y : B.Realization) :
    y ∈ realizationSegment B x y := right_mem_segment ℝ x.1 y.1

theorem realizationOpenSegment_subset_realizationSegment (B : AbstractSimplicialComplex W)
    (x y : B.Realization) : realizationOpenSegment B x y ⊆ realizationSegment B x y :=
  fun _ hp ↦ openSegment_subset_segment ℝ x.1 y.1 hp

theorem realizationLineMap_mem_realizationSegment {Δ : Finset W} (hΔ : Δ ∈ B)
    {x y : B.Realization} (hx : x ∈ faceRealization B Δ) (hy : y ∈ faceRealization B Δ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    realizationLineMap hΔ hx hy ht₀ ht₁ ∈ realizationSegment B x y :=
  ⟨1 - t, t, sub_nonneg.mpr ht₁, ht₀, sub_add_cancel 1 t, rfl⟩

/-- Any segment between two points of `faceRealization B Δ` stays inside `faceRealization B Δ`. -/
theorem realizationSegment_subset_faceRealization {Δ : Finset W} {x y : B.Realization}
    (hx : x ∈ faceRealization B Δ) (hy : y ∈ faceRealization B Δ) :
    realizationSegment B x y ⊆ faceRealization B Δ := by
  rintro p ⟨a, b, _, _, _, hp⟩
  rw [mem_faceRealization_iff, ← hp]
  exact support_add_smul_subset hx hy a b

/-- On a common face `Δ ∈ B`, `realizationSegment B x y` consists of all `realizationLineMap`
points for `t ∈ [0, 1]`. -/
theorem mem_realizationSegment_iff_exists_realizationLineMap {Δ : Finset W} (hΔ : Δ ∈ B)
    {x y : B.Realization} (hx : x ∈ faceRealization B Δ) (hy : y ∈ faceRealization B Δ)
    {p : B.Realization} :
    p ∈ realizationSegment B x y ↔
      ∃ (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1), p = realizationLineMap hΔ hx hy ht₀ ht₁ :=
  ⟨fun ⟨a, b, _, hb, hab, hp⟩ ↦
    ⟨b, hb, by linarith, Subtype.ext (by simpa [show a = 1 - b by linarith] using hp.symm)⟩,
    fun ⟨t, ht₀, ht₁, hEq⟩ ↦ hEq ▸ realizationLineMap_mem_realizationSegment hΔ hx hy ht₀ ht₁⟩

private lemma pair_decomp [DecidableEq W] {u w : W} (huw : u ≠ w) {p : B.Realization}
    (hp : p ∈ faceRealization B {u, w}) :
    p.1 u • (B.vertex u).1 + p.1 w • (B.vertex w).1 = p.1 := by
  ext v
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
  by_cases hvu : v = u
  · subst hvu; simp [Ne.symm huw]
  · by_cases hvw : v = w
    · subst hvw; simp [huw]
    · simp [Ne.symm hvu, Ne.symm hvw,
        mem_faceRealization_iff_forall_eq_zero.mp hp v (by simp [hvu, hvw])]

/-- The closed realization of a pair `{u, w}` is the closed segment between its vertices. -/
theorem faceRealization_pair_eq_realizationSegment [DecidableEq W]
    (B : AbstractSimplicialComplex W) (u w : W) :
    faceRealization B {u, w} = realizationSegment B (B.vertex u) (B.vertex w) := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ realizationSegment_subset_faceRealization
    (vertex_mem_faceRealization (by simp)) (vertex_mem_faceRealization (by simp)) hp⟩
  by_cases huw : u = w
  · subst huw; rw [show p = B.vertex u by simpa using hp]; exact left_mem_realizationSegment B _ _
  · have hsum := sum_faceRealization_eq_one hp
    rw [Finset.sum_pair huw] at hsum
    exact ⟨p.1 u, p.1 w, AbstractSimplicialComplex.Realization.nonneg B p u,
      AbstractSimplicialComplex.Realization.nonneg B p w, hsum, pair_decomp huw hp⟩

/-- For `u ≠ w`, `faceInterior B {u, w}` is the open segment between `B.vertex u` and
`B.vertex w`. -/
theorem faceInterior_pair_eq_realizationOpenSegment [DecidableEq W]
    (B : AbstractSimplicialComplex W) {u w : W} (huw : u ≠ w) :
    faceInterior B {u, w} = realizationOpenSegment B (B.vertex u) (B.vertex w) := by
  ext p
  constructor
  · intro hp
    have hpos := (mem_faceInterior_iff_forall_pos.mp hp).1
    have hface := faceInterior_subset_faceRealization hp
    have hsum := sum_faceRealization_eq_one hface
    rw [Finset.sum_pair huw] at hsum
    exact ⟨p.1 u, p.1 w, hpos u (by simp), hpos w (by simp), hsum, pair_decomp huw hface⟩
  · rintro ⟨a, b, ha, hb, _, hp⟩
    rw [mem_faceInterior_iff_forall_pos]
    have hpu : p.1 u = a := by simpa [huw] using congrArg (fun f : W →₀ ℝ ↦ f u) hp.symm
    have hpw : p.1 w = b := by simpa [Ne.symm huw] using congrArg (fun f : W →₀ ℝ ↦ f w) hp.symm
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hvw
      · exact hpu ▸ ha
      · exact Finset.mem_singleton.mp hvw ▸ hpw ▸ hb
    · rw [congrArg (fun f : W →₀ ℝ ↦ f v) hp.symm]
      simp [show u ≠ v from fun h ↦ hv (by simp [h]), show w ≠ v from fun h ↦ hv (by simp [h])]

end FacesAndSegments

section PiecewiseLinear

variable {W : Type*} {B : AbstractSimplicialComplex W}

/-- Barycentric linear extension of a vertex function `val : W → ℝ` to `B.Realization`. -/
noncomputable def barycentricExtend (B : AbstractSimplicialComplex W) (val : W → ℝ)
    (p : B.Realization) : ℝ :=
  p.1.sum (fun v c ↦ c * val v)

theorem barycentricExtend_def (B : AbstractSimplicialComplex W) (val : W → ℝ) :
    barycentricExtend B val = fun p ↦ p.1.sum (fun v c ↦ c * val v) := by rfl

theorem barycentricExtend_apply (B : AbstractSimplicialComplex W) (val : W → ℝ)
    (p : B.Realization) : barycentricExtend B val p = p.1.sum (fun v c ↦ c * val v) := by rfl

/-- On a face `Δ` containing the support of `p`, `barycentricExtend` is a finite sum over `Δ`. -/
theorem barycentricExtend_eq_sum_of_mem_faceRealization {Δ : Finset W} (val : W → ℝ)
    {p : B.Realization} (hp : p ∈ faceRealization B Δ) :
    barycentricExtend B val p = ∑ v ∈ Δ, p.1 v * val v := by
  rw [barycentricExtend_apply, Finsupp.sum]
  exact Finset.sum_subset hp fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv]

@[simp]
theorem barycentricExtend_vertex (B : AbstractSimplicialComplex W) (val : W → ℝ) (v : W) :
    barycentricExtend B val (B.vertex v) = val v := by simp [barycentricExtend_apply]

@[simp]
theorem barycentricExtend_zero (B : AbstractSimplicialComplex W) (p : B.Realization) :
    barycentricExtend B 0 p = 0 := by simp [barycentricExtend_apply]

@[simp]
theorem barycentricExtend_const (B : AbstractSimplicialComplex W) (c : ℝ) (p : B.Realization) :
    barycentricExtend B (fun _ ↦ c) p = c := by simp [barycentricExtend_apply, ← Finsupp.sum_mul]

theorem barycentricExtend_add (B : AbstractSimplicialComplex W) (val₁ val₂ : W → ℝ)
    (p : B.Realization) :
    barycentricExtend B (val₁ + val₂) p =
      barycentricExtend B val₁ p + barycentricExtend B val₂ p := by
  simp only [barycentricExtend_apply, Pi.add_apply, mul_add, Finsupp.sum, Finset.sum_add_distrib]

theorem barycentricExtend_neg (B : AbstractSimplicialComplex W) (val : W → ℝ)
    (p : B.Realization) :
    barycentricExtend B (-val) p = -barycentricExtend B val p := by
  simp only [barycentricExtend_apply, Pi.neg_apply, mul_neg, Finsupp.sum, Finset.sum_neg_distrib]

theorem barycentricExtend_sub (B : AbstractSimplicialComplex W) (val₁ val₂ : W → ℝ)
    (p : B.Realization) :
    barycentricExtend B (val₁ - val₂) p =
      barycentricExtend B val₁ p - barycentricExtend B val₂ p := by
  rw [sub_eq_add_neg, barycentricExtend_add, barycentricExtend_neg, sub_eq_add_neg]

theorem barycentricExtend_smul (B : AbstractSimplicialComplex W) (c : ℝ) (val : W → ℝ)
    (p : B.Realization) :
    barycentricExtend B (c • val) p = c * barycentricExtend B val p := by
  simp only [barycentricExtend_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `barycentricExtend B val` is affine along convex combinations on every simplex `Δ ∈ B`. -/
theorem barycentricExtend_realizationLineMap (val : W → ℝ) {Δ : Finset W} (hΔ : Δ ∈ B)
    {p q : B.Realization} (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    barycentricExtend B val (realizationLineMap hΔ hp hq ht₀ ht₁) =
      (1 - t) * barycentricExtend B val p + t * barycentricExtend B val q := by
  rw [barycentricExtend_eq_sum_of_mem_faceRealization val
      (realizationLineMap_mem_faceRealization hΔ hp hq ht₀ ht₁),
    barycentricExtend_eq_sum_of_mem_faceRealization val hp,
    barycentricExtend_eq_sum_of_mem_faceRealization val hq,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [realizationLineMap_apply]; ring

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every barycentric extension `barycentricExtend B val` is continuous on `B.Realization` in the
weak (coherent) topology. -/
theorem continuous_barycentricExtend (B : AbstractSimplicialComplex W) (val : W → ℝ) :
    Continuous (barycentricExtend B val) := by
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  have hEq : barycentricExtend B val ∘ B.faceInclusion σ =
      fun x : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ ∑ v ∈ σ.1, x.1 v * val v := by
    ext x
    have hx : B.faceInclusion σ x ∈ faceRealization B σ.1 := by
      simpa [mem_faceRealization_iff] using
        AbstractSimplicialComplex.StandardSimplex.support_subset x
    simpa using barycentricExtend_eq_sum_of_mem_faceRealization val hx
  rw [hEq]
  have hcoord : ∀ v : W,
      Continuous (fun x : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ x.1 v) := fun v ↦
    ((continuous_apply v).comp
      (B.continuous_realization_coe.comp (B.continuous_faceInclusion σ))).congr
      fun x ↦ congrArg (fun f : W →₀ ℝ ↦ f v) (B.faceInclusion_val σ x)
  exact continuous_sum_finset σ.1
    (fun v (x : AbstractSimplicialComplex.StandardSimplex σ.1) ↦ x.1 v * val v) fun v _ ↦
    (hcoord v).mul continuous_const

/-- A function `g : B.Realization → ℝ` is simplicial piecewise-linear if it is affine along convex
combinations inside every simplex `Δ ∈ B`. -/
def IsSimplicialPiecewiseLinear (B : AbstractSimplicialComplex W)
    (g : B.Realization → ℝ) : Prop :=
  ∀ ⦃Δ : Finset W⦄ (hΔ : Δ ∈ B) ⦃p q : B.Realization⦄
    (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ)
    ⦃t : ℝ⦄ (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1),
    g (realizationLineMap hΔ hp hq ht₀ ht₁) = (1 - t) * g p + t * g q

theorem isSimplicialPiecewiseLinear_def (B : AbstractSimplicialComplex W)
    (g : B.Realization → ℝ) :
    IsSimplicialPiecewiseLinear B g =
      ∀ ⦃Δ : Finset W⦄ (hΔ : Δ ∈ B) ⦃p q : B.Realization⦄
        (hp : p ∈ faceRealization B Δ) (hq : q ∈ faceRealization B Δ)
        ⦃t : ℝ⦄ (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1),
        g (realizationLineMap hΔ hp hq ht₀ ht₁) = (1 - t) * g p + t * g q := by rfl

theorem IsSimplicialPiecewiseLinear.of_barycentricExtend (B : AbstractSimplicialComplex W)
    (val : W → ℝ) : IsSimplicialPiecewiseLinear B (barycentricExtend B val) :=
  fun _ hΔ _ _ hp hq _ ht₀ ht₁ ↦ barycentricExtend_realizationLineMap val hΔ hp hq ht₀ ht₁

theorem IsSimplicialPiecewiseLinear.const (B : AbstractSimplicialComplex W) (c : ℝ) :
    IsSimplicialPiecewiseLinear B (fun _ ↦ c) := fun _ _ _ _ _ _ _ _ _ ↦ by ring

theorem IsSimplicialPiecewiseLinear.add {g₁ g₂ : B.Realization → ℝ}
    (hg₁ : IsSimplicialPiecewiseLinear B g₁) (hg₂ : IsSimplicialPiecewiseLinear B g₂) :
    IsSimplicialPiecewiseLinear B (g₁ + g₂) :=
  fun _ hΔ _ _ hp hq _ ht₀ ht₁ ↦ by
    simp only [Pi.add_apply, hg₁ hΔ hp hq ht₀ ht₁, hg₂ hΔ hp hq ht₀ ht₁]; ring

theorem IsSimplicialPiecewiseLinear.neg {g : B.Realization → ℝ}
    (hg : IsSimplicialPiecewiseLinear B g) : IsSimplicialPiecewiseLinear B (-g) :=
  fun _ hΔ _ _ hp hq _ ht₀ ht₁ ↦ by simp only [Pi.neg_apply, hg hΔ hp hq ht₀ ht₁]; ring

theorem IsSimplicialPiecewiseLinear.sub {g₁ g₂ : B.Realization → ℝ}
    (hg₁ : IsSimplicialPiecewiseLinear B g₁) (hg₂ : IsSimplicialPiecewiseLinear B g₂) :
    IsSimplicialPiecewiseLinear B (g₁ - g₂) :=
  sub_eq_add_neg g₁ g₂ ▸ hg₁.add hg₂.neg

theorem IsSimplicialPiecewiseLinear.smul (c : ℝ) {g : B.Realization → ℝ}
    (hg : IsSimplicialPiecewiseLinear B g) : IsSimplicialPiecewiseLinear B (c • g) :=
  fun _ hΔ _ _ hp hq _ ht₀ ht₁ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hg hΔ hp hq ht₀ ht₁]; ring

private lemma eq_barycentricExtend_of_support_card {g : B.Realization → ℝ}
    (hg : IsSimplicialPiecewiseLinear B g) :
    ∀ (n : ℕ) (p : B.Realization), p.1.support.card = n →
      g p = barycentricExtend B (fun v ↦ g (B.vertex v)) p
  | 0, p, hcard => by
      have hsum := AbstractSimplicialComplex.Realization.sum_eq_one B p
      simp [Finsupp.sum, Finset.card_eq_zero.mp hcard] at hsum
  | 1, p, hcard => by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      rw [AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq B p hv]; simp
  | m + 2, p, hcard => by
      classical
      let Δ := p.1.support
      have hΔ_card : Δ.card = m + 2 := hcard
      have hΔ : Δ ∈ B := B.support_mem p
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < Δ.card by omega)
      have hpv_pos : 0 < p.1 v :=
        AbstractSimplicialComplex.Realization.pos_of_mem_support B p hv
      have hpv_lt : p.1 v < 1 := lt_of_le_of_ne
        (AbstractSimplicialComplex.Realization.le_one B p v) fun h1 ↦ by
          rw [(AbstractSimplicialComplex.Realization.eq_vertex_iff B p v).mpr h1,
            AbstractSimplicialComplex.support_vertex, Finset.card_singleton] at hcard
          omega
      have h1sub_pos : 0 < 1 - p.1 v := sub_pos.mpr hpv_lt
      have h1sub_ne : 1 - p.1 v ≠ 0 := h1sub_pos.ne'
      let q₀ : W →₀ ℝ := (1 - p.1 v)⁻¹ • p.1.erase v
      have hq₀_supp : q₀.support = Δ.erase v := by
        rw [Finsupp.support_smul_eq (inv_ne_zero h1sub_ne), Finsupp.support_erase]
      have hcard_erase : (Δ.erase v).card = m + 1 := by
        rw [Finset.card_erase_of_mem hv, hΔ_card]; omega
      have hq₀_space : q₀ ∈ (AbstractSimplicialComplex.standardGeometricComplex B).space := by
        rw [AbstractSimplicialComplex.mem_realization_iff]
        refine ⟨Δ.erase v, B.isRelLowerSet_faces.mem_of_le hΔ (Finset.erase_subset v Δ)
          (Finset.card_pos.mp (by omega)), ?_⟩
        rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
        refine ⟨fun w ↦ mul_nonneg (inv_nonneg.mpr h1sub_pos.le) ?_, ?_, hq₀_supp.subset⟩
        · by_cases hwv : w = v
          · simp [hwv]
          · simpa [Finsupp.erase_ne hwv] using AbstractSimplicialComplex.Realization.nonneg B p w
        · have herase := Finsupp.add_sum_erase' p.1 v (fun _ r ↦ r) (fun _ ↦ rfl)
          rw [AbstractSimplicialComplex.Realization.sum_eq_one B p] at herase
          rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
          simp only [smul_eq_mul, ← Finsupp.mul_sum]
          rw [show (p.1.erase v).sum (fun _ r ↦ r) = 1 - p.1 v by linarith,
            inv_mul_cancel₀ h1sub_ne]
      let q : B.Realization := ⟨q₀, hq₀_space⟩
      have hq_face : q ∈ faceRealization B Δ := hq₀_supp.subset.trans (Finset.erase_subset v Δ)
      have hv_face : B.vertex v ∈ faceRealization B Δ := vertex_mem_faceRealization hv
      have hp_eq : p = realizationLineMap hΔ hq_face hv_face hpv_pos.le hpv_lt.le := by
        apply Subtype.ext; ext w
        simp only [realizationLineMap_apply, AbstractSimplicialComplex.vertex_val, q, q₀,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [Finsupp.erase_ne hwv, Ne.symm hwv, mul_inv_cancel_left₀ h1sub_ne]
      have ih := eq_barycentricExtend_of_support_card hg (m + 1) q (hq₀_supp.symm ▸ hcard_erase)
      have hgp : g p = (1 - p.1 v) * g q + p.1 v * g (B.vertex v) := by
        conv_lhs => rw [hp_eq]
        exact hg hΔ hq_face hv_face hpv_pos.le hpv_lt.le
      rw [hgp, ih, barycentricExtend_eq_sum_of_mem_faceRealization _ hq₀_supp.subset,
        Finset.mul_sum]
      have hmul : ∑ w ∈ Δ.erase v, (1 - p.1 v) * (q.1 w * g (B.vertex w)) =
          ∑ w ∈ Δ.erase v, p.1 w * g (B.vertex w) :=
        Finset.sum_congr rfl fun w hw ↦ by
          simp only [q, q₀, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.erase_ne (Finset.ne_of_mem_erase hw)]
          rw [← mul_assoc, mul_inv_cancel_left₀ h1sub_ne]
      rw [hmul, barycentricExtend_eq_sum_of_mem_faceRealization _ (Finset.Subset.refl Δ),
        ← Finset.add_sum_erase Δ (fun w ↦ p.1 w * g (B.vertex w)) hv, add_comm]

/-- A function on `B.Realization` is simplicial piecewise-linear if and only if it agrees
everywhere with the barycentric extension of its vertex values. -/
theorem isSimplicialPiecewiseLinear_iff_eq_barycentricExtend {g : B.Realization → ℝ} :
    IsSimplicialPiecewiseLinear B g ↔
      ∀ p : B.Realization, g p = barycentricExtend B (fun v ↦ g (B.vertex v)) p :=
  ⟨fun hg p ↦ eq_barycentricExtend_of_support_card hg p.1.support.card p rfl,
    fun hEq ↦ funext hEq ▸ IsSimplicialPiecewiseLinear.of_barycentricExtend B _⟩

theorem IsSimplicialPiecewiseLinear.eq_barycentricExtend {g : B.Realization → ℝ}
    (hg : IsSimplicialPiecewiseLinear B g) (p : B.Realization) :
    g p = barycentricExtend B (fun v ↦ g (B.vertex v)) p :=
  isSimplicialPiecewiseLinear_iff_eq_barycentricExtend.mp hg p

theorem IsSimplicialPiecewiseLinear.eq_sum_of_mem_faceRealization {g : B.Realization → ℝ}
    (hg : IsSimplicialPiecewiseLinear B g) {Δ : Finset W} {p : B.Realization}
    (hp : p ∈ faceRealization B Δ) :
    g p = ∑ v ∈ Δ, p.1 v * g (B.vertex v) := by
  rw [hg.eq_barycentricExtend p, barycentricExtend_eq_sum_of_mem_faceRealization _ hp]

/-- Every simplicial piecewise-linear function on `B.Realization` is continuous. -/
theorem IsSimplicialPiecewiseLinear.continuous {g : B.Realization → ℝ}
    (hg : IsSimplicialPiecewiseLinear B g) : Continuous g :=
  funext hg.eq_barycentricExtend ▸ continuous_barycentricExtend B (fun v ↦ g (B.vertex v))

end PiecewiseLinear

section ZeroLocus

variable {W : Type*} {B : AbstractSimplicialComplex W} {h : B.Realization → ℝ}

/-- Zero locus of a real-valued function `h` inside the closed geometric face `Δ` of `B`. -/
def simplexZeroLocus (B : AbstractSimplicialComplex W) (h : B.Realization → ℝ)
    (Δ : Finset W) : Set B.Realization := {p ∈ faceRealization B Δ | h p = 0}

theorem simplexZeroLocus_def (B : AbstractSimplicialComplex W) (h : B.Realization → ℝ)
    (Δ : Finset W) : simplexZeroLocus B h Δ = {p ∈ faceRealization B Δ | h p = 0} := by rfl

@[simp]
theorem mem_simplexZeroLocus_iff {Δ : Finset W} {p : B.Realization} :
    p ∈ simplexZeroLocus B h Δ ↔ p ∈ faceRealization B Δ ∧ h p = 0 := by rfl

theorem simplexZeroLocus_subset_faceRealization {Δ : Finset W} :
    simplexZeroLocus B h Δ ⊆ faceRealization B Δ := fun _ hp ↦ hp.1

theorem simplexZeroLocus_mono {Δ₁ Δ₂ : Finset W} (hsub : Δ₁ ⊆ Δ₂) :
    simplexZeroLocus B h Δ₁ ⊆ simplexZeroLocus B h Δ₂ :=
  fun _ hp ↦ ⟨faceRealization_mono hsub hp.1, hp.2⟩

@[simp]
theorem simplexZeroLocus_empty (B : AbstractSimplicialComplex W) (h : B.Realization → ℝ) :
    simplexZeroLocus B h ∅ = ∅ := by simp [simplexZeroLocus]

theorem vertex_mem_simplexZeroLocus_iff {Δ : Finset W} {v : W} :
    B.vertex v ∈ simplexZeroLocus B h Δ ↔ v ∈ Δ ∧ h (B.vertex v) = 0 := by simp

/-- Any segment between two points of `simplexZeroLocus B h Δ` stays inside `simplexZeroLocus`
when `h` is simplicial piecewise-linear. -/
theorem realizationSegment_subset_simplexZeroLocus (hh : IsSimplicialPiecewiseLinear B h)
    {Δ : Finset W} {x y : B.Realization} (hx : x ∈ simplexZeroLocus B h Δ)
    (hy : y ∈ simplexZeroLocus B h Δ) :
    realizationSegment B x y ⊆ simplexZeroLocus B h Δ := by
  rintro p ⟨a, b, ha, hb, hab, hpEq⟩
  refine ⟨realizationSegment_subset_faceRealization hx.1 hy.1 ⟨a, b, ha, hb, hab, hpEq⟩, ?_⟩
  let L : (W →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun v ↦ h (B.vertex v))
  have hL : ∀ q : B.Realization, h q = L q.1 := fun q ↦ by
    rw [hh.eq_barycentricExtend q, barycentricExtend_apply]
    simp [L, Finsupp.linearCombination_apply]
  rw [hL p, ← hpEq, map_add, map_smul, map_smul, ← hL x, ← hL y, hx.2, hy.2]; simp

private lemma sub_ne_zero_of_mul_neg {a b : ℝ} (hneg : a * b < 0) : a - b ≠ 0 := by
  rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith

/-- Unique interior root on an edge `{u, w} ∈ B` across which `h` strictly changes sign. -/
noncomputable def edgeZeroPoint [DecidableEq W] {u w : W} (huw_mem : ({u, w} : Finset W) ∈ B)
    (hneg : h (B.vertex u) * h (B.vertex w) < 0) : B.Realization :=
  realizationLineMap (t := h (B.vertex u) / (h (B.vertex u) - h (B.vertex w))) huw_mem
    (vertex_mem_faceRealization (Finset.mem_insert_self u {w}))
    (vertex_mem_faceRealization (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
    (by rcases mul_neg_iff.mp hneg with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · exact div_nonneg hu.le (by linarith)
        · exact div_nonneg_of_nonpos hu.le (by linarith))
    (by rcases mul_neg_iff.mp hneg with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · exact (div_le_one (by linarith)).mpr (by linarith)
        · rw [div_le_one_of_neg (by linarith)]; linarith)

@[simp]
theorem edgeZeroPoint_apply_left [DecidableEq W] {u w : W} (huw_mem : ({u, w} : Finset W) ∈ B)
    (hneg : h (B.vertex u) * h (B.vertex w) < 0) :
    (edgeZeroPoint huw_mem hneg).1 u =
      -h (B.vertex w) / (h (B.vertex u) - h (B.vertex w)) := by
  have huw : u ≠ w := fun hEq ↦ by subst hEq; nlinarith [mul_self_nonneg (h (B.vertex u))]
  have hsub := sub_ne_zero_of_mul_neg hneg
  simp only [edgeZeroPoint, realizationLineMap_apply, AbstractSimplicialComplex.vertex_val,
    Finsupp.single_apply, ite_true, ite_eq_right_iff.mpr fun h : w = u ↦ (huw h.symm).elim]
  field_simp; ring

@[simp]
theorem edgeZeroPoint_apply_right [DecidableEq W] {u w : W} (huw_mem : ({u, w} : Finset W) ∈ B)
    (hneg : h (B.vertex u) * h (B.vertex w) < 0) :
    (edgeZeroPoint huw_mem hneg).1 w =
      h (B.vertex u) / (h (B.vertex u) - h (B.vertex w)) := by
  have huw : u ≠ w := fun hEq ↦ by subst hEq; nlinarith [mul_self_nonneg (h (B.vertex u))]
  simp [edgeZeroPoint, huw]

theorem edgeZeroPoint_apply_of_ne [DecidableEq W] {u w v : W}
    (huw_mem : ({u, w} : Finset W) ∈ B) (hneg : h (B.vertex u) * h (B.vertex w) < 0)
    (hvu : v ≠ u) (hvw : v ≠ w) : (edgeZeroPoint huw_mem hneg).1 v = 0 := by
  simp [edgeZeroPoint, Ne.symm hvu, Ne.symm hvw]

theorem edgeZeroPoint_mem_faceInterior [DecidableEq W] {u w : W}
    (huw_mem : ({u, w} : Finset W) ∈ B) (hneg : h (B.vertex u) * h (B.vertex w) < 0) :
    edgeZeroPoint huw_mem hneg ∈ faceInterior B {u, w} := by
  rw [mem_faceInterior_iff_forall_pos]
  have hu_pos : 0 < -h (B.vertex w) / (h (B.vertex u) - h (B.vertex w)) := by
    rcases mul_neg_iff.mp hneg with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hw_pos : 0 < h (B.vertex u) / (h (B.vertex u) - h (B.vertex w)) := by
    rcases mul_neg_iff.mp hneg with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact div_pos hu (by linarith)
    · exact div_pos_of_neg_of_neg hu (by linarith)
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ edgeZeroPoint_apply_of_ne huw_mem hneg
    (fun h ↦ hv (by simp [h])) (fun h ↦ hv (by simp [h]))⟩
  rcases Finset.mem_insert.mp hv with rfl | hvw
  · simpa using hu_pos
  · rw [Finset.mem_singleton.mp hvw]; simpa using hw_pos

theorem edgeZeroPoint_ne_vertex [DecidableEq W] {u w : W} (huw_mem : ({u, w} : Finset W) ∈ B)
    (hneg : h (B.vertex u) * h (B.vertex w) < 0) (v : W) :
    edgeZeroPoint huw_mem hneg ≠ B.vertex v := by
  have huw : u ≠ w := fun hEq ↦ by subst hEq; nlinarith [mul_self_nonneg (h (B.vertex u))]
  exact ne_vertex_of_mem_faceInterior (by simp [Finset.card_pair huw])
    (edgeZeroPoint_mem_faceInterior huw_mem hneg) v

theorem edgeZeroPoint_mem_simplexZeroLocus [DecidableEq W] (hh : IsSimplicialPiecewiseLinear B h)
    {u w : W} (huw_mem : ({u, w} : Finset W) ∈ B)
    (hneg : h (B.vertex u) * h (B.vertex w) < 0) :
    edgeZeroPoint huw_mem hneg ∈ simplexZeroLocus B h {u, w} := by
  have hface := faceInterior_subset_faceRealization (edgeZeroPoint_mem_faceInterior huw_mem hneg)
  have huw : u ≠ w := fun hEq ↦ by subst hEq; nlinarith [mul_self_nonneg (h (B.vertex u))]
  have hsub := sub_ne_zero_of_mul_neg hneg
  refine ⟨hface, ?_⟩
  rw [hh.eq_sum_of_mem_faceRealization hface, Finset.sum_pair huw,
    edgeZeroPoint_apply_left, edgeZeroPoint_apply_right]
  field_simp; ring

/-- When `h` strictly changes sign across an edge `{u, w} ∈ B`, its zero locus on `{u, w}` is the
singleton `{edgeZeroPoint huw_mem hneg}`. -/
theorem simplexZeroLocus_pair_eq_singleton_edgeZeroPoint [DecidableEq W]
    (hh : IsSimplicialPiecewiseLinear B h) {u w : W} (huw_mem : ({u, w} : Finset W) ∈ B)
    (hneg : h (B.vertex u) * h (B.vertex w) < 0) :
    simplexZeroLocus B h {u, w} = {edgeZeroPoint huw_mem hneg} := by
  have huw : u ≠ w := fun hEq ↦ by subst hEq; nlinarith [mul_self_nonneg (h (B.vertex u))]
  have hsub := sub_ne_zero_of_mul_neg hneg
  ext y; simp only [mem_singleton_iff]
  refine ⟨fun ⟨hy_face, hy_zero⟩ ↦ ?_, fun hy ↦ hy ▸ edgeZeroPoint_mem_simplexZeroLocus hh _ _⟩
  have hsum := sum_faceRealization_eq_one hy_face
  rw [Finset.sum_pair huw] at hsum
  rw [hh.eq_sum_of_mem_faceRealization hy_face, Finset.sum_pair huw] at hy_zero
  have hyu : y.1 u = -h (B.vertex w) / (h (B.vertex u) - h (B.vertex w)) := by
    rw [eq_div_iff hsub]; rw [show y.1 w = 1 - y.1 u by linarith] at hy_zero; linarith
  have hyw : y.1 w = h (B.vertex u) / (h (B.vertex u) - h (B.vertex w)) := by
    rw [eq_div_iff hsub]; rw [show y.1 u = 1 - y.1 w by linarith] at hy_zero; linarith
  apply Subtype.ext; ext v
  by_cases hvu : v = u
  · subst hvu; simp [hyu]
  · by_cases hvw : v = w
    · subst hvw; simp [hyw]
    · rw [mem_faceRealization_iff_forall_eq_zero.mp hy_face v (by simp [hvu, hvw]),
        edgeZeroPoint_apply_of_ne huw_mem hneg hvu hvw]

/-- If `h (B.vertex u) * h (B.vertex w) < 0` on an edge `{u, w} ∈ B`, there is a unique zero of
`h` on `{u, w}`, lying in `faceInterior B {u, w}` with explicit barycentric coordinates. -/
theorem existsUnique_mem_simplexZeroLocus_pair_of_mul_neg [DecidableEq W]
    (hh : IsSimplicialPiecewiseLinear B h) {u w : W} (huw_mem : ({u, w} : Finset W) ∈ B)
    (hneg : h (B.vertex u) * h (B.vertex w) < 0) :
    ∃! x : B.Realization, x ∈ faceRealization B {u, w} ∧ h x = 0 ∧
      x ∈ faceInterior B {u, w} ∧ x ≠ B.vertex u ∧ x ≠ B.vertex w ∧
      x.1 u = -h (B.vertex w) / (h (B.vertex u) - h (B.vertex w)) ∧
      x.1 w = h (B.vertex u) / (h (B.vertex u) - h (B.vertex w)) := by
  have hm := edgeZeroPoint_mem_simplexZeroLocus hh huw_mem hneg
  refine ⟨edgeZeroPoint huw_mem hneg, ⟨hm.1, hm.2, edgeZeroPoint_mem_faceInterior huw_mem hneg,
    edgeZeroPoint_ne_vertex huw_mem hneg u, edgeZeroPoint_ne_vertex huw_mem hneg w,
    edgeZeroPoint_apply_left huw_mem hneg, edgeZeroPoint_apply_right huw_mem hneg⟩, ?_⟩
  rintro y ⟨hy_face, hy_zero, _⟩
  have hy_mem : y ∈ simplexZeroLocus B h {u, w} := ⟨hy_face, hy_zero⟩
  rwa [simplexZeroLocus_pair_eq_singleton_edgeZeroPoint hh huw_mem hneg, mem_singleton_iff]
    at hy_mem

/-- If `h (B.vertex u) = 0` and `h (B.vertex w) ≠ 0`, the edge zero locus is `{B.vertex u}`. -/
theorem simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero [DecidableEq W]
    (hh : IsSimplicialPiecewiseLinear B h) {u w : W} (hu : h (B.vertex u) = 0)
    (hw : h (B.vertex w) ≠ 0) : simplexZeroLocus B h {u, w} = {B.vertex u} := by
  have huw : u ≠ w := fun hEq ↦ hw (hEq ▸ hu)
  ext p; simp only [mem_simplexZeroLocus_iff, mem_singleton_iff]
  refine ⟨fun ⟨hp_face, hp_zero⟩ ↦ ?_, fun hp ↦ hp ▸ ⟨vertex_mem_faceRealization (by simp), hu⟩⟩
  rw [hh.eq_sum_of_mem_faceRealization hp_face, Finset.sum_pair huw, hu, mul_zero, zero_add,
    mul_eq_zero] at hp_zero
  have hp_supp : p ∈ faceRealization B {u} := mem_faceRealization_iff_forall_eq_zero.mpr
    fun v hv ↦ by
      by_cases hvw : v = w
      · exact hvw ▸ hp_zero.resolve_right hw
      · exact mem_faceRealization_iff_forall_eq_zero.mp hp_face v
          (by simp [Finset.notMem_singleton.mp hv, hvw])
  simpa using hp_supp

/-- If `h` vanishes at both endpoints of `{u, w}`, the zero locus is all of
`faceRealization B {u, w}`. -/
theorem simplexZeroLocus_pair_of_eq_zero [DecidableEq W] (hh : IsSimplicialPiecewiseLinear B h)
    {u w : W} (hu : h (B.vertex u) = 0) (hw : h (B.vertex w) = 0) :
    simplexZeroLocus B h {u, w} = faceRealization B {u, w} := by
  ext p; simp only [mem_simplexZeroLocus_iff, and_iff_left_iff_imp]
  intro hp; rw [hh.eq_sum_of_mem_faceRealization hp]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rcases Finset.mem_insert.mp hv with rfl | hvw
  · simp [hu]
  · rw [Finset.mem_singleton.mp hvw]; simp [hw]

/-- If `h` has the same nonzero sign at both endpoints of `{u, w}`, the zero locus is empty. -/
theorem simplexZeroLocus_pair_of_mul_pos [DecidableEq W] (hh : IsSimplicialPiecewiseLinear B h)
    {u w : W} (hpos : 0 < h (B.vertex u) * h (B.vertex w)) :
    simplexZeroLocus B h {u, w} = ∅ := by
  ext p; simp only [mem_simplexZeroLocus_iff, mem_empty_iff_false, iff_false, not_and]
  intro hp_face hp_zero
  by_cases huw : u = w
  · subst huw; rw [show p = B.vertex u by simpa using hp_face] at hp_zero; simp [hp_zero] at hpos
  · have hsum := sum_faceRealization_eq_one hp_face
    rw [Finset.sum_pair huw] at hsum
    rw [hh.eq_sum_of_mem_faceRealization hp_face, Finset.sum_pair huw] at hp_zero
    have hpu := AbstractSimplicialComplex.Realization.nonneg B p u
    have hpw := AbstractSimplicialComplex.Realization.nonneg B p w
    rcases mul_pos_iff.mp hpos with ⟨hu, hw⟩ | ⟨hu, hw⟩ <;>
      rcases eq_or_lt_of_le hpu with hpu0 | hpu_pos
    · have : p.1 w = 1 := by linarith
      nlinarith
    · linarith [mul_pos hpu_pos hu, mul_nonneg hpw hw.le]
    · have : p.1 w = 1 := by linarith
      nlinarith
    · linarith [mul_neg_of_pos_of_neg hpu_pos hu, mul_nonpos_of_nonneg_of_nonpos hpw hw.le]

/-- Simplex barycentric coordinate representation of `simplexZeroLocus B h Δ` inside `Δ → ℝ`. -/
def simplexZeroLocusCoords (B : AbstractSimplicialComplex W) (h : B.Realization → ℝ)
    (Δ : Finset W) : Set (Δ → ℝ) :=
  {x : Δ → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∑ v, x v * h (B.vertex v) = 0}

theorem simplexZeroLocusCoords_def (B : AbstractSimplicialComplex W) (h : B.Realization → ℝ)
    (Δ : Finset W) :
    simplexZeroLocusCoords B h Δ =
      {x : Δ → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∑ v, x v * h (B.vertex v) = 0} := by rfl

@[simp]
theorem mem_simplexZeroLocusCoords_iff {Δ : Finset W} {x : Δ → ℝ} :
    x ∈ simplexZeroLocusCoords B h Δ ↔
      (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∑ v, x v * h (B.vertex v) = 0 := by rfl

/-- In simplex barycentric coordinates `Δ → ℝ`, the zero-locus hyperplane slice is a convex
polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_simplexZeroLocusCoords (B : AbstractSimplicialComplex W)
    (h : B.Realization → ℝ) (Δ : Finset W) :
    TauCeti.IsConvexPolyhedron (simplexZeroLocusCoords B h Δ) := by
  let sumCLM : (Δ → ℝ) →L[ℝ] ℝ := ∑ v : Δ, ContinuousLinearMap.proj (R := ℝ) v
  let evalCLM : (Δ → ℝ) →L[ℝ] ℝ :=
    ∑ v : Δ, h (B.vertex v) • ContinuousLinearMap.proj (R := ℝ) v
  let gNonneg (v : Δ) : (Δ → ℝ) →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.proj (R := ℝ) v)).toContinuousAffineMap
  let gSumLe : (Δ → ℝ) →ᴬ[ℝ] ℝ :=
    sumCLM.toContinuousAffineMap - ContinuousAffineMap.const ℝ (Δ → ℝ) 1
  let gSumGe : (Δ → ℝ) →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ (Δ → ℝ) 1 - sumCLM.toContinuousAffineMap
  have hsum : ∀ x : Δ → ℝ, sumCLM.toContinuousAffineMap x = ∑ v : Δ, x v := fun x ↦ by
    simp [sumCLM]
  have heval : ∀ x : Δ → ℝ,
      evalCLM.toContinuousAffineMap x = ∑ v : Δ, x v * h (B.vertex v) := fun x ↦ by
    simp only [evalCLM, ContinuousLinearMap.coe_toContinuousAffineMap, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hneg_eval : ∀ x : Δ → ℝ,
      (-evalCLM).toContinuousAffineMap x = -∑ v : Δ, x v * h (B.vertex v) :=
    fun x ↦ congrArg Neg.neg (heval x)
  have hnonneg : ∀ (v : Δ) (x : Δ → ℝ), gNonneg v x = -x v := fun _ _ ↦ rfl
  convert (TauCeti.isConvexPolyhedron_setOf_forall gNonneg).inter
    (((TauCeti.isConvexPolyhedron_setOf_le gSumLe).inter
      (TauCeti.isConvexPolyhedron_setOf_le gSumGe)).inter
      ((TauCeti.isConvexPolyhedron_setOf_le evalCLM.toContinuousAffineMap).inter
        (TauCeti.isConvexPolyhedron_setOf_le (-evalCLM).toContinuousAffineMap))) using 1
  ext x
  simp only [mem_simplexZeroLocusCoords_iff, mem_inter_iff, mem_ofPred_eq, gSumLe, gSumGe,
    ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const, Function.const_apply,
    hnonneg, hsum, heval, hneg_eval, neg_nonpos]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    fun ⟨h1, ⟨h2a, h2b⟩, h3a, h3b⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

/-- Inductive boundary-face formula: the intersection of `simplexZeroLocus B h Δ` with
`faceBoundary B Δ` is the union of `simplexZeroLocus B h τ` over facets `τ` of `Δ`. -/
theorem simplexZeroLocus_inter_faceBoundary_eq_biUnion_facets (B : AbstractSimplicialComplex W)
    (h : B.Realization → ℝ) (Δ : Finset W) :
    simplexZeroLocus B h Δ ∩ faceBoundary B Δ =
      ⋃ τ ∈ Δ.powersetCard (Δ.card - 1), simplexZeroLocus B h τ := by
  ext p; rw [faceBoundary_eq_biUnion_facets]
  simp only [mem_inter_iff, mem_simplexZeroLocus_iff, mem_iUnion, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨_, hp0⟩, ⟨τ, hτ, hpτ⟩⟩ ↦ ⟨τ, hτ, hpτ, hp0⟩,
    fun ⟨τ, hτ, hpτ, hp0⟩ ↦ ⟨⟨faceRealization_mono hτ.1 hpτ, hp0⟩, ⟨τ, hτ, hpτ⟩⟩⟩

private lemma edge_convex_comb_of_pos [DecidableEq W] (hh : IsSimplicialPiecewiseLinear B h)
    {Δ : Finset W} (hΔ : Δ ∈ B) {p : B.Realization} (hp_face : p ∈ faceRealization B Δ)
    (V₀ Vpos Vneg : Finset W) (T : Set (W →₀ ℝ))
    (hV₀_mem : ∀ v ∈ V₀, (B.vertex v).1 ∈ T)
    (hVpos : ∀ u ∈ Vpos, u ∈ Δ ∧ 0 < h (B.vertex u))
    (hVneg : ∀ w ∈ Vneg, w ∈ Δ ∧ h (B.vertex w) < 0)
    (hT_edge : ∀ u ∈ Vpos, ∀ w ∈ Vneg, simplexZeroLocus B h {u, w} ⊆ {q | q.1 ∈ T})
    (hpart_val : ∀ f : W → ℝ,
      ∑ v ∈ Δ, f v = ∑ v ∈ V₀, f v + ∑ v ∈ Vpos, f v + ∑ v ∈ Vneg, f v)
    (hpart_vec : ∑ v ∈ Δ, p.1 v • Finsupp.single v (1 : ℝ) =
      ∑ v ∈ V₀, p.1 v • Finsupp.single v (1 : ℝ) +
        ∑ u ∈ Vpos, p.1 u • Finsupp.single u (1 : ℝ) +
        ∑ w ∈ Vneg, p.1 w • Finsupp.single w (1 : ℝ))
    (hp_single : ∑ v ∈ Δ, p.1 v • Finsupp.single v (1 : ℝ) = p.1)
    {Spos Sneg : ℝ} (hSpos_def : Spos = ∑ u ∈ Vpos, p.1 u * h (B.vertex u))
    (hSneg_def : Sneg = ∑ w ∈ Vneg, p.1 w * (-h (B.vertex w)))
    (hSneg_eq : Sneg = Spos) (hSpos_gt : 0 < Spos) :
    p.1 ∈ convexHull ℝ T := by
  have hSpos_ne : Spos ≠ 0 := hSpos_gt.ne'
  let edgeMem (uw : ↥(Vpos ×ˢ Vneg)) : ({uw.1.1, uw.1.2} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (Finset.insert_subset_iff.mpr
      ⟨(hVpos _ (Finset.mem_product.mp uw.2).1).1,
        Finset.singleton_subset_iff.mpr (hVneg _ (Finset.mem_product.mp uw.2).2).1⟩) (by simp)
  let edgeNeg (uw : ↥(Vpos ×ˢ Vneg)) : h (B.vertex uw.1.1) * h (B.vertex uw.1.2) < 0 :=
    mul_neg_of_pos_of_neg (hVpos _ (Finset.mem_product.mp uw.2).1).2
      (hVneg _ (Finset.mem_product.mp uw.2).2).2
  let pts : ↥V₀ ⊕ ↥(Vpos ×ˢ Vneg) → W →₀ ℝ
    | Sum.inl v => (B.vertex v.1).1
    | Sum.inr uw => (edgeZeroPoint (edgeMem uw) (edgeNeg uw)).1
  let wts : ↥V₀ ⊕ ↥(Vpos ×ˢ Vneg) → ℝ
    | Sum.inl v => p.1 v.1
    | Sum.inr uw =>
        p.1 uw.1.1 * p.1 uw.1.2 * (h (B.vertex uw.1.1) - h (B.vertex uw.1.2)) * Spos⁻¹
  have hpts_mem : ∀ i ∈ (Finset.univ : Finset (↥V₀ ⊕ ↥(Vpos ×ˢ Vneg))),
      pts i ∈ convexHull ℝ T := by
    rintro (v | uw) _
    · exact subset_convexHull ℝ T (hV₀_mem v.1 v.2)
    · exact subset_convexHull ℝ T (hT_edge _ (Finset.mem_product.mp uw.2).1 _
        (Finset.mem_product.mp uw.2).2 (edgeZeroPoint_mem_simplexZeroLocus hh _ _))
  have hwts_nonneg : ∀ i ∈ (Finset.univ : Finset (↥V₀ ⊕ ↥(Vpos ×ˢ Vneg))), 0 ≤ wts i := by
    rintro (v | uw) _
    · exact AbstractSimplicialComplex.Realization.nonneg B p v.1
    · have hu := (hVpos _ (Finset.mem_product.mp uw.2).1).2
      have hw := (hVneg _ (Finset.mem_product.mp uw.2).2).2
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (AbstractSimplicialComplex.Realization.nonneg B p uw.1.1)
        (AbstractSimplicialComplex.Realization.nonneg B p uw.1.2)) (by linarith))
        (inv_nonneg.mpr hSpos_gt.le)
  have hwts_sum : ∑ i ∈ (Finset.univ : Finset (↥V₀ ⊕ ↥(Vpos ×ˢ Vneg))), wts i = 1 := by
    rw [Fintype.sum_sum_type, Finset.sum_coe_sort V₀ (fun v ↦ p.1 v),
      (Finset.sum_coe_sort (Vpos ×ˢ Vneg)
        (fun uw ↦ p.1 uw.1 * p.1 uw.2 * (h (B.vertex uw.1) - h (B.vertex uw.2)) *
          Spos⁻¹)).trans (Finset.sum_product _ _ _)]
    have hsplit : ∑ u ∈ Vpos, ∑ w ∈ Vneg,
        p.1 u * p.1 w * (h (B.vertex u) - h (B.vertex w)) * Spos⁻¹ =
        (Spos * (∑ w ∈ Vneg, p.1 w) + (∑ u ∈ Vpos, p.1 u) * Sneg) * Spos⁻¹ := by
      rw [hSpos_def, hSneg_def]; simp_rw [← Finset.sum_mul]; congr 1
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hprod_sum : ∑ u ∈ Vpos, ∑ w ∈ Vneg,
        p.1 u * p.1 w * (h (B.vertex u) - h (B.vertex w)) * Spos⁻¹ =
        ∑ u ∈ Vpos, p.1 u + ∑ w ∈ Vneg, p.1 w := by
      rw [hsplit, hSneg_eq]; field_simp; ring
    rw [hprod_sum, ← add_assoc, ← hpart_val, sum_faceRealization_eq_one hp_face]
  have hcomb_eq : ∑ i ∈ (Finset.univ : Finset (↥V₀ ⊕ ↥(Vpos ×ˢ Vneg))),
      wts i • pts i = p.1 := by
    rw [Fintype.sum_sum_type]
    have hl : ∑ v : ↥V₀, wts (Sum.inl v) • pts (Sum.inl v) =
        ∑ v ∈ V₀, p.1 v • Finsupp.single v (1 : ℝ) := by
      simpa only [wts, pts, AbstractSimplicialComplex.vertex_val] using
        Finset.sum_coe_sort V₀ (fun v ↦ p.1 v • Finsupp.single v (1 : ℝ))
    have hpair_expand : ∀ uw : ↥(Vpos ×ˢ Vneg),
        wts (Sum.inr uw) • pts (Sum.inr uw) =
          (p.1 uw.1.1 * (p.1 uw.1.2 * (-h (B.vertex uw.1.2))) * Spos⁻¹) •
            Finsupp.single uw.1.1 (1 : ℝ) +
          ((p.1 uw.1.1 * h (B.vertex uw.1.1)) * p.1 uw.1.2 * Spos⁻¹) •
            Finsupp.single uw.1.2 (1 : ℝ) := fun uw ↦ by
      have hu := (hVpos _ (Finset.mem_product.mp uw.2).1).2
      have hw := (hVneg _ (Finset.mem_product.mp uw.2).2).2
      have hdiff_ne : h (B.vertex uw.1.1) - h (B.vertex uw.1.2) ≠ 0 := by linarith
      have huw : uw.1.1 ≠ uw.1.2 := fun hEq ↦ by rw [hEq] at hu; linarith
      ext x
      simp only [wts, pts, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
      by_cases hxu : x = uw.1.1
      · rw [hxu, edgeZeroPoint_apply_left]
        simp only [Finsupp.single_apply, ite_true,
          ite_eq_right_iff.mpr fun h : uw.1.2 = uw.1.1 ↦ (huw h.symm).elim, mul_one, mul_zero,
          add_zero]
        field_simp
      · by_cases hxw : x = uw.1.2
        · rw [hxw, edgeZeroPoint_apply_right]
          simp only [Finsupp.single_apply, ite_true,
            ite_eq_right_iff.mpr fun h : uw.1.1 = uw.1.2 ↦ (huw h).elim, mul_one, mul_zero,
            zero_add]
          field_simp
        · rw [edgeZeroPoint_apply_of_ne _ _ hxu hxw]
          simp [Ne.symm hxu, Ne.symm hxw]
    have hr : ∑ uw : ↥(Vpos ×ˢ Vneg), wts (Sum.inr uw) • pts (Sum.inr uw) =
        ∑ u ∈ Vpos, p.1 u • Finsupp.single u (1 : ℝ) +
          ∑ w ∈ Vneg, p.1 w • Finsupp.single w (1 : ℝ) := by
      simp_rw [hpair_expand]
      let term (uw : W × W) : W →₀ ℝ :=
        (p.1 uw.1 * (p.1 uw.2 * (-h (B.vertex uw.2))) * Spos⁻¹) • Finsupp.single uw.1 (1 : ℝ) +
        ((p.1 uw.1 * h (B.vertex uw.1)) * p.1 uw.2 * Spos⁻¹) • Finsupp.single uw.2 (1 : ℝ)
      change ∑ uw : ↥(Vpos ×ˢ Vneg), term uw.1 = _
      rw [Finset.sum_coe_sort (Vpos ×ˢ Vneg) term, Finset.sum_product]
      simp only [term, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← hSneg_def]
        rw [hSneg_eq, mul_inv_cancel_right₀ hSpos_ne]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1
        simp_rw [← Finset.sum_mul, ← hSpos_def]
        rw [mul_right_comm, mul_inv_cancel₀ hSpos_ne, one_mul]
    rw [hl, hr, ← add_assoc, ← hpart_vec, hp_single]
  rw [← hcomb_eq]
  exact (convex_convexHull ℝ T).sum_mem hwts_nonneg hwts_sum hpts_mem

/-- **Edge-Intersection Convex-Hull Theorem**: on any simplex `Δ ∈ B` with `2 ≤ Δ.card`, a point
`p : B.Realization` belongs to `simplexZeroLocus B h Δ` if and only if `p.1` lies in the convex
hull of the zero-locus points along the edges (`Δ.powersetCard 2`) of `Δ`. -/
theorem simplexZeroLocus_eq_convexHull_edge_intersections (hh : IsSimplicialPiecewiseLinear B h)
    {Δ : Finset W} (hΔ : Δ ∈ B) (hcard : 2 ≤ Δ.card) (p : B.Realization) :
    p ∈ simplexZeroLocus B h Δ ↔
      p.1 ∈ convexHull ℝ
        ((Subtype.val : B.Realization → (W →₀ ℝ)) ''
          (⋃ e ∈ Δ.powersetCard 2, simplexZeroLocus B h e)) := by
  classical
  let T : Set (W →₀ ℝ) :=
    (Subtype.val : B.Realization → (W →₀ ℝ)) ''
      (⋃ e ∈ Δ.powersetCard 2, simplexZeroLocus B h e)
  constructor
  · rintro ⟨hp_face, hp_zero⟩
    let V₀ := Δ.filter (fun v ↦ h (B.vertex v) = 0)
    let Vpos := Δ.filter (fun v ↦ 0 < h (B.vertex v))
    let Vneg := Δ.filter (fun v ↦ h (B.vertex v) < 0)
    have hV₀_mem : ∀ v ∈ V₀, (B.vertex v).1 ∈ T := fun v hv ↦ by
      have hvΔ := (Finset.mem_filter.mp hv).1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvΔ]; omega)
      refine ⟨B.vertex v, mem_iUnion₂.mpr ⟨{v, u}, Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hvΔ,
          Finset.singleton_subset_iff.mpr (Finset.erase_subset v Δ hu)⟩,
          Finset.card_pair (Finset.ne_of_mem_erase hu).symm⟩,
        vertex_mem_faceRealization (by simp), (Finset.mem_filter.mp hv).2⟩, rfl⟩
    have hpart_val : ∀ f : W → ℝ,
        ∑ v ∈ Δ, f v = ∑ v ∈ V₀, f v + ∑ v ∈ Vpos, f v + ∑ v ∈ Vneg, f v := fun f ↦ by
      have hdisj₁ : Disjoint V₀ Vpos := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
      have hdisj₂ : Disjoint (V₀ ∪ Vpos) Vneg := Finset.disjoint_left.mpr fun v hv hneg ↦ by
        rcases Finset.mem_union.mp hv with h0 | hpos <;>
          linarith [(Finset.mem_filter.mp ‹_›).2, (Finset.mem_filter.mp hneg).2]
      have hunion : V₀ ∪ Vpos ∪ Vneg = Δ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, V₀, Vpos, Vneg]
        refine ⟨fun h ↦ by rcases h with (⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩ <;> exact hv, fun hv ↦ ?_⟩
        rcases lt_trichotomy (h (B.vertex v)) 0 with hlt | heq | hgt
        · exact Or.inr ⟨hv, hlt⟩
        · exact Or.inl (Or.inl ⟨hv, heq⟩)
        · exact Or.inl (Or.inr ⟨hv, hgt⟩)
      rw [← hunion, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
    have hpart_vec : ∑ v ∈ Δ, p.1 v • Finsupp.single v (1 : ℝ) =
        ∑ v ∈ V₀, p.1 v • Finsupp.single v (1 : ℝ) +
          ∑ u ∈ Vpos, p.1 u • Finsupp.single u (1 : ℝ) +
          ∑ w ∈ Vneg, p.1 w • Finsupp.single w (1 : ℝ) := by
      ext x; simp only [Finset.sum_apply', Finsupp.add_apply]; exact hpart_val _
    let Spos : ℝ := ∑ u ∈ Vpos, p.1 u * h (B.vertex u)
    let Sneg : ℝ := ∑ w ∈ Vneg, p.1 w * (-h (B.vertex w))
    have hSpos_nonneg : 0 ≤ Spos := Finset.sum_nonneg fun u hu ↦
      mul_nonneg (AbstractSimplicialComplex.Realization.nonneg B p u)
        (Finset.mem_filter.mp hu).2.le
    have hSneg_eq : Sneg = Spos := by
      have h0 := hh.eq_sum_of_mem_faceRealization hp_face
      rw [hp_zero, hpart_val, Finset.sum_eq_zero (s := V₀)
        (fun _ hv ↦ by simp [(Finset.mem_filter.mp hv).2])] at h0
      have : ∑ w ∈ Vneg, p.1 w * h (B.vertex w) = -Sneg := by simp [Sneg, Finset.sum_neg_distrib]
      linarith
    have hp_single : ∑ v ∈ Δ, p.1 v • Finsupp.single v (1 : ℝ) = p.1 := by
      rw [← Finset.sum_subset hp_face (fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv])]
      simpa [Finsupp.sum] using p.1.sum_single
    rcases eq_or_lt_of_le hSpos_nonneg with hS0 | hSpos_gt
    · have hpos_zero : ∀ u ∈ Vpos, p.1 u = 0 := fun u hu ↦
        (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
          mul_nonneg (AbstractSimplicialComplex.Realization.nonneg B p x)
            (Finset.mem_filter.mp hx).2.le).mp hS0.symm u hu)).resolve_right
          (Finset.mem_filter.mp hu).2.ne'
      have hneg_zero : ∀ w ∈ Vneg, p.1 w = 0 := fun w hw ↦
        (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
          mul_nonneg (AbstractSimplicialComplex.Realization.nonneg B p x)
            (neg_nonneg.mpr (Finset.mem_filter.mp hx).2.le)).mp
            (hSneg_eq.trans hS0.symm) w hw)).resolve_right
          (neg_ne_zero.mpr (Finset.mem_filter.mp hw).2.ne)
      have hsumV₀ : ∑ v ∈ V₀, p.1 v = 1 := by
        have h1 := sum_faceRealization_eq_one hp_face
        rw [hpart_val, Finset.sum_eq_zero hpos_zero, Finset.sum_eq_zero hneg_zero] at h1
        linarith
      have hpV₀ : ∑ v ∈ V₀, p.1 v • (B.vertex v).1 = p.1 := by
        have hEq := hp_single
        rw [hpart_vec, Finset.sum_eq_zero (s := Vpos) (fun u hu ↦ by simp [hpos_zero u hu]),
          Finset.sum_eq_zero (s := Vneg) (fun w hw ↦ by simp [hneg_zero w hw]),
          add_zero, add_zero] at hEq
        simpa only [AbstractSimplicialComplex.vertex_val] using hEq
      rw [← hpV₀]
      exact (convex_convexHull ℝ T).sum_mem
        (fun v _ ↦ AbstractSimplicialComplex.Realization.nonneg B p v) hsumV₀
        (fun v hv ↦ subset_convexHull ℝ T (hV₀_mem v hv))
    · refine edge_convex_comb_of_pos hh hΔ hp_face V₀ Vpos Vneg T hV₀_mem
        (fun _ h ↦ Finset.mem_filter.mp h) (fun _ h ↦ Finset.mem_filter.mp h) ?_
        hpart_val hpart_vec hp_single rfl rfl hSneg_eq hSpos_gt
      intro u hu w hw q hq
      have hu' := Finset.mem_filter.mp hu
      have hw' := Finset.mem_filter.mp hw
      have huw : u ≠ w := fun hEq ↦ by rw [hEq] at hu'; linarith [hu'.2, hw'.2]
      exact ⟨q, mem_iUnion₂.mpr ⟨{u, w}, Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hu'.1, Finset.singleton_subset_iff.mpr hw'.1⟩,
          Finset.card_pair huw⟩, hq⟩, rfl⟩
  · intro hpT
    let C : Set (W →₀ ℝ) :=
      {q : W →₀ ℝ | (∀ v ∉ Δ, q v = 0) ∧ ∑ v ∈ Δ, q v * h (B.vertex v) = 0}
    have hC_conv : Convex ℝ C := by
      rintro q₁ ⟨hq₁_supp, hq₁_val⟩ q₂ ⟨hq₂_supp, hq₂_val⟩ a b _ _ _
      refine ⟨fun v hv ↦ by simp [hq₁_supp v hv, hq₂_supp v hv], ?_⟩
      have hlin : ∑ v ∈ Δ, ((a • q₁ + b • q₂) v * h (B.vertex v)) =
          a * (∑ v ∈ Δ, q₁ v * h (B.vertex v)) + b * (∑ v ∈ Δ, q₂ v * h (B.vertex v)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
      rw [hlin, hq₁_val, hq₂_val]; ring
    have hsub : T ⊆ C := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨e, he, hq_face, hq_zero⟩ := mem_iUnion₂.mp hq
      have hqΔ := faceRealization_mono (Finset.mem_powersetCard.mp he).1 hq_face
      exact ⟨mem_faceRealization_iff_forall_eq_zero.mp hqΔ,
        (hh.eq_sum_of_mem_faceRealization hqΔ).symm.trans hq_zero⟩
    have hpC : p.1 ∈ C := convexHull_min hsub hC_conv hpT
    have hp_face : p ∈ faceRealization B Δ := mem_faceRealization_iff_forall_eq_zero.mpr hpC.1
    exact ⟨hp_face, (hh.eq_sum_of_mem_faceRealization hp_face).trans hpC.2⟩

private lemma mem_powersetCard_two_triple [DecidableEq W] {a b c : W} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {e : Finset W} :
    e ∈ ({a, b, c} : Finset W).powersetCard 2 ↔ e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
  have ha : a ∉ ({b, c} : Finset W) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset W) := by simp [hbc]
  rw [Finset.powersetCard_succ_insert ha, Finset.powersetCard_succ_insert hb]
  simp [Finset.powersetCard_one, or_comm]

private lemma biUnion_edges_triple [DecidableEq W] {a b c : W} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (⋃ e ∈ ({a, b, c} : Finset W).powersetCard 2, simplexZeroLocus B h e) =
      simplexZeroLocus B h {a, b} ∪ simplexZeroLocus B h {a, c} ∪
        simplexZeroLocus B h {b, c} := by
  ext p; simp only [mem_iUnion, mem_powersetCard_two_triple hab hac hbc, mem_union]
  exact ⟨fun ⟨e, he, hp⟩ ↦ by rcases he with rfl | rfl | rfl <;> simp [hp], fun hp ↦ by
    rcases hp with (hp | hp) | hp
    · exact ⟨{a, b}, Or.inl rfl, hp⟩
    · exact ⟨{a, c}, Or.inr (Or.inl rfl), hp⟩
    · exact ⟨{b, c}, Or.inr (Or.inr rfl), hp⟩⟩

private lemma eq_segment_of_convexHull_between {S U : Set B.Realization} {x y : B.Realization}
    (hS : ∀ p, p ∈ S ↔ p.1 ∈ convexHull ℝ ((Subtype.val : B.Realization → (W →₀ ℝ)) '' U))
    (hx : x ∈ U) (hy : y ∈ U) (hU : U ⊆ realizationSegment B x y) :
    S = realizationSegment B x y := by
  ext p; rw [hS, mem_realizationSegment_iff, ← convexHull_pair]
  refine ⟨fun hp ↦ convexHull_min ?_ (convex_convexHull ℝ _) hp, fun hp ↦ convexHull_mono ?_ hp⟩
  · rintro _ ⟨q, hq, rfl⟩; rw [convexHull_pair]; exact hU hq
  · rintro _ (rfl | rfl)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, rfl⟩

private lemma triangle_chord_of_mul_neg [DecidableEq W] (hh : IsSimplicialPiecewiseLinear B h)
    {Δ : Finset W} (hΔ : Δ ∈ B) {u v w : W} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hEqΔ : ({u, v, w} : Finset W) = Δ) (hneg₁ : h (B.vertex u) * h (B.vertex v) < 0)
    (hneg₂ : h (B.vertex u) * h (B.vertex w) < 0) :
    ∃ e₁ ∈ Δ.powersetCard 2, ∃ e₂ ∈ Δ.powersetCard 2,
      e₁ ≠ e₂ ∧
      ∃ x ∈ faceInterior B e₁, ∃ y ∈ faceInterior B e₂,
        x ≠ y ∧ (∀ z : W, x ≠ B.vertex z) ∧ (∀ z : W, y ≠ B.vertex z) ∧
          simplexZeroLocus B h Δ = realizationSegment B x y := by
  have he₁_pow : ({u, v} : Finset W) ∈ Δ.powersetCard 2 :=
    hEqΔ ▸ (mem_powersetCard_two_triple huv huw hvw).mpr (Or.inl rfl)
  have he₂_pow : ({u, w} : Finset W) ∈ Δ.powersetCard 2 :=
    hEqΔ ▸ (mem_powersetCard_two_triple huv huw hvw).mpr (Or.inr (Or.inl rfl))
  have he₁_mem : ({u, v} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (Finset.mem_powersetCard.mp he₁_pow).1 (by simp)
  have he₂_mem : ({u, w} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (Finset.mem_powersetCard.mp he₂_pow).1 (by simp)
  have he_ne : ({u, v} : Finset W) ≠ {u, w} := fun hEq ↦ by
    have hv : v ∈ ({u, w} : Finset W) := hEq ▸ by simp
    rcases Finset.mem_insert.mp hv with rfl | hvw'
    · exact huv rfl
    · exact hvw (Finset.mem_singleton.mp hvw')
  let x := edgeZeroPoint he₁_mem hneg₁
  let y := edgeZeroPoint he₂_mem hneg₂
  have hx_int : x ∈ faceInterior B {u, v} := edgeZeroPoint_mem_faceInterior he₁_mem hneg₁
  have hy_int : y ∈ faceInterior B {u, w} := edgeZeroPoint_mem_faceInterior he₂_mem hneg₂
  have hxy : x ≠ y := fun hEq ↦
    (disjoint_left.mp (disjoint_faceInterior_of_ne he_ne)) hx_int (hEq ▸ hy_int)
  have hpos_vw : 0 < h (B.vertex v) * h (B.vertex w) := by
    have hu_sq : 0 < h (B.vertex u) * h (B.vertex u) :=
      mul_self_pos.mpr fun h0 ↦ by simp [h0] at hneg₁
    have := mul_pos_of_neg_of_neg hneg₁ hneg₂; nlinarith
  have hcardΔ : 2 ≤ Δ.card := by
    rw [← hEqΔ, Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]; omega
  have hU : (⋃ e ∈ Δ.powersetCard 2, simplexZeroLocus B h e) = {x, y} := by
    rw [← hEqΔ, biUnion_edges_triple huv huw hvw,
      simplexZeroLocus_pair_eq_singleton_edgeZeroPoint hh he₁_mem hneg₁,
      simplexZeroLocus_pair_eq_singleton_edgeZeroPoint hh he₂_mem hneg₂,
      simplexZeroLocus_pair_of_mul_pos hh hpos_vw, union_empty, singleton_union]
  refine ⟨{u, v}, he₁_pow, {u, w}, he₂_pow, he_ne, x, hx_int, y, hy_int, hxy,
    edgeZeroPoint_ne_vertex he₁_mem hneg₁, edgeZeroPoint_ne_vertex he₂_mem hneg₂, ?_⟩
  refine eq_segment_of_convexHull_between
    (fun p ↦ by rw [simplexZeroLocus_eq_convexHull_edge_intersections hh hΔ hcardΔ p, hU])
    (by simp) (by simp) fun z hz ↦ ?_
  rcases hz with rfl | rfl
  · exact left_mem_realizationSegment B x y
  · exact right_mem_realizationSegment B x y

/-- **Generic Triangle Chord Theorem**: if `Δ ∈ B` is a triangle (`Δ.card = 3`) and `h` vanishes
at no vertex of `Δ`, then `simplexZeroLocus B h Δ` is either empty or the segment between interior
points of two distinct edges of `Δ` (neither endpoint being a vertex of `B`). -/
theorem simplexZeroLocus_triangle_of_vertex_ne_zero (hh : IsSimplicialPiecewiseLinear B h)
    {Δ : Finset W} (hΔ : Δ ∈ B) (hcard : Δ.card = 3) (hgen : ∀ v ∈ Δ, h (B.vertex v) ≠ 0) :
    simplexZeroLocus B h Δ = ∅ ∨
      ∃ e₁ ∈ Δ.powersetCard 2, ∃ e₂ ∈ Δ.powersetCard 2,
        e₁ ≠ e₂ ∧
        ∃ x ∈ faceInterior B e₁, ∃ y ∈ faceInterior B e₂,
          x ≠ y ∧ (∀ v : W, x ≠ B.vertex v) ∧ (∀ v : W, y ≠ B.vertex v) ∧
            simplexZeroLocus B h Δ = realizationSegment B x y := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have ha : h (B.vertex a) ≠ 0 := hgen a (by simp)
  have hb : h (B.vertex b) ≠ 0 := hgen b (by simp)
  have hc : h (B.vertex c) ≠ 0 := hgen c (by simp)
  have ha_sq : 0 < h (B.vertex a) * h (B.vertex a) := mul_self_pos.mpr ha
  rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with hab_neg | hab_pos
  · rcases lt_or_gt_of_ne (mul_ne_zero ha hc) with hac_neg | hac_pos
    · exact Or.inr (triangle_chord_of_mul_neg hh hΔ hab hac hbc rfl hab_neg hac_neg)
    · have hbc_neg : h (B.vertex b) * h (B.vertex c) < 0 := by
        have := mul_neg_of_neg_of_pos hab_neg hac_pos; nlinarith
      exact Or.inr (triangle_chord_of_mul_neg hh hΔ hab.symm hbc hac
        (by ext x; simp; tauto) (mul_comm (h (B.vertex a)) _ ▸ hab_neg) hbc_neg)
  · rcases lt_or_gt_of_ne (mul_ne_zero ha hc) with hac_neg | hac_pos
    · have hbc_neg : h (B.vertex b) * h (B.vertex c) < 0 := by
        have := mul_neg_of_pos_of_neg hab_pos hac_neg; nlinarith
      exact Or.inr (triangle_chord_of_mul_neg hh hΔ hac.symm hbc.symm hab
        (by ext x; simp; tauto) (mul_comm (h (B.vertex a)) _ ▸ hac_neg)
        (mul_comm (h (B.vertex b)) _ ▸ hbc_neg))
    · left
      have hbc_pos : 0 < h (B.vertex b) * h (B.vertex c) := by
        have := mul_pos hab_pos hac_pos; nlinarith
      ext p
      rw [simplexZeroLocus_eq_convexHull_edge_intersections hh hΔ (by omega) p,
        biUnion_edges_triple hab hac hbc, simplexZeroLocus_pair_of_mul_pos hh hab_pos,
        simplexZeroLocus_pair_of_mul_pos hh hac_pos, simplexZeroLocus_pair_of_mul_pos hh hbc_pos]
      simp

private lemma triangle_edge_of_two_zeros [DecidableEq W] (hh : IsSimplicialPiecewiseLinear B h)
    {Δ : Finset W} (hΔ : Δ ∈ B) (hcard : Δ.card = 3) {u v w : W} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hΔ_eq : ({u, v, w} : Finset W) = Δ) (hu0 : h (B.vertex u) = 0)
    (hv0 : h (B.vertex v) = 0) (hw0 : h (B.vertex w) ≠ 0) :
    simplexZeroLocus B h Δ = realizationSegment B (B.vertex u) (B.vertex v) := by
  have hU : (⋃ e ∈ Δ.powersetCard 2, simplexZeroLocus B h e) =
      realizationSegment B (B.vertex u) (B.vertex v) := by
    rw [← hΔ_eq, biUnion_edges_triple huv huw hvw, simplexZeroLocus_pair_of_eq_zero hh hu0 hv0,
      simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh hu0 hw0,
      simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh hv0 hw0,
      faceRealization_pair_eq_realizationSegment]
    ext q; simp only [mem_union, mem_singleton_iff]
    exact ⟨fun h ↦ by
      rcases h with (hq | rfl) | rfl
      · exact hq
      · exact left_mem_realizationSegment B _ _
      · exact right_mem_realizationSegment B _ _, fun hq ↦ Or.inl (Or.inl hq)⟩
  exact eq_segment_of_convexHull_between
    (fun p ↦ by rw [simplexZeroLocus_eq_convexHull_edge_intersections hh hΔ (by omega) p, hU])
    (left_mem_realizationSegment B _ _) (right_mem_realizationSegment B _ _) Subset.rfl

/-- **Four-Way Triangle Zero-Locus Classification**: for any triangle `Δ ∈ B` (`Δ.card = 3`) and
simplicial piecewise-linear function `h`, `simplexZeroLocus B h Δ` is either `∅`, the full
triangle `faceRealization B Δ`, a single vertex `{B.vertex v}` (`v ∈ Δ`), or a nondegenerate line
segment `realizationSegment B x y` between distinct boundary points `x, y ∈ faceBoundary B Δ`. -/
theorem simplexZeroLocus_triangle_classification (hh : IsSimplicialPiecewiseLinear B h)
    {Δ : Finset W} (hΔ : Δ ∈ B) (hcard : Δ.card = 3) :
    simplexZeroLocus B h Δ = ∅ ∨
      simplexZeroLocus B h Δ = faceRealization B Δ ∨
      (∃ v ∈ Δ, simplexZeroLocus B h Δ = {B.vertex v}) ∨
      ∃ x y : B.Realization, x ≠ y ∧ x ∈ faceBoundary B Δ ∧ y ∈ faceBoundary B Δ ∧
        simplexZeroLocus B h Δ = realizationSegment B x y := by
  classical
  by_cases hgen : ∀ v ∈ Δ, h (B.vertex v) ≠ 0
  · rcases simplexZeroLocus_triangle_of_vertex_ne_zero hh hΔ hcard hgen with hemp |
      ⟨e₁, he₁, e₂, he₂, _, x, hx, y, hy, hxy, _, _, hseg⟩
    · exact Or.inl hemp
    · refine Or.inr (Or.inr (Or.inr ⟨x, y, hxy, ?_, ?_, hseg⟩))
      · rw [mem_faceBoundary_iff, hx]
        have h1 := Finset.mem_powersetCard.mp he₁
        exact Finset.ssubset_iff_subset_ne.mpr ⟨h1.1, fun hEq ↦ by rw [hEq] at h1; omega⟩
      · rw [mem_faceBoundary_iff, hy]
        have h2 := Finset.mem_powersetCard.mp he₂
        exact Finset.ssubset_iff_subset_ne.mpr ⟨h2.1, fun hEq ↦ by rw [hEq] at h2; omega⟩
  · push Not at hgen
    obtain ⟨u, huΔ, hu0⟩ := hgen
    obtain ⟨v, w, hvw, herase⟩ := Finset.card_eq_two.mp
      (show (Δ.erase u).card = 2 by rw [Finset.card_erase_of_mem huΔ]; omega)
    have huv : u ≠ v := (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_self v {w})).symm
    have huw : u ≠ w := (Finset.ne_of_mem_erase
      (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).symm
    have hΔ_eq : ({u, v, w} : Finset W) = Δ := by rw [← herase, Finset.insert_erase huΔ]
    have hv_bdry_of : ∀ z ∈ Δ, B.vertex z ∈ faceBoundary B Δ := fun z hz ↦ by
      rw [mem_faceBoundary_iff, AbstractSimplicialComplex.support_vertex]
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr hz, fun hEq ↦ by rw [← hEq] at hcard; simp at hcard⟩
    by_cases hv0 : h (B.vertex v) = 0
    · by_cases hw0 : h (B.vertex w) = 0
      · right; left; ext p
        simp only [mem_simplexZeroLocus_iff, and_iff_left_iff_imp]
        intro hp; rw [hh.eq_sum_of_mem_faceRealization hp, ← hΔ_eq]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · simp [hu0]
        · rcases Finset.mem_insert.mp hzv with rfl | hzw
          · simp [hv0]
          · rw [Finset.mem_singleton.mp hzw]; simp [hw0]
      · exact Or.inr (Or.inr (Or.inr ⟨B.vertex u, B.vertex v,
          fun hEq ↦ huv (B.vertex_injective hEq), hv_bdry_of u huΔ,
          hv_bdry_of v (hΔ_eq ▸ by simp),
          triangle_edge_of_two_zeros hh hΔ hcard huv huw hvw hΔ_eq hu0 hv0 hw0⟩))
    · by_cases hw0 : h (B.vertex w) = 0
      · exact Or.inr (Or.inr (Or.inr ⟨B.vertex u, B.vertex w,
          fun hEq ↦ huw (B.vertex_injective hEq), hv_bdry_of u huΔ,
          hv_bdry_of w (hΔ_eq ▸ by simp),
          triangle_edge_of_two_zeros hh hΔ hcard huw huv hvw.symm
            (by rw [← hΔ_eq]; ext x; simp; tauto) hu0 hw0 hv0⟩))
      · rcases lt_or_gt_of_ne (mul_ne_zero hv0 hw0) with hvw_neg | hvw_pos
        · right; right; right
          have hvw_mem : ({v, w} : Finset W) ∈ B := B.isRelLowerSet_faces.mem_of_le hΔ
            (hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto) (by simp)
          let y := edgeZeroPoint hvw_mem hvw_neg
          have hy_bdry : y ∈ faceBoundary B Δ := by
            rw [mem_faceBoundary_iff, edgeZeroPoint_mem_faceInterior hvw_mem hvw_neg]
            exact Finset.ssubset_iff_subset_ne.mpr
              ⟨hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto,
                fun hEq ↦ by rw [← hEq, Finset.card_pair hvw] at hcard; omega⟩
          refine ⟨B.vertex u, y, (edgeZeroPoint_ne_vertex hvw_mem hvw_neg u).symm,
            hv_bdry_of u huΔ, hy_bdry, ?_⟩
          have hU : (⋃ e ∈ Δ.powersetCard 2, simplexZeroLocus B h e) = {B.vertex u, y} := by
            rw [← hΔ_eq, biUnion_edges_triple huv huw hvw,
              simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh hu0 hv0,
              simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh hu0 hw0,
              simplexZeroLocus_pair_eq_singleton_edgeZeroPoint hh hvw_mem hvw_neg,
              union_self, singleton_union]
          refine eq_segment_of_convexHull_between
            (fun p ↦ by
              rw [simplexZeroLocus_eq_convexHull_edge_intersections hh hΔ (by omega) p, hU])
            (by simp) (by simp) fun z hz ↦ ?_
          rcases hz with rfl | rfl
          · exact left_mem_realizationSegment B _ _
          · exact right_mem_realizationSegment B _ _
        · right; right; left
          refine ⟨u, huΔ, ?_⟩
          have hU : (⋃ e ∈ Δ.powersetCard 2, simplexZeroLocus B h e) = {B.vertex u} := by
            rw [← hΔ_eq, biUnion_edges_triple huv huw hvw,
              simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh hu0 hv0,
              simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh hu0 hw0,
              simplexZeroLocus_pair_of_mul_pos hh hvw_pos, union_empty, union_self]
          ext p
          rw [simplexZeroLocus_eq_convexHull_edge_intersections hh hΔ (by omega) p, hU,
            image_singleton, convexHull_singleton, mem_singleton_iff, mem_singleton_iff]
          exact ⟨Subtype.ext, congrArg Subtype.val⟩

end ZeroLocus

end Papers.arxiv_2210_06424
