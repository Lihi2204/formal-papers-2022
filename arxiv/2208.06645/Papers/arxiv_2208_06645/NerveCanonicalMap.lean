module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v2),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.PartitionOfUnity
public import Papers.arxiv_2208_06645.OpenCover
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

import all Papers.arxiv_2208_06645.OpenCover
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Nerves of Open Covers and Pointed Canonical Maps

Nerves of open covers, pointed nerve refinement projections, simplicial contiguity homotopies,
canonical bonding homomorphisms, pointed canonical maps, and normal pointed open covers from
Section 2.2 of Aceti–Brazas (`arXiv:2208.06645v2`), equipped with the weak realization topology.

## Main declarations

- `Papers.arxiv_2208_06645.OpenCover.NerveVertex`, `Papers.arxiv_2208_06645.OpenCover.nerve`:
  nonempty members of an open cover `𝒰` and the abstract simplicial nerve `N(𝒰)`.
- `Papers.arxiv_2208_06645.PointedOpenCover.baseNerveVertex`,
  `Papers.arxiv_2208_06645.PointedOpenCover.baseVertex`,
  `Papers.arxiv_2208_06645.PointedOpenCover.IsNerveProjection`,
  `Papers.arxiv_2208_06645.PointedOpenCover.bondingHom`,
  `Papers.arxiv_2208_06645.PointedOpenCover.comapNerveHom`: pointed nerves, refinement
  projections, contiguity uniqueness, bonding homomorphisms `p_{𝒰,𝒱#}`, and pullback nerve maps.
- `Papers.arxiv_2208_06645.PointedOpenCover.IsCanonicalMap`,
  `Papers.arxiv_2208_06645.PointedOpenCover.IsNormal`,
  `Papers.arxiv_2208_06645.PointedOpenCover.isNormal_univ`,
  `Papers.arxiv_2208_06645.PointedOpenCover.isNormal_of_paracompact`,
  `Papers.arxiv_2208_06645.PointedOpenCover.canonicalHom`: pointed canonical maps, normal
  pointed covers, paracompact Hausdorff and pullback normality, and canonical maps `p_{𝒰#}`.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 1, line 202; Section 2.2, lines 244–265).

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Topology.Homotopy
open AbstractSimplicialComplex

universe u v w

namespace Papers.arxiv_2208_06645

/-! ### Simplicial straight-line and contiguity homotopy helpers -/

section RealizationHelpers

private theorem finsupp_lineMap_mem_space {ι : Type*} {K : AbstractSimplicialComplex ι}
    {x₁ x₂ : Realization K} (hsupp : ∀ a : ι, a ∈ x₁.1.support ∨ a ∈ x₂.1.support →
      ∃ σ ∈ K, ∀ b : ι, b ∈ x₁.1.support ∨ b ∈ x₂.1.support → b ∈ σ) (t : unitInterval) :
    ((1 - (t : ℝ)) • x₁.1 + (t : ℝ) • x₂.1) ∈ (standardGeometricComplex K).space := by
  classical
  let m : ι →₀ ℝ := (1 - (t : ℝ)) • x₁.1 + (t : ℝ) • x₂.1
  have hnn (i : ι) : 0 ≤ m i := by
    simp only [m, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (Realization.nonneg K x₁ i))
      (mul_nonneg t.2.1 (Realization.nonneg K x₂ i))
  have hsum : m.sum (fun _ r ↦ r) = 1 := by
    have hlin (z : ι →₀ ℝ) : z.sum (fun _ r ↦ r) =
        z.sum (fun _ ↦ LinearMap.id (R := ℝ) (M := ℝ)) := rfl
    rw [hlin, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index_linearMap', Finsupp.sum_smul_index_linearMap', ← hlin, ← hlin,
      Realization.sum_eq_one K x₁, Realization.sum_eq_one K x₂]; simp only [smul_eq_mul]; ring
  have hm_sub : ∀ a ∈ m.support, a ∈ x₁.1.support ∨ a ∈ x₂.1.support := fun a ha ↦ by
    by_contra hnot; push Not at hnot; apply Finsupp.mem_support_iff.mp ha
    simp [m, Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2]
  obtain ⟨a₀, ha₀⟩ : m.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun hm0 ↦ by rw [hm0] at hsum; simp at hsum
  obtain ⟨σ, hσ, hσsub⟩ := hsupp a₀ (hm_sub a₀ ha₀)
  exact TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨hnn, hsum, K.isRelLowerSet_faces.mem_of_le hσ (fun b hb ↦ hσsub b (hm_sub b hb)) ⟨a₀, ha₀⟩⟩

/-- Straight-line homotopy in `|K|` between continuous maps on a compact space `Q` whose pointwise
union of barycentric supports spans a simplex of `K`. -/
def compactStraightLineHomotopy {ι Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    {K : AbstractSimplicialComplex ι} (r₁ r₂ : C(Q, Realization K))
    (hsupp : ∀ (q : Q) (a : ι), a ∈ (r₁ q).1.support ∨ a ∈ (r₂ q).1.support →
      ∃ σ ∈ K, ∀ b : ι, b ∈ (r₁ q).1.support ∨ b ∈ (r₂ q).1.support → b ∈ σ) :
    r₁.Homotopy r₂ where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (r₁ p.2).1 + (p.1 : ℝ) • (r₂ p.2).1,
    finsupp_lineMap_mem_space (hsupp p.2) p.1⟩
  continuous_toFun := by
    classical
    obtain ⟨V₁, hV₁⟩ := exists_finset_support_subset_of_isCompact (isCompact_range r₁.continuous)
    obtain ⟨V₂, hV₂⟩ := exists_finset_support_subset_of_isCompact (isCompact_range r₂.continuous)
    let V : Set ι := ((V₁ ∪ V₂ : Finset ι) : Set ι)
    let C : Set (Realization K) := {x : Realization K | (x.1.support : Set ι) ⊆ V}
    have hind : Topology.IsInducing (fun x : C ↦ (x.1.1 : ι → ℝ)) :=
      (K.isClosedEmbedding_realization_coe_restrict
        (K.isCompact_setOf_support_subset V (Finset.finite_toSet _))).isEmbedding.toIsInducing
    let m (p : unitInterval × Q) : Realization K :=
      ⟨(1 - (p.1 : ℝ)) • (r₁ p.2).1 + (p.1 : ℝ) • (r₂ p.2).1,
        finsupp_lineMap_mem_space (hsupp p.2) p.1⟩
    have hmV (p : unitInterval × Q) : m p ∈ C := fun a ha ↦ by
      have ha' : a ∈ (r₁ p.2).1.support ∨ a ∈ (r₂ p.2).1.support := by
        by_contra hnot; push Not at hnot; apply Finsupp.mem_support_iff.mp ha
        simp [m, Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2]
      exact ha'.elim (fun h1 ↦ Finset.mem_union_left _ (hV₁ _ (mem_range_self p.2) h1))
        (fun h2 ↦ Finset.mem_union_right _ (hV₂ _ (mem_range_self p.2) h2))
    let mC : unitInterval × Q → C := fun p ↦ ⟨m p, hmV p⟩
    have hmC_cont : Continuous mC := hind.continuous_iff.mpr <| continuous_pi fun a ↦ by
      have hc₁ : Continuous fun p : unitInterval × Q ↦ (r₁ p.2).1 a :=
        ((continuous_apply a).comp (continuous_realization_coe K)).comp
          (r₁.continuous.comp continuous_snd)
      have hc₂ : Continuous fun p : unitInterval × Q ↦ (r₂ p.2).1 a :=
        ((continuous_apply a).comp (continuous_realization_coe K)).comp
          (r₂.continuous.comp continuous_snd)
      change Continuous fun p : unitInterval × Q ↦
        (1 - (p.1 : ℝ)) * (r₁ p.2).1 a + (p.1 : ℝ) * (r₂ p.2).1 a; fun_prop
    exact continuous_subtype_val.comp hmC_cont
  map_zero_left _ := Subtype.ext (by simp)
  map_one_left _ := Subtype.ext (by simp)

/-- Barycentric coordinate formula for `compactStraightLineHomotopy`. -/
@[simp] theorem compactStraightLineHomotopy_val {ι Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    {K : AbstractSimplicialComplex ι} (r₁ r₂ : C(Q, Realization K))
    (hsupp : ∀ (q : Q) (a : ι), a ∈ (r₁ q).1.support ∨ a ∈ (r₂ q).1.support →
      ∃ σ ∈ K, ∀ b : ι, b ∈ (r₁ q).1.support ∨ b ∈ (r₂ q).1.support → b ∈ σ)
    (t : unitInterval) (q : Q) :
    ((compactStraightLineHomotopy r₁ r₂ hsupp (t, q) : Realization K) : ι →₀ ℝ) =
      (1 - (t : ℝ)) • (r₁ q).1 + (t : ℝ) • (r₂ q).1 := by rfl

private def compactStraightLineHomotopyRel {ι Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    {K : AbstractSimplicialComplex ι} (r₁ r₂ : C(Q, Realization K))
    (hsupp : ∀ (q : Q) (a : ι), a ∈ (r₁ q).1.support ∨ a ∈ (r₂ q).1.support →
      ∃ σ ∈ K, ∀ b : ι, b ∈ (r₁ q).1.support ∨ b ∈ (r₂ q).1.support → b ∈ σ)
    {S : Set Q} (hS : ∀ q ∈ S, r₁ q = r₂ q) : r₁.HomotopyRel r₂ S where
  toHomotopy := compactStraightLineHomotopy r₁ r₂ hsupp
  prop' t q hq := Subtype.ext <| by
    change (1 - (t : ℝ)) • (r₁ q).1 + (t : ℝ) • (r₂ q).1 = (r₁ q).1
    rw [hS q hq]; ext a; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring

private theorem genLoop_homotopic_of_comp_homotopyRel {N X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} {g₁ g₂ : C(X, Y)} (hg₁ : g₁ x₀ = y₀) (hg₂ : g₂ x₀ = y₀)
    {γ : Ω^ N X x₀} (H : (g₁.comp (γ : C(N → unitInterval, X))).HomotopyRel
      (g₂.comp (γ : C(N → unitInterval, X))) (Cube.boundary N)) :
    GenLoop.Homotopic (_root_.GenLoop.map g₁ hg₁ γ) (_root_.GenLoop.map g₂ hg₂ γ) :=
  ⟨⟨⟨⟨fun tp ↦ H (tp.1, tp.2), H.continuous⟩,
    fun u ↦ (H.apply_zero u).trans (_root_.GenLoop.map_apply g₁ hg₁ γ u).symm,
    fun u ↦ (H.apply_one u).trans (_root_.GenLoop.map_apply g₂ hg₂ γ u).symm⟩,
    fun t u hu ↦ (H.eq_fst t hu).trans (_root_.GenLoop.map_apply g₁ hg₁ γ u).symm⟩⟩

private def stdSimplexInclusion {β : Type*} {ρ τ : Finset β} (h : ρ ⊆ τ)
    (y : StandardSimplex ρ) : StandardSimplex τ :=
  ⟨y.1, by
    simpa only [Finset.coe_image] using convexHull_mono (image_mono (Finset.coe_subset.mpr h))
      (by simpa only [Finset.coe_image] using y.2)⟩

private theorem continuous_stdSimplexInclusion {β : Type*} {ρ τ : Finset β} (h : ρ ⊆ τ) :
    Continuous (stdSimplexInclusion h) :=
  continuous_induced_rng.mpr
    (continuous_induced_dom : Continuous fun y : StandardSimplex ρ ↦ (y.1 : β → ℝ))

private def contiguousSimplicialHomotopyRel {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f₁ f₂ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hcont : ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f₁ ∪ σ.image f₂ ∈ L)
    {S : Set (Realization K)} (hS : ∀ x ∈ S, f₁.realizationMap x = f₂.realizationMap x) :
    f₁.realizationMap.HomotopyRel f₂.realizationMap S := by
  let H : ∀ σ : TauCeti.SetLike.Face K,
      (f₁.realizationMap.comp ⟨faceInclusion K σ, continuous_faceInclusion K σ⟩).Homotopy
        (f₂.realizationMap.comp ⟨faceInclusion K σ, continuous_faceInclusion K σ⟩) := fun σ ↦ by
    let τ : TauCeti.SetLike.Face L := ⟨σ.1.image f₁ ∪ σ.1.image f₂, hcont σ.2⟩
    let j₁ (x : StandardSimplex σ.1) : StandardSimplex τ.1 :=
      stdSimplexInclusion Finset.subset_union_left (StandardSimplex.map x f₁)
    let j₂ (x : StandardSimplex σ.1) : StandardSimplex τ.1 :=
      stdSimplexInclusion Finset.subset_union_right (StandardSimplex.map x f₂)
    have hj₁ : Continuous j₁ :=
      (continuous_stdSimplexInclusion _).comp (StandardSimplex.continuous_map f₁)
    have hj₂ : Continuous j₂ :=
      (continuous_stdSimplexInclusion _).comp (StandardSimplex.continuous_map f₂)
    have hline_cont : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦
        StandardSimplex.lineMap (j₁ p.2) (j₂ p.2) p.1) := by
      rw [continuous_induced_rng]; refine continuous_pi fun b ↦ ?_
      have hc₁ : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦ (j₁ p.2).1 b) :=
        (continuous_apply b).comp ((continuous_induced_dom : Continuous fun y :
          StandardSimplex τ.1 ↦ (y.1 : β → ℝ)).comp (hj₁.comp continuous_snd))
      have hc₂ : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦ (j₂ p.2).1 b) :=
        (continuous_apply b).comp ((continuous_induced_dom : Continuous fun y :
          StandardSimplex τ.1 ↦ (y.1 : β → ℝ)).comp (hj₂.comp continuous_snd))
      have heq : (fun p : unitInterval × StandardSimplex σ.1 ↦
          (StandardSimplex.lineMap (j₁ p.2) (j₂ p.2) p.1).1 b) =
          fun p ↦ (1 - (p.1 : ℝ)) * (j₁ p.2).1 b + (p.1 : ℝ) * (j₂ p.2).1 b := by
        funext p; simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
      change Continuous fun p : unitInterval × StandardSimplex σ.1 ↦
        (StandardSimplex.lineMap (j₁ p.2) (j₂ p.2) p.1).1 b
      rw [heq]; fun_prop
    exact
      { toFun := fun p ↦ faceInclusion L τ (StandardSimplex.lineMap (j₁ p.2) (j₂ p.2) p.1)
        continuous_toFun := (continuous_faceInclusion L τ).comp hline_cont
        map_zero_left := fun _ ↦ Subtype.ext (by simp [j₁, stdSimplexInclusion])
        map_one_left := fun _ ↦ Subtype.ext (by simp [j₂, stdSimplexInclusion]) }
  refine homotopyRelOfFaces K H (fun σ₁ σ₂ x y hxy t ↦ ?_) (fun σ t x hx ↦ ?_)
  · have hxval : (x : α →₀ ℝ) = (y : α →₀ ℝ) := by
      simpa only [faceInclusion_val] using congrArg Subtype.val hxy
    apply Subtype.ext
    change (faceInclusion L _ (StandardSimplex.lineMap _ _ t)).1 =
      (faceInclusion L _ (StandardSimplex.lineMap _ _ t)).1
    simp [faceInclusion_val, StandardSimplex.coe_lineMap, stdSimplexInclusion, hxval]
  · have hmap : Finsupp.mapDomain f₁ x.1 = Finsupp.mapDomain f₂ x.1 := by
      simpa only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        faceInclusion_val] using congrArg Subtype.val (hS _ hx)
    apply Subtype.ext
    change (faceInclusion L _ (StandardSimplex.lineMap _ _ t)).1 =
      (f₁.realizationMap (faceInclusion K σ x)).1
    simp [faceInclusion_val, stdSimplexInclusion, hmap]

end RealizationHelpers

/-! ### Nerve of an open cover -/

namespace OpenCover

variable {X : Type u} [TopologicalSpace X]

/-- Nonempty open subsets belonging to an open cover `𝒰`, serving as vertices of `N(𝒰)`. -/
abbrev NerveVertex (𝒰 : OpenCover X) : Type u := {U : Opens X // U ∈ 𝒰 ∧ (U : Set X).Nonempty}

/-- The abstract simplicial nerve `N(𝒰)` of an open cover `𝒰`: a finite set of nonempty members
of `𝒰` spans a simplex iff it is nonempty and has nonempty common intersection in `X`. -/
def nerve (𝒰 : OpenCover X) : AbstractSimplicialComplex 𝒰.NerveVertex where
  faces := {σ : Finset 𝒰.NerveVertex | σ.Nonempty ∧ (⋂ v ∈ σ, (v.1 : Set X)).Nonempty}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, x, hx⟩; rw [mem_iInter₂] at hx
    exact ⟨hσne, fun τ hτσ hτne ↦ ⟨hτne, x, mem_iInter₂.mpr fun v hv ↦ hx v (hτσ hv)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.mem_singleton, iInter_iInter_eq_left] using v.2.2⟩

/-- Defining formula for `OpenCover.nerve`. -/
theorem nerve_def (𝒰 : OpenCover X) : (𝒰.nerve : Set (Finset 𝒰.NerveVertex)) =
    {σ : Finset 𝒰.NerveVertex | σ.Nonempty ∧ (⋂ v ∈ σ, (v.1 : Set X)).Nonempty} := by rfl

/-- Membership characterization for simplices of `N(𝒰)`. -/
@[simp] theorem mem_nerve_iff {𝒰 : OpenCover X} {σ : Finset 𝒰.NerveVertex} :
    σ ∈ 𝒰.nerve ↔ σ.Nonempty ∧ (⋂ v ∈ σ, (v.1 : Set X)).Nonempty := by rfl

/-- A nonempty finite set of nerve vertices with a common point in `X` spans a simplex of `N(𝒰)`. -/
theorem mem_nerve_of_mem {𝒰 : OpenCover X} {σ : Finset 𝒰.NerveVertex} (hσ : σ.Nonempty)
    (x : X) (hx : ∀ v ∈ σ, x ∈ v.1) : σ ∈ 𝒰.nerve := ⟨hσ, x, mem_iInter₂.mpr hx⟩

end OpenCover

/-! ### Pointed nerves, refinement projections, and bonding homomorphisms -/

namespace PointedOpenCover

section ProjectionsAndCanonicalMaps

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}

/-- The abstract simplicial nerve `N(𝒰)` of a pointed open cover `(𝒰, U₀)`. -/
abbrev nerve (𝒰 : PointedOpenCover X x₀) : AbstractSimplicialComplex 𝒰.toOpenCover.NerveVertex :=
  𝒰.toOpenCover.nerve

/-- The distinguished vertex `[U₀]` of `N(𝒰)` for a pointed open cover `(𝒰, U₀)` of `(X, x₀)`. -/
def baseNerveVertex (𝒰 : PointedOpenCover X x₀) : 𝒰.toOpenCover.NerveVertex :=
  ⟨𝒰.baseSet, 𝒰.baseSet_mem, ⟨x₀, 𝒰.basepoint_mem⟩⟩

/-- Defining formula for `PointedOpenCover.baseNerveVertex`. -/
theorem baseNerveVertex_def (𝒰 : PointedOpenCover X x₀) :
    𝒰.baseNerveVertex = ⟨𝒰.baseSet, 𝒰.baseSet_mem, ⟨x₀, 𝒰.basepoint_mem⟩⟩ := by rfl

/-- The underlying open set of `baseNerveVertex` is `baseSet`. -/
@[simp] theorem coe_baseNerveVertex (𝒰 : PointedOpenCover X x₀) :
    (𝒰.baseNerveVertex : Opens X) = 𝒰.baseSet := by rfl

/-- `NerveVertex` of a pointed open cover is inhabited by `[U₀]`. -/
instance instInhabitedNerveVertex (𝒰 : PointedOpenCover X x₀) :
    Inhabited 𝒰.toOpenCover.NerveVertex := ⟨𝒰.baseNerveVertex⟩

/-- The distinguished basepoint `[U₀]` in the weak geometric realization `|N(𝒰)|`. -/
def baseVertex (𝒰 : PointedOpenCover X x₀) : Realization 𝒰.nerve :=
  vertex 𝒰.nerve 𝒰.baseNerveVertex

/-- Defining formula for `PointedOpenCover.baseVertex`. -/
theorem baseVertex_def (𝒰 : PointedOpenCover X x₀) :
    𝒰.baseVertex = vertex 𝒰.nerve 𝒰.baseNerveVertex := by rfl

/-- Barycentric coordinate formula for `PointedOpenCover.baseVertex`. -/
@[simp] theorem baseVertex_val (𝒰 : PointedOpenCover X x₀) :
    (𝒰.baseVertex : 𝒰.toOpenCover.NerveVertex →₀ ℝ) = Finsupp.single 𝒰.baseNerveVertex 1 := by
  rw [baseVertex_def, vertex_val]

/-- A point of `|N(𝒰)|` equals `baseVertex` iff its coordinate at `baseNerveVertex` is `1`. -/
@[simp] theorem eq_baseVertex_iff {𝒰 : PointedOpenCover X x₀} {y : Realization 𝒰.nerve} :
    y = 𝒰.baseVertex ↔ y.1 𝒰.baseNerveVertex = 1 := by
  rw [baseVertex_def, Realization.eq_vertex_iff]

private def IsGeneralNerveMap (f : C(X, Y)) (𝒰 : PointedOpenCover X x₀)
    (𝒱 : PointedOpenCover Y y₀)
    (θ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex) : Prop :=
  (∀ u : 𝒰.toOpenCover.NerveVertex, (u.1 : Set X) ⊆ (θ u).1.comap f) ∧
    θ 𝒰.baseNerveVertex = 𝒱.baseNerveVertex

private theorem IsGeneralNerveMap.comp {Z : Type w} [TopologicalSpace Z] {z₀ : Z}
    {g : C(Y, Z)} {f : C(X, Y)} {𝒰 : PointedOpenCover X x₀} {𝒱 : PointedOpenCover Y y₀}
    {𝒲 : PointedOpenCover Z z₀} {θ₂ : 𝒱.toOpenCover.NerveVertex → 𝒲.toOpenCover.NerveVertex}
    {θ₁ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (h₂ : IsGeneralNerveMap g 𝒱 𝒲 θ₂) (h₁ : IsGeneralNerveMap f 𝒰 𝒱 θ₁) :
    IsGeneralNerveMap (g.comp f) 𝒰 𝒲 (θ₂ ∘ θ₁) :=
  ⟨fun u _ hx ↦ h₂.1 _ (h₁.1 u hx), by change θ₂ (θ₁ _) = _; rw [h₁.2, h₂.2]⟩

private def IsGeneralNerveMap.simplicialMap {f : C(X, Y)} {𝒰 : PointedOpenCover X x₀}
    {𝒱 : PointedOpenCover Y y₀} [DecidableEq 𝒱.toOpenCover.NerveVertex]
    {θ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hθ : IsGeneralNerveMap f 𝒰 𝒱 θ) : PreAbstractSimplicialComplex.SimplicialMap
      𝒰.nerve.toPreAbstractSimplicialComplex 𝒱.nerve.toPreAbstractSimplicialComplex where
  toFun := θ
  map_face' σ hσ := by
    obtain ⟨hσne, x, hx⟩ := hσ; rw [mem_iInter₂] at hx
    refine ⟨hσne.image θ, f x, mem_iInter₂.mpr fun m hm ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm; exact hθ.1 u (hx u hu)

private def IsGeneralNerveMap.realizationMap {f : C(X, Y)} {𝒰 : PointedOpenCover X x₀}
    {𝒱 : PointedOpenCover Y y₀} {θ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hθ : IsGeneralNerveMap f 𝒰 𝒱 θ) : C(Realization 𝒰.nerve, Realization 𝒱.nerve) := by
  classical exact hθ.simplicialMap.realizationMap

private theorem IsGeneralNerveMap.realizationMap_val {f : C(X, Y)} {𝒰 : PointedOpenCover X x₀}
    {𝒱 : PointedOpenCover Y y₀} {θ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hθ : IsGeneralNerveMap f 𝒰 𝒱 θ) (z : Realization 𝒰.nerve) :
    (hθ.realizationMap z : 𝒱.toOpenCover.NerveVertex →₀ ℝ) = Finsupp.mapDomain θ z.1 := by
  classical simp [IsGeneralNerveMap.realizationMap, IsGeneralNerveMap.simplicialMap]

private theorem IsGeneralNerveMap.realizationMap_baseVertex {f : C(X, Y)}
    {𝒰 : PointedOpenCover X x₀} {𝒱 : PointedOpenCover Y y₀}
    {θ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex} (hθ : IsGeneralNerveMap f 𝒰 𝒱 θ) :
    hθ.realizationMap 𝒰.baseVertex = 𝒱.baseVertex := Subtype.ext <| by
  rw [hθ.realizationMap_val, baseVertex_val, baseVertex_val, Finsupp.mapDomain_single, hθ.2]

private theorem IsGeneralNerveMap.realizationMap_comp {Z : Type w} [TopologicalSpace Z] {z₀ : Z}
    {g : C(Y, Z)} {f : C(X, Y)} {𝒰 : PointedOpenCover X x₀} {𝒱 : PointedOpenCover Y y₀}
    {𝒲 : PointedOpenCover Z z₀} {θ₂ : 𝒱.toOpenCover.NerveVertex → 𝒲.toOpenCover.NerveVertex}
    {θ₁ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (h₂ : IsGeneralNerveMap g 𝒱 𝒲 θ₂) (h₁ : IsGeneralNerveMap f 𝒰 𝒱 θ₁) :
    (h₂.comp h₁).realizationMap = h₂.realizationMap.comp h₁.realizationMap :=
  ContinuousMap.ext fun z ↦ Subtype.ext <| by
    rw [ContinuousMap.comp_apply, (h₂.comp h₁).realizationMap_val, h₂.realizationMap_val,
      h₁.realizationMap_val, Finsupp.mapDomain_comp]

private theorem IsGeneralNerveMap.mapHom_comp {n : ℕ} [NeZero n] {Z : Type w} [TopologicalSpace Z]
    {z₀ : Z} {g : C(Y, Z)} {f : C(X, Y)} {𝒰 : PointedOpenCover X x₀} {𝒱 : PointedOpenCover Y y₀}
    {𝒲 : PointedOpenCover Z z₀} {θ₂ : 𝒱.toOpenCover.NerveVertex → 𝒲.toOpenCover.NerveVertex}
    {θ₁ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (h₂ : IsGeneralNerveMap g 𝒱 𝒲 θ₂) (h₁ : IsGeneralNerveMap f 𝒰 𝒱 θ₁) :
    (HomotopyGroup.mapHom (N := Fin n) h₂.realizationMap h₂.realizationMap_baseVertex).comp
      (HomotopyGroup.mapHom h₁.realizationMap h₁.realizationMap_baseVertex) =
      HomotopyGroup.mapHom (h₂.comp h₁).realizationMap (h₂.comp h₁).realizationMap_baseVertex := by
  rw [HomotopyGroup.mapHom_comp]
  ext α; exact HomotopyGroup.map_congr (h₂.realizationMap_comp h₁).symm _ _ α

private def IsGeneralNerveMap.homotopyRel {f : C(X, Y)} {𝒰 : PointedOpenCover X x₀}
    {𝒱 : PointedOpenCover Y y₀} {θ₁ θ₂ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hθ₁ : IsGeneralNerveMap f 𝒰 𝒱 θ₁) (hθ₂ : IsGeneralNerveMap f 𝒰 𝒱 θ₂) :
    hθ₁.realizationMap.HomotopyRel hθ₂.realizationMap {𝒰.baseVertex} := by
  classical
  refine contiguousSimplicialHomotopyRel hθ₁.simplicialMap hθ₂.simplicialMap (fun σ hσ ↦ ?_) ?_
  · obtain ⟨hσne, x, hx⟩ := hσ; rw [mem_iInter₂] at hx
    refine ⟨Finset.union_nonempty.mpr (Or.inl (hσne.image _)), f x, mem_iInter₂.mpr fun m hm ↦ ?_⟩
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm₁; exact hθ₁.1 u (hx u hu)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm₂; exact hθ₂.1 u (hx u hu)
  · rintro _ rfl
    change hθ₁.realizationMap 𝒰.baseVertex = hθ₂.realizationMap 𝒰.baseVertex
    rw [hθ₁.realizationMap_baseVertex, hθ₂.realizationMap_baseVertex]

private theorem IsGeneralNerveMap.mapHom_eq {n : ℕ} [NeZero n] {f : C(X, Y)}
    {𝒰 : PointedOpenCover X x₀} {𝒱 : PointedOpenCover Y y₀}
    {θ₁ θ₂ : 𝒰.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hθ₁ : IsGeneralNerveMap f 𝒰 𝒱 θ₁) (hθ₂ : IsGeneralNerveMap f 𝒰 𝒱 θ₂) :
    HomotopyGroup.mapHom (N := Fin n) hθ₁.realizationMap hθ₁.realizationMap_baseVertex =
      HomotopyGroup.mapHom (N := Fin n) hθ₂.realizationMap hθ₂.realizationMap_baseVertex :=
  HomotopyGroup.mapHom_eq_of_homotopicRel hθ₁.realizationMap_baseVertex
    (mem_singleton _) ⟨hθ₁.homotopyRel hθ₂⟩

/-- A vertex map `φ : N(𝒱)_0 → N(𝒰)_0` is a pointed nerve refinement projection if `V ⊆ φ(V)` for
every nonempty `V ∈ 𝒱` and `φ([V₀]) = [U₀]`. -/
def IsNerveProjection (𝒱 𝒰 : PointedOpenCover X x₀)
    (φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex) : Prop :=
  (∀ v : 𝒱.toOpenCover.NerveVertex, (v.1 : Set X) ⊆ (φ v).1) ∧
    φ 𝒱.baseNerveVertex = 𝒰.baseNerveVertex

/-- Defining characterization of `PointedOpenCover.IsNerveProjection`. -/
theorem isNerveProjection_def {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex} :
    IsNerveProjection 𝒱 𝒰 φ ↔ (∀ v : 𝒱.toOpenCover.NerveVertex, (v.1 : Set X) ⊆ (φ v).1) ∧
      φ 𝒱.baseNerveVertex = 𝒰.baseNerveVertex := by rfl

private theorem IsNerveProjection.toGeneral {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hφ : IsNerveProjection 𝒱 𝒰 φ) : IsGeneralNerveMap (ContinuousMap.id X) 𝒱 𝒰 φ := ⟨hφ.1, hφ.2⟩

/-- The identity map on vertices is a pointed nerve projection for any pointed open cover. -/
theorem IsNerveProjection.id (𝒰 : PointedOpenCover X x₀) : IsNerveProjection 𝒰 𝒰 _root_.id :=
  ⟨fun _ ↦ Subset.rfl, rfl⟩

/-- Composition of pointed nerve projections is a pointed nerve projection. -/
theorem IsNerveProjection.comp {𝒲 𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    {ψ : 𝒲.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hφ : IsNerveProjection 𝒱 𝒰 φ) (hψ : IsNerveProjection 𝒲 𝒱 ψ) :
    IsNerveProjection 𝒲 𝒰 (φ ∘ ψ) :=
  ⟨fun m ↦ (hψ.1 m).trans (hφ.1 (ψ m)), by simp [hψ.2, hφ.2]⟩

/-- Existence of a pointed nerve projection from `𝒱` to `𝒰` implies `𝒱.Refines 𝒰`. -/
theorem IsNerveProjection.refines {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hφ : IsNerveProjection 𝒱 𝒰 φ) : 𝒱.Refines 𝒰 := by
  refine ⟨fun V hV ↦ ?_, ?_⟩
  · by_cases hne : (V : Set X).Nonempty
    · exact ⟨(φ ⟨V, hV, hne⟩).1, (φ ⟨V, hV, hne⟩).2.1, hφ.1 ⟨V, hV, hne⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨𝒰.baseSet, 𝒰.baseSet_mem, fun x hx ↦ False.elim (by rw [hne] at hx; exact hx)⟩
  · have h := hφ.1 𝒱.baseNerveVertex; rwa [hφ.2, coe_baseNerveVertex, coe_baseNerveVertex] at h

/-- Chosen pointed nerve projection associated to a pointed refinement `h : 𝒱.Refines 𝒰`. -/
def Refines.chooseNerveProjection {𝒱 𝒰 : PointedOpenCover X x₀}
    (h : 𝒱.Refines 𝒰) : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex := by
  classical
  exact fun v ↦ if v = 𝒱.baseNerveVertex then 𝒰.baseNerveVertex
    else ⟨Classical.choose (h.1 v.2.1), (Classical.choose_spec (h.1 v.2.1)).1,
      v.2.2.mono (Classical.choose_spec (h.1 v.2.1)).2⟩

/-- `Refines.chooseNerveProjection` satisfies `IsNerveProjection`. -/
theorem Refines.isNerveProjection_chooseNerveProjection {𝒱 𝒰 : PointedOpenCover X x₀}
    (h : 𝒱.Refines 𝒰) : IsNerveProjection 𝒱 𝒰 h.chooseNerveProjection := by
  refine ⟨fun v ↦ ?_, by simp [Refines.chooseNerveProjection]⟩
  dsimp only [Refines.chooseNerveProjection]; split_ifs with hv
  · subst hv; exact h.2
  · exact (Classical.choose_spec (h.1 v.2.1)).2

/-- A pointed nerve projection from `𝒱` to `𝒰` exists if and only if `𝒱.Refines 𝒰`. -/
theorem exists_isNerveProjection_iff {𝒱 𝒰 : PointedOpenCover X x₀} :
    (∃ φ, IsNerveProjection 𝒱 𝒰 φ) ↔ 𝒱.Refines 𝒰 :=
  ⟨fun ⟨_, hφ⟩ ↦ hφ.refines,
    fun h ↦ ⟨h.chooseNerveProjection, h.isNerveProjection_chooseNerveProjection⟩⟩

/-- Continuous map `|N(𝒱)| → |N(𝒰)|` of weak realizations induced by a pointed nerve projection. -/
def IsNerveProjection.realizationMap {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hφ : IsNerveProjection 𝒱 𝒰 φ) : C(Realization 𝒱.nerve, Realization 𝒰.nerve) :=
  hφ.toGeneral.realizationMap

/-- Barycentric coordinate formula for `IsNerveProjection.realizationMap`. -/
@[simp] theorem IsNerveProjection.realizationMap_val {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hφ : IsNerveProjection 𝒱 𝒰 φ) (x : Realization 𝒱.nerve) :
    (hφ.realizationMap x : 𝒰.toOpenCover.NerveVertex →₀ ℝ) = Finsupp.mapDomain φ x.1 :=
  hφ.toGeneral.realizationMap_val x

/-- `IsNerveProjection.realizationMap` sends each vertex `v` of `N(𝒱)` to `φ(v)` in `|N(𝒰)|`. -/
@[simp] theorem IsNerveProjection.realizationMap_vertex {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hφ : IsNerveProjection 𝒱 𝒰 φ) (v : 𝒱.toOpenCover.NerveVertex) :
    hφ.realizationMap (vertex 𝒱.nerve v) = vertex 𝒰.nerve (φ v) := Subtype.ext (by simp)

/-- `IsNerveProjection.realizationMap` preserves the distinguished base vertex. -/
@[simp] theorem IsNerveProjection.realizationMap_baseVertex {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex} (hφ : IsNerveProjection 𝒱 𝒰 φ) :
    hφ.realizationMap 𝒱.baseVertex = 𝒰.baseVertex := hφ.toGeneral.realizationMap_baseVertex

/-- Realization of the identity pointed nerve projection is the identity map on `|N(𝒰)|`. -/
@[simp] theorem IsNerveProjection.realizationMap_id (𝒰 : PointedOpenCover X x₀) :
    (IsNerveProjection.id 𝒰).realizationMap = ContinuousMap.id (Realization 𝒰.nerve) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (by simp)

/-- Realization of a composite pointed nerve projection is the composite of the realizations. -/
@[simp] theorem IsNerveProjection.realizationMap_comp {𝒲 𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    {ψ : 𝒲.toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hφ : IsNerveProjection 𝒱 𝒰 φ) (hψ : IsNerveProjection 𝒲 𝒱 ψ) :
    (hφ.comp hψ).realizationMap = hφ.realizationMap.comp hψ.realizationMap :=
  hφ.toGeneral.realizationMap_comp hψ.toGeneral

/-- Any two pointed nerve projections from `𝒱` to `𝒰` have realizations homotopic rel `{[V₀]}`. -/
def IsNerveProjection.homotopyRel {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ₁ φ₂ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hφ₁ : IsNerveProjection 𝒱 𝒰 φ₁) (hφ₂ : IsNerveProjection 𝒱 𝒰 φ₂) :
    hφ₁.realizationMap.HomotopyRel hφ₂.realizationMap {𝒱.baseVertex} :=
  hφ₁.toGeneral.homotopyRel hφ₂.toGeneral

/-- Any two pointed nerve projections from `𝒱` to `𝒰` induce the same homomorphism on `π_n`. -/
theorem IsNerveProjection.mapHom_eq {n : ℕ} [NeZero n] {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ₁ φ₂ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex}
    (hφ₁ : IsNerveProjection 𝒱 𝒰 φ₁) (hφ₂ : IsNerveProjection 𝒱 𝒰 φ₂) :
    HomotopyGroup.mapHom (N := Fin n) hφ₁.realizationMap hφ₁.realizationMap_baseVertex =
      HomotopyGroup.mapHom (N := Fin n) hφ₂.realizationMap hφ₂.realizationMap_baseVertex :=
  hφ₁.toGeneral.mapHom_eq hφ₂.toGeneral

/-- The canonical bonding homomorphism `p_{𝒰,𝒱#} : π_n(|N(𝒱)|, [V₀]) →* π_n(|N(𝒰)|, [U₀])`
induced by a pointed open cover refinement `h : 𝒱.Refines 𝒰`. -/
def bondingHom {n : ℕ} [NeZero n] {𝒱 𝒰 : PointedOpenCover X x₀} (h : 𝒱.Refines 𝒰) :
    HomotopyGroup (Fin n) (Realization 𝒱.nerve) 𝒱.baseVertex →*
      HomotopyGroup (Fin n) (Realization 𝒰.nerve) 𝒰.baseVertex :=
  HomotopyGroup.mapHom h.isNerveProjection_chooseNerveProjection.realizationMap
    h.isNerveProjection_chooseNerveProjection.realizationMap_baseVertex

/-- Defining formula for `PointedOpenCover.bondingHom`. -/
theorem bondingHom_def {n : ℕ} [NeZero n] {𝒱 𝒰 : PointedOpenCover X x₀} (h : 𝒱.Refines 𝒰) :
    bondingHom (n := n) h =
      HomotopyGroup.mapHom h.isNerveProjection_chooseNerveProjection.realizationMap
        h.isNerveProjection_chooseNerveProjection.realizationMap_baseVertex := by rfl

/-- `PointedOpenCover.bondingHom` agrees with `HomotopyGroup.mapHom` for any pointed projection. -/
theorem bondingHom_eq_mapHom {n : ℕ} [NeZero n] {𝒱 𝒰 : PointedOpenCover X x₀} (h : 𝒱.Refines 𝒰)
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex} (hφ : IsNerveProjection 𝒱 𝒰 φ) :
    bondingHom (n := n) h =
      HomotopyGroup.mapHom hφ.realizationMap hφ.realizationMap_baseVertex :=
  h.isNerveProjection_chooseNerveProjection.mapHom_eq hφ

/-- Reflexive pointed refinement induces the identity bonding homomorphism. -/
@[simp] theorem bondingHom_refl {n : ℕ} [NeZero n] (𝒰 : PointedOpenCover X x₀) :
    bondingHom (n := n) (Refines.refl 𝒰) =
      MonoidHom.id (HomotopyGroup (Fin n) (Realization 𝒰.nerve) 𝒰.baseVertex) := by
  rw [bondingHom_eq_mapHom (Refines.refl 𝒰) (IsNerveProjection.id 𝒰)]
  ext α; exact (HomotopyGroup.map_congr (IsNerveProjection.realizationMap_id 𝒰) _ rfl α).trans
    (HomotopyGroup.map_id_apply α)

/-- Functoriality of `PointedOpenCover.bondingHom` under composition of pointed refinements. -/
theorem bondingHom_trans {n : ℕ} [NeZero n] {𝒲 𝒱 𝒰 : PointedOpenCover X x₀}
    (h₁ : 𝒲.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰) :
    (bondingHom (n := n) h₂).comp (bondingHom (n := n) h₁) = bondingHom (h₁.trans h₂) := by
  let hψ := h₁.isNerveProjection_chooseNerveProjection
  let hφ := h₂.isNerveProjection_chooseNerveProjection
  rw [bondingHom_eq_mapHom h₁ hψ, bondingHom_eq_mapHom h₂ hφ,
    bondingHom_eq_mapHom (h₁.trans h₂) (hφ.comp hψ)]
  exact hφ.toGeneral.mapHom_comp hψ.toGeneral

/-- Composition formula `(bondingHom h₂).comp (bondingHom h₁) = bondingHom (h₁.trans h₂)`. -/
theorem bondingHom_comp {n : ℕ} [NeZero n] {𝒲 𝒱 𝒰 : PointedOpenCover X x₀}
    (h₁ : 𝒲.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰) :
    (bondingHom (n := n) h₂).comp (bondingHom (n := n) h₁) = bondingHom (h₁.trans h₂) :=
  bondingHom_trans h₁ h₂

/-- Pointwise composition of `PointedOpenCover.bondingHom` along chained pointed refinements. -/
@[simp] theorem bondingHom_bondingHom_apply {n : ℕ} [NeZero n] {𝒲 𝒱 𝒰 : PointedOpenCover X x₀}
    (h₁ : 𝒲.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰)
    (α : HomotopyGroup (Fin n) (Realization 𝒲.nerve) 𝒲.baseVertex) :
    bondingHom h₂ (bondingHom h₁ α) = bondingHom (h₁.trans h₂) α :=
  DFunLike.congr_fun (bondingHom_trans h₁ h₂) α

/-! ### Pullback nerve homomorphisms along based continuous maps -/

private def chooseComapNerveMap (f : C(X, Y)) (hf : f x₀ = y₀) (𝒱 : PointedOpenCover Y y₀) :
    (𝒱.comap f hf).toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex := by
  classical
  exact fun u ↦ if u = (𝒱.comap f hf).baseNerveVertex then 𝒱.baseNerveVertex
    else
      have hu : ∃ V ∈ 𝒱, V.comap f = u.1 := (OpenCover.mem_comap_iff (f := f)).mp u.2.1
      ⟨Classical.choose hu, (Classical.choose_spec hu).1, by
        obtain ⟨x, hx⟩ := u.2.2; rw [← (Classical.choose_spec hu).2] at hx; exact ⟨f x, hx⟩⟩

private theorem isGeneralNerveMap_chooseComapNerveMap (f : C(X, Y)) (hf : f x₀ = y₀)
    (𝒱 : PointedOpenCover Y y₀) :
    IsGeneralNerveMap f (𝒱.comap f hf) 𝒱 (chooseComapNerveMap f hf 𝒱) := by
  refine ⟨fun u ↦ ?_, by simp [chooseComapNerveMap]⟩
  dsimp only [chooseComapNerveMap]; split_ifs with hu
  · subst hu; exact Subset.rfl
  · intro x hx; rwa [(Classical.choose_spec ((OpenCover.mem_comap_iff (f := f)).mp u.2.1)).2]

/-- Canonical homomorphism `π_n(|N(f⁻¹𝒱)|, [f⁻¹V₀]) →* π_n(|N(𝒱)|, [V₀])` induced on nerves by
pulling back a pointed open cover along a based continuous map `f : (X, x₀) → (Y, y₀)`. -/
def comapNerveHom {n : ℕ} [NeZero n] (f : C(X, Y)) (hf : f x₀ = y₀) (𝒱 : PointedOpenCover Y y₀) :
    HomotopyGroup (Fin n) (Realization (𝒱.comap f hf).nerve) (𝒱.comap f hf).baseVertex →*
      HomotopyGroup (Fin n) (Realization 𝒱.nerve) 𝒱.baseVertex :=
  HomotopyGroup.mapHom (isGeneralNerveMap_chooseComapNerveMap f hf 𝒱).realizationMap
    (isGeneralNerveMap_chooseComapNerveMap f hf 𝒱).realizationMap_baseVertex

private theorem comapNerveHom_eq_mapHom {n : ℕ} [NeZero n] {f : C(X, Y)} {hf : f x₀ = y₀}
    {𝒱 : PointedOpenCover Y y₀}
    {θ : (𝒱.comap f hf).toOpenCover.NerveVertex → 𝒱.toOpenCover.NerveVertex}
    (hθ : IsGeneralNerveMap f (𝒱.comap f hf) 𝒱 θ) :
    comapNerveHom (n := n) f hf 𝒱 =
      HomotopyGroup.mapHom hθ.realizationMap hθ.realizationMap_baseVertex :=
  (isGeneralNerveMap_chooseComapNerveMap f hf 𝒱).mapHom_eq hθ

/-- Naturality of `PointedOpenCover.comapNerveHom` with respect to pointed cover refinements. -/
theorem bondingHom_comp_comapNerveHom {n : ℕ} [NeZero n] (f : C(X, Y)) (hf : f x₀ = y₀)
    {𝒱₂ 𝒱₁ : PointedOpenCover Y y₀} (h : 𝒱₂.Refines 𝒱₁) :
    (bondingHom (n := n) h).comp (comapNerveHom f hf 𝒱₂) =
      (comapNerveHom f hf 𝒱₁).comp (bondingHom (comap_mono f hf h)) := by
  let hθ₂ := isGeneralNerveMap_chooseComapNerveMap f hf 𝒱₂
  let hθ₁ := isGeneralNerveMap_chooseComapNerveMap f hf 𝒱₁
  let hφ := h.isNerveProjection_chooseNerveProjection
  let hφ' := (comap_mono f hf h).isNerveProjection_chooseNerveProjection
  rw [bondingHom_eq_mapHom h hφ, comapNerveHom_eq_mapHom hθ₂, comapNerveHom_eq_mapHom hθ₁,
    bondingHom_eq_mapHom (comap_mono f hf h) hφ']
  dsimp only [IsNerveProjection.realizationMap, IsNerveProjection.realizationMap_baseVertex]
  rw [hφ.toGeneral.mapHom_comp hθ₂, hθ₁.mapHom_comp hφ'.toGeneral]
  exact (hφ.toGeneral.comp hθ₂).mapHom_eq (hθ₁.comp hφ'.toGeneral)

/-- For the identity map on `X`, `comapNerveHom` agrees with `bondingHom`. -/
theorem comapNerveHom_id_eq_bondingHom {n : ℕ} [NeZero n] (𝒰 : PointedOpenCover X x₀)
    (hid : ContinuousMap.id X x₀ = x₀) (href : (𝒰.comap (ContinuousMap.id X) hid).Refines 𝒰) :
    comapNerveHom (n := n) (ContinuousMap.id X) hid 𝒰 = bondingHom href := by
  let hθ := isGeneralNerveMap_chooseComapNerveMap (ContinuousMap.id X) hid 𝒰
  exact (comapNerveHom_eq_mapHom hθ).trans (bondingHom_eq_mapHom href ⟨fun u ↦ hθ.1 u, hθ.2⟩).symm

/-- Functoriality of `PointedOpenCover.comapNerveHom` under composition of based continuous maps. -/
theorem comapNerveHom_comp_bondingHom {n : ℕ} [NeZero n] {Z : Type w} [TopologicalSpace Z]
    {z₀ : Z} (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀)
    (hgf : (g.comp f) x₀ = z₀) (𝒲 : PointedOpenCover Z z₀)
    (href : (𝒲.comap (g.comp f) hgf).Refines ((𝒲.comap g hg).comap f hf)) :
    (comapNerveHom (n := n) g hg 𝒲).comp
      ((comapNerveHom f hf (𝒲.comap g hg)).comp (bondingHom href)) =
      comapNerveHom (g.comp f) hgf 𝒲 := by
  let hθ_g := isGeneralNerveMap_chooseComapNerveMap g hg 𝒲
  let hθ_f := isGeneralNerveMap_chooseComapNerveMap f hf (𝒲.comap g hg)
  let hφ := href.isNerveProjection_chooseNerveProjection
  rw [comapNerveHom_eq_mapHom hθ_g, comapNerveHom_eq_mapHom hθ_f, bondingHom_eq_mapHom href hφ]
  dsimp only [IsNerveProjection.realizationMap, IsNerveProjection.realizationMap_baseVertex]
  rw [hθ_f.mapHom_comp hφ.toGeneral, hθ_g.mapHom_comp (hθ_f.comp hφ.toGeneral)]
  exact (comapNerveHom_eq_mapHom
    (hθ_g.comp (hθ_f.comp hφ.toGeneral) : IsGeneralNerveMap (g.comp f) _ _ _)).symm

/-! ### Pointed canonical maps and normal pointed open covers -/

/-- A continuous map `p : C(X, |N(𝒰)|)` is a pointed canonical map for `(𝒰, U₀)` if
`p⁻¹(st([U], N(𝒰))) ⊆ U` for every nonempty `U ∈ 𝒰` and `p(x₀) = [U₀]`. -/
def IsCanonicalMap (𝒰 : PointedOpenCover X x₀) (p : C(X, Realization 𝒰.nerve)) : Prop :=
  (∀ v : 𝒰.toOpenCover.NerveVertex, p ⁻¹' 𝒰.nerve.openStarRealization v ⊆ (v.1 : Set X)) ∧
    p x₀ = 𝒰.baseVertex

/-- Defining characterization of `PointedOpenCover.IsCanonicalMap`. -/
theorem isCanonicalMap_def {𝒰 : PointedOpenCover X x₀} {p : C(X, Realization 𝒰.nerve)} :
    𝒰.IsCanonicalMap p ↔
      (∀ v : 𝒰.toOpenCover.NerveVertex, p ⁻¹' 𝒰.nerve.openStarRealization v ⊆ (v.1 : Set X)) ∧
        p x₀ = 𝒰.baseVertex := by rfl

/-- Support characterization of pointed canonical maps: every vertex in `(p x).support` contains `x`
and `p(x₀) = [U₀]`. -/
theorem isCanonicalMap_iff_support {𝒰 : PointedOpenCover X x₀} {p : C(X, Realization 𝒰.nerve)} :
    𝒰.IsCanonicalMap p ↔
      (∀ (x : X) (v : 𝒰.toOpenCover.NerveVertex), v ∈ (p x).1.support → x ∈ v.1) ∧
        p x₀ = 𝒰.baseVertex :=
  and_congr_left' ⟨fun h _ v hv ↦ h v ((𝒰.nerve.mem_openStarRealization_iff_mem_support).mpr hv),
    fun h v _ hx ↦ h _ v ((𝒰.nerve.mem_openStarRealization_iff_mem_support).mp hx)⟩

/-- If `p` is canonical for `𝒰` and `v ∈ (p x).support`, then `x ∈ v`. -/
theorem IsCanonicalMap.mem_of_mem_support {𝒰 : PointedOpenCover X x₀}
    {p : C(X, Realization 𝒰.nerve)} (hp : 𝒰.IsCanonicalMap p) {x : X}
    {v : 𝒰.toOpenCover.NerveVertex} (hv : v ∈ (p x).1.support) : x ∈ v.1 :=
  hp.1 v ((𝒰.nerve.mem_openStarRealization_iff_mem_support).mpr hv)

/-- Basepoint preservation `p(x₀) = [U₀]` of a pointed canonical map. -/
theorem IsCanonicalMap.map_basepoint {𝒰 : PointedOpenCover X x₀}
    {p : C(X, Realization 𝒰.nerve)} (hp : 𝒰.IsCanonicalMap p) : p x₀ = 𝒰.baseVertex := hp.2

/-- Composing a pointed canonical map for `𝒱` with a pointed nerve projection yields a pointed
canonical map for `𝒰`. -/
theorem IsCanonicalMap.comp_realizationMap {𝒱 𝒰 : PointedOpenCover X x₀}
    {φ : 𝒱.toOpenCover.NerveVertex → 𝒰.toOpenCover.NerveVertex} (hφ : IsNerveProjection 𝒱 𝒰 φ)
    {p : C(X, Realization 𝒱.nerve)} (hp : 𝒱.IsCanonicalMap p) :
    𝒰.IsCanonicalMap (hφ.realizationMap.comp p) := by
  refine ⟨fun u x hx ↦ ?_, by simp [hp.map_basepoint]⟩
  have hsupp : u ∈ ((hφ.realizationMap (p x)).1).support :=
    (𝒰.nerve.mem_openStarRealization_iff_mem_support).mp hx
  rw [hφ.realizationMap_val] at hsupp; classical
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hsupp)
  exact hφ.1 v (hp.mem_of_mem_support hv)

/-- After precomposing with `g : C(Q, X)` from a compact space `Q`, any two pointed canonical maps
for `(𝒰, U₀)` are homotopic relative to `g⁻¹({x₀})`. -/
def IsCanonicalMap.homotopyRel_comp {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    {𝒰 : PointedOpenCover X x₀} {p₁ p₂ : C(X, Realization 𝒰.nerve)}
    (hp₁ : 𝒰.IsCanonicalMap p₁) (hp₂ : 𝒰.IsCanonicalMap p₂) (g : C(Q, X)) :
    (p₁.comp g).HomotopyRel (p₂.comp g) (g ⁻¹' {x₀}) := by
  classical
  refine compactStraightLineHomotopyRel (p₁.comp g) (p₂.comp g) (fun q a ha ↦ ?_) fun q hq ↦ ?_
  · refine ⟨(p₁ (g q)).1.support ∪ (p₂ (g q)).1.support,
      OpenCover.mem_nerve_of_mem ⟨a, Finset.mem_union.mpr ha⟩ (g q) fun b hb ↦ ?_,
      fun b hb ↦ Finset.mem_union.mpr hb⟩
    exact (Finset.mem_union.mp hb).elim hp₁.mem_of_mem_support hp₂.mem_of_mem_support
  · have hgx : g q = x₀ := hq; simp [hgx, hp₁.map_basepoint, hp₂.map_basepoint]

/-- Any two pointed canonical maps for `(𝒰, U₀)` induce the same homomorphism on `π_n(X, x₀)`,
without paracompactness or local-finiteness assumptions. -/
theorem IsCanonicalMap.mapHom_eq {n : ℕ} [NeZero n] {𝒰 : PointedOpenCover X x₀}
    {p₁ p₂ : C(X, Realization 𝒰.nerve)} (hp₁ : 𝒰.IsCanonicalMap p₁) (hp₂ : 𝒰.IsCanonicalMap p₂) :
    HomotopyGroup.mapHom (N := Fin n) p₁ hp₁.map_basepoint =
      HomotopyGroup.mapHom (N := Fin n) p₂ hp₂.map_basepoint := by
  ext α; refine Quotient.inductionOn α fun γ ↦ Quotient.sound ?_
  let H := hp₁.homotopyRel_comp hp₂ (γ : C(Fin n → unitInterval, X))
  exact genLoop_homotopic_of_comp_homotopyRel hp₁.map_basepoint hp₂.map_basepoint
    ⟨H.toHomotopy, fun t u hu ↦ H.eq_fst t (γ.2 u hu)⟩

private def partitionPoint (𝒰 : PointedOpenCover X x₀)
    (ρ : PartitionOfUnity 𝒰.toOpenCover.NerveVertex X Set.univ)
    (hsub : ∀ v : 𝒰.toOpenCover.NerveVertex, Function.support (ρ v) ⊆ (v.1 : Set X))
    (x : X) : Realization 𝒰.nerve :=
  ⟨Finsupp.onFinset (ρ.finsupport x) (fun v ↦ ρ v x) fun v hv ↦ (ρ.mem_finsupport x).mpr hv, by
    have hsupp : (Finsupp.onFinset (ρ.finsupport x) (fun v ↦ ρ v x)
        fun v hv ↦ (ρ.mem_finsupport x).mpr hv).support = ρ.finsupport x := by
      ext v; simp [ρ.mem_finsupport]
    refine TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨fun v ↦ ρ.nonneg v x, ?_, ?_⟩
    · change ∑ v ∈ (Finsupp.onFinset (ρ.finsupport x) _ _).support, ρ v x = 1
      rw [hsupp]; exact ρ.sum_finsupport (mem_univ x)
    · obtain ⟨v₀, hv₀⟩ := ρ.exists_pos (mem_univ x)
      have hv₀_mem : v₀ ∈ (Finsupp.onFinset (ρ.finsupport x) (fun v ↦ ρ v x)
          fun v hv ↦ (ρ.mem_finsupport x).mpr hv).support := by
        rw [hsupp, ρ.mem_finsupport]; exact hv₀.ne'
      refine OpenCover.mem_nerve_of_mem ⟨v₀, hv₀_mem⟩ x fun v hv ↦ ?_
      rw [hsupp, ρ.mem_finsupport] at hv; exact hsub v hv⟩

/-- Construct a continuous nerve map `C(X, |N(𝒰)|)` from a partition of unity subordinate to `𝒰`. -/
def canonicalMapOfPartitionOfUnity (𝒰 : PointedOpenCover X x₀)
    (ρ : PartitionOfUnity 𝒰.toOpenCover.NerveVertex X Set.univ)
    (hsub : ∀ v : 𝒰.toOpenCover.NerveVertex, Function.support (ρ v) ⊆ (v.1 : Set X)) :
    C(X, Realization 𝒰.nerve) where
  toFun := partitionPoint 𝒰 ρ hsub
  continuous_toFun := continuous_iff_continuousAt.mpr fun x₁ ↦ by
    rcases ρ.exists_finset_nhds x₁ with ⟨F, hF⟩
    let O : Set X := {y : X | Function.support (fun v ↦ ρ v y) ⊆ (F : Set _)}
    let C : Set (Realization 𝒰.nerve) :=
      {z : Realization 𝒰.nerve | (z.1.support : Set 𝒰.toOpenCover.NerveVertex) ⊆ (F : Set _)}
    have hC : IsCompact C := 𝒰.nerve.isCompact_setOf_support_subset (F : Set _) F.finite_toSet
    have hind : Topology.IsInducing (fun z : C ↦ (z.1.1 : 𝒰.toOpenCover.NerveVertex → ℝ)) :=
      (𝒰.nerve.isClosedEmbedding_realization_coe_restrict hC).isEmbedding.toIsInducing
    have hpO (y : O) : partitionPoint 𝒰 ρ hsub y.1 ∈ C := fun v hv ↦
      y.2 (by simpa [partitionPoint] using hv)
    let q : O → C := fun y ↦ ⟨partitionPoint 𝒰 ρ hsub y.1, hpO y⟩
    have hq_cont : Continuous q :=
      hind.continuous_iff.mpr (continuous_pi fun v ↦ (ρ v).continuous.comp continuous_subtype_val)
    have hdom : Continuous (O.domRestrict (partitionPoint 𝒰 ρ hsub)) :=
      (continuous_subtype_val (p := (· ∈ C))).comp hq_cont
    exact (continuousOn_iff_continuous_domRestrict.mpr hdom).continuousAt (hF.mono fun _ hy ↦ hy.2)

/-- Barycentric coordinate evaluation of `canonicalMapOfPartitionOfUnity`. -/
@[simp] theorem canonicalMapOfPartitionOfUnity_val_apply (𝒰 : PointedOpenCover X x₀)
    (ρ : PartitionOfUnity 𝒰.toOpenCover.NerveVertex X Set.univ)
    (hsub : ∀ v : 𝒰.toOpenCover.NerveVertex, Function.support (ρ v) ⊆ (v.1 : Set X))
    (x : X) (v : 𝒰.toOpenCover.NerveVertex) :
    (canonicalMapOfPartitionOfUnity 𝒰 ρ hsub x).1 v = ρ v x := by
  simp [canonicalMapOfPartitionOfUnity, partitionPoint]

/-- When `ρ([U₀])(x₀) = 1`, `canonicalMapOfPartitionOfUnity` is a pointed canonical map for `𝒰`. -/
theorem isCanonicalMap_canonicalMapOfPartitionOfUnity (𝒰 : PointedOpenCover X x₀)
    (ρ : PartitionOfUnity 𝒰.toOpenCover.NerveVertex X Set.univ)
    (hsub : ∀ v : 𝒰.toOpenCover.NerveVertex, Function.support (ρ v) ⊆ (v.1 : Set X))
    (hbase : ρ 𝒰.baseNerveVertex x₀ = 1) :
    𝒰.IsCanonicalMap (canonicalMapOfPartitionOfUnity 𝒰 ρ hsub) := by
  refine ⟨fun v x hx ↦ ?_, ?_⟩
  · have hpos : 0 < (canonicalMapOfPartitionOfUnity 𝒰 ρ hsub x).1 v :=
      (𝒰.nerve.mem_openStarRealization).mp hx
    rw [canonicalMapOfPartitionOfUnity_val_apply] at hpos; exact hsub v hpos.ne'
  · rw [eq_baseVertex_iff, canonicalMapOfPartitionOfUnity_val_apply]; exact hbase

/-- A pointed open cover `(𝒰, U₀)` is *normal* if it admits a pointed canonical map. -/
def IsNormal (𝒰 : PointedOpenCover X x₀) : Prop :=
  ∃ p : C(X, Realization 𝒰.nerve), 𝒰.IsCanonicalMap p

/-- Defining characterization of `PointedOpenCover.IsNormal`. -/
theorem isNormal_def {𝒰 : PointedOpenCover X x₀} :
    𝒰.IsNormal ↔ ∃ p : C(X, Realization 𝒰.nerve), 𝒰.IsCanonicalMap p := by rfl

/-- Chosen pointed canonical map `C(X, |N(𝒰)|)` of a normal pointed open cover. -/
def IsNormal.chooseCanonicalMap {𝒰 : PointedOpenCover X x₀} (h : 𝒰.IsNormal) :
    C(X, Realization 𝒰.nerve) := Classical.choose h

/-- `IsNormal.chooseCanonicalMap` satisfies `IsCanonicalMap`. -/
theorem IsNormal.isCanonicalMap_chooseCanonicalMap {𝒰 : PointedOpenCover X x₀}
    (h : 𝒰.IsNormal) : 𝒰.IsCanonicalMap h.chooseCanonicalMap := Classical.choose_spec h

end ProjectionsAndCanonicalMaps

section Univ

/-- The indiscrete pointed open cover `({⊤}, ⊤)` is normal on every pointed topological space. -/
theorem isNormal_univ (X : Type u) [TopologicalSpace X] (x₀ : X) :
    (PointedOpenCover.univ X x₀).IsNormal := by
  refine ⟨ContinuousMap.const X (PointedOpenCover.univ X x₀).baseVertex, fun v x _ ↦ ?_, rfl⟩
  rw [OpenCover.mem_univ_iff.mp v.2.1]; exact trivial

end Univ

section NormalAndCanonicalHom

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}

/-- Any pointed open cover refined by a normal pointed open cover is itself normal. -/
theorem isNormal_of_refines {𝒱 𝒰 : PointedOpenCover X x₀}
    (href : 𝒱.Refines 𝒰) (h𝒱 : 𝒱.IsNormal) : 𝒰.IsNormal :=
  let ⟨p, hp⟩ := h𝒱
  ⟨href.isNerveProjection_chooseNerveProjection.realizationMap.comp p,
    hp.comp_realizationMap href.isNerveProjection_chooseNerveProjection⟩

/-- Every pointed open cover of a paracompact Hausdorff space is normal. -/
theorem isNormal_of_paracompact [ParacompactSpace X] [T2Space X]
    (𝒰 : PointedOpenCover X x₀) : 𝒰.IsNormal := by
  classical
  let W : 𝒰.toOpenCover.NerveVertex → Set X := fun v ↦
    if v = 𝒰.baseNerveVertex then (v.1 : Set X) else (v.1 : Set X) \ {x₀}
  have hW_open (v) : IsOpen (W v) := by
    dsimp only [W]; split_ifs <;> [exact v.1.isOpen; exact v.1.isOpen.sdiff isClosed_singleton]
  have hW_cov : (Set.univ : Set X) ⊆ ⋃ v, W v := fun x _ ↦ by
    by_cases hx : x = x₀
    · subst hx; exact mem_iUnion.mpr ⟨𝒰.baseNerveVertex, by simp [W, 𝒰.basepoint_mem]⟩
    · obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
      refine mem_iUnion.mpr ⟨⟨U, hU, ⟨x, hxU⟩⟩, ?_⟩
      dsimp only [W]; split_ifs <;> [exact hxU; exact ⟨hxU, hx⟩]
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hW_open hW_cov
  have hsub (v) : Function.support (ρ v) ⊆ (v.1 : Set X) :=
    (subset_tsupport (ρ v)).trans ((hρ v).trans (by
      dsimp only [W]; split_ifs <;> [exact Subset.rfl; exact Set.sdiff_subset]))
  have hbase : ρ 𝒰.baseNerveVertex x₀ = 1 := by
    have hzero : ∀ v ≠ 𝒰.baseNerveVertex, ρ v x₀ = 0 := fun v hv ↦ by
      by_contra hne
      have hxW : x₀ ∈ W v := hρ v (subset_tsupport (ρ v) hne); simp [W, hv] at hxW
    have hsum := ρ.sum_eq_one (mem_univ x₀)
    rwa [finsum_eq_single (fun v ↦ ρ v x₀) 𝒰.baseNerveVertex hzero] at hsum
  exact ⟨canonicalMapOfPartitionOfUnity 𝒰 ρ hsub,
    isCanonicalMap_canonicalMapOfPartitionOfUnity 𝒰 ρ hsub hbase⟩

private def comapPullbackVertex (f : C(X, Y)) (hf : f x₀ = y₀) (𝒱 : PointedOpenCover Y y₀)
    (v : 𝒱.toOpenCover.NerveVertex) : (𝒱.comap f hf).toOpenCover.NerveVertex := by
  classical
  exact if hv : (v.1.comap f : Set X).Nonempty then
    ⟨v.1.comap f, (OpenCover.mem_comap_iff (f := f)).mpr ⟨v.1, v.2.1, rfl⟩, hv⟩
  else (𝒱.comap f hf).baseNerveVertex

/-- Pulling back a pointed canonical map along a based continuous map `f : (X, x₀) → (Y, y₀)`
produces a pointed canonical map for `𝒱.comap f hf`, without paracompactness assumptions. -/
def IsCanonicalMap.pullback (f : C(X, Y)) (hf : f x₀ = y₀)
    {𝒱 : PointedOpenCover Y y₀} {p : C(Y, Realization 𝒱.nerve)} (hp : 𝒱.IsCanonicalMap p) :
    C(X, Realization (𝒱.comap f hf).nerve) := by
  classical
  let P : PreAbstractSimplicialComplex 𝒱.toOpenCover.NerveVertex :=
    { faces := {σ | σ.Nonempty ∧ (⋂ v ∈ σ, (v.1.comap f : Set X)).Nonempty}
      isRelLowerSet_faces := by
        rintro σ ⟨hσne, x, hx⟩; rw [mem_iInter₂] at hx
        exact ⟨hσne, fun τ hτσ hτne ↦ ⟨hτne, x, mem_iInter₂.mpr fun v hv ↦ hx v (hτσ hv)⟩⟩ }
  have hP : P ≤ 𝒱.nerve.toPreAbstractSimplicialComplex := by
    rintro σ ⟨hσne, x, hx⟩; rw [mem_iInter₂] at hx
    exact ⟨hσne, f x, mem_iInter₂.mpr fun v hv ↦ hx v hv⟩
  let ψ := comapPullbackVertex f hf 𝒱
  have hψ_face {σ : Finset 𝒱.toOpenCover.NerveVertex} (hσ : σ ∈ P) :
      σ.image ψ ∈ (𝒱.comap f hf).nerve := by
    obtain ⟨hσne, x, hx⟩ := hσ; rw [mem_iInter₂] at hx
    refine ⟨hσne.image ψ, x, mem_iInter₂.mpr fun u hu ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hvne : (v.1.comap f : Set X).Nonempty := ⟨x, hx v hv⟩
    simp only [ψ, comapPullbackVertex, hvne, dite_true]; exact hx v hv
  let g : {z : Realization 𝒱.nerve // z.1.support ∈ P} → Realization (𝒱.comap f hf).nerve :=
    fun z ↦ faceInclusion (𝒱.comap f hf).nerve ⟨z.1.1.support.image ψ, hψ_face z.2⟩
      (StandardSimplex.map ⟨z.1.1, by
        have h := mem_convexHull_carrier 𝒱.nerve z.1; rwa [carrier_val] at h⟩ ψ)
  have hg_cont : Continuous g := by
    rw [continuous_subtype_iff_faceInclusion hP]; intro σ hσ
    convert (continuous_faceInclusion (𝒱.comap f hf).nerve ⟨σ.image ψ, hψ_face hσ⟩).comp
      (StandardSimplex.continuous_map ψ (σ := σ)) using 1
    funext m; exact Subtype.ext (by simp [g, faceInclusion_val, StandardSimplex.map_val])
  have hp_mem (x : X) : (p (f x)).1.support ∈ P :=
    ⟨𝒱.nerve.isRelLowerSet_faces.prop_of_mem (support_mem 𝒱.nerve (p (f x))), x,
      mem_iInter₂.mpr fun v hv ↦ hp.mem_of_mem_support hv⟩
  exact ⟨fun x ↦ g ⟨p (f x), hp_mem x⟩, hg_cont.comp ((p.comp f).continuous.subtype_mk hp_mem)⟩

/-- `IsCanonicalMap.pullback` is a pointed canonical map for `𝒱.comap f hf`. -/
theorem IsCanonicalMap.isCanonicalMap_pullback (f : C(X, Y)) (hf : f x₀ = y₀)
    {𝒱 : PointedOpenCover Y y₀} {p : C(Y, Realization 𝒱.nerve)} (hp : 𝒱.IsCanonicalMap p) :
    (𝒱.comap f hf).IsCanonicalMap (hp.pullback f hf) := by
  classical
  have hval (x : X) : ((hp.pullback f hf x : Realization (𝒱.comap f hf).nerve) :
      (𝒱.comap f hf).toOpenCover.NerveVertex →₀ ℝ) =
      Finsupp.mapDomain (comapPullbackVertex f hf 𝒱) (p (f x)).1 := by
    simp [IsCanonicalMap.pullback]
  refine ⟨fun u x hx ↦ ?_, ?_⟩
  · have hsupp : u ∈ (hp.pullback f hf x).1.support :=
      ((𝒱.comap f hf).nerve.mem_openStarRealization_iff_mem_support).mp hx
    rw [hval x] at hsupp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hsupp)
    have hfx : x ∈ v.1.comap f := hp.mem_of_mem_support hv
    have hvne : (v.1.comap f : Set X).Nonempty := ⟨x, hfx⟩
    simp only [comapPullbackVertex, hvne, dite_true]; exact hfx
  · apply Subtype.ext
    rw [hval x₀, baseVertex_val, hf, hp.map_basepoint, baseVertex_val, Finsupp.mapDomain_single]
    congr 1
    have hv0 : (𝒱.baseNerveVertex.1.comap f : Set X).Nonempty :=
      ⟨x₀, by change f x₀ ∈ 𝒱.baseSet; rw [hf]; exact 𝒱.basepoint_mem⟩
    simp only [comapPullbackVertex, hv0, dite_true]; rfl

/-- Pulling back a normal pointed open cover along a based continuous map preserves normality. -/
theorem isNormal_comap (f : C(X, Y)) (hf : f x₀ = y₀) {𝒱 : PointedOpenCover Y y₀}
    (h𝒱 : 𝒱.IsNormal) : (𝒱.comap f hf).IsNormal :=
  let ⟨_, hp⟩ := h𝒱; ⟨hp.pullback f hf, hp.isCanonicalMap_pullback f hf⟩

/-- The canonical homomorphism `p_{𝒰#} : π_n(X, x₀) →* π_n(|N(𝒰)|, [U₀])` associated to a normal
pointed open cover `(𝒰, U₀)`. -/
def canonicalHom (𝒰 : PointedOpenCover X x₀) (h : 𝒰.IsNormal) (n : ℕ) [NeZero n] :
    HomotopyGroup (Fin n) X x₀ →*
      HomotopyGroup (Fin n) (Realization 𝒰.nerve) 𝒰.baseVertex :=
  HomotopyGroup.mapHom h.chooseCanonicalMap h.isCanonicalMap_chooseCanonicalMap.map_basepoint

/-- Defining formula for `PointedOpenCover.canonicalHom`. -/
theorem canonicalHom_def (𝒰 : PointedOpenCover X x₀) (h : 𝒰.IsNormal) (n : ℕ) [NeZero n] :
    𝒰.canonicalHom h n = HomotopyGroup.mapHom h.chooseCanonicalMap
      h.isCanonicalMap_chooseCanonicalMap.map_basepoint := by rfl

/-- `PointedOpenCover.canonicalHom` agrees with `HomotopyGroup.mapHom` for every canonical map. -/
theorem canonicalHom_eq_mapHom (𝒰 : PointedOpenCover X x₀) (h : 𝒰.IsNormal) (n : ℕ) [NeZero n]
    {p : C(X, Realization 𝒰.nerve)} (hp : 𝒰.IsCanonicalMap p) :
    𝒰.canonicalHom h n = HomotopyGroup.mapHom p hp.map_basepoint :=
  h.isCanonicalMap_chooseCanonicalMap.mapHom_eq hp

/-- Compatibility `p_{𝒰,𝒱#} ∘ p_{𝒱#} = p_{𝒰#}` between bonding and canonical homomorphisms. -/
theorem bondingHom_comp_canonicalHom {n : ℕ} [NeZero n] {𝒱 𝒰 : PointedOpenCover X x₀}
    (href : 𝒱.Refines 𝒰) (h𝒱 : 𝒱.IsNormal) (h𝒰 : 𝒰.IsNormal) :
    (bondingHom (n := n) href).comp (𝒱.canonicalHom h𝒱 n) = 𝒰.canonicalHom h𝒰 n := by
  let hφ := href.isNerveProjection_chooseNerveProjection
  let hp := h𝒱.isCanonicalMap_chooseCanonicalMap
  rw [bondingHom_eq_mapHom href hφ, 𝒱.canonicalHom_eq_mapHom h𝒱 n hp,
    𝒰.canonicalHom_eq_mapHom h𝒰 n (hp.comp_realizationMap hφ), HomotopyGroup.mapHom_comp]

/-- Pointwise compatibility `bondingHom href (𝒱.canonicalHom h𝒱 n α) = 𝒰.canonicalHom h𝒰 n α`. -/
@[simp] theorem bondingHom_canonicalHom_apply {n : ℕ} [NeZero n] {𝒱 𝒰 : PointedOpenCover X x₀}
    (href : 𝒱.Refines 𝒰) (h𝒱 : 𝒱.IsNormal) (h𝒰 : 𝒰.IsNormal) (α : HomotopyGroup (Fin n) X x₀) :
    bondingHom href (𝒱.canonicalHom h𝒱 n α) = 𝒰.canonicalHom h𝒰 n α :=
  DFunLike.congr_fun (bondingHom_comp_canonicalHom href h𝒱 h𝒰) α

/-- Naturality of `PointedOpenCover.canonicalHom` under pullback along a based continuous map. -/
theorem comapNerveHom_comp_canonicalHom {n : ℕ} [NeZero n] (f : C(X, Y)) (hf : f x₀ = y₀)
    {𝒱 : PointedOpenCover Y y₀} (h𝒱 : 𝒱.IsNormal) (hcomap : (𝒱.comap f hf).IsNormal) :
    (comapNerveHom (n := n) f hf 𝒱).comp ((𝒱.comap f hf).canonicalHom hcomap n) =
      (𝒱.canonicalHom h𝒱 n).comp (HomotopyGroup.mapHom f hf) := by
  classical
  let hθ := isGeneralNerveMap_chooseComapNerveMap f hf 𝒱
  let hp := h𝒱.isCanonicalMap_chooseCanonicalMap
  let hq := hcomap.isCanonicalMap_chooseCanonicalMap
  rw [comapNerveHom_eq_mapHom hθ, (𝒱.comap f hf).canonicalHom_eq_mapHom hcomap n hq,
    𝒱.canonicalHom_eq_mapHom h𝒱 n hp, HomotopyGroup.mapHom_comp, HomotopyGroup.mapHom_comp]
  ext α; refine Quotient.inductionOn α fun γ ↦ Quotient.sound ?_
  let r₁ : C(Fin n → unitInterval, Realization 𝒱.nerve) :=
    (hθ.realizationMap.comp hcomap.chooseCanonicalMap).comp (γ : C(Fin n → unitInterval, X))
  let r₂ : C(Fin n → unitInterval, Realization 𝒱.nerve) :=
    (h𝒱.chooseCanonicalMap.comp f).comp (γ : C(Fin n → unitInterval, X))
  have hsupp (s : Fin n → unitInterval) (m : 𝒱.toOpenCover.NerveVertex)
      (hm : m ∈ (r₁ s).1.support ∨ m ∈ (r₂ s).1.support) : ∃ σ ∈ 𝒱.nerve,
        ∀ b : 𝒱.toOpenCover.NerveVertex, b ∈ (r₁ s).1.support ∨ b ∈ (r₂ s).1.support → b ∈ σ := by
    refine ⟨(r₁ s).1.support ∪ (r₂ s).1.support,
      OpenCover.mem_nerve_of_mem ⟨m, Finset.mem_union.mpr hm⟩ (f (γ s)) (fun b hb ↦ ?_),
      fun b hb ↦ Finset.mem_union.mpr hb⟩
    rcases Finset.mem_union.mp hb with hb₁ | hb₂
    · dsimp only [r₁, ContinuousMap.comp_apply] at hb₁; rw [hθ.realizationMap_val] at hb₁
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb₁)
      exact hθ.1 u (hq.mem_of_mem_support hu)
    · exact hp.mem_of_mem_support hb₂
  refine genLoop_homotopic_of_comp_homotopyRel _ _
    (compactStraightLineHomotopyRel r₁ r₂ hsupp (S := Cube.boundary (Fin n)) fun s hs ↦ ?_)
  have hgs : γ s = x₀ := γ.2 s hs
  change hθ.realizationMap (hcomap.chooseCanonicalMap (γ s)) = h𝒱.chooseCanonicalMap (f (γ s))
  rw [hgs, hq.map_basepoint, hθ.realizationMap_baseVertex, hf, hp.map_basepoint]

end NormalAndCanonicalHom

end PointedOpenCover

end Papers.arxiv_2208_06645
