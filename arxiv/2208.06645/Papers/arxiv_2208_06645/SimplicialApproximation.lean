module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v1),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06645.IteratedSubdivision
public import Papers.arxiv_2208_06645.OpenCover
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Order.Chain

/-!
# Open-Star Covers, Star Approximations, and Simplicial Approximation

Open-star covers of weak realizations, the simplicial-approximation star condition
`IsStarApproximation`, straight-line relative homotopies on weak realizations (without finiteness or
local-finiteness hypotheses on the target complex), coordinate mesh contraction
`(1 - (D : ℝ)⁻¹) ^ m` across iterated barycentric subdivisions, Lebesgue-number star refinement, and
the unpointed and pointed Simplicial Approximation Theorems for finite domain complexes in
Aceti–Brazas (`arXiv:2208.06645v1`).

## Main declarations

- `Papers.arxiv_2208_06645.openStarCover`, `Papers.arxiv_2208_06645.pointedOpenStarCover`:
  canonical unpointed and pointed open covers of `|K|` by open vertex stars.
- `Papers.arxiv_2208_06645.IsStarApproximation`: the star condition
  `g(|st(v, K)|) ⊆ |st(ψ(v), L)|`, inducing a simplicial map `IsStarApproximation.simplicialMap`
  and straight-line homotopies `IsStarApproximation.homotopyRel`,
  `IsStarApproximation.homotopyRelVertex`, and `IsStarApproximation.homotopy`.
- `Papers.arxiv_2208_06645.abs_iteratedBarycentricSubdivisionHomeomorph_sub_le`,
  `Papers.arxiv_2208_06645.norm_iteratedBarycentricSubdivisionHomeomorph_sub_le`: barycentric
  coordinate mesh contraction `(1 - (D : ℝ)⁻¹) ^ m` on simplices and open stars of `sd^m K`.
- `Papers.arxiv_2208_06645.exists_closedStar_subset_of_openCover`,
  `Papers.arxiv_2208_06645.exists_openStar_subset_of_openCover`,
  `Papers.arxiv_2208_06645.exists_simplicialApproximation`,
  `Papers.arxiv_2208_06645.exists_pointed_simplicialApproximation`: Lebesgue-number star
  refinement and the unpointed and pointed Simplicial Approximation Theorems.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v1`,
  Section 2.1, lines 225–236; Section 5, proof of , lines 459–467;
  Section 6, proof of , lines 535–545): open stars `st(v, K)`, Lebesgue-number
  subdivision refinement, star approximations, and unpointed and pointed simplicial approximations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Set Topology
open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex
  (barycentricSubdivision card_le_of_mem_barycentricSubdivision mem_barycentricSubdivision_iff)

universe u v

namespace Papers.arxiv_2208_06645

/-! ### Open-star covers, star approximations, and relative homotopies -/

section OpenStarCover

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- The canonical open cover `{|st(v, K)| | v : ι}` of `|K|` by open vertex stars. -/
def openStarCover : OpenCover (Realization K) :=
  OpenCover.ofIndexed
    (fun v : ι ↦ ⟨K.openStarRealization v, K.isOpen_openStarRealization v⟩)
    K.exists_mem_openStarRealization

/-- Membership in `openStarCover K` holds precisely for the open vertex stars of `K`. -/
@[simp]
theorem mem_openStarCover_iff {U : TopologicalSpace.Opens (Realization K)} :
    U ∈ openStarCover K ↔
      ∃ v : ι, (⟨K.openStarRealization v, K.isOpen_openStarRealization v⟩ :
        TopologicalSpace.Opens (Realization K)) = U :=
  OpenCover.mem_ofIndexed_iff

/-- The canonical pointed open cover of `(|K|, vertex K v₀)` with distinguished set
`|st(v₀, K)|`. -/
def pointedOpenStarCover (v₀ : ι) :
    PointedOpenCover (Realization K) (vertex K v₀) where
  toOpenCover := openStarCover K
  baseSet := ⟨K.openStarRealization v₀, K.isOpen_openStarRealization v₀⟩
  baseSet_mem := (mem_openStarCover_iff K).mpr ⟨v₀, rfl⟩
  basepoint_mem := by
    change vertex K v₀ ∈ K.openStarRealization v₀
    rw [mem_openStarRealization_iff_mem_support, support_vertex]
    exact Finset.mem_singleton_self v₀

/-- The underlying unpointed cover of `pointedOpenStarCover K v₀` is `openStarCover K`. -/
@[simp]
theorem pointedOpenStarCover_toOpenCover (v₀ : ι) :
    (pointedOpenStarCover K v₀).toOpenCover = openStarCover K := by rfl

/-- The distinguished base set of `pointedOpenStarCover K v₀` is `|st(v₀, K)|`. -/
@[simp]
theorem pointedOpenStarCover_baseSet (v₀ : ι) :
    ((pointedOpenStarCover K v₀).baseSet : Set (Realization K)) = K.openStarRealization v₀ := by
  rfl

end OpenStarCover

/-- `IsStarApproximation g ψ` states that the vertex assignment `ψ : ι → κ` satisfies the
simplicial-approximation star condition `g(|st(v, K)|) ⊆ |st(ψ(v), L)|` for `g : C(|K|, |L|)`. -/
def IsStarApproximation {ι : Type u} {κ : Type v}
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (g : C(Realization K, Realization L)) (ψ : ι → κ) : Prop :=
  ∀ v : ι, Set.MapsTo g (K.openStarRealization v) (L.openStarRealization (ψ v))

/-- Definitional unfolding of `IsStarApproximation`. -/
theorem isStarApproximation_def {ι : Type u} {κ : Type v}
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (g : C(Realization K, Realization L)) (ψ : ι → κ) :
    IsStarApproximation g ψ =
      ∀ v : ι, Set.MapsTo g (K.openStarRealization v) (L.openStarRealization (ψ v)) := by rfl

/-- Characterization of `IsStarApproximation` in terms of `Set.MapsTo` on open vertex stars. -/
theorem isStarApproximation_iff {ι : Type u} {κ : Type v}
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {g : C(Realization K, Realization L)} {ψ : ι → κ} :
    IsStarApproximation g ψ ↔
      ∀ v : ι, Set.MapsTo g (K.openStarRealization v) (L.openStarRealization (ψ v)) := by rfl

namespace IsStarApproximation

section General

variable {ι : Type u} {κ : Type v}
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {g : C(Realization K, Realization L)} {ψ : ι → κ}

/-- A star approximation sends each open vertex star into the open star of the image vertex. -/
theorem mapsTo (h : IsStarApproximation g ψ) (v : ι) :
    Set.MapsTo g (K.openStarRealization v) (L.openStarRealization (ψ v)) :=
  h v

/-- Whenever `v` lies in the barycentric support of `x : |K|`, `ψ v` lies in the support of `g x`.
-/
theorem mem_support (h : IsStarApproximation g ψ) {x : Realization K} {v : ι}
    (hv : v ∈ x.1.support) : ψ v ∈ (g x).1.support :=
  (L.mem_openStarRealization_iff_mem_support).mp
    (h v ((K.mem_openStarRealization_iff_mem_support).mpr hv))

/-- Composition of star approximations is a star approximation. -/
theorem comp {μ : Type*} {M : AbstractSimplicialComplex μ}
    {g' : C(Realization L, Realization M)} {ψ' : κ → μ}
    (h' : IsStarApproximation g' ψ') (h : IsStarApproximation g ψ) :
    IsStarApproximation (g'.comp g) (ψ' ∘ ψ) :=
  fun v ↦ (h' (ψ v)).comp (h v)

/-- Every simplicial map `φ : K → L` is a star approximation to its own realization map `|φ|`. -/
theorem of_simplicialMap [DecidableEq κ]
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    IsStarApproximation φ.realizationMap φ := by
  intro v x hx
  rw [L.mem_openStarRealization_iff_mem_support,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
  exact Finset.mem_image_of_mem φ ((K.mem_openStarRealization_iff_mem_support).mp hx)

/-- If `g` maps `vertex K v` to `vertex L w`, any star approximation `ψ` to `g` satisfies
`ψ v = w`. -/
theorem apply_eq_of_map_vertex (h : IsStarApproximation g ψ) {v : ι} {w : κ}
    (hv : g (vertex K v) = vertex L w) : ψ v = w := by
  have hv_mem : v ∈ (vertex K v).1.support := by
    rw [support_vertex]; exact Finset.mem_singleton_self v
  have hw_mem : ψ v ∈ (g (vertex K v)).1.support := h.mem_support hv_mem
  rw [hv, support_vertex] at hw_mem
  exact Finset.mem_singleton.mp hw_mem

variable [DecidableEq κ]

/-- A vertex assignment satisfying the star condition `IsStarApproximation g ψ` sends every face
of `K` to a face of `L`, yielding a bundled `SimplicialMap`. -/
def simplicialMap (h : IsStarApproximation g ψ) :
    SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE ψ <| (SimplicialMap.map_le_iff ψ).mpr fun σ hσ ↦ by
    let x : Realization K :=
      ⟨faceBarycenter K ⟨σ, hσ⟩, mem_realization_iff.mpr ⟨σ, hσ, faceBarycenter_mem K ⟨σ, hσ⟩⟩⟩
    have hsub : σ.image ψ ⊆ (g x).1.support := Finset.image_subset_iff.mpr fun v hv ↦ by
      refine h.mem_support ((K.mem_openStarRealization_iff_mem_support).mp ?_)
      rw [mem_openStarRealization]
      change 0 < faceBarycenter K ⟨σ, hσ⟩ v
      rw [faceBarycenter_apply]; simp only [hv, ↓reduceIte]
      have hpos : 0 < σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem hσ)
      positivity
    exact L.isRelLowerSet_faces.mem_of_le (support_mem L (g x)) hsub
      ((K.isRelLowerSet_faces.prop_of_mem hσ).image ψ)

/-- The underlying vertex function of `h.simplicialMap` is `ψ`. -/
@[simp]
theorem coe_simplicialMap (h : IsStarApproximation g ψ) : ⇑h.simplicialMap = ψ :=
  SimplicialMap.coe_ofMapLE ψ _

/-- Pointwise evaluation of `h.simplicialMap` at a vertex `v`. -/
theorem simplicialMap_apply (h : IsStarApproximation g ψ) (v : ι) : h.simplicialMap v = ψ v := by
  rw [coe_simplicialMap]

/-- For every `x : |K|`, the support of `|ψ|(x)` is contained in the support of `g x`, so both
points lie in the closed simplex of `L` spanned by `(g x).1.support`. -/
theorem support_simplicialMap_realizationMap_subset (h : IsStarApproximation g ψ)
    (x : Realization K) :
    (h.simplicialMap.realizationMap x).1.support ⊆ (g x).1.support := by
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    h.coe_simplicialMap]
  exact Finset.image_subset_iff.mpr fun v hv ↦ h.mem_support hv

/-- If `g (vertex K v) = vertex L w`, then `|ψ|` agrees with `g` at `vertex K v`. -/
theorem simplicialMap_realizationMap_vertex_eq_of_map_vertex (h : IsStarApproximation g ψ)
    {v : ι} {w : κ} (hv : g (vertex K v) = vertex L w) :
    h.simplicialMap.realizationMap (vertex K v) = g (vertex K v) := by
  rw [SimplicialMap.realizationMap_vertex, h.coe_simplicialMap, h.apply_eq_of_map_vertex hv, hv]

private theorem support_linePoint_subset (h : IsStarApproximation g ψ) (t : unitInterval)
    (x : Realization K) :
    ((1 - (t : ℝ)) • (g x).1 + (t : ℝ) • (h.simplicialMap.realizationMap x).1).support ⊆
      (g x).1.support := by
  intro w hw
  have hw0 := Finsupp.mem_support_iff.mp hw
  by_contra hw'
  have h₁ : (g x).1 w = 0 := Finsupp.notMem_support_iff.mp hw'
  have h₂ : (h.simplicialMap.realizationMap x).1 w = 0 :=
    Finsupp.notMem_support_iff.mp fun hmem ↦
      hw' (h.support_simplicialMap_realizationMap_subset x hmem)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h₁, h₂, mul_zero, add_zero,
    ne_eq, not_true_eq_false] at hw0

private theorem linePoint_mem_realization (h : IsStarApproximation g ψ) (t : unitInterval)
    (x : Realization K) :
    (1 - (t : ℝ)) • (g x).1 + (t : ℝ) • (h.simplicialMap.realizationMap x).1 ∈
      (standardGeometricComplex L).space := by
  rw [TauCeti.mem_standardGeometricComplex_space_iff]
  have hsum : ((1 - (t : ℝ)) • (g x).1 + (t : ℝ) • (h.simplicialMap.realizationMap x).1).sum
      (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (by simp), Finsupp.sum_smul_index' (by simp)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, Realization.sum_eq_one]; ring
  refine ⟨fun w ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (Realization.nonneg L (g x) w))
    (mul_nonneg t.2.1 (Realization.nonneg L (h.simplicialMap.realizationMap x) w)), hsum, ?_⟩
  refine L.isRelLowerSet_faces.mem_of_le (support_mem L (g x))
    (support_linePoint_subset h t x) (Finsupp.support_nonempty_iff.mpr fun hzero ↦ ?_)
  rw [hzero] at hsum; simp at hsum

private def linePoint (h : IsStarApproximation g ψ) (t : unitInterval)
    (x : Realization K) : Realization L :=
  ⟨(1 - (t : ℝ)) • (g x).1 + (t : ℝ) • (h.simplicialMap.realizationMap x).1,
    linePoint_mem_realization h t x⟩

private theorem continuous_linePoint_faceInclusion (h : IsStarApproximation g ψ)
    (σ : TauCeti.SetLike.Face K) :
    Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦
      linePoint h p.1 (faceInclusion K σ p.2)) := by
  let C : Set (Realization L) := Set.range (g ∘ faceInclusion K σ)
  have hSfin : ((fun y : Realization L ↦ y.1.support) '' C).Finite :=
    finite_image_support_of_isCompact
      (isCompact_range (g.continuous.comp (continuous_faceInclusion K σ)))
  let P : PreAbstractSimplicialComplex κ := {
    faces := {ρ | ρ.Nonempty ∧ ∃ τ ∈ (fun y : Realization L ↦ y.1.support) '' C, ρ ⊆ τ}
    isRelLowerSet_faces := by
      rintro ρ ⟨hρne, τ, hτ, hρτ⟩
      exact ⟨hρne, fun η hηρ hηne ↦ ⟨hηne, τ, hτ, hηρ.trans hρτ⟩⟩ }
  have hPL : P ≤ L.toPreAbstractSimplicialComplex := by
    rintro ρ ⟨hρne, _, ⟨y, -, rfl⟩, hρy⟩
    exact L.isRelLowerSet_faces.mem_of_le (support_mem L y) hρy hρne
  have hPfin : P.faces.Finite :=
    (hSfin.biUnion fun τ _ ↦ τ.powerset.finite_toSet).subset fun _ ⟨_, _, hτ, hρτ⟩ ↦
      Set.mem_biUnion hτ (Finset.mem_powerset.mpr hρτ)
  let Y : Set (Realization L) := {z | z.1.support ∈ P}
  have hind : Topology.IsInducing (fun z : Y ↦ (z.1.1 : κ → ℝ)) :=
    (L.isClosedEmbedding_realization_coe_restrict
      (L.isCompact_setOf_support_mem hPL hPfin)).isInducing
  let F : unitInterval × StandardSimplex σ.1 → Y := fun p ↦
    ⟨linePoint h p.1 (faceInclusion K σ p.2),
      ⟨L.isRelLowerSet_faces.prop_of_mem
          (support_mem L (linePoint h p.1 (faceInclusion K σ p.2))),
        (g (faceInclusion K σ p.2)).1.support, ⟨g (faceInclusion K σ p.2), ⟨p.2, rfl⟩, rfl⟩,
        support_linePoint_subset h p.1 (faceInclusion K σ p.2)⟩⟩
  have hFcont : Continuous F := by
    rw [hind.continuous_iff]
    refine continuous_pi fun w ↦ ?_
    simp only [F, linePoint, Function.comp_apply, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ht : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hg_c : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦
        (g (faceInclusion K σ p.2)).1 w) :=
      (continuous_apply w).comp ((continuous_realization_coe L).comp
        (g.continuous.comp ((continuous_faceInclusion K σ).comp continuous_snd)))
    have hψ_c : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦
        (h.simplicialMap.realizationMap (faceInclusion K σ p.2)).1 w) :=
      (continuous_apply w).comp ((continuous_realization_coe L).comp
        (h.simplicialMap.realizationMap.continuous.comp
          ((continuous_faceInclusion K σ).comp continuous_snd)))
    exact ((continuous_const.sub ht).mul hg_c).add (ht.mul hψ_c)
  exact continuous_subtype_val.comp hFcont

private def faceHomotopy (h : IsStarApproximation g ψ)
    (σ : TauCeti.SetLike.Face K) :
    (g.comp ⟨faceInclusion K σ, continuous_faceInclusion K σ⟩).Homotopy
      (h.simplicialMap.realizationMap.comp
        ⟨faceInclusion K σ, continuous_faceInclusion K σ⟩) where
  toFun p := linePoint h p.1 (faceInclusion K σ p.2)
  continuous_toFun := continuous_linePoint_faceInclusion h σ
  map_zero_left _ := Subtype.ext (by simp [linePoint])
  map_one_left _ := Subtype.ext (by simp [linePoint])

private theorem faceHomotopy_apply (h : IsStarApproximation g ψ) (σ : TauCeti.SetLike.Face K)
    (t : unitInterval) (x : StandardSimplex σ.1) :
    faceHomotopy h σ (t, x) = linePoint h t (faceInclusion K σ x) := rfl

/-- Straight-line homotopy `t ↦ (1 - t) • g + t • |ψ|` from `g` to `|ψ|` relative to any subset
`S : Set |K|` on which `|ψ|` agrees with `g`. No finiteness or local-finiteness hypothesis on `K`
or `L` is required. -/
def homotopyRel (h : IsStarApproximation g ψ) {S : Set (Realization K)}
    (hS : ∀ x ∈ S, h.simplicialMap.realizationMap x = g x) :
    g.HomotopyRel h.simplicialMap.realizationMap S :=
  homotopyRelOfFaces K (faceHomotopy h)
    (fun _ _ _ _ hxy _ ↦ by rw [faceHomotopy_apply, faceHomotopy_apply, hxy])
    (fun σ t x hx ↦ by
      apply Subtype.ext; rw [faceHomotopy_apply]
      change (1 - (t : ℝ)) • (g (faceInclusion K σ x)).1 +
        (t : ℝ) • (h.simplicialMap.realizationMap (faceInclusion K σ x)).1 =
          (g (faceInclusion K σ x)).1
      rw [hS _ hx, ← add_smul, sub_add_cancel, one_smul])

/-- Coordinate vector of `h.homotopyRel hS (t, x)` in `κ →₀ ℝ`. -/
@[simp]
theorem homotopyRel_apply_val (h : IsStarApproximation g ψ) {S : Set (Realization K)}
    (hS : ∀ x ∈ S, h.simplicialMap.realizationMap x = g x) (t : unitInterval) (x : Realization K) :
    (h.homotopyRel hS (t, x) : κ →₀ ℝ) =
      (1 - (t : ℝ)) • (g x).1 + (t : ℝ) • (h.simplicialMap.realizationMap x).1 := by
  have hx : faceInclusion K (carrier K x) ⟨x.1, mem_convexHull_carrier K x⟩ = x :=
    Subtype.ext (faceInclusion_val _ _ _)
  have hval : h.homotopyRel hS (t, faceInclusion K (carrier K x) ⟨x.1, mem_convexHull_carrier K x⟩)
      = faceHomotopy h (carrier K x) (t, ⟨x.1, mem_convexHull_carrier K x⟩) :=
    homotopyRelOfFaces_apply_faceInclusion K (faceHomotopy h) _ _ (carrier K x) t
      ⟨x.1, mem_convexHull_carrier K x⟩
  rw [hx] at hval; rw [hval, faceHomotopy_apply, hx]; rfl

/-- Straight-line homotopy from `g` to `|ψ|` for any star approximation `IsStarApproximation g ψ`.
-/
def homotopy (h : IsStarApproximation g ψ) : g.Homotopy h.simplicialMap.realizationMap :=
  (h.homotopyRel (S := ∅) (by simp)).toHomotopy

/-- Coordinate vector of `h.homotopy (t, x)` in `κ →₀ ℝ`. -/
@[simp]
theorem homotopy_apply_val (h : IsStarApproximation g ψ) (t : unitInterval) (x : Realization K) :
    (h.homotopy (t, x) : κ →₀ ℝ) =
      (1 - (t : ℝ)) • (g x).1 + (t : ℝ) • (h.simplicialMap.realizationMap x).1 :=
  h.homotopyRel_apply_val _ t x

/-- Pointed straight-line homotopy relative to `{vertex K v₀}` whenever `g` sends `vertex K v₀` to
a vertex `vertex L w₀` of `L`. -/
def homotopyRelVertex (h : IsStarApproximation g ψ) {v₀ : ι} {w₀ : κ}
    (hv₀ : g (vertex K v₀) = vertex L w₀) :
    g.HomotopyRel h.simplicialMap.realizationMap {vertex K v₀} :=
  h.homotopyRel fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]
    exact h.simplicialMap_realizationMap_vertex_eq_of_map_vertex hv₀

end General

end IsStarApproximation

/-! ### Mesh contraction and the Simplicial Approximation Theorem -/

section MeshAndApproximation

private def iteratedBarycentricSubdivisionLinearMap {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    (m : ℕ) → (iteratedSubdivisionVertex K m →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ)
  | 0 => LinearMap.id
  | m + 1 =>
    (barycentricSubdivisionLinearMap K).comp
      (iteratedBarycentricSubdivisionLinearMap
        (barycentricSubdivision K.toPreAbstractSimplicialComplex) m)

private theorem iteratedBarycentricSubdivisionHomeomorph_val {ι : Type u}
    (K : AbstractSimplicialComplex ι) (m : ℕ) :
    ∀ x : Realization (iteratedBarycentricSubdivision K m),
      (iteratedBarycentricSubdivisionHomeomorph K m x : ι →₀ ℝ) =
        iteratedBarycentricSubdivisionLinearMap K m x.1 := by
  induction m generalizing ι with
  | zero => intro x; rw [iteratedBarycentricSubdivisionHomeomorph_zero]; rfl
  | succ _ ih =>
    intro x
    rw [iteratedBarycentricSubdivisionHomeomorph_succ_apply,
      barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val]
    exact congrArg (barycentricSubdivisionLinearMap K) (ih _ x)

private theorem faceBarycenter_eq_sum_single {ι : Type u}
    (K : AbstractSimplicialComplex ι) (τ : TauCeti.SetLike.Face K) :
    faceBarycenter K τ = ∑ v ∈ τ.1, (τ.1.card : ℝ)⁻¹ • Finsupp.single v (1 : ℝ) := by
  classical
  ext w; rw [faceBarycenter_apply, Finset.sum_apply']; simp [Finsupp.single_apply, eq_comm]

private theorem barycentricSubdivision_single_le {ι : Type u}
    (K : AbstractSimplicialComplex ι) {D : ℕ} (L : (ι →₀ ℝ) →ₗ[ℝ] ℝ)
    {σ : Finset ι} {M : ℝ} (hM : ∀ v ∈ σ, L (Finsupp.single v 1) ≤ M)
    {τ : TauCeti.SetLike.Face K} (hτσ : τ.1 ⊆ σ) (hτD : τ.1.card ≤ D)
    {u₀ : ι} (hu₀ : u₀ ∈ τ.1) :
    (L.comp (barycentricSubdivisionLinearMap K)) (Finsupp.single τ 1) ≤
      M - (M - L (Finsupp.single u₀ 1)) * (D : ℝ)⁻¹ := by
  classical
  have hτ_pos : 0 < τ.1.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hpos_r : (0 : ℝ) < τ.1.card := Nat.cast_pos.mpr hτ_pos
  have hsum : ∑ v ∈ τ.1, L (Finsupp.single v 1) ≤
      (τ.1.card : ℝ) * M - (M - L (Finsupp.single u₀ 1)) := by
    rw [← Finset.add_sum_erase _ _ hu₀]
    have herase : ∑ v ∈ τ.1.erase u₀, L (Finsupp.single v 1) ≤
        ((τ.1.erase u₀).card : ℝ) * M := by
      calc ∑ v ∈ τ.1.erase u₀, L (Finsupp.single v 1)
          ≤ ∑ _ ∈ τ.1.erase u₀, M :=
            Finset.sum_le_sum fun v hv ↦ hM v (hτσ (Finset.mem_of_mem_erase hv))
        _ = ((τ.1.erase u₀).card : ℝ) * M := by simp
    rw [Finset.card_erase_of_mem hu₀, Nat.cast_sub hτ_pos, Nat.cast_one] at herase; linarith
  have hval : (L.comp (barycentricSubdivisionLinearMap K)) (Finsupp.single τ 1) =
      (τ.1.card : ℝ)⁻¹ * ∑ v ∈ τ.1, L (Finsupp.single v 1) := by
    rw [LinearMap.comp_apply, barycentricSubdivisionLinearMap_single,
      faceBarycenter_eq_sum_single, map_sum]
    simp only [map_smul, smul_eq_mul, ← Finset.mul_sum]
  rw [hval]
  have h₁ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos_r.le)
  have h₂ : (τ.1.card : ℝ)⁻¹ * ((τ.1.card : ℝ) * M - (M - L (Finsupp.single u₀ 1))) =
      M - (M - L (Finsupp.single u₀ 1)) * (τ.1.card : ℝ)⁻¹ := by
    rw [mul_sub, inv_mul_cancel_left₀ hpos_r.ne', mul_comm]
  have h₃ : (M - L (Finsupp.single u₀ 1)) * (D : ℝ)⁻¹ ≤
      (M - L (Finsupp.single u₀ 1)) * (τ.1.card : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ hpos_r (Nat.cast_le.mpr hτD))
      (sub_nonneg.mpr (hM u₀ (hτσ hu₀)))
  linarith

private theorem linear_oscillation_barycentricSubdivision_le {ι : Type u}
    (K : AbstractSimplicialComplex ι) {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D)
    (L : (ι →₀ ℝ) →ₗ[ℝ] ℝ) {C : ℝ}
    (hL : ∀ σ ∈ K, ∀ u ∈ σ, ∀ v ∈ σ, L (Finsupp.single u 1) - L (Finsupp.single v 1) ≤ C) :
    ∀ ρ ∈ barycentricSubdivision K.toPreAbstractSimplicialComplex,
      ∀ τ₁ ∈ ρ, ∀ τ₂ ∈ ρ,
        (L.comp (barycentricSubdivisionLinearMap K)) (Finsupp.single τ₁ 1) -
          (L.comp (barycentricSubdivisionLinearMap K)) (Finsupp.single τ₂ 1) ≤
            (1 - (D : ℝ)⁻¹) * C := by
  classical
  intro ρ hρ τ₁ hτ₁ τ₂ hτ₂
  obtain ⟨hρne, hchain⟩ := mem_barycentricSubdivision_iff.mp hρ
  obtain ⟨σ_max, _, hmax⟩ := hchain.exists_isGreatest ρ.finite_toSet hρne
  obtain ⟨σ_min, _, hmin⟩ := hchain.exists_isLeast ρ.finite_toSet hρne
  have hmax_ne : σ_max.1.Nonempty := K.isRelLowerSet_faces.prop_of_mem σ_max.2
  obtain ⟨u₀, hu₀_min⟩ := K.isRelLowerSet_faces.prop_of_mem σ_min.2
  let φ : ι → ℝ := fun v ↦ L (Finsupp.single v 1)
  obtain ⟨u_max, hu_max, hM_eq⟩ := σ_max.1.exists_mem_eq_sup' hmax_ne φ
  obtain ⟨u_min, hu_min, hm_eq⟩ := σ_max.1.exists_mem_eq_inf' hmax_ne φ
  have hupper := barycentricSubdivision_single_le K L
    (σ := σ_max.1) (M := σ_max.1.sup' hmax_ne φ) (fun _ hv ↦ Finset.le_sup' φ hv)
    (hmax hτ₁) (hD τ₁.1 τ₁.2) (hmin hτ₁ hu₀_min)
  have hlower_neg := barycentricSubdivision_single_le K (-L)
    (σ := σ_max.1) (M := -σ_max.1.inf' hmax_ne φ)
    (fun _ hv ↦ neg_le_neg (Finset.inf'_le φ hv))
    (hmax hτ₂) (hD τ₂.1 τ₂.2) (hmin hτ₂ hu₀_min)
  simp only [LinearMap.neg_comp, LinearMap.neg_apply] at hlower_neg
  have hMm : σ_max.1.sup' hmax_ne φ - σ_max.1.inf' hmax_ne φ ≤ C := by
    rw [hM_eq, hm_eq]; exact hL σ_max.1 σ_max.2 u_max hu_max u_min hu_min
  have hmul := mul_le_mul_of_nonneg_left hMm (sub_nonneg.mpr (Nat.cast_inv_le_one (α := ℝ) D))
  linarith

private theorem linear_oscillation_iteratedBarycentricSubdivision_le {ι : Type u}
    (K : AbstractSimplicialComplex ι) {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D) (m : ℕ)
    (L : (ι →₀ ℝ) →ₗ[ℝ] ℝ) {C : ℝ}
    (hL : ∀ σ ∈ K, ∀ u ∈ σ, ∀ v ∈ σ, L (Finsupp.single u 1) - L (Finsupp.single v 1) ≤ C) :
    ∀ ρ ∈ iteratedBarycentricSubdivision K m,
      ∀ u ∈ ρ, ∀ v ∈ ρ,
        (L.comp (iteratedBarycentricSubdivisionLinearMap K m)) (Finsupp.single u 1) -
          (L.comp (iteratedBarycentricSubdivisionLinearMap K m)) (Finsupp.single v 1) ≤
            (1 - (D : ℝ)⁻¹) ^ m * C := by
  induction m generalizing ι C with
  | zero =>
    intro ρ hρ u hu v hv
    change L (Finsupp.single u 1) - L (Finsupp.single v 1) ≤ (1 - (D : ℝ)⁻¹) ^ 0 * C
    rw [pow_zero, one_mul]; exact hL ρ hρ u hu v hv
  | succ m ih =>
    have hD' : ∀ ρ ∈ barycentricSubdivision K.toPreAbstractSimplicialComplex, ρ.card ≤ D :=
      fun _ hρ ↦ card_le_of_mem_barycentricSubdivision hD hρ
    have hih := ih _ hD' (L.comp (barycentricSubdivisionLinearMap K))
      (linear_oscillation_barycentricSubdivision_le K hD L hL)
    intro ρ hρ u hu v hv
    rw [pow_succ, mul_assoc]
    exact hih ρ hρ u hu v hv

private theorem exists_mem_support_linear_le {α : Type*} (M : AbstractSimplicialComplex α)
    (Φ : (α →₀ ℝ) →ₗ[ℝ] ℝ) (z : Realization M) :
    ∃ u₀ ∈ z.1.support, Φ z.1 ≤ Φ (Finsupp.single u₀ 1) := by
  have hz_ne : z.1.support.Nonempty := M.isRelLowerSet_faces.prop_of_mem (support_mem M z)
  obtain ⟨u₀, hu₀, hmax⟩ := z.1.support.exists_mem_eq_sup' hz_ne fun u ↦ Φ (Finsupp.single u 1)
  refine ⟨u₀, hu₀, ?_⟩
  have hΦ : Φ z.1 = ∑ u ∈ z.1.support, z.1 u * Φ (Finsupp.single u 1) := by
    conv_lhs => rw [← z.1.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hs : Finsupp.single u (z.1 u) = z.1 u • Finsupp.single u (1 : ℝ) := by ext; simp
    rw [hs, map_smul, smul_eq_mul]
  have hz_sum : ∑ u ∈ z.1.support, z.1 u = 1 := by
    simpa [Finsupp.sum] using Realization.sum_eq_one M z
  rw [hΦ, ← hmax]
  calc ∑ u ∈ z.1.support, z.1 u * Φ (Finsupp.single u 1)
      ≤ ∑ u ∈ z.1.support, z.1 u * z.1.support.sup' hz_ne (fun w ↦ Φ (Finsupp.single w 1)) :=
        Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun w ↦ Φ (Finsupp.single w 1)) hu) (Realization.nonneg M z u)
    _ = (∑ u ∈ z.1.support, z.1 u) * z.1.support.sup' hz_ne (fun w ↦ Φ (Finsupp.single w 1)) :=
        (Finset.sum_mul _ _ _).symm
    _ = z.1.support.sup' hz_ne (fun w ↦ Φ (Finsupp.single w 1)) := by rw [hz_sum, one_mul]

private theorem linear_sub_le_of_support_subset {α : Type*} (M : AbstractSimplicialComplex α)
    (Φ : (α →₀ ℝ) →ₗ[ℝ] ℝ) {ρ : Finset α} {B : ℝ}
    (hB : ∀ u ∈ ρ, ∀ v ∈ ρ, Φ (Finsupp.single u 1) - Φ (Finsupp.single v 1) ≤ B)
    {x y : Realization M} (hx : x.1.support ⊆ ρ) (hy : y.1.support ⊆ ρ) :
    Φ x.1 - Φ y.1 ≤ B := by
  obtain ⟨u₀, hu₀, hxu⟩ := exists_mem_support_linear_le M Φ x
  obtain ⟨v₀, hv₀, hyv⟩ := exists_mem_support_linear_le M (-Φ) y
  simp only [LinearMap.neg_apply] at hyv
  linarith [hB u₀ (hx hu₀) v₀ (hy hv₀)]

/-- **Coordinate mesh contraction on simplices.** If every face of `K` has at most `D` vertices,
then any two points `x, y : |sd^m K|` lying in a common closed simplex `ρ ∈ sd^m K` have
`w`-barycentric-coordinate difference in `|K|` at most `(1 - (D : ℝ)⁻¹) ^ m`. -/
theorem abs_iteratedBarycentricSubdivisionHomeomorph_sub_le {ι : Type u}
    (K : AbstractSimplicialComplex ι) {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D) (m : ℕ)
    {ρ : Finset (iteratedSubdivisionVertex K m)} (hρ : ρ ∈ iteratedBarycentricSubdivision K m)
    {x y : Realization (iteratedBarycentricSubdivision K m)}
    (hx : x.1.support ⊆ ρ) (hy : y.1.support ⊆ ρ) (w : ι) :
    |(iteratedBarycentricSubdivisionHomeomorph K m x).1 w -
      (iteratedBarycentricSubdivisionHomeomorph K m y).1 w| ≤ (1 - (D : ℝ)⁻¹) ^ m := by
  classical
  let L : (ι →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lapply w
  have hL : ∀ σ ∈ K, ∀ u ∈ σ, ∀ v ∈ σ, L (Finsupp.single u 1) - L (Finsupp.single v 1) ≤ 1 := by
    intro _ _ u _ v _
    change Finsupp.single u (1 : ℝ) w - Finsupp.single v (1 : ℝ) w ≤ 1
    by_cases hu : u = w <;> by_cases hv : v = w <;> simp [hu, hv]
  have hosc := linear_oscillation_iteratedBarycentricSubdivision_le K hD m L hL ρ hρ
  simp only [mul_one] at hosc
  rw [iteratedBarycentricSubdivisionHomeomorph_val, iteratedBarycentricSubdivisionHomeomorph_val]
  exact abs_sub_le_iff.mpr
    ⟨linear_sub_le_of_support_subset _ _ hosc hx hy,
      linear_sub_le_of_support_subset _ _ hosc hy hx⟩

/-- On a finite vertex type, any two points in a common closed simplex of `sd^m K` map to points of
`|K|` at sup-norm distance at most `(1 - (D : ℝ)⁻¹) ^ m` in `ι → ℝ`. -/
theorem norm_iteratedBarycentricSubdivisionHomeomorph_sub_le {ι : Type u} [Fintype ι]
    (K : AbstractSimplicialComplex ι) {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D) (m : ℕ)
    {ρ : Finset (iteratedSubdivisionVertex K m)} (hρ : ρ ∈ iteratedBarycentricSubdivision K m)
    {x y : Realization (iteratedBarycentricSubdivision K m)}
    (hx : x.1.support ⊆ ρ) (hy : y.1.support ⊆ ρ) :
    ‖((iteratedBarycentricSubdivisionHomeomorph K m x).1 : ι → ℝ) -
      ((iteratedBarycentricSubdivisionHomeomorph K m y).1 : ι → ℝ)‖ ≤ (1 - (D : ℝ)⁻¹) ^ m := by
  refine (pi_norm_le_iff_of_nonneg
    (pow_nonneg (sub_nonneg.mpr (Nat.cast_inv_le_one D)) m)).mpr fun w ↦ ?_
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    abs_iteratedBarycentricSubdivisionHomeomorph_sub_le K hD m hρ hx hy w

/-- Any point `x` in the open star of `u` in `sd^m K` has sup-norm coordinate distance at most
`(1 - (D : ℝ)⁻¹) ^ m` from `vertex _ u` after mapping into `|K|`. -/
theorem norm_iteratedBarycentricSubdivisionHomeomorph_sub_vertex_le {ι : Type u} [Fintype ι]
    (K : AbstractSimplicialComplex ι) {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D) (m : ℕ)
    {u : iteratedSubdivisionVertex K m} {x : Realization (iteratedBarycentricSubdivision K m)}
    (hx : x ∈ (iteratedBarycentricSubdivision K m).openStarRealization u) :
    ‖((iteratedBarycentricSubdivisionHomeomorph K m x).1 : ι → ℝ) -
      ((iteratedBarycentricSubdivisionHomeomorph K m
        (vertex (iteratedBarycentricSubdivision K m) u)).1 : ι → ℝ)‖ ≤ (1 - (D : ℝ)⁻¹) ^ m := by
  refine norm_iteratedBarycentricSubdivisionHomeomorph_sub_le K hD m
    (support_mem (iteratedBarycentricSubdivision K m) x) Finset.Subset.rfl ?_
  rw [support_vertex]
  exact Finset.singleton_subset_iff.mpr
    (((iteratedBarycentricSubdivision K m).mem_openStarRealization_iff_mem_support).mp hx)

/-- Any two points `x, y` in the same open star of `sd^m K` have sup-norm coordinate distance at
most `2 * (1 - (D : ℝ)⁻¹) ^ m` after mapping into `|K|`. -/
theorem norm_iteratedBarycentricSubdivisionHomeomorph_sub_le_of_mem_openStarRealization
    {ι : Type u} [Fintype ι] (K : AbstractSimplicialComplex ι) {D : ℕ}
    (hD : ∀ σ ∈ K, σ.card ≤ D) (m : ℕ) {u : iteratedSubdivisionVertex K m}
    {x y : Realization (iteratedBarycentricSubdivision K m)}
    (hx : x ∈ (iteratedBarycentricSubdivision K m).openStarRealization u)
    (hy : y ∈ (iteratedBarycentricSubdivision K m).openStarRealization u) :
    ‖((iteratedBarycentricSubdivisionHomeomorph K m x).1 : ι → ℝ) -
      ((iteratedBarycentricSubdivisionHomeomorph K m y).1 : ι → ℝ)‖ ≤
        2 * (1 - (D : ℝ)⁻¹) ^ m := by
  let c : ι → ℝ := (iteratedBarycentricSubdivisionHomeomorph K m
    (vertex (iteratedBarycentricSubdivision K m) u)).1
  have htri := norm_sub_le (((iteratedBarycentricSubdivisionHomeomorph K m x).1 : ι → ℝ) - c)
    (((iteratedBarycentricSubdivisionHomeomorph K m y).1 : ι → ℝ) - c)
  rw [sub_sub_sub_cancel_right] at htri
  linarith [norm_iteratedBarycentricSubdivisionHomeomorph_sub_vertex_le K hD m hx,
    norm_iteratedBarycentricSubdivisionHomeomorph_sub_vertex_le K hD m hy]

/-- **Lebesgue-number star and closed-face refinement.** For a finite vertex type `ι` and any open
cover `𝒰` of `|K|`, there exists `m : ℕ` such that for every vertex `u` of `sd^m K`, the union of
all closed simplices of `sd^m K` containing `u` (and in particular the open star `|st(u, sd^m K)|`)
maps under `|sd^m K| ≃ₜ |K|` into a single member of `𝒰`. -/
theorem exists_closedStar_subset_of_openCover {ι : Type u} [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝒰 : OpenCover (Realization K)) :
    ∃ m : ℕ, ∀ u : iteratedSubdivisionVertex K m, ∃ U ∈ 𝒰,
      iteratedBarycentricSubdivisionHomeomorph K m ''
        {x : Realization (iteratedBarycentricSubdivision K m) |
          ∃ ρ ∈ iteratedBarycentricSubdivision K m, u ∈ ρ ∧ x.1.support ⊆ ρ} ⊆ U := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := K.realizationHomeomorphRange (Set.toFinite K.faces)
  let R := Set.range fun y : Realization K ↦ (y.1 : ι → ℝ)
  have : CompactSpace R := e.compactSpace
  let c : {U : TopologicalSpace.Opens (Realization K) // U ∈ 𝒰} → Set R :=
    fun U ↦ e.symm ⁻¹' (U.1 : Set (Realization K))
  have hc_cov : (Set.univ : Set R) ⊆ ⋃ U, c U := fun p _ ↦ by
    obtain ⟨U, hU, hp⟩ := 𝒰.exists_mem (e.symm p)
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hp⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun U ↦ U.1.isOpen.preimage e.symm.continuous) hc_cov
  let D : ℕ := Fintype.card ι + 1
  have hD : ∀ σ ∈ K, σ.card ≤ D := fun σ _ ↦ (Finset.card_le_univ σ).trans (Nat.le_succ _)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ
    (sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos (Fintype.card ι)))))
  refine ⟨m, fun u ↦ ?_⟩
  let z₀ := iteratedBarycentricSubdivisionHomeomorph K m
    (vertex (iteratedBarycentricSubdivision K m) u)
  obtain ⟨⟨U, hU⟩, hball⟩ := hleb (e z₀) (Set.mem_univ _)
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨x, ⟨ρ, hρ, huρ, hxρ⟩, rfl⟩
  have hu_supp : (vertex (iteratedBarycentricSubdivision K m) u).1.support ⊆ ρ := by
    rw [support_vertex]; exact Finset.singleton_subset_iff.mpr huρ
  have hdist : dist (e (iteratedBarycentricSubdivisionHomeomorph K m x)) (e z₀) < δ := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_realizationHomeomorphRange_apply,
      coe_realizationHomeomorphRange_apply]
    exact (norm_iteratedBarycentricSubdivisionHomeomorph_sub_le K hD m hρ hxρ hu_supp).trans_lt hm
  simpa [c, e] using hball (Metric.mem_ball.mpr hdist)

/-- For a finite vertex type `ι` and any open cover `𝒰` of `|K|`, after sufficiently many
barycentric subdivisions every open star of `sd^m K` maps into some member of `𝒰`. -/
theorem exists_openStar_subset_of_openCover {ι : Type u} [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝒰 : OpenCover (Realization K)) :
    ∃ m : ℕ, ∀ u : iteratedSubdivisionVertex K m, ∃ U ∈ 𝒰,
      iteratedBarycentricSubdivisionHomeomorph K m ''
        (iteratedBarycentricSubdivision K m).openStarRealization u ⊆ U := by
  obtain ⟨m, hm⟩ := exists_closedStar_subset_of_openCover K 𝒰
  refine ⟨m, fun u ↦ ?_⟩
  obtain ⟨U, hU, hsub⟩ := hm u
  refine ⟨U, hU, (Set.image_mono fun x hx ↦ ?_).trans hsub⟩
  exact ⟨x.1.support, support_mem _ x,
    ((iteratedBarycentricSubdivision K m).mem_openStarRealization_iff_mem_support).mp hx,
    Finset.Subset.rfl⟩

/-- **Simplicial Approximation Theorem.** For a finite vertex type `ι`, an arbitrary target vertex
type `κ`, and any continuous map `f : C(|K|, |L|)`, there exist `m : ℕ` and a vertex assignment
`ψ : sd^m K → L` satisfying the star condition `IsStarApproximation (f ∘ homeo) ψ` (and hence
inducing a simplicial map `sd^m K → L` whose realization is homotopic to `f ∘ homeo`). -/
theorem exists_simplicialApproximation {ι : Type u} {κ : Type v} [Finite ι]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : C(Realization K, Realization L)) :
    ∃ (m : ℕ) (ψ : iteratedSubdivisionVertex K m → κ),
      IsStarApproximation
        (f.comp (iteratedBarycentricSubdivisionHomeomorph K m :
          C(Realization (iteratedBarycentricSubdivision K m), Realization K))) ψ := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · exact ⟨0, fun u ↦ hEmpty.elim u, fun u ↦ hEmpty.elim u⟩
  · obtain ⟨m, hm⟩ := exists_openStar_subset_of_openCover K ((openStarCover L).comap f)
    have hex : ∀ u : iteratedSubdivisionVertex K m, ∃ w : κ,
        Set.MapsTo
          (f.comp (iteratedBarycentricSubdivisionHomeomorph K m :
            C(Realization (iteratedBarycentricSubdivision K m), Realization K)))
          ((iteratedBarycentricSubdivision K m).openStarRealization u)
          (L.openStarRealization w) := fun u ↦ by
      obtain ⟨U, hU, hsub⟩ := hm u
      obtain ⟨V, hV, rfl⟩ := OpenCover.mem_comap_iff.mp hU
      obtain ⟨w, rfl⟩ := (mem_openStarCover_iff L).mp hV
      exact ⟨w, fun x hx ↦ hsub ⟨x, hx, rfl⟩⟩
    exact ⟨m, fun u ↦ (hex u).choose, fun u ↦ (hex u).choose_spec⟩

/-- **Pointed Simplicial Approximation Theorem.** Given a finite vertex type `ι` and a continuous
map `f : C(|K|, |L|)` sending `vertex K v₀` to `vertex L w₀`, there exist `m : ℕ` and a vertex map
`ψ : sd^m K → L` fixing the base vertex (`ψ (iteratedSingletonVertex K m v₀) = w₀`) and satisfying
`IsStarApproximation (f ∘ homeo) ψ` (inducing a pointed homotopy relative to the base vertex). -/
theorem exists_pointed_simplicialApproximation {ι : Type u} {κ : Type v} [Finite ι]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (f : C(Realization K, Realization L)) {v₀ : ι} {w₀ : κ}
    (hf₀ : f (vertex K v₀) = vertex L w₀) :
    ∃ (m : ℕ) (ψ : iteratedSubdivisionVertex K m → κ),
      ψ (iteratedSingletonVertex K m v₀) = w₀ ∧
        IsStarApproximation
          (f.comp (iteratedBarycentricSubdivisionHomeomorph K m :
            C(Realization (iteratedBarycentricSubdivision K m), Realization K))) ψ := by
  obtain ⟨m, ψ, hψ⟩ := exists_simplicialApproximation f
  refine ⟨m, ψ, hψ.apply_eq_of_map_vertex ?_, hψ⟩
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    iteratedBarycentricSubdivisionHomeomorph_vertex, hf₀]

end MeshAndApproximation

end Papers.arxiv_2208_06645
end
end
