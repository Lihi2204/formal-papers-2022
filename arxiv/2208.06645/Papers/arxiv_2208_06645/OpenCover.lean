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

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Open Covers and Pointed Open Covers

Foundational carriers for open covers and pointed open covers of a topological space `X` from
Section 2.2 of Aceti–Brazas (`arXiv:2208.06645v2`), avoiding universe-level bumps by bundling
subsets of `TopologicalSpace.Opens X`. Empty open sets are permitted as members of an open cover so
that continuous pullbacks `𝒰.comap f` and pairwise intersection covers `𝒰₁.inter 𝒰₂` are defined
unconditionally.

## Main declarations

- `Papers.arxiv_2208_06645.OpenCover`: an open cover of `X`, bundled as a collection of
  `TopologicalSpace.Opens X` covering every point of `X`, equipped with
  `SetLike (OpenCover X) (Opens X)`.
- `Papers.arxiv_2208_06645.OpenCover.Refines`: `𝒱.Refines 𝒰` (`𝒰 ≼ 𝒱`), meaning every `V ∈ 𝒱` is
  contained in some `U ∈ 𝒰`.
- `Papers.arxiv_2208_06645.OpenCover.univ`, `Papers.arxiv_2208_06645.OpenCover.inter`,
  `Papers.arxiv_2208_06645.OpenCover.comap`, `Papers.arxiv_2208_06645.OpenCover.ofIndexed`,
  `Papers.arxiv_2208_06645.OpenCover.toPointed`: trivial cover, common refinement by binary
  intersections, pullback along a continuous map, cover from an indexed open family, and pointing a
  cover at a member containing `x₀`.
- `Papers.arxiv_2208_06645.PointedOpenCover`: a pointed open cover `(𝒰, U₀)` of `(X, x₀)` with
  `U₀ ∈ 𝒰` and `x₀ ∈ U₀`, together with pointed refinement, binary intersection, and pullback.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 2.2, lines 241–243): open covers `O(X)`, refinement `𝒰 ≼ 𝒱`, pointed open covers
  `(𝒰, U₀) ∈ O(X, x₀)`, and pointed refinement `(𝒰, U₀) ≼ (𝒱, V₀)`.

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace

universe u v w

namespace Papers.arxiv_2208_06645

/-! ### Unpointed open covers -/

/-- An open cover of a topological space `X`, bundled as a set of open subsets whose union is `X`.
Empty open sets may belong to `sets`, allowing unconditional pullbacks and intersections. -/
structure OpenCover (X : Type u) [TopologicalSpace X] : Type u where
  /-- The underlying set of open subsets in the cover. -/
  sets : Set (Opens X)
  /-- Every point of `X` belongs to at least one member of `sets`. -/
  exists_mem : ∀ x : X, ∃ U ∈ sets, x ∈ U

namespace OpenCover

section Univ

/-- The indiscrete one-set open cover `{⊤}` of `X`. -/
def univ (X : Type u) [TopologicalSpace X] : OpenCover X where
  sets := {⊤}
  exists_mem _ := ⟨⊤, mem_singleton ⊤, trivial⟩

end Univ

section Basic

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

/-- Membership of open sets in an open cover `𝒰`. -/
instance instSetLike : SetLike (OpenCover X) (Opens X) where
  coe := OpenCover.sets
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[simp]
theorem mem_sets {𝒰 : OpenCover X} {U : Opens X} : U ∈ 𝒰.sets ↔ U ∈ 𝒰 :=
  Iff.rfl

@[simp]
theorem mem_mk {s : Set (Opens X)} {h} {U : Opens X} :
    U ∈ (⟨s, h⟩ : OpenCover X) ↔ U ∈ s :=
  Iff.rfl

@[ext]
theorem ext {𝒰₁ 𝒰₂ : OpenCover X} (h : ∀ U : Opens X, U ∈ 𝒰₁ ↔ U ∈ 𝒰₂) : 𝒰₁ = 𝒰₂ :=
  SetLike.ext h

/-- The union of all members of an open cover is `Set.univ`. -/
@[simp]
theorem iUnion_eq_univ (𝒰 : OpenCover X) : (⋃ U ∈ 𝒰, (U : Set X)) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨U, hU, hx⟩ := 𝒰.exists_mem x
  exact mem_iUnion₂.mpr ⟨U, hU, hx⟩

/-- `𝒱.Refines 𝒰` (`𝒰 ≼ 𝒱`) means every `V ∈ 𝒱` is a subset of some `U ∈ 𝒰`. -/
def Refines (𝒱 𝒰 : OpenCover X) : Prop :=
  ∀ ⦃V : Opens X⦄, V ∈ 𝒱 → ∃ U ∈ 𝒰, (V : Set X) ⊆ U

theorem refines_def (𝒱 𝒰 : OpenCover X) :
    𝒱.Refines 𝒰 = ∀ ⦃V : Opens X⦄, V ∈ 𝒱 → ∃ U ∈ 𝒰, (V : Set X) ⊆ U := by
  rfl

@[refl]
theorem Refines.refl (𝒰 : OpenCover X) : 𝒰.Refines 𝒰 :=
  fun V hV ↦ ⟨V, hV, Subset.rfl⟩

theorem Refines.trans {𝒰 𝒱 𝒲 : OpenCover X} (h₁ : 𝒲.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰) :
    𝒲.Refines 𝒰 := by
  intro W hW
  obtain ⟨V, hV, hWV⟩ := h₁ hW
  obtain ⟨U, hU, hVU⟩ := h₂ hV
  exact ⟨U, hU, hWV.trans hVU⟩

/-- If `𝒰.sets ⊆ 𝒱.sets`, then `𝒰` refines `𝒱`. -/
theorem Refines.of_subset {𝒰 𝒱 : OpenCover X} (h : (𝒰 : Set (Opens X)) ⊆ 𝒱) : 𝒰.Refines 𝒱 :=
  fun U hU ↦ ⟨U, h hU, Subset.rfl⟩

@[simp]
theorem mem_univ_iff {U : Opens X} : U ∈ univ X ↔ U = ⊤ :=
  Iff.rfl

/-- Default open cover `{⊤}` of `X`. -/
instance instInhabited : Inhabited (OpenCover X) :=
  ⟨univ X⟩

/-- Every open cover refines `OpenCover.univ X`. -/
theorem refines_univ (𝒰 : OpenCover X) : 𝒰.Refines (univ X) :=
  fun _ _ ↦ ⟨⊤, rfl, subset_univ _⟩

/-- The pairwise-intersection open cover `{U₁ ⊓ U₂ | U₁ ∈ 𝒰₁, U₂ ∈ 𝒰₂}` refining both covers. -/
def inter (𝒰₁ 𝒰₂ : OpenCover X) : OpenCover X where
  sets := {W | ∃ U₁ ∈ 𝒰₁, ∃ U₂ ∈ 𝒰₂, W = U₁ ⊓ U₂}
  exists_mem x := by
    obtain ⟨U₁, hU₁, hx₁⟩ := 𝒰₁.exists_mem x
    obtain ⟨U₂, hU₂, hx₂⟩ := 𝒰₂.exists_mem x
    exact ⟨U₁ ⊓ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, hx₁, hx₂⟩

@[simp]
theorem mem_inter_iff {𝒰₁ 𝒰₂ : OpenCover X} {W : Opens X} :
    W ∈ 𝒰₁.inter 𝒰₂ ↔ ∃ U₁ ∈ 𝒰₁, ∃ U₂ ∈ 𝒰₂, W = U₁ ⊓ U₂ :=
  Iff.rfl

theorem inter_refines_left (𝒰₁ 𝒰₂ : OpenCover X) : (𝒰₁.inter 𝒰₂).Refines 𝒰₁ := by
  rintro _ ⟨U₁, hU₁, U₂, -, rfl⟩
  exact ⟨U₁, hU₁, inter_subset_left⟩

theorem inter_refines_right (𝒰₁ 𝒰₂ : OpenCover X) : (𝒰₁.inter 𝒰₂).Refines 𝒰₂ := by
  rintro _ ⟨U₁, -, U₂, hU₂, rfl⟩
  exact ⟨U₂, hU₂, inter_subset_right⟩

theorem refines_inter {𝒲 𝒰₁ 𝒰₂ : OpenCover X} (h₁ : 𝒲.Refines 𝒰₁) (h₂ : 𝒲.Refines 𝒰₂) :
    𝒲.Refines (𝒰₁.inter 𝒰₂) := by
  intro W hW
  obtain ⟨U₁, hU₁, hWU₁⟩ := h₁ hW
  obtain ⟨U₂, hU₂, hWU₂⟩ := h₂ hW
  exact ⟨U₁ ⊓ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, subset_inter hWU₁ hWU₂⟩

/-- Pullback open cover `f⁻¹(𝒱) = {V.comap f | V ∈ 𝒱}` along a continuous map `f : C(X, Y)`. -/
def comap (f : C(X, Y)) (𝒱 : OpenCover Y) : OpenCover X where
  sets := (Opens.comap f) '' 𝒱.sets
  exists_mem x := by
    obtain ⟨V, hV, hfx⟩ := 𝒱.exists_mem (f x)
    exact ⟨V.comap f, mem_image_of_mem _ hV, hfx⟩

@[simp]
theorem mem_comap_iff {f : C(X, Y)} {𝒱 : OpenCover Y} {U : Opens X} :
    U ∈ 𝒱.comap f ↔ ∃ V ∈ 𝒱, V.comap f = U :=
  Iff.rfl

@[simp]
theorem comap_id (𝒰 : OpenCover X) : 𝒰.comap (ContinuousMap.id X) = 𝒰 := by
  ext U
  simp

theorem comap_comp (g : C(Y, Z)) (f : C(X, Y)) (𝒲 : OpenCover Z) :
    𝒲.comap (g.comp f) = (𝒲.comap g).comap f := by
  ext U
  simp only [mem_comap_iff]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨W.comap g, ⟨W, hW, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, rfl⟩

theorem comap_mono (f : C(X, Y)) {𝒱₁ 𝒱₂ : OpenCover Y} (h : 𝒱₂.Refines 𝒱₁) :
    (𝒱₂.comap f).Refines (𝒱₁.comap f) := by
  rintro _ ⟨V₂, hV₂, rfl⟩
  obtain ⟨V₁, hV₁, hsub⟩ := h hV₂
  exact ⟨V₁.comap f, ⟨V₁, hV₁, rfl⟩, preimage_mono hsub⟩

/-- Construct an `OpenCover X` from an indexed covering family `U : ι → Opens X`. -/
def ofIndexed {ι : Type*} (U : ι → Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i) : OpenCover X where
  sets := range U
  exists_mem x := by
    obtain ⟨i, hi⟩ := hU x
    exact ⟨U i, mem_range_self i, hi⟩

@[simp]
theorem mem_ofIndexed_iff {ι : Type*} {U : ι → Opens X} {hU : ∀ x : X, ∃ i, x ∈ U i}
    {V : Opens X} : V ∈ ofIndexed U hU ↔ ∃ i, U i = V :=
  Iff.rfl

end Basic

end OpenCover

/-! ### Pointed open covers -/

/-- A pointed open cover `(𝒰, U₀)` of a pointed space `(X, x₀)`, consisting of an open cover `𝒰`
together with a distinguished member `baseSet ∈ 𝒰` containing `x₀`. -/
structure PointedOpenCover (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u
    extends OpenCover X where
  /-- The distinguished open set `U₀ ∈ 𝒰` containing the basepoint `x₀`. -/
  baseSet : Opens X
  /-- Membership of the distinguished open set in the cover. -/
  baseSet_mem : baseSet ∈ toOpenCover
  /-- The basepoint belongs to the distinguished open set. -/
  basepoint_mem : x₀ ∈ baseSet

/-- Equip an open cover `𝒰` with a chosen member `U₀ ∈ 𝒰` containing `x₀`. -/
def OpenCover.toPointed {X : Type u} [TopologicalSpace X] (𝒰 : OpenCover X) (x₀ : X) {U₀ : Opens X}
    (hU₀ : U₀ ∈ 𝒰) (hx₀ : x₀ ∈ U₀) : PointedOpenCover X x₀ where
  toOpenCover := 𝒰
  baseSet := U₀
  baseSet_mem := hU₀
  basepoint_mem := hx₀

namespace PointedOpenCover

section Univ

/-- The indiscrete pointed open cover `({⊤}, ⊤)` of `(X, x₀)`. -/
def univ (X : Type u) [TopologicalSpace X] (x₀ : X) : PointedOpenCover X x₀ where
  toOpenCover := OpenCover.univ X
  baseSet := ⊤
  baseSet_mem := rfl
  basepoint_mem := trivial

end Univ

section Basic

variable {X : Type u} [TopologicalSpace X] {x₀ : X}
  {Y : Type v} [TopologicalSpace Y] {y₀ : Y}

/-- Membership of open sets in the underlying open cover of a pointed open cover. -/
instance instMembership : Membership (Opens X) (PointedOpenCover X x₀) where
  mem 𝒰 U := U ∈ 𝒰.toOpenCover

@[simp]
theorem mem_toOpenCover {𝒰 : PointedOpenCover X x₀} {U : Opens X} :
    U ∈ 𝒰.toOpenCover ↔ U ∈ 𝒰 :=
  Iff.rfl

@[ext]
theorem ext {𝒰₁ 𝒰₂ : PointedOpenCover X x₀} (hcov : 𝒰₁.toOpenCover = 𝒰₂.toOpenCover)
    (hbase : 𝒰₁.baseSet = 𝒰₂.baseSet) : 𝒰₁ = 𝒰₂ := by
  cases 𝒰₁
  cases 𝒰₂
  cases hcov
  cases hbase
  rfl

/-- `𝒱.Refines 𝒰` (`(𝒰, U₀) ≼ (𝒱, V₀)`) means `𝒱` refines `𝒰` as open covers and `V₀ ⊆ U₀`. -/
def Refines (𝒱 𝒰 : PointedOpenCover X x₀) : Prop :=
  𝒱.toOpenCover.Refines 𝒰.toOpenCover ∧ (𝒱.baseSet : Set X) ⊆ 𝒰.baseSet

theorem refines_def (𝒱 𝒰 : PointedOpenCover X x₀) :
    𝒱.Refines 𝒰 = (𝒱.toOpenCover.Refines 𝒰.toOpenCover ∧ (𝒱.baseSet : Set X) ⊆ 𝒰.baseSet) := by
  rfl

@[refl]
theorem Refines.refl (𝒰 : PointedOpenCover X x₀) : 𝒰.Refines 𝒰 :=
  ⟨OpenCover.Refines.refl _, Subset.rfl⟩

theorem Refines.trans {𝒰 𝒱 𝒲 : PointedOpenCover X x₀}
    (h₁ : 𝒲.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰) : 𝒲.Refines 𝒰 :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Default pointed open cover `({⊤}, ⊤)` of `(X, x₀)`. -/
instance instInhabited : Inhabited (PointedOpenCover X x₀) :=
  ⟨univ X x₀⟩

theorem refines_univ (𝒰 : PointedOpenCover X x₀) : 𝒰.Refines (univ X x₀) :=
  ⟨𝒰.toOpenCover.refines_univ, subset_univ _⟩

/-- Common pointed refinement `(𝒰₁ ⊓ 𝒰₂, U₁ ⊓ U₂)` of two pointed open covers of `(X, x₀)`. -/
def inter (𝒰₁ 𝒰₂ : PointedOpenCover X x₀) : PointedOpenCover X x₀ where
  toOpenCover := 𝒰₁.toOpenCover.inter 𝒰₂.toOpenCover
  baseSet := 𝒰₁.baseSet ⊓ 𝒰₂.baseSet
  baseSet_mem := ⟨𝒰₁.baseSet, 𝒰₁.baseSet_mem, 𝒰₂.baseSet, 𝒰₂.baseSet_mem, rfl⟩
  basepoint_mem := ⟨𝒰₁.basepoint_mem, 𝒰₂.basepoint_mem⟩

theorem inter_refines_left (𝒰₁ 𝒰₂ : PointedOpenCover X x₀) : (𝒰₁.inter 𝒰₂).Refines 𝒰₁ :=
  ⟨OpenCover.inter_refines_left _ _, inter_subset_left⟩

theorem inter_refines_right (𝒰₁ 𝒰₂ : PointedOpenCover X x₀) : (𝒰₁.inter 𝒰₂).Refines 𝒰₂ :=
  ⟨OpenCover.inter_refines_right _ _, inter_subset_right⟩

theorem refines_inter {𝒲 𝒰₁ 𝒰₂ : PointedOpenCover X x₀}
    (h₁ : 𝒲.Refines 𝒰₁) (h₂ : 𝒲.Refines 𝒰₂) : 𝒲.Refines (𝒰₁.inter 𝒰₂) :=
  ⟨OpenCover.refines_inter h₁.1 h₂.1, subset_inter h₁.2 h₂.2⟩

/-- Pullback of a pointed open cover along a based continuous map `f : (X, x₀) → (Y, y₀)`. -/
def comap (f : C(X, Y)) (hf : f x₀ = y₀) (𝒱 : PointedOpenCover Y y₀) : PointedOpenCover X x₀ where
  toOpenCover := 𝒱.toOpenCover.comap f
  baseSet := 𝒱.baseSet.comap f
  baseSet_mem := mem_image_of_mem _ 𝒱.baseSet_mem
  basepoint_mem := by
    change f x₀ ∈ 𝒱.baseSet
    rw [hf]
    exact 𝒱.basepoint_mem

theorem comap_mono (f : C(X, Y)) (hf : f x₀ = y₀) {𝒱₁ 𝒱₂ : PointedOpenCover Y y₀}
    (h : 𝒱₂.Refines 𝒱₁) : (𝒱₂.comap f hf).Refines (𝒱₁.comap f hf) :=
  ⟨OpenCover.comap_mono f h.1, preimage_mono h.2⟩

end Basic

end PointedOpenCover

end Papers.arxiv_2208_06645
