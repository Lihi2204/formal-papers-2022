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

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.NoetherianSpace
public import Papers.arxiv_2208_06645.OpenCover
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere

import PaperLib.Topology.Compactness.Michael
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball

/-!
# Open-Cover Stars, Star Refinements, Stone's Paracompactness Lemma, and $LC^n$ Spaces

First part of Section 4 ("Recursive Extension Lemmas") of Aceti–Brazas (`arXiv:2208.06645v2`):
open-cover stars $\mathrm{St}(A, \mathcal{U})$, barycentric-star refinements
($\mathcal{V} \succeq_* \mathcal{U}$), star refinements ($\mathcal{V} \succeq_{**} \mathcal{U}$),
Stone's barycentric-star characterization of paracompactness, bundled subcomplex realization
inclusions, and local $n$-connectedness ($LC^n$, `n : ℕ∞`).

Aceti–Brazas explicitly adopt Willard's convention (Section 4, line 374), under which paracompact
spaces are Hausdorff; on `[T1Space X]`,
`paracompactSpace_and_t2Space_iff_forall_exists_isBarycentricStarRefinement` matches Stone's
characterization verbatim, while on `[RegularSpace X]`,
`paracompactSpace_iff_forall_exists_isBarycentricStarRefinement` characterizes Mathlib's
separation-free `ParacompactSpace X` directly. As a convention comparison, `CofiniteNat` (`ℕ` with
the cofinite topology) is $T_1$, compact, and separation-free paracompact, yet non-Hausdorff and
fails universal barycentric-star refinement.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2208_06645`:

- `OpenCover.star`, `OpenCover.IsBarycentricStarRefinement`, `OpenCover.IsStarRefinement`:
  open-cover stars $\mathrm{St}(A, \mathcal{U})$, barycentric-star refinements
  ($\mathcal{V} \succeq_* \mathcal{U}$), and star refinements
  ($\mathcal{V} \succeq_{**} \mathcal{U}$).
- `paracompactSpace_iff_forall_exists_isBarycentricStarRefinement`,
  `paracompactSpace_and_t2Space_iff_forall_exists_isBarycentricStarRefinement`,
  `OpenCover.exists_isBarycentricStarRefinement`, `OpenCover.exists_isStarRefinement`: Stone's
  barycentric-star characterization of paracompactness and existence of star refinements on
  paracompact Hausdorff spaces.
- `CofiniteNat`, `t1Space_cofiniteNat`, `compactSpace_cofiniteNat`, `paracompactSpace_cofiniteNat`,
  `not_t2Space_cofiniteNat`, `not_forall_exists_isBarycentricStarRefinement_cofiniteNat`:
  convention-comparison sharpness witness comparing Willard's Hausdorff-included paracompactness
  with separation-free `ParacompactSpace`.
- `realizationMap_vertex`, `realizationContinuousMap`: bundled continuous realization inclusions
  `C(|K|, |L|)` for subcomplexes `K ≤ L`.
- `IsLCAt`, `IsLC`, `IsLCAt.mono`, `IsLC.mono`, `isLCAt_iff_isOpen`,
  `isLC_zero_iff_locallyPathConnectedSpace`, `isLC_top_of_locallyContractibleSpace`,
  `isLC_top_of_locallyContractible`: pointwise and global local $n$-connectedness ($LC^n$,
  `n : ℕ∞`).

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 4): cover stars $\mathrm{St}(A, \mathcal{U})$ and monotonicity (line 374), Definition 4.1
  (lines 376–384), Lemma 4.2 (, lines 386–388), and Definition 4.3
  (lines 390–392).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology

universe u v w

namespace Papers.arxiv_2208_06645

/-! ### Open-cover stars and star refinements -/

namespace OpenCover

section Star

variable {X : Type u} [TopologicalSpace X]

/-- Every member of a refining open cover `𝒱` is contained in some member of `𝒰`. -/
theorem Refines.exists_subset {𝒱 𝒰 : OpenCover X} (h : 𝒱.Refines 𝒰) {V : Opens X} (hV : V ∈ 𝒱) :
    ∃ U ∈ 𝒰, (V : Set X) ⊆ U :=
  Eq.mp (refines_def 𝒱 𝒰) h hV

/-- The star $\mathrm{St}(A, \mathcal{U})$ of `A ⊆ X` with respect to an open cover `𝒰`. -/
def star (𝒰 : OpenCover X) (A : Set X) : Set X :=
  ⋃ U ∈ 𝒰, ⋃ (_ : (A ∩ U).Nonempty), (U : Set X)

theorem star_def (𝒰 : OpenCover X) (A : Set X) :
    𝒰.star A = ⋃ U ∈ 𝒰, ⋃ (_ : (A ∩ U).Nonempty), (U : Set X) := by rfl

@[simp]
theorem mem_star_iff {𝒰 : OpenCover X} {A : Set X} {x : X} :
    x ∈ 𝒰.star A ↔ ∃ U ∈ 𝒰, (A ∩ U).Nonempty ∧ x ∈ U := by
  simp only [star_def, mem_iUnion, SetLike.mem_coe, exists_prop]

/-- Every open-cover star `𝒰.star A` is open in `X`. -/
theorem isOpen_star (𝒰 : OpenCover X) (A : Set X) : IsOpen (𝒰.star A) :=
  isOpen_biUnion fun U _ ↦ isOpen_iUnion fun _ ↦ U.2

/-- Every subset `A` of `X` is contained in its star `𝒰.star A`. -/
theorem subset_star (𝒰 : OpenCover X) (A : Set X) : A ⊆ 𝒰.star A := fun x hx ↦ by
  obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
  exact mem_star_iff.mpr ⟨U, hU, ⟨x, hx, hxU⟩, hxU⟩

/-- If `U ∈ 𝒰` meets `A`, then `U` is contained in `𝒰.star A`. -/
theorem subset_star_of_mem {𝒰 : OpenCover X} {A : Set X} {U : Opens X}
    (hU : U ∈ 𝒰) (hne : (A ∩ U).Nonempty) : (U : Set X) ⊆ 𝒰.star A :=
  fun _ hx ↦ mem_star_iff.mpr ⟨U, hU, hne, hx⟩

/-- Open-cover stars are monotone in the subset `A`. -/
theorem star_mono_set (𝒰 : OpenCover X) {A B : Set X} (hAB : A ⊆ B) :
    𝒰.star A ⊆ 𝒰.star B := fun _ hx ↦ by
  obtain ⟨U, hU, hne, hxU⟩ := mem_star_iff.mp hx
  exact mem_star_iff.mpr ⟨U, hU, hne.mono (inter_subset_inter_left _ hAB), hxU⟩

/-- Open-cover stars are monotone with respect to open-cover refinement. -/
theorem star_mono_cover {𝒰 𝒱 : OpenCover X} (h : 𝒱.Refines 𝒰) (A : Set X) :
    𝒱.star A ⊆ 𝒰.star A := fun _ hx ↦ by
  obtain ⟨V, hV, hne, hxV⟩ := mem_star_iff.mp hx
  obtain ⟨U, hU, hVU⟩ := h.exists_subset hV
  exact mem_star_iff.mpr ⟨U, hU, hne.mono (inter_subset_inter_right _ hVU), hVU hxV⟩

/-- Membership in `𝒰.star {x}` means sharing some cover member `U ∈ 𝒰` with `x`. -/
theorem mem_star_singleton_iff {𝒰 : OpenCover X} {x y : X} :
    y ∈ 𝒰.star {x} ↔ ∃ U ∈ 𝒰, x ∈ U ∧ y ∈ U :=
  mem_star_iff.trans <| exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ by simp [singleton_inter_nonempty]

/-- Point-star membership is symmetric: `y ∈ 𝒰.star {x} ↔ x ∈ 𝒰.star {y}`. -/
theorem mem_star_singleton_comm {𝒰 : OpenCover X} {x y : X} :
    y ∈ 𝒰.star {x} ↔ x ∈ 𝒰.star {y} :=
  mem_star_singleton_iff.trans <| (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm).trans
    mem_star_singleton_iff.symm

/-- Every point `x : X` belongs to `𝒰.star {x}`. -/
theorem mem_star_singleton_self (𝒰 : OpenCover X) (x : X) : x ∈ 𝒰.star {x} :=
  𝒰.subset_star {x} (mem_singleton x)

/-- Any member `U ∈ 𝒰` containing `x` is contained in `𝒰.star {x}`. -/
theorem subset_star_singleton_of_mem {𝒰 : OpenCover X} {U : Opens X} {x : X}
    (hU : U ∈ 𝒰) (hx : x ∈ U) : (U : Set X) ⊆ 𝒰.star {x} :=
  fun _ hy ↦ mem_star_singleton_iff.mpr ⟨U, hU, hx, hy⟩

/-- `𝒱` is a *barycentric-star refinement* of `𝒰` ($\mathcal{V} \succeq_* \mathcal{U}$) if `𝒱`
refines `𝒰` and every point star `𝒱.star {x}` lies in some `U ∈ 𝒰`. -/
def IsBarycentricStarRefinement (𝒱 𝒰 : OpenCover X) : Prop :=
  𝒱.Refines 𝒰 ∧ ∀ x : X, ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U

theorem isBarycentricStarRefinement_def (𝒱 𝒰 : OpenCover X) :
    𝒱.IsBarycentricStarRefinement 𝒰 = (𝒱.Refines 𝒰 ∧ ∀ x : X, ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U) := by rfl

theorem isBarycentricStarRefinement_iff {𝒱 𝒰 : OpenCover X} :
    𝒱.IsBarycentricStarRefinement 𝒰 ↔ 𝒱.Refines 𝒰 ∧ ∀ x : X, ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U := by rfl

/-- Every barycentric-star refinement is an open-cover refinement. -/
theorem IsBarycentricStarRefinement.refines {𝒱 𝒰 : OpenCover X}
    (h : 𝒱.IsBarycentricStarRefinement 𝒰) : 𝒱.Refines 𝒰 := h.1

/-- Every point star of a barycentric-star refinement lies in a member of `𝒰`. -/
theorem IsBarycentricStarRefinement.exists_star_singleton_subset {𝒱 𝒰 : OpenCover X}
    (h : 𝒱.IsBarycentricStarRefinement 𝒰) (x : X) : ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U := h.2 x

/-- Barycentric-star refinement is transitive. -/
theorem IsBarycentricStarRefinement.trans {𝒰 𝒱 𝒲 : OpenCover X}
    (hWV : 𝒲.IsBarycentricStarRefinement 𝒱) (hVU : 𝒱.IsBarycentricStarRefinement 𝒰) :
    𝒲.IsBarycentricStarRefinement 𝒰 := by
  refine ⟨hWV.refines.trans hVU.refines, fun x ↦ ?_⟩
  obtain ⟨U, hU, hUx⟩ := hVU.2 x
  exact ⟨U, hU, (star_mono_cover hWV.refines {x}).trans hUx⟩

/-- On a nonempty space `X`, `𝒱.IsBarycentricStarRefinement 𝒰` reduces to the pointwise star
condition. -/
theorem isBarycentricStarRefinement_iff_forall_point [Nonempty X] {𝒱 𝒰 : OpenCover X} :
    𝒱.IsBarycentricStarRefinement 𝒰 ↔ ∀ x : X, ∃ U ∈ 𝒰, 𝒱.star {x} ⊆ U := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [refines_def]
  intro V hV
  rcases (V : Set X).eq_empty_or_nonempty with hemp | ⟨x, hxV⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨U, hU, -⟩ := h x₀
    exact ⟨U, hU, hemp ▸ empty_subset _⟩
  · obtain ⟨U, hU, hsub⟩ := h x
    exact ⟨U, hU, (subset_star_singleton_of_mem hV hxV).trans hsub⟩

/-- `𝒱` is a *star refinement* of `𝒰` ($\mathcal{V} \succeq_{**} \mathcal{U}$) if every member star
`𝒱.star V` (`V ∈ 𝒱`) lies in some `U ∈ 𝒰`. -/
def IsStarRefinement (𝒱 𝒰 : OpenCover X) : Prop :=
  ∀ ⦃V : Opens X⦄, V ∈ 𝒱 → ∃ U ∈ 𝒰, 𝒱.star V ⊆ U

theorem isStarRefinement_def (𝒱 𝒰 : OpenCover X) :
    𝒱.IsStarRefinement 𝒰 = ∀ ⦃V : Opens X⦄, V ∈ 𝒱 → ∃ U ∈ 𝒰, 𝒱.star V ⊆ U := by rfl

theorem isStarRefinement_iff {𝒱 𝒰 : OpenCover X} :
    𝒱.IsStarRefinement 𝒰 ↔ ∀ ⦃V : Opens X⦄, V ∈ 𝒱 → ∃ U ∈ 𝒰, 𝒱.star V ⊆ U := by rfl

/-- Every star refinement is an open-cover refinement. -/
theorem IsStarRefinement.refines {𝒱 𝒰 : OpenCover X} (h : 𝒱.IsStarRefinement 𝒰) :
    𝒱.Refines 𝒰 := by
  rw [refines_def]
  intro V hV
  obtain ⟨U, hU, hsub⟩ := h hV
  exact ⟨U, hU, (𝒱.subset_star V).trans hsub⟩

/-- Every star refinement is unconditionally a barycentric-star refinement. -/
theorem IsStarRefinement.isBarycentricStarRefinement {𝒱 𝒰 : OpenCover X}
    (h : 𝒱.IsStarRefinement 𝒰) : 𝒱.IsBarycentricStarRefinement 𝒰 := by
  refine ⟨h.refines, fun x ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := 𝒱.exists_mem x
  obtain ⟨U, hU, hsub⟩ := h hV
  exact ⟨U, hU, (𝒱.star_mono_set (singleton_subset_iff.mpr hxV)).trans hsub⟩

/-- Composing two barycentric-star refinements yields a star refinement. -/
theorem IsBarycentricStarRefinement.isStarRefinement_trans {𝒰 𝒱 𝒲 : OpenCover X}
    (hWV : 𝒲.IsBarycentricStarRefinement 𝒱) (hVU : 𝒱.IsBarycentricStarRefinement 𝒰) :
    𝒲.IsStarRefinement 𝒰 := fun W hW ↦ by
  rcases (W : Set X).eq_empty_or_nonempty with hemp | ⟨x, hxW⟩
  · obtain ⟨U, hU, -⟩ := (hWV.refines.trans hVU.refines).exists_subset hW
    refine ⟨U, hU, fun z hz ↦ ?_⟩
    obtain ⟨W', -, hne, -⟩ := mem_star_iff.mp hz
    rw [hemp, empty_inter] at hne
    exact absurd hne not_nonempty_empty
  · obtain ⟨U, hU, hUx⟩ := hVU.2 x
    refine ⟨U, hU, fun z hz ↦ hUx ?_⟩
    obtain ⟨W', hW', ⟨y, hyW, hyW'⟩, hzW'⟩ := mem_star_iff.mp hz
    obtain ⟨V, hV, hVy⟩ := hWV.2 y
    exact mem_star_singleton_iff.mpr ⟨V, hV,
      hVy (mem_star_singleton_iff.mpr ⟨W, hW, hyW, hxW⟩),
      hVy (mem_star_singleton_iff.mpr ⟨W', hW', hyW', hzW'⟩)⟩

end Star

end OpenCover

/-! ### Stone's barycentric-star characterization of paracompactness -/

section StoneParacompact

variable {X : Type u} [TopologicalSpace X]

private theorem exists_isBarycentricStarRefinement_of_regular_paracompact
    [RegularSpace X] [ParacompactSpace X] (𝒰 : OpenCover X) :
    ∃ 𝒱 : OpenCover X, 𝒱.IsBarycentricStarRefinement 𝒰 := by
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · exact ⟨𝒰, OpenCover.Refines.refl 𝒰, fun x ↦ isEmptyElim x⟩
  · let α := {U : Opens X // U ∈ 𝒰}
    have hUcov : (⋃ a : α, (a.1 : Set X)) = univ := iUnion_eq_univ_iff.mpr fun x ↦ by
      obtain ⟨U, hU, hxU⟩ := 𝒰.exists_mem x
      exact ⟨⟨U, hU⟩, hxU⟩
    obtain ⟨β, F, hFc, hFcov, hFlf, hFref⟩ :=
      (paracompactSpace_iff_closed_locallyFinite_refinement (X := X)).mp ‹ParacompactSpace X›
        α (fun a ↦ (a.1 : Set X)) (fun a ↦ a.1.2) hUcov
    choose ξ hξ using hFref
    have hexO : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ {b : β | (F b ∩ O).Nonempty}.Finite :=
      fun x ↦ by
        obtain ⟨N, hNx, hNfin⟩ := hFlf x
        obtain ⟨O, hON, hOo, hxO⟩ := mem_nhds_iff.mp hNx
        exact ⟨O, hOo, hxO, hNfin.subset fun b ⟨y, hyF, hyO⟩ ↦ ⟨y, hyF, hON hyO⟩⟩
    choose U₀ hU₀o hxU₀ hS₀fin using hexO
    let S₁ : X → Set β := fun x ↦ {b : β | (F b ∩ U₀ x).Nonempty ∧ x ∉ F b}
    let B : X → Set β := fun x ↦ {b : β | x ∈ F b}
    have hS₁fin : ∀ x : X, (S₁ x).Finite := fun x ↦ (hS₀fin x).subset fun _ hb ↦ hb.1
    have hBfin : ∀ x : X, (B x).Finite := fun x ↦
      (hS₀fin x).subset fun _ hbx ↦ ⟨x, hbx, hxU₀ x⟩
    let V : X → Opens X := fun x ↦
      ⟨U₀ x ∩ (⋂ b ∈ S₁ x, (F b)ᶜ) ∩ (⋂ b ∈ B x, ((ξ b).1 : Set X)),
        ((hU₀o x).inter ((hS₁fin x).isOpen_biInter fun b _ ↦ (hFc b).isOpen_compl)).inter
          ((hBfin x).isOpen_biInter fun b _ ↦ (ξ b).1.2)⟩
    have hxV : ∀ x : X, x ∈ V x := fun x ↦
      ⟨⟨hxU₀ x, mem_iInter₂.mpr fun _ hb ↦ hb.2⟩, mem_iInter₂.mpr fun b hb ↦ hξ b hb⟩
    let 𝒱 : OpenCover X := OpenCover.ofIndexed V fun x ↦ ⟨x, hxV x⟩
    refine ⟨𝒱, OpenCover.isBarycentricStarRefinement_iff_forall_point.mpr fun z ↦ ?_⟩
    obtain ⟨b₀, hzb₀⟩ := iUnion_eq_univ_iff.mp hFcov z
    refine ⟨(ξ b₀).1, (ξ b₀).2, fun y hy ↦ ?_⟩
    obtain ⟨W, hW, hzW, hyW⟩ := OpenCover.mem_star_singleton_iff.mp hy
    obtain ⟨x, rfl⟩ := OpenCover.mem_ofIndexed_iff.mp hW
    have hxb₀ : x ∈ F b₀ := by
      by_contra hxnot
      exact (mem_iInter₂.mp hzW.1.2 b₀ ⟨⟨z, hzb₀, hzW.1.1⟩, hxnot⟩) hzb₀
    exact mem_iInter₂.mp hyW.2 b₀ hxb₀

private theorem regularSpace_of_t1_barycentricStarRefinement [T1Space X]
    (href : ∀ 𝒰 : OpenCover X, ∃ 𝒱 : OpenCover X, 𝒱.IsBarycentricStarRefinement 𝒰) :
    RegularSpace X := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  obtain ⟨U₀, hU₀s, hU₀o, hxU₀⟩ := mem_nhds_iff.mp hs
  let fam : Bool → Opens X := Bool.rec ⟨U₀, hU₀o⟩ ⟨{x}ᶜ, isOpen_compl_singleton⟩
  have hcov : ∀ z : X, ∃ b : Bool, z ∈ fam b := fun z ↦ by
    by_cases hzx : z = x
    · exact ⟨false, hzx ▸ hxU₀⟩
    · exact ⟨true, hzx⟩
  let 𝒰 : OpenCover X := OpenCover.ofIndexed fam hcov
  obtain ⟨𝒱, hV⟩ := href 𝒰
  obtain ⟨𝒲, hW⟩ := href 𝒱
  have hstar : 𝒲.IsStarRefinement 𝒰 := hW.isStarRefinement_trans hV
  refine ⟨closure (𝒲.star {x}),
    mem_of_superset ((𝒲.isOpen_star {x}).mem_nhds (𝒲.mem_star_singleton_self x)) subset_closure,
    isClosed_closure, fun y hy ↦ hU₀s ?_⟩
  obtain ⟨W_y, hW_y, hyW_y⟩ := 𝒲.exists_mem y
  obtain ⟨z, hzW_y, hzstar⟩ := (mem_closure_iff.mp hy) W_y W_y.2 hyW_y
  obtain ⟨W_x, hW_x, hxW_x, hzW_x⟩ := OpenCover.mem_star_singleton_iff.mp hzstar
  obtain ⟨U, hU, hUsub⟩ := hstar hW_x
  have hxU : x ∈ U := hUsub (𝒲.subset_star W_x hxW_x)
  have hyU : y ∈ U := hUsub (OpenCover.subset_star_of_mem hW_y ⟨z, hzW_x, hzW_y⟩ hyW_y)
  obtain ⟨b, rfl⟩ := OpenCover.mem_ofIndexed_iff.mp hU
  cases b with
  | false => exact hyU
  | true => exact (hxU (mem_singleton x)).elim

private theorem paracompactSpace_of_regular_barycentricStarRefinement [RegularSpace X]
    (href : ∀ 𝒰 : OpenCover X, ∃ 𝒱 : OpenCover X, 𝒱.IsBarycentricStarRefinement 𝒰) :
    ParacompactSpace X := by
  have hexStar : ∀ 𝒰 : OpenCover X, ∃ 𝒲 : OpenCover X, 𝒲.IsStarRefinement 𝒰 := fun 𝒰 ↦ by
    obtain ⟨𝒱, hV⟩ := href 𝒰
    obtain ⟨𝒲, hW⟩ := href 𝒱
    exact ⟨𝒲, hW.isStarRefinement_trans hV⟩
  choose nextStar hnextStar using hexStar
  refine (paracompactSpace_iff_sigmaLocallyFinite_open_refinement (X := X)).mpr
    fun α U_fam hUo hUcov ↦ ?_
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · refine ⟨PEmpty.{u + 1}, fun b ↦ b.elim, fun b ↦ b.elim,
      eq_univ_iff_forall.mpr fun x ↦ isEmptyElim x,
      isSigmaLocallyFinite_of_countable _, fun b ↦ b.elim⟩
  · have hex_mem : ∀ x : X, ∃ a : α, x ∈ U_fam a := fun x ↦ iUnion_eq_univ_iff.mp hUcov x
    let 𝒰 : OpenCover X := OpenCover.ofIndexed (fun a : α ↦ ⟨U_fam a, hUo a⟩) hex_mem
    let I := {O : Opens X // O ∈ 𝒰}
    have hwf : WellFounded (WellOrderingRel (α := I)) := WellOrderingRel.isWellOrder.wf
    let 𝒲 : ℕ → OpenCover X := fun n ↦ Nat.rec 𝒰 (fun _ W ↦ nextStar W) n
    have hstar : ∀ n : ℕ, (𝒲 (n + 1)).IsStarRefinement (𝒲 n) := fun n ↦ hnextStar (𝒲 n)
    let V : ℕ → I → Set X := fun n i ↦ ⋃ (W ∈ 𝒲 n) (_ : (𝒲 n).star W ⊆ i.1), (W : Set X)
    have hV_sub : ∀ (n : ℕ) (i : I), V n i ⊆ i.1 := fun n i x hx ↦ by
      simp only [V, mem_iUnion, SetLike.mem_coe, exists_prop] at hx
      obtain ⟨W, _, hWi, hxW⟩ := hx
      exact hWi ((𝒲 n).subset_star W hxW)
    have hstar_V : ∀ (n : ℕ) (i : I), (𝒲 (n + 1)).star (V n i) ⊆ V (n + 1) i := by
      intro n i y hy
      obtain ⟨W₁, hW₁, ⟨z, hzV, hzW₁⟩, hyW₁⟩ := OpenCover.mem_star_iff.mp hy
      simp only [V, mem_iUnion, SetLike.mem_coe, exists_prop] at hzV ⊢
      obtain ⟨W₀, _, hW₀i, hzW₀⟩ := hzV
      obtain ⟨U₀, hU₀, hW₁U₀⟩ := hstar n hW₁
      have hzU₀ : z ∈ U₀ := hW₁U₀ ((𝒲 (n + 1)).subset_star W₁ hzW₁)
      exact ⟨W₁, hW₁,
        hW₁U₀.trans ((OpenCover.subset_star_of_mem hU₀ ⟨z, hzW₀, hzU₀⟩).trans hW₀i), hyW₁⟩
    let A : ℕ → I → Set X := fun n i ↦ V n i \ ⋃ (j : I) (_ : WellOrderingRel j i), V (n + 1) j
    let G : ℕ × I → Set X := fun p ↦ (𝒲 (p.1 + 3)).star (A p.1 p.2)
    have hG_sub : ∀ (n : ℕ) (i : I), G (n, i) ⊆ i.1 := fun n i ↦
      ((𝒲 (n + 3)).star_mono_set sdiff_subset).trans
        ((OpenCover.star_mono_cover ((hstar (n + 2)).refines.trans (hstar (n + 1)).refines)
          (V n i)).trans ((hstar_V n i).trans (hV_sub (n + 1) i)))
    have hG_lf : ∀ n : ℕ, LocallyFinite (fun i : I ↦ G (n, i)) := fun n z ↦ by
      obtain ⟨W_z, hW_z, hzW_z⟩ := (𝒲 (n + 3)).exists_mem z
      refine ⟨W_z, W_z.2.mem_nhds hzW_z, Set.Subsingleton.finite fun j hj i hi ↦ ?_⟩
      have hnot_lt : ∀ {p q : I}, (G (n, p) ∩ W_z).Nonempty → (G (n, q) ∩ W_z).Nonempty →
          ¬ WellOrderingRel p q := by
        intro p q ⟨y_p, hy_pG, hy_pWz⟩ ⟨y_q, hy_qG, hy_qWz⟩ hpq
        obtain ⟨W_p, hW_p, ⟨b, hbA, hbWp⟩, hy_pWp⟩ := OpenCover.mem_star_iff.mp hy_pG
        obtain ⟨W_q, hW_q, ⟨a, haA, haWq⟩, hy_qWq⟩ := OpenCover.mem_star_iff.mp hy_qG
        obtain ⟨U₂, hU₂, hU₂sub⟩ := hstar (n + 2) hW_p
        have hbU₂ : b ∈ U₂ := hU₂sub ((𝒲 (n + 3)).subset_star W_p hbWp)
        have hWzU₂ : (W_z : Set X) ⊆ U₂ :=
          (OpenCover.subset_star_of_mem hW_z ⟨y_p, hy_pWp, hy_pWz⟩).trans hU₂sub
        obtain ⟨U₂', hU₂', hWqU₂'⟩ := (hstar (n + 2)).refines.exists_subset hW_q
        have ha_star : a ∈ (𝒲 (n + 2)).star U₂ :=
          OpenCover.mem_star_iff.mpr ⟨U₂', hU₂', ⟨y_q, hWzU₂ hy_qWz, hWqU₂' hy_qWq⟩, hWqU₂' haWq⟩
        obtain ⟨U₁, hU₁, hU₁sub⟩ := hstar (n + 1) hU₂
        have haV : a ∈ V (n + 1) p := hstar_V n p (OpenCover.mem_star_iff.mpr
          ⟨U₁, hU₁, ⟨b, hbA.1, hU₁sub ((𝒲 (n + 2)).subset_star U₂ hbU₂)⟩, hU₁sub ha_star⟩)
        exact haA.2 (mem_iUnion₂.mpr ⟨p, hpq, haV⟩)
      rcases trichotomous_of WellOrderingRel j i with hlt | rfl | hgt
      · exact (hnot_lt hj hi hlt).elim
      · rfl
      · exact (hnot_lt hi hj hgt).elim
    refine ⟨ℕ × I, G, fun p ↦ (𝒲 (p.1 + 3)).isOpen_star _, ?_, ?_, fun p ↦ ?_⟩
    · refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
      obtain ⟨W₁, hW₁, hxW₁⟩ := (𝒲 1).exists_mem x
      obtain ⟨U₀, hU₀, hW₁U₀⟩ := hstar 0 hW₁
      let Sx : Set I := {i : I | ∃ n : ℕ, x ∈ V n i}
      have hne_set : Sx.Nonempty := ⟨⟨U₀, hU₀⟩, 1, by
        simp only [V, mem_iUnion, SetLike.mem_coe, exists_prop]
        exact ⟨W₁, hW₁, hW₁U₀, hxW₁⟩⟩
      let i₀ := hwf.min Sx hne_set
      obtain ⟨n₀, hxn₀⟩ := hwf.min_mem Sx hne_set
      refine ⟨(n₀, i₀), (𝒲 (n₀ + 3)).subset_star _ ⟨hxn₀, ?_⟩⟩
      simp only [mem_iUnion, not_exists]
      exact fun j hji₀ hxj ↦ hwf.not_lt_min Sx (⟨n₀ + 1, hxj⟩ : j ∈ Sx) hji₀
    · refine ⟨fun n ↦ {p : ℕ × I | p.1 = n}, iUnion_eq_univ_iff.mpr fun p ↦ ⟨p.1, rfl⟩,
        fun n ↦ ?_⟩
      let φ : {p : ℕ × I | p.1 = n} → I := fun p ↦ p.1.2
      have hφ_inj : Function.Injective φ := fun p₁ p₂ h ↦
        Subtype.ext (Prod.ext (p₁.2.trans p₂.2.symm) h)
      convert (hG_lf n).comp_injective hφ_inj using 1
      ext ⟨⟨m, i⟩, hm⟩ y
      subst hm; rfl
    · obtain ⟨a, ha⟩ := OpenCover.mem_ofIndexed_iff.mp p.2.2
      exact ⟨a, (hG_sub p.1 p.2).trans (by rw [← ha]; exact Subset.rfl)⟩

/-- **Stone's barycentric-star characterization of paracompactness** on regular spaces: a regular
space `X` is paracompact if and only if every open cover admits a barycentric-star refinement. -/
theorem paracompactSpace_iff_forall_exists_isBarycentricStarRefinement [RegularSpace X] :
    ParacompactSpace X ↔
      ∀ 𝒰 : OpenCover X, ∃ 𝒱 : OpenCover X, 𝒱.IsBarycentricStarRefinement 𝒰 :=
  ⟨fun _ ↦ exists_isBarycentricStarRefinement_of_regular_paracompact,
    paracompactSpace_of_regular_barycentricStarRefinement⟩

/-- **Stone's barycentric-star characterization of paracompact Hausdorff spaces** on $T_1$ spaces:
a $T_1$ space `X` is paracompact and Hausdorff if and only if every open cover admits a
barycentric-star refinement. -/
theorem paracompactSpace_and_t2Space_iff_forall_exists_isBarycentricStarRefinement [T1Space X] :
    (ParacompactSpace X ∧ T2Space X) ↔
      ∀ 𝒰 : OpenCover X, ∃ 𝒱 : OpenCover X, 𝒱.IsBarycentricStarRefinement 𝒰 := by
  refine ⟨fun ⟨_, _⟩ ↦ exists_isBarycentricStarRefinement_of_regular_paracompact, fun href ↦ ?_⟩
  let _ : RegularSpace X := regularSpace_of_t1_barycentricStarRefinement href
  exact ⟨paracompactSpace_of_regular_barycentricStarRefinement href, inferInstance⟩

/-- Every open cover of a paracompact Hausdorff space admits a barycentric-star refinement. -/
theorem OpenCover.exists_isBarycentricStarRefinement [ParacompactSpace X] [T2Space X]
    (𝒰 : OpenCover X) : ∃ 𝒱 : OpenCover X, 𝒱.IsBarycentricStarRefinement 𝒰 :=
  exists_isBarycentricStarRefinement_of_regular_paracompact 𝒰

/-- Every open cover of a paracompact Hausdorff space admits a star refinement. -/
theorem OpenCover.exists_isStarRefinement [ParacompactSpace X] [T2Space X]
    (𝒰 : OpenCover X) : ∃ 𝒱 : OpenCover X, 𝒱.IsStarRefinement 𝒰 := by
  obtain ⟨𝒱, hV⟩ := 𝒰.exists_isBarycentricStarRefinement
  obtain ⟨𝒲, hW⟩ := 𝒱.exists_isBarycentricStarRefinement
  exact ⟨𝒲, hW.isStarRefinement_trans hV⟩

/-- The natural numbers with the cofinite topology, comparing Willard's Hausdorff-included
paracompactness convention with separation-free `ParacompactSpace`. -/
abbrev CofiniteNat : Type := CofiniteTopology ℕ

/-- `CofiniteNat` is a $T_1$ topological space. -/
theorem t1Space_cofiniteNat : T1Space CofiniteNat := inferInstance

/-- `CofiniteNat` is compact. -/
theorem compactSpace_cofiniteNat : CompactSpace CofiniteNat :=
  ⟨NoetherianSpace.isCompact univ⟩

/-- Being compact, `CofiniteNat` is paracompact in Mathlib's separation-free sense. -/
theorem paracompactSpace_cofiniteNat : ParacompactSpace CofiniteNat := by
  let _ : CompactSpace CofiniteNat := compactSpace_cofiniteNat
  exact inferInstance

/-- `CofiniteNat` is not Hausdorff (`¬ T2Space CofiniteNat`). -/
theorem not_t2Space_cofiniteNat : ¬ T2Space CofiniteNat := by
  intro hT2
  have hne : CofiniteTopology.of (0 : ℕ) ≠ CofiniteTopology.of 1 :=
    fun h ↦ Nat.zero_ne_one (CofiniteTopology.of.injective h)
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hUV⟩ := t2_separation hne
  have hUc : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hUo ⟨_, h0U⟩
  have hVc : Vᶜ.Finite := CofiniteTopology.isOpen_iff.mp hVo ⟨_, h1V⟩
  have huniv : (univ : Set CofiniteNat).Finite := (hUc.union hVc).subset fun x _ ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inr (disjoint_left.mp hUV hxU)
    · exact Or.inl hxU
  have : Infinite CofiniteNat :=
    Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  exact Set.infinite_univ huniv

/-- Not every open cover of `CofiniteNat` admits a barycentric-star refinement, showing that
Hausdorffness cannot be omitted from Stone's characterization when `ParacompactSpace` does not
include `T2Space`. -/
theorem not_forall_exists_isBarycentricStarRefinement_cofiniteNat :
    ¬ ∀ 𝒰 : OpenCover CofiniteNat, ∃ 𝒱 : OpenCover CofiniteNat,
        𝒱.IsBarycentricStarRefinement 𝒰 := fun href ↦
  not_t2Space_cofiniteNat
    ((paracompactSpace_and_t2Space_iff_forall_exists_isBarycentricStarRefinement.mpr href).2)

end StoneParacompact

/-! ### Bundled subcomplex realization inclusions -/

section RealizationInclusion

open AbstractSimplicialComplex

variable {ι : Type u} {K L M : AbstractSimplicialComplex ι}

/-- Subcomplex realization inclusion maps vertices to the corresponding vertices. -/
@[scoped simp]
theorem realizationMap_vertex (hKL : K ≤ L) (v : ι) :
    realizationMap hKL (vertex K v) = vertex L v :=
  Subtype.ext (by rw [realizationMap_val, vertex_val, vertex_val])

/-- The continuous map `C(|K|, |L|)` induced by an inclusion `K ≤ L` of complexes. -/
def realizationContinuousMap (hKL : K ≤ L) : C(Realization K, Realization L) :=
  ⟨realizationMap hKL, continuous_realizationMap hKL⟩

theorem realizationContinuousMap_def (hKL : K ≤ L) :
    realizationContinuousMap hKL = ⟨realizationMap hKL, continuous_realizationMap hKL⟩ := by rfl

@[simp]
theorem coe_realizationContinuousMap (hKL : K ≤ L) :
    ⇑(realizationContinuousMap hKL) = realizationMap hKL := by rfl

theorem realizationContinuousMap_apply (hKL : K ≤ L) (x : Realization K) :
    realizationContinuousMap hKL x = realizationMap hKL x := by rfl

@[simp]
theorem realizationContinuousMap_refl (K : AbstractSimplicialComplex ι) :
    realizationContinuousMap (le_refl K) = ContinuousMap.id (Realization K) := by
  ext x; simp

theorem realizationContinuousMap_trans (hKL : K ≤ L) (hLM : L ≤ M) :
    realizationContinuousMap (hKL.trans hLM) =
      (realizationContinuousMap hLM).comp (realizationContinuousMap hKL) :=
  ContinuousMap.ext fun x ↦ Subtype.ext (by simp)

end RealizationInclusion

/-! ### Local $n$-connectedness ($LC^n$) -/

section IsLC

open AbstractSimplicialComplex

/-- A space `X` is locally $n$-connected ($LC^n$) at `x : X` (`n : ℕ∞`) if every `U ∈ 𝓝 x`
contains `V ∈ 𝓝 x` with `V ⊆ U` such that every map `|∂Δ_{k+1}| → V` (`(k : ℕ∞) ≤ n`) extends to
`|Δ_{k+1}| → U`. -/
def IsLCAt (n : ℕ∞) (X : Type u) [TopologicalSpace X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n →
    ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ V →
      ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
        Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f

/-- A topological space `X` is $LC^n$ (`n : ℕ∞`) if it is $LC^n$ at every point `x : X`. -/
def IsLC (n : ℕ∞) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsLCAt n X x

theorem isLCAt_def (n : ℕ∞) (X : Type u) [TopologicalSpace X] (x : X) :
    IsLCAt n X x = (∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n →
      ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ V →
        ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
          Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f) := by rfl

theorem isLC_def (n : ℕ∞) (X : Type u) [TopologicalSpace X] :
    IsLC n X = ∀ x : X, IsLCAt n X x := by rfl

section IsLCAPI

variable {X : Type u} [TopologicalSpace X]

/-- Every point of an $LC^n$ space satisfies `IsLCAt n X x`. -/
theorem IsLC.isLCAt {n : ℕ∞} (h : IsLC n X) (x : X) : IsLCAt n X x := h x

/-- Pointwise $LC^n$ is antitone in the dimension bound `n : ℕ∞`. -/
theorem IsLCAt.mono {m n : ℕ∞} {x : X} (h : IsLCAt n X x) (hmn : m ≤ n) : IsLCAt m X x := by
  intro U hU
  obtain ⟨V, hV, hVU, hext⟩ := h U hU
  exact ⟨V, hV, hVU, fun k hk ↦ hext k (hk.trans hmn)⟩

/-- Global $LC^n$ is antitone in the dimension bound `n : ℕ∞`. -/
theorem IsLC.mono {m n : ℕ∞} (h : IsLC n X) (hmn : m ≤ n) : IsLC m X :=
  fun x ↦ (h x).mono hmn

/-- Open-neighborhood characterization of `IsLCAt n X x`. -/
theorem isLCAt_iff_isOpen {n : ℕ∞} {x : X} :
    IsLCAt n X x ↔ ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ k : ℕ, (k : ℕ∞) ≤ n →
        ∀ f : C(Realization (standardSuccSimplexBoundary k), X), Set.range f ⊆ V →
          ∃ g : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), X),
            Set.range g ⊆ U ∧ g.comp (realizationContinuousMap le_top) = f := by
  refine ⟨fun h U hUo hxU ↦ ?_, fun h U' hU' ↦ ?_⟩
  · obtain ⟨V', hV', hV'U, hext⟩ := h U (hUo.mem_nhds hxU)
    obtain ⟨V, hVV', hVo, hxV⟩ := mem_nhds_iff.mp hV'
    exact ⟨V, hVo, hxV, hVV'.trans hV'U, fun k hk f hf ↦ hext k hk f (hf.trans hVV')⟩
  · obtain ⟨U, hUU', hUo, hxU⟩ := mem_nhds_iff.mp hU'
    obtain ⟨V, hVo, hxV, hVU, hext⟩ := h U hUo hxU
    refine ⟨V, hVo.mem_nhds hxV, hVU.trans hUU', fun k hk f hf ↦ ?_⟩
    obtain ⟨g, hgU, hgf⟩ := hext k hk f hf
    exact ⟨g, hgU.trans hUU', hgf⟩

private theorem standardSuccSimplexBoundary_zero_eq_bot :
    standardSuccSimplexBoundary 0 = (⊥ : AbstractSimplicialComplex (Fin 2)) :=
  toPreAbstractSimplicialComplex_injective <|
    (standardSuccSimplexBoundary_toPreAbstractSimplicialComplex 0).trans
      PreAbstractSimplicialComplex.simplexBoundary_univ_fin_two

private theorem eq_vertex_zero_or_one_of_boundaryZero
    (z : Realization (standardSuccSimplexBoundary 0)) :
    z = vertex (standardSuccSimplexBoundary 0) 0 ∨
      z = vertex (standardSuccSimplexBoundary 0) 1 := by
  let hle : standardSuccSimplexBoundary 0 ≤ ⊥ := standardSuccSimplexBoundary_zero_eq_bot.le
  let hge : (⊥ : AbstractSimplicialComplex (Fin 2)) ≤ standardSuccSimplexBoundary 0 :=
    standardSuccSimplexBoundary_zero_eq_bot.ge
  let i : Fin 2 := realizationBotHomeomorph (realizationMap hle z)
  have hbot : realizationMap hle z = vertex ⊥ i :=
    realizationBotHomeomorph.injective (by simp [i])
  have hcomp := congrArg (realizationMap hge) hbot
  rw [realizationMap_vertex] at hcomp
  have hz : z = vertex (standardSuccSimplexBoundary 0) i := (Subtype.ext (by simp)).trans hcomp
  exact (Fin.exists_fin_two.mp ⟨i, rfl⟩).elim (fun hi ↦ Or.inl (hi ▸ hz)) fun hi ↦ Or.inr (hi ▸ hz)

/-- A space `X` is $LC^0$ iff it is locally path-connected (`LocallyPathConnectedSpace`). -/
theorem isLC_zero_iff_locallyPathConnectedSpace : IsLC 0 X ↔ LocallyPathConnectedSpace X := by
  constructor
  · intro hLC
    refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr fun x U hUo hxU ↦ ?_
    obtain ⟨V, hVx, hVU, hext⟩ := hLC x U (hUo.mem_nhds hxU)
    refine mem_of_superset hVx fun y hyV ↦ ?_
    have hxV : x ∈ V := mem_of_mem_nhds hVx
    let hle : standardSuccSimplexBoundary 0 ≤ ⊥ := standardSuccSimplexBoundary_zero_eq_bot.le
    let fFun : Realization (standardSuccSimplexBoundary 0) → X :=
      ![x, y] ∘ realizationBotHomeomorph ∘ realizationMap hle
    let f : C(Realization (standardSuccSimplexBoundary 0), X) :=
      ⟨fFun, continuous_of_discreteTopology.comp
        (realizationBotHomeomorph.continuous.comp (continuous_realizationMap hle))⟩
    have hfV : Set.range f ⊆ V := by
      rintro _ ⟨z, rfl⟩
      dsimp only [f, ContinuousMap.coe_mk, fFun, Function.comp_apply]
      rcases Fin.exists_fin_two.mp ⟨realizationBotHomeomorph (realizationMap hle z), rfl⟩ with
        h0 | h1 <;> [rw [h0]; rw [h1]] <;> assumption
    obtain ⟨g, hgU, hgf⟩ := hext 0 le_rfl f hfV
    let γ : unitInterval → X := fun t ↦ g (realizationOneSimplexHomeomorphUnitInterval.symm t)
    have hγ0 : γ 0 = x := by
      have hv0 : realizationOneSimplexHomeomorphUnitInterval.symm 0 =
          realizationMap le_top (vertex (standardSuccSimplexBoundary 0) 0) := by
        apply realizationOneSimplexHomeomorphUnitInterval.injective; simp
      change g (realizationOneSimplexHomeomorphUnitInterval.symm 0) = x
      rw [hv0]
      simpa [f, fFun] using DFunLike.congr_fun hgf (vertex (standardSuccSimplexBoundary 0) 0)
    have hγ1 : γ 1 = y := by
      have hv1 : realizationOneSimplexHomeomorphUnitInterval.symm 1 =
          realizationMap le_top (vertex (standardSuccSimplexBoundary 0) 1) := by
        apply realizationOneSimplexHomeomorphUnitInterval.injective; simp
      change g (realizationOneSimplexHomeomorphUnitInterval.symm 1) = y
      rw [hv1]
      simpa [f, fFun] using DFunLike.congr_fun hgf (vertex (standardSuccSimplexBoundary 0) 1)
    exact ⟨⟨⟨γ, g.continuous.comp realizationOneSimplexHomeomorphUnitInterval.symm.continuous⟩,
      hγ0, hγ1⟩, fun _ ↦ hgU (mem_range_self _)⟩
  · intro _ x U hU
    obtain ⟨V, ⟨hVx, hVpc⟩, hVU⟩ := (path_connected_basis x).mem_iff.mp hU
    refine ⟨V, hVx, hVU, fun k hk f hfV ↦ ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (WithTop.coe_le_coe.mp hk)
    subst hk0
    let v₀ := vertex (standardSuccSimplexBoundary 0) 0
    let v₁ := vertex (standardSuccSimplexBoundary 0) 1
    obtain ⟨γ, hγV⟩ := hVpc.joinedIn (f v₀) (hfV (mem_range_self v₀))
      (f v₁) (hfV (mem_range_self v₁))
    let g : C(Realization (⊤ : AbstractSimplicialComplex (Fin 2)), X) :=
      ⟨γ ∘ realizationOneSimplexHomeomorphUnitInterval,
        γ.continuous.comp realizationOneSimplexHomeomorphUnitInterval.continuous⟩
    refine ⟨g, fun _ ⟨_, h⟩ ↦ h ▸ hVU (hγV _), ?_⟩
    ext z
    rcases eq_vertex_zero_or_one_of_boundaryZero z with rfl | rfl <;> simp [g, v₀, v₁]

private theorem exists_extension_of_nullhomotopic {Y : Type*} [TopologicalSpace Y] (k : ℕ)
    (f₀ : C(Realization (standardSuccSimplexBoundary k), Y)) (hf₀ : f₀.Nullhomotopic) :
    ∃ g₀ : C(Realization (⊤ : AbstractSimplicialComplex (Fin (k + 2))), Y),
      g₀.comp (realizationContinuousMap le_top) = f₀ := by
  let B := standardSuccSimplexBoundary k
  let T := (⊤ : AbstractSimplicialComplex (Fin (k + 2)))
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let e := realizationTopHomeomorphClosedBall (k + 1)
  obtain ⟨y₀, ⟨H⟩⟩ := hf₀
  let H' : C(unitInterval × Realization B, Y) := H.symm.toContinuousMap
  have hnorm : ∀ z : Realization B, ‖(e (realizationMap (L := T) le_top z)).1‖ = 1 := fun z ↦ by
    rw [realizationTopHomeomorphClosedBall_norm_eq_one_iff, realizationMap_val]
    exact (mem_standardSuccSimplexBoundary_iff.mp (support_mem B z)).2.ne
  let q : unitInterval × Realization B → Metric.closedBall (0 : E) 1 :=
    fun p ↦ ⟨(p.1 : ℝ) • (e (realizationMap (L := T) le_top p.2)).1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1, hnorm p.2, mul_one]
      exact p.1.2.2⟩
  have hq_cont : Continuous q :=
    (continuous_subtype_val.fst'.smul
      ((e.continuous.comp (continuous_realizationMap le_top)).subtype_val.comp
        continuous_snd)).subtype_mk _
  have hq_surj : Function.Surjective q := fun x ↦ by
    by_cases hx : x.1 = 0
    · exact ⟨(0, vertex B 0), Subtype.ext (by simp [q, hx])⟩
    · have hpos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
      have hle : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      let u : Metric.closedBall (0 : E) 1 := ⟨‖x.1‖⁻¹ • x.1, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']⟩
      let w : Realization T := e.symm u
      have hw_ne : w.1.support ≠ Finset.univ := by
        rw [← realizationTopHomeomorphClosedBall_norm_eq_one_iff (k + 1) w]
        change ‖(e (e.symm u)).1‖ = 1
        rw [Homeomorph.apply_symm_apply]
        simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
      have hw_mem : w.1.support ∈ B := mem_standardSuccSimplexBoundary_iff.mpr
        ⟨T.isRelLowerSet_faces.prop_of_mem (support_mem T w), Finset.ssubset_univ_iff.mpr hw_ne⟩
      obtain ⟨z, hz⟩ := (mem_range_realizationMap (L := T) le_top w).mpr hw_mem
      refine ⟨(⟨‖x.1‖, hpos.le, hle⟩, z), Subtype.ext ?_⟩
      change ‖x.1‖ • (e (realizationMap (L := T) le_top z)).1 = x.1
      rw [hz]
      change ‖x.1‖ • (e (e.symm u)).1 = x.1
      rw [Homeomorph.apply_symm_apply]
      simp [u, smul_smul, hpos.ne']
  have hq_quot : Topology.IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  have hH'_const : ∀ p₁ p₂, q p₁ = q p₂ → H' p₁ = H' p₂ := by
    intro p₁ p₂ hp
    have hval : (p₁.1 : ℝ) • (e (realizationMap (L := T) le_top p₁.2)).1 =
        (p₂.1 : ℝ) • (e (realizationMap (L := T) le_top p₂.2)).1 := congrArg Subtype.val hp
    have ht_eq : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by
      simpa [norm_smul, Real.norm_of_nonneg p₁.1.2.1, Real.norm_of_nonneg p₂.1.2.1, hnorm] using
        congrArg norm hval
    have ht : p₁.1 = p₂.1 := Subtype.ext ht_eq
    by_cases ht0 : p₁.1 = 0
    · have hp₁ : p₁ = (0, p₁.2) := Prod.ext ht0 rfl
      have hp₂ : p₂ = (0, p₂.2) := Prod.ext (ht.symm.trans ht0) rfl
      rw [hp₁, hp₂]
      change H.symm (0, p₁.2) = H.symm (0, p₂.2); simp
    · have htr₂ : (p₂.1 : ℝ) ≠ 0 := fun h ↦ ht0 (ht.trans (Subtype.ext h))
      rw [ht_eq] at hval
      have he_eq : e (realizationMap (L := T) le_top p₁.2) =
          e (realizationMap (L := T) le_top p₂.2) :=
        Subtype.ext (smul_right_injective E htr₂ hval)
      rw [Prod.ext ht (realizationMap_injective le_top (e.injective he_eq))]
  let ΦFun : Metric.closedBall (0 : E) 1 → Y := fun x ↦ H' (Function.surjInv hq_surj x)
  have hΦ_comp : ΦFun ∘ q = H' := funext fun p ↦
    hH'_const _ _ (Function.surjInv_eq hq_surj (q p))
  have hΦ_cont : Continuous ΦFun :=
    (Topology.IsQuotientMap.continuous_iff hq_quot).mpr (hΦ_comp ▸ H'.continuous)
  refine ⟨⟨ΦFun ∘ e, hΦ_cont.comp e.continuous⟩, ?_⟩
  ext z
  have heq_q : e (realizationMap (L := T) le_top z) = q (1, z) := Subtype.ext (by simp [q])
  change ΦFun (e (realizationMap (L := T) le_top z)) = f₀ z
  rw [heq_q]
  have hval := congrFun hΦ_comp (1, z)
  dsimp only [Function.comp_apply] at hval
  rw [hval]
  change H.symm (1, z) = f₀ z; simp

/-- Every classical locally contractible space (`LocallyContractibleSpace X`) is $LC^\infty$. -/
theorem isLC_top_of_locallyContractibleSpace (h : LocallyContractibleSpace X) : IsLC ⊤ X := by
  intro x U hU
  obtain ⟨V, hVU, hVx, hnull⟩ := h x U hU
  refine ⟨V, hVx, hVU, fun k _ f hfV ↦ ?_⟩
  let fV : C(Realization (standardSuccSimplexBoundary k), V) :=
    ⟨fun z ↦ ⟨f z, hfV (mem_range_self z)⟩, f.continuous.subtype_mk _⟩
  let fU : C(Realization (standardSuccSimplexBoundary k), U) :=
    (ContinuousMap.inclusion hVU).comp fV
  obtain ⟨gU, hgU⟩ := exists_extension_of_nullhomotopic k fU (hnull.comp_left fV)
  let subU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨subU.comp gU, fun _ ⟨w, hw⟩ ↦ hw ▸ (gU w).2,
    ContinuousMap.ext fun z ↦ congrArg Subtype.val (DFunLike.congr_fun hgU z)⟩

/-- If every `x : X` and `U ∈ 𝓝 x` contains a contractible neighborhood `V ∈ 𝓝 x` with `V ⊆ U`,
then `X` is $LC^\infty$ (`IsLC ⊤ X`). -/
theorem isLC_top_of_locallyContractible
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ContractibleSpace V) : IsLC ⊤ X := by
  have hslc : StronglyLocallyContractibleSpace X :=
    { contractible_basis x := Filter.hasBasis_self.mpr fun U hU ↦ by
        obtain ⟨V, hVx, hVU, hVcontr⟩ := h x U hU
        exact ⟨V, hVx, hVcontr, hVU⟩ }
  exact isLC_top_of_locallyContractibleSpace hslc.locallyContractible

end IsLCAPI

end IsLC

end Papers.arxiv_2208_06645
