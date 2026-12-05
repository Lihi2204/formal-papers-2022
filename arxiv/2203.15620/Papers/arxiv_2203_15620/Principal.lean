module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.EquivalenceComposition
public import TauCeti.Topology.CategoryTheory.Groupoid.Constructions
public import TauCeti.Topology.CategoryTheory.Groupoid.Effective.TrivialGerbe

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Topologically and Essentially Principal Groupoids

This module formalizes Sections 3.1–3.3 (`\label{sec:topol-essent-princ}`, `main.tex:734–896`) of
van Wyk and Williams (*Properties preserved by groupoid equivalence*, `arXiv:2203.15620v1`):

1. **Invariant subsets and groupoid reductions (`\label{rem-red-prin}`)**:
   `IsInvariantSubset`, `GroupoidReduction`, and `GroupoidReduction.isOpenGroupoid`.
2. **Topologically and essentially principal groupoids (`\label{def-top-ess-prin}`,
   `\label{lem-gx-top-prin}`, `\label{cor-gx-essen-prin}`, `\label{thm-top-ess-prin}`)**:
   `IsTopologicallyPrincipal`, `IsEssentiallyPrincipal`, blow-up invariance, reduction
   commutation (`\eqref{eq:1}`), and invariance under groupoid equivalence.
3. **Étale and effective groupoids (`\label{ex-not-etale}`, Remark `[Effective]`)**:
   `IsEtaleGroupoid`, `IsEffectiveEtaleGroupoid`, Renault's equivalence between topological
   principality and effectiveness for second-countable étale groupoids, the non-étale blow-up
   counterexample, and invariance of effectiveness among second-countable étale groupoids.

Discrete triviality and strongly principal groupoids (`main.tex:898–1018`) are formalized in
`Papers.«arxiv-2203.15620».StronglyPrincipal`.

## Main declarations

- `Papers.«arxiv-2203.15620».IsInvariantSubset`, `Papers.«arxiv-2203.15620».GroupoidReduction`,
  `Papers.«arxiv-2203.15620».GroupoidReduction.isOpenGroupoid`.
- `Papers.«arxiv-2203.15620».IsTopologicallyPrincipal`,
  `Papers.«arxiv-2203.15620».IsEssentiallyPrincipal`,
  `Papers.«arxiv-2203.15620».isTopologicallyPrincipal_iff_blowUp`,
  `Papers.«arxiv-2203.15620».blowUp_reduction_iso`,
  `Papers.«arxiv-2203.15620».isEssentiallyPrincipal_iff_blowUp`,
  `Papers.«arxiv-2203.15620».topologically_and_essentially_principal_of_equivalence`.
- `Papers.«arxiv-2203.15620».IsEtaleGroupoid`, `Papers.«arxiv-2203.15620».IsEffectiveEtaleGroupoid`,
  `Papers.«arxiv-2203.15620».IsTopologicallyPrincipal.isEffectiveEtaleGroupoid`,
  `Papers.«arxiv-2203.15620».IsEffectiveEtaleGroupoid.isTopologicallyPrincipal`,
  `Papers.«arxiv-2203.15620».not_isEtaleCategory_blowUp_of_not_discreteTopology_fiber`,
  `Papers.«arxiv-2203.15620».isEffectiveEtaleGroupoid_iff_of_secondCountable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

section TopologyHelpers

private theorem dense_preimage_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) {s : Set Y} (hs : Dense s) : Dense (f ⁻¹' s) :=
  dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦
    let ⟨_, ⟨x', hx'U, rfl⟩, hys⟩ := hs.inter_open_nonempty _ (hf U hU) ⟨f x, x, hxU, rfl⟩
    ⟨x', hx'U, hys⟩

private theorem dense_image_of_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) {s : Set X}
    (hs : Dense s) : Dense (f '' s) :=
  dense_iff_inter_open.mpr fun V hV ⟨y, hyV⟩ ↦
    let ⟨x, hx⟩ := hf_surj y
    let ⟨x', hx'V, hx's⟩ := hs.inter_open_nonempty _ (hV.preimage hf_cont)
      ⟨x, by rw [Set.mem_preimage, hx]; exact hyV⟩
    ⟨f x', hx'V, x', hx's, rfl⟩

private theorem dense_compl_of_interior_eq_empty {X : Type*} [TopologicalSpace X] {s : Set X}
    (h : interior s = ∅) : Dense sᶜ := by
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hUsub : U ⊆ s := fun x hxU ↦ by_contra fun hxs ↦
    Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxU, hxs⟩
  have hsub := interior_maximal hUsub hU
  rw [h, Set.subset_empty_iff] at hsub
  exact hUne.ne_empty hsub

private theorem isOpenMap_restrictPreimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) (F : Set Y) :
    IsOpenMap (F.restrictPreimage f) := by
  intro U hU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_induced_iff]
  refine ⟨f '' W, hf W hW, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.restrictPreimage]
  exact ⟨fun ⟨w, hwW, hfw⟩ ↦ ⟨w, hfw ▸ hy, hwW, Subtype.ext hfw⟩,
    fun ⟨w, _, hwW, h⟩ ↦ ⟨w, hwW, congrArg Subtype.val h⟩⟩

end TopologyHelpers

/-! ### 1. Invariant Subsets and Groupoid Reductions (`\label{rem-red-prin}`) -/

/-- A subset `F ⊆ G^{(0)}` of objects of a quiver/groupoid `G` is `G`-invariant (saturated) if
every arrow has its source in `F` if and only if its range (target) lies in `F`. -/
def IsInvariantSubset (G : Type*) [Quiver G] (F : Set G) : Prop :=
  ∀ a : Quiver.Total G, a.left ∈ F ↔ a.right ∈ F

namespace IsInvariantSubset

/-- The full object set `Set.univ` is invariant. -/
theorem univ (G : Type*) [Quiver G] : IsInvariantSubset G Set.univ :=
  fun _ ↦ Iff.rfl

/-- Preimage of a `G`-invariant subset along `f : X → G` is `(BlowUp G f)`-invariant. -/
theorem preimage_blowUp {G : Type*} [Category G] {X : Type*} (f : X → G) {F : Set G}
    (hF : IsInvariantSubset G F) : IsInvariantSubset (BlowUp G f) (f ⁻¹' F) :=
  fun a ↦ hF ⟨f a.left, f a.right, a.hom.hom⟩

/-- Saturation of a `(BlowUp G f)`-invariant subset `C ⊆ X`: `f ⁻¹' (f '' C) = C`. -/
theorem preimage_image_blowUp {G : Type*} [Category G] {X : Type*} (f : X → G)
    {C : Set (BlowUp G f)} (hC : IsInvariantSubset (BlowUp G f) C) :
    f ⁻¹' (f '' C) = C := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
  rintro ⟨x, hx, hxy⟩
  let a : Quiver.Total (BlowUp G f) := ⟨x, y, InducedCategory.homMk (eqToHom hxy)⟩
  exact (hC a).mp hx

/-- Direct image of a `(BlowUp G f)`-invariant subset along a surjection `f : X → G` is
`G`-invariant. -/
theorem image_blowUp {G : Type*} [Category G] {X : Type*} {f : X → G}
    (hf_surj : Function.Surjective f) {C : Set (BlowUp G f)}
    (hC : IsInvariantSubset (BlowUp G f) C) : IsInvariantSubset G (f '' C) := by
  intro b
  constructor
  · rintro ⟨x, hx, hbx⟩
    obtain ⟨y, hby⟩ := hf_surj b.right
    let a : Quiver.Total (BlowUp G f) :=
      ⟨x, y, InducedCategory.homMk (Quiver.homOfEq b.hom hbx.symm hby.symm)⟩
    exact ⟨y, (hC a).mp hx, hby⟩
  · rintro ⟨y, hy, hby⟩
    obtain ⟨x, hbx⟩ := hf_surj b.left
    let a : Quiver.Total (BlowUp G f) :=
      ⟨x, y, InducedCategory.homMk (Quiver.homOfEq b.hom hbx.symm hby.symm)⟩
    exact ⟨x, (hC a).mpr hy, hbx⟩

/-- Preimage of an `H`-invariant subset under a topological groupoid isomorphism is
`G`-invariant. -/
theorem preimage_objHomeomorph {G H : Type*} [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (e : TopGroupoidIso G H) {F : Set H} (hF : IsInvariantSubset H F) :
    IsInvariantSubset G (e.objHomeomorph ⁻¹' F) :=
  fun a ↦ hF (e.totalHomeomorph a)

end IsInvariantSubset

/-- The reduction `G(F) = { γ ∈ G : r(γ) ∈ F and s(γ) ∈ F }` of a groupoid `G` to a subset
`F ⊆ G^{(0)}` (`\label{rem-red-prin}`), realized canonically as the full subcategory on
`fun u : G ↦ u ∈ F`. -/
abbrev GroupoidReduction (G : Type*) [Category G] (F : Set G) : Type _ :=
  ObjectProperty.FullSubcategory (fun u : G ↦ u ∈ F)

namespace GroupoidReduction

/-- Canonical homeomorphism `GroupoidReduction G F ≃ₜ F` identifying the object space of the
reduction with the subspace `F ⊆ G`. -/
def objectHomeomorph (G : Type*) [Category G] [TopologicalSpace G] (F : Set G) :
    GroupoidReduction G F ≃ₜ F where
  toFun x := ⟨x.obj, x.property⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom

/-- Hom-set equivalence `(x ⟶ y) ≃ (x.obj ⟶ y.obj)` in `GroupoidReduction G F`. -/
def homEquiv {G : Type*} [Category G] {F : Set G} (x y : GroupoidReduction G F) :
    (x ⟶ y) ≃ (x.obj ⟶ y.obj) where
  toFun φ := φ.hom
  invFun ψ := ObjectProperty.homMk ψ
  left_inv _ := rfl
  right_inv _ := rfl

/-- Isotropy triviality at `x : GroupoidReduction G F` agrees with isotropy triviality at
`x.obj : G`. -/
theorem subsingleton_hom_iff {G : Type*} [Category G] {F : Set G} (x : GroupoidReduction G F) :
    Subsingleton (x ⟶ x) ↔ Subsingleton (x.obj ⟶ x.obj) :=
  (homEquiv x x).subsingleton_congr

/-- When `F ⊆ G` is closed, the canonical total-arrow inclusion
`Quiver.Total (GroupoidReduction G F) → Quiver.Total G` is a closed embedding. -/
theorem isClosedEmbedding_total {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G]
    {F : Set G} (hF : IsClosed F) :
    IsClosedEmbedding (fun a : Quiver.Total (GroupoidReduction G F) ↦
      (⟨a.left.obj, a.right.obj, a.hom.hom⟩ : Quiver.Total G)) := by
  refine ⟨TauCeti.isEmbedding_total_fullSubcategory, ?_⟩
  rw [TauCeti.range_total_fullSubcategory]
  exact (hF.preimage TauCeti.IsTopologicalGroupoid.continuous_source).inter
    (hF.preimage TauCeti.IsTopologicalGroupoid.continuous_target)

/-- **Remark (`\label{rem-red-prin}`, `main.tex:768`)**: for any closed `G`-invariant subset
`F ⊆ G^{(0)}`, the reduction `G(F)` is a locally compact Hausdorff topological groupoid with
open range and source maps. -/
theorem isOpenGroupoid {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    {F : Set G} (hF_closed : IsClosed F) (hF_inv : IsInvariantSubset G F) :
    IsOpenGroupoid (GroupoidReduction G F) := by
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have : LocallyCompactSpace (Quiver.Total (GroupoidReduction G F)) :=
    (isClosedEmbedding_total hF_closed).locallyCompactSpace
  refine IsOpenGroupoid.of_isOpenMap_source ?_
  intro U hU
  obtain ⟨W, hW, rfl⟩ := TauCeti.isEmbedding_total_fullSubcategory.isInducing.isOpen_iff.mp hU
  rw [TauCeti.isEmbedding_obj_fullSubcategory.isInducing.isOpen_iff]
  refine ⟨Quiver.Total.left '' W, (IsOpenGroupoid.isOpenMap_source (G := G)) W hW, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨b, hbW, hbx⟩
    have hbr : b.right ∈ F := (hF_inv b).mp (hbx.symm ▸ x.property)
    let a : Quiver.Total (GroupoidReduction G F) :=
      ⟨⟨b.left, hbx.symm ▸ x.property⟩, ⟨b.right, hbr⟩, ObjectProperty.homMk b.hom⟩
    exact ⟨a, hbW, ObjectProperty.FullSubcategory.ext hbx⟩
  · rintro ⟨a, haW, rfl⟩
    exact ⟨⟨a.left.obj, a.right.obj, a.hom.hom⟩, haW, rfl⟩

/-- Canonical preimage map `↑(f ⁻¹' F) → GroupoidReduction G F` induced by `f : X → G`. -/
def restrictPreimage {G X : Type*} [Category G] (f : X → G) (F : Set G) :
    ↑(f ⁻¹' F) → GroupoidReduction G F :=
  fun x ↦ ⟨f x.1, x.2⟩

theorem continuous_restrictPreimage {G X : Type*} [Category G] [TopologicalSpace G]
    [TopologicalSpace X] {f : X → G} (hf : Continuous f) (F : Set G) :
    Continuous (restrictPreimage f F) :=
  (objectHomeomorph G F).symm.continuous.comp hf.restrictPreimage

theorem isOpenMap_restrictPreimage {G X : Type*} [Category G] [TopologicalSpace G]
    [TopologicalSpace X] {f : X → G} (hf : IsOpenMap f) (F : Set G) :
    IsOpenMap (restrictPreimage f F) :=
  (objectHomeomorph G F).symm.isOpenMap.comp
    (Papers.arxiv_2203_15620.isOpenMap_restrictPreimage hf F)

theorem surjective_restrictPreimage {G X : Type*} [Category G] [TopologicalSpace G]
    {f : X → G} (hf : Function.Surjective f) (F : Set G) :
    Function.Surjective (restrictPreimage f F) :=
  (objectHomeomorph G F).symm.surjective.comp (hf.restrictPreimage F)

end GroupoidReduction

/-! ### 2. Topologically and Essentially Principal Groupoids (`\label{def-top-ess-prin}`) -/

/-- A groupoid `G` is *topologically principal* (`\label{def-top-ess-prin}`, `main.tex:742`) if
`{ u ∈ G^{(0)} : G(u) = {u} }` is dense in `G^{(0)}`. -/
def IsTopologicallyPrincipal (G : Type*) [Quiver G] [TopologicalSpace G] : Prop :=
  Dense { u : G | Subsingleton (u ⟶ u) }

theorem isTopologicallyPrincipal_iff (G : Type*) [Quiver G] [TopologicalSpace G] :
    IsTopologicallyPrincipal G ↔ Dense { u : G | Subsingleton (u ⟶ u) } := Iff.rfl

/-- A groupoid `G` is *essentially principal* (`\label{def-top-ess-prin}`, `main.tex:743`) if
for every closed `G`-invariant subset `F ⊆ G^{(0)}`, `{ u ∈ F : G(u) = {u} }` is dense in `F`. -/
def IsEssentiallyPrincipal (G : Type*) [Quiver G] [TopologicalSpace G] : Prop :=
  ∀ F : Set G, IsClosed F → IsInvariantSubset G F → Dense { u : F | Subsingleton (u.1 ⟶ u.1) }

theorem isEssentiallyPrincipal_iff (G : Type*) [Quiver G] [TopologicalSpace G] :
    IsEssentiallyPrincipal G ↔
      ∀ F : Set G, IsClosed F → IsInvariantSubset G F →
        Dense { u : F | Subsingleton (u.1 ⟶ u.1) } := Iff.rfl

/-- Every essentially principal groupoid is topologically principal (taking `F = Set.univ`). -/
theorem IsEssentiallyPrincipal.isTopologicallyPrincipal {G : Type*} [Quiver G] [TopologicalSpace G]
    (h : IsEssentiallyPrincipal G) : IsTopologicallyPrincipal G := by
  have hdense := h Set.univ isClosed_univ (IsInvariantSubset.univ G)
  have hpre : (Homeomorph.Set.univ G).symm ⁻¹'
      { u : (Set.univ : Set G) | Subsingleton (u.1 ⟶ u.1) } =
      { u : G | Subsingleton (u ⟶ u) } := by ext u; rfl
  rw [IsTopologicallyPrincipal, ← hpre]
  exact dense_preimage_of_isOpenMap (Homeomorph.Set.univ G).symm.isOpenMap hdense

/-- **Remark (`\label{rem-red-prin}`, `main.tex:768`)**: `G` is essentially principal if and
only if the reduction `G(F)` is topologically principal for every closed `G`-invariant subset
`F ⊆ G^{(0)}`. -/
theorem isEssentiallyPrincipal_iff_forall_closed_invariant_reduction
    (G : Type*) [Category G] [TopologicalSpace G] :
    IsEssentiallyPrincipal G ↔
      ∀ F : Set G, IsClosed F → IsInvariantSubset G F →
        IsTopologicallyPrincipal (GroupoidReduction G F) := by
  refine ⟨fun h F hF_closed hF_inv ↦ ?_, fun h F hF_closed hF_inv ↦ ?_⟩
  · have hpre : (GroupoidReduction.objectHomeomorph G F) ⁻¹'
        { u : F | Subsingleton (u.1 ⟶ u.1) } =
        { x : GroupoidReduction G F | Subsingleton (x ⟶ x) } := by
      ext x; exact (GroupoidReduction.subsingleton_hom_iff x).symm
    rw [IsTopologicallyPrincipal, ← hpre]
    exact dense_preimage_of_isOpenMap (GroupoidReduction.objectHomeomorph G F).isOpenMap
      (h F hF_closed hF_inv)
  · have hpre : (GroupoidReduction.objectHomeomorph G F).symm ⁻¹'
        { x : GroupoidReduction G F | Subsingleton (x ⟶ x) } =
        { u : F | Subsingleton (u.1 ⟶ u.1) } := by
      ext u; exact GroupoidReduction.subsingleton_hom_iff _
    rw [← hpre]
    exact dense_preimage_of_isOpenMap (GroupoidReduction.objectHomeomorph G F).symm.isOpenMap
      (h F hF_closed hF_inv)

/-- Equivalence `(u ⟶ u) ≃ (e.toFun.obj u ⟶ e.toFun.obj u)` induced by `e`. -/
def TopGroupoidIso.homEquivSelf {G H : Type*} [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (e : TopGroupoidIso G H) (u : G) : (u ⟶ u) ≃ (e.toFun.obj u ⟶ e.toFun.obj u) where
  toFun f := e.toFun.map f
  invFun g :=
    eqToHom (Functor.congr_obj e.left_inv u).symm ≫ e.invFun.map g ≫
      eqToHom (Functor.congr_obj e.left_inv u)
  left_inv f := by
    have hmap : e.invFun.map (e.toFun.map f) = (e.toFun ⋙ e.invFun).map f := rfl
    change eqToHom _ ≫ e.invFun.map (e.toFun.map f) ≫ eqToHom _ = f
    rw [hmap, Functor.congr_hom e.left_inv f]
    simp
  right_inv g := by
    have map_eqTo : ∀ {a b : G} (h : a = b),
        e.toFun.map (eqToHom h) = eqToHom (congrArg e.toFun.obj h) := by rintro _ _ rfl; simp
    have h1 := map_eqTo (Functor.congr_obj e.left_inv u).symm
    have h2 := map_eqTo (Functor.congr_obj e.left_inv u)
    have hmap : e.toFun.map (e.invFun.map g) = (e.invFun ⋙ e.toFun).map g := rfl
    change e.toFun.map (eqToHom (Functor.congr_obj e.left_inv u).symm ≫
      e.invFun.map g ≫ eqToHom (Functor.congr_obj e.left_inv u)) = g
    rw [Functor.map_comp, Functor.map_comp, h1, h2, hmap, Functor.congr_hom e.right_inv g]
    simp

/-- Topological groupoid isomorphism preserves `IsTopologicallyPrincipal`. -/
theorem TopGroupoidIso.isTopologicallyPrincipal_iff {G H : Type*} [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (e : TopGroupoidIso G H) :
    IsTopologicallyPrincipal G ↔ IsTopologicallyPrincipal H := by
  have hpre : e.objHomeomorph ⁻¹' { v : H | Subsingleton (v ⟶ v) } =
      { u : G | Subsingleton (u ⟶ u) } := by
    ext u; exact (e.homEquivSelf u).subsingleton_congr.symm
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have himg := dense_image_of_surjective e.objHomeomorph.continuous e.objHomeomorph.surjective hG
    rwa [← hpre, e.objHomeomorph.surjective.image_preimage] at himg
  · rw [IsTopologicallyPrincipal, ← hpre]
    exact dense_preimage_of_isOpenMap e.objHomeomorph.isOpenMap hH

/-- Homeomorphism `(φ.objHomeomorph ⁻¹' F) ≃ₜ F` induced by a topological groupoid isomorphism. -/
private def TopGroupoidIso.restrictObjHomeomorph {A B : Type*} [Category A] [Category B]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (φ : TopGroupoidIso A B) (F : Set B) : (φ.objHomeomorph ⁻¹' F) ≃ₜ F where
  toFun u := ⟨φ.objHomeomorph u.1, u.2⟩
  invFun v := ⟨φ.objHomeomorph.symm v.1, by simp [v.2]⟩
  left_inv u := Subtype.ext (φ.objHomeomorph.symm_apply_apply u.1)
  right_inv v := Subtype.ext (φ.objHomeomorph.apply_symm_apply v.1)
  continuous_toFun := (φ.objHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (φ.objHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun v ↦ by simp [v.2])

private theorem topGroupoidIso_isEssentially_of {A B : Type*} [Category A] [Category B]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    (PA : A → Prop) (PB : B → Prop) (φ : TopGroupoidIso A B)
    (hP : ∀ u : A, PA u ↔ PB (φ.objHomeomorph u))
    (hA : ∀ F : Set A, IsClosed F → IsInvariantSubset A F → Dense { u : F | PA u.1 }) :
    ∀ F : Set B, IsClosed F → IsInvariantSubset B F → Dense { v : F | PB v.1 } := by
  intro F hF_closed hF_inv
  let ψ := φ.restrictObjHomeomorph F
  have hpre : ψ.symm ⁻¹' { u : φ.objHomeomorph ⁻¹' F | PA u.1 } = { v : F | PB v.1 } := by
    ext v
    have h1 := hP (φ.objHomeomorph.symm v.1)
    change PA (φ.objHomeomorph.symm v.1) ↔ PB v.1
    rw [h1, φ.objHomeomorph.apply_symm_apply]
  rw [← hpre]
  exact dense_preimage_of_isOpenMap ψ.symm.isOpenMap
    (hA _ (hF_closed.preimage φ.objHomeomorph.continuous)
      (IsInvariantSubset.preimage_objHomeomorph φ hF_inv))

/-- Topological groupoid isomorphism preserves `IsEssentiallyPrincipal`. -/
theorem TopGroupoidIso.isEssentiallyPrincipal_iff {G H : Type*} [Category G] [Category H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (e : TopGroupoidIso G H) :
    IsEssentiallyPrincipal G ↔ IsEssentiallyPrincipal H :=
  ⟨topGroupoidIso_isEssentially_of (fun u : G ↦ Subsingleton (u ⟶ u))
      (fun v : H ↦ Subsingleton (v ⟶ v)) e fun u ↦ (e.homEquivSelf u).subsingleton_congr,
    topGroupoidIso_isEssentially_of (fun v : H ↦ Subsingleton (v ⟶ v))
      (fun u : G ↦ Subsingleton (u ⟶ u)) e.symm fun v ↦ (e.symm.homEquivSelf v).subsingleton_congr⟩

/-- The isotropy group `G[X](x)` of a blow-up is trivial if and only if `G(f(x))` is trivial
(`main.tex:787–789`). -/
theorem BlowUp.subsingleton_hom_iff {G : Type*} [Category G] {X : Type*} (f : X → G)
    (x : BlowUp G f) : Subsingleton (x ⟶ x) ↔ Subsingleton (f x ⟶ f x) :=
  ({ toFun := fun φ : x ⟶ x ↦ φ.hom
     invFun := InducedCategory.homMk
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } : (x ⟶ x) ≃ (f x ⟶ f x)).subsingleton_congr

/-- **Lemma (`\label{lem-gx-top-prin}`, `main.tex:791`)**: if `f : X → G^{(0)}` is a continuous,
open surjection, then `G` is topologically principal if and only if `G[X]` is topologically
principal. -/
theorem isTopologicallyPrincipal_iff_blowUp {G : Type*} [Category G] [TopologicalSpace G]
    {X : Type*} [TopologicalSpace X] {f : X → G}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    IsTopologicallyPrincipal G ↔ IsTopologicallyPrincipal (BlowUp G f) := by
  have hpre : f ⁻¹' { u : G | Subsingleton (u ⟶ u) } =
      { x : BlowUp G f | Subsingleton (x ⟶ x) } := by
    ext x; exact (BlowUp.subsingleton_hom_iff f x).symm
  refine ⟨fun hG ↦ ?_, fun hGX ↦ ?_⟩
  · rw [IsTopologicallyPrincipal, ← hpre]
    exact dense_preimage_of_isOpenMap hf_open hG
  · rw [IsTopologicallyPrincipal]
    have himg : Dense (f '' { x : BlowUp G f | Subsingleton (x ⟶ x) }) :=
      dense_image_of_surjective hf_cont hf_surj hGX
    rwa [← hpre, hf_surj.image_preimage] at himg

/-- **Equation (`\eqref{eq:1}`, `main.tex:814`)**: for any `f : X → G` and `F ⊆ G`, the
reduction `G[X](f⁻¹(F))` is canonically isomorphic as a topological groupoid to the blow-up
`G(F)[f⁻¹(F)]` along `GroupoidReduction.restrictPreimage f F`. -/
def blowUp_reduction_iso {G : Type*} [Category G]
    [TopologicalSpace (Quiver.Total G)] {X : Type*} [TopologicalSpace X]
    (f : X → G) (F : Set G) :
    TopGroupoidIso (GroupoidReduction (BlowUp G f) (f ⁻¹' F))
      (BlowUp (GroupoidReduction G F) (GroupoidReduction.restrictPreimage f F)) where
  toFun :=
    { obj := fun x ↦ ⟨(x.obj : X), x.property⟩
      map := fun φ ↦ InducedCategory.homMk (ObjectProperty.homMk φ.hom.hom)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  invFun :=
    { obj := fun y ↦ ⟨(y.1 : BlowUp G f), y.2⟩
      map := fun ψ ↦ ObjectProperty.homMk (InducedCategory.homMk ψ.hom.hom)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  left_inv := rfl
  right_inv := rfl
  continuous_toFun := by
    refine ⟨continuous_induced_rng.mpr continuous_induced_dom, ?_⟩
    rw [InducedCategory.continuous_total_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact (GroupoidReduction.objectHomeomorph (BlowUp G f) (f ⁻¹' F)).continuous.comp
        (TauCeti.continuous_source_fullSubcategory InducedCategory.continuous_source)
    · exact (GroupoidReduction.objectHomeomorph (BlowUp G f) (f ⁻¹' F)).continuous.comp
        (TauCeti.continuous_target_fullSubcategory InducedCategory.continuous_target)
    · refine (TauCeti.isEmbedding_total_fullSubcategory (C := G)).continuous_iff.mpr ?_
      exact (InducedCategory.continuous_mapTotal_inducedFunctor f).comp
        (TauCeti.isEmbedding_total_fullSubcategory
          (C := BlowUp G f) (P := fun u : BlowUp G f ↦ u ∈ f ⁻¹' F)).continuous
  continuous_invFun := by
    refine ⟨continuous_induced_rng.mpr continuous_induced_dom, ?_⟩
    refine (TauCeti.isEmbedding_total_fullSubcategory
      (C := BlowUp G f) (P := fun u : BlowUp G f ↦ u ∈ f ⁻¹' F)).continuous_iff.mpr ?_
    rw [InducedCategory.continuous_total_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact continuous_subtype_val.comp InducedCategory.continuous_source
    · exact continuous_subtype_val.comp InducedCategory.continuous_target
    · exact (TauCeti.isEmbedding_total_fullSubcategory (C := G)).continuous.comp
        (InducedCategory.continuous_mapTotal_inducedFunctor
          (GroupoidReduction.restrictPreimage f F))

/-- **Corollary (`\label{cor-gx-essen-prin}`, `main.tex:819`)**: if `f : X → G^{(0)}` is a
continuous, open surjection, then `G` is essentially principal if and only if `G[X]` is
essentially principal. -/
theorem isEssentiallyPrincipal_iff_blowUp {G : Type*} [Category G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] {X : Type*} [TopologicalSpace X] {f : X → G}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    IsEssentiallyPrincipal G ↔ IsEssentiallyPrincipal (BlowUp G f) := by
  rw [isEssentiallyPrincipal_iff_forall_closed_invariant_reduction,
    isEssentiallyPrincipal_iff_forall_closed_invariant_reduction]
  refine ⟨fun hG C hC_closed hC_inv ↦ ?_, fun hGX F hF_closed hF_inv ↦ ?_⟩
  · let F : Set G := f '' C
    have hCF : f ⁻¹' F = C := IsInvariantSubset.preimage_image_blowUp f hC_inv
    have hF_closed : IsClosed F :=
      (hf_open.isQuotientMap hf_cont hf_surj).isClosed_preimage.mp (hCF.symm ▸ hC_closed)
    have hblow_tp : IsTopologicallyPrincipal
        (BlowUp (GroupoidReduction G F) (GroupoidReduction.restrictPreimage f F)) :=
      (isTopologicallyPrincipal_iff_blowUp (GroupoidReduction.continuous_restrictPreimage hf_cont F)
        (GroupoidReduction.isOpenMap_restrictPreimage hf_open F)
        (GroupoidReduction.surjective_restrictPreimage hf_surj F)).mp
        (hG F hF_closed (IsInvariantSubset.image_blowUp hf_surj hC_inv))
    have hred_tp := (blowUp_reduction_iso f F).isTopologicallyPrincipal_iff.mpr hblow_tp
    rwa [hCF] at hred_tp
  · have hblow_tp : IsTopologicallyPrincipal
        (BlowUp (GroupoidReduction G F) (GroupoidReduction.restrictPreimage f F)) :=
      (blowUp_reduction_iso f F).isTopologicallyPrincipal_iff.mp
        (hGX (f ⁻¹' F) (hF_closed.preimage hf_cont) (IsInvariantSubset.preimage_blowUp f hF_inv))
    exact (isTopologicallyPrincipal_iff_blowUp
      (GroupoidReduction.continuous_restrictPreimage hf_cont F)
      (GroupoidReduction.isOpenMap_restrictPreimage hf_open F)
      (GroupoidReduction.surjective_restrictPreimage hf_surj F)).mpr hblow_tp

/-- **Theorem (`\label{thm-top-ess-prin}`, `main.tex:776`)**: if `G` and `H` are equivalent
groupoids, then:
1. `G` is topologically principal if and only if `H` is topologically principal; and
2. `G` is essentially principal if and only if `H` is essentially principal. -/
theorem topologically_and_essentially_principal_of_equivalence
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    (h : EquivalentGroupoids G H) :
    (IsTopologicallyPrincipal G ↔ IsTopologicallyPrincipal H) ∧
      (IsEssentiallyPrincipal G ↔ IsEssentiallyPrincipal H) := by
  obtain ⟨X, Y, tX, tY, lcX, t2X, lcY, t2Y, f, g, hf_cont, hf_open, hf_surj,
    hg_cont, hg_open, hg_surj, ⟨φ⟩⟩ := equivalentGroupoids_iff_exists_blowUp_iso.mp h
  refine ⟨?_, ?_⟩
  · exact (isTopologicallyPrincipal_iff_blowUp hf_cont hf_open hf_surj).trans
      (φ.isTopologicallyPrincipal_iff.trans
        (isTopologicallyPrincipal_iff_blowUp hg_cont hg_open hg_surj).symm)
  · exact (isEssentiallyPrincipal_iff_blowUp hf_cont hf_open hf_surj).trans
      (φ.isEssentiallyPrincipal_iff.trans
        (isEssentiallyPrincipal_iff_blowUp hg_cont hg_open hg_surj).symm)

/-! ### 3. Étale and Effective Groupoids (`main.tex:862–895`) -/

/-- A topological groupoid `G` is *étale* (`main.tex:862`) when its source and target maps are
local homeomorphisms (`CategoryTheory.IsEtaleCategory G`). -/
abbrev IsEtaleGroupoid (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  CategoryTheory.IsEtaleCategory G

theorem isEtaleGroupoid_iff (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    IsEtaleGroupoid G ↔ CategoryTheory.IsEtaleCategory G := Iff.rfl

/-- An étale groupoid `G` is *effective* (`main.tex:862–864`) if the interior of its isotropy
bundle (`TauCeti.ineffectiveArrows G`) is reduced to the unit space
`Set.range (fun u : G ↦ ⟨u, u, 𝟙 u⟩)`. -/
def IsEffectiveEtaleGroupoid (G : Type*) [Category G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  IsEtaleGroupoid G ∧
    TauCeti.ineffectiveArrows G = Set.range fun u : G ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G)

/-- **Renault's Proposition (`ren:irms08` Prop. 3.6, `main.tex:865–866`)**: every topologically
principal Hausdorff étale groupoid is effective. -/
theorem IsTopologicallyPrincipal.isEffectiveEtaleGroupoid {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [TauCeti.IsTopologicalGroupoid G] [T2Space (Quiver.Total G)]
    (het : IsEtaleGroupoid G) (htp : IsTopologicallyPrincipal G) :
    IsEffectiveEtaleGroupoid G := by
  let := Groupoid.ofIsGroupoid (C := G)
  refine ⟨het, ?_⟩
  ext a
  refine ⟨fun ha ↦ ?_, ?_⟩
  · by_contra haR
    let R := Set.range fun u : G ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G)
    have hR_closed : IsClosed R :=
      TauCeti.isClosed_range_unit TauCeti.IsTopologicalGroupoid.continuous_unit
        TauCeti.IsTopologicalGroupoid.continuous_source
    let W := TauCeti.ineffectiveArrows G ∩ Rᶜ
    have hW_open : IsOpen W := TauCeti.isOpen_ineffectiveArrows.inter hR_closed.isOpen_compl
    have haW : a ∈ W := ⟨ha, haR⟩
    have hU_open : IsOpen (Quiver.Total.left '' W) :=
      het.isLocalHomeomorph_source.isOpenMap W hW_open
    obtain ⟨u, ⟨b, ⟨hb_ineff, hb_notR⟩, hbl⟩, hsub⟩ :=
      htp.inter_open_nonempty (Quiver.Total.left '' W) hU_open ⟨a.left, a, haW, rfl⟩
    have hbr : b.right = b.left := (TauCeti.left_eq_right_of_mem_ineffectiveArrows hb_ineff).symm
    rcases b with ⟨w₁, w₂, g⟩
    dsimp only at hbl hbr
    subst w₁
    subst w₂
    have hg : g = 𝟙 u := @Subsingleton.elim _ hsub g (𝟙 u)
    exact hb_notR ⟨u, by simp [hg]⟩
  · rintro ⟨u, rfl⟩
    exact TauCeti.id_mem_ineffectiveArrows het.isLocalHomeomorph_source u

/-- **Renault's Proposition (`ren:irms08` Prop. 3.6, `main.tex:866–867`)**: every second-countable
locally compact Hausdorff effective étale groupoid is topologically principal. -/
theorem IsEffectiveEtaleGroupoid.isTopologicallyPrincipal {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [IsOpenGroupoid G] [SecondCountableTopology (Quiver.Total G)]
    (heff : IsEffectiveEtaleGroupoid G) :
    IsTopologicallyPrincipal G := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have : BaireSpace G := inferInstance
  let R := Set.range fun u : G ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G)
  have hR_clopen : IsClopen R :=
    TauCeti.isClopen_range_unit TauCeti.IsTopologicalGroupoid.continuous_unit
      heff.1.isLocalHomeomorph_source
  obtain ⟨ℬ, hℬ_count, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis (Quiver.Total G)
  have hcover : ∀ a ∈ Rᶜ, ∃ B ∈ ℬ, a ∈ B ∧ ∃ K : Set (Quiver.Total G),
      IsCompact K ∧ B ⊆ K ∧ K ⊆ Rᶜ ∧ Set.InjOn Quiver.Total.left K := by
    intro a ha
    obtain ⟨W, hW_nhds, hinj⟩ := isLocallyInjective_iff_nhds.mp
      heff.1.isLocalHomeomorph_source.isLocallyInjective a
    obtain ⟨K, ⟨hK_nhds, hK_comp⟩, hK_sub⟩ := (compact_basis_nhds a).mem_iff.mp
      (Filter.inter_mem hW_nhds (hR_clopen.1.isOpen_compl.mem_nhds ha))
    obtain ⟨B, hBℬ, haB, hBK⟩ := hℬ_basis.mem_nhds_iff.mp hK_nhds
    exact ⟨B, hBℬ, haB, K, hK_comp, hBK, fun b hb ↦ (hK_sub hb).2,
      hinj.mono fun b hb ↦ (hK_sub hb).1⟩
  let ℬ₀ : Set (Set (Quiver.Total G)) :=
    { B ∈ ℬ | ∃ K : Set (Quiver.Total G),
      IsCompact K ∧ B ⊆ K ∧ K ⊆ Rᶜ ∧ Set.InjOn Quiver.Total.left K }
  have hℬ₀_count : ℬ₀.Countable := hℬ_count.mono fun _ h ↦ h.1
  let E : Set (Quiver.Total G) → Set G := fun B ↦
    Quiver.Total.left '' (B ∩ { a : Quiver.Total G | a.left = a.right })
  have hdense_compl : ∀ B ∈ ℬ₀, Dense (closure (E B))ᶜ := by
    rintro B ⟨hBℬ, K, hK_comp, hBK, hKR, hK_inj⟩
    have hB_open : IsOpen B := hℬ_basis.isOpen hBℬ
    let F_K : Set G := Quiver.Total.left '' (K ∩ { a : Quiver.Total G | a.left = a.right })
    have hFK_closed : IsClosed F_K :=
      ((hK_comp.inter_right
        (isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_source
          TauCeti.IsTopologicalGroupoid.continuous_target)).image
        TauCeti.IsTopologicalGroupoid.continuous_source).isClosed
    have hEB_sub : closure (E B) ⊆ F_K :=
      hFK_closed.closure_subset_iff.mpr
        (Set.image_mono (Set.inter_subset_inter_left _ hBK))
    refine dense_compl_of_interior_eq_empty ?_
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨_, hau, ⟨a, ⟨haB, _⟩, rfl⟩⟩ :=
      (mem_closure_iff.mp (interior_subset hu)) (interior (closure (E B)))
        isOpen_interior hu
    let U : Set (Quiver.Total G) := B ∩ (Quiver.Total.left ⁻¹' interior (closure (E B)))
    have hU_open : IsOpen U := hB_open.inter (isOpen_interior.preimage
      TauCeti.IsTopologicalGroupoid.continuous_source)
    have haU : a ∈ U := ⟨haB, hau⟩
    have hU_sub : U ⊆ { c : Quiver.Total G | c.left = c.right } := by
      intro c ⟨hcB, hcu⟩
      obtain ⟨a', ⟨ha'K, ha'lr⟩, ha'c⟩ := hEB_sub (interior_subset hcu)
      have hca' : c = a' := hK_inj (hBK hcB) ha'K ha'c.symm
      rw [hca']
      exact ha'lr
    have ha_ineff : a ∈ TauCeti.ineffectiveArrows G :=
      TauCeti.mem_ineffectiveArrows_iff.mpr (Filter.mem_of_superset (hU_open.mem_nhds haU) hU_sub)
    rw [heff.2] at ha_ineff
    exact hKR (hBK haB) ha_ineff
  have hsub : (⋂ B ∈ ℬ₀, (closure (E B))ᶜ) ⊆ { u : G | Subsingleton (u ⟶ u) } := by
    intro u hu
    by_contra hnot
    simp only [Set.mem_ofPred_eq] at hnot
    rw [subsingleton_iff] at hnot
    push Not at hnot
    obtain ⟨f, g, hfg⟩ := hnot
    let a : Quiver.Total G := ⟨u, u, f ≫ inv g⟩
    have haR : a ∈ Rᶜ := by
      rintro ⟨v, hv⟩
      have hvu : v = u := congrArg Quiver.Total.left hv
      subst hvu
      have h1 : f ≫ inv g = 𝟙 v := (eq_of_heq (Quiver.Total.mk.inj hv).2.2).symm
      exact hfg (((IsIso.comp_inv_eq g).mp h1).trans (Category.id_comp g))
    obtain ⟨B, hBℬ, haB, K, hK⟩ := hcover a haR
    have hu_mem := Set.mem_iInter₂.mp hu B ⟨hBℬ, K, hK⟩
    exact hu_mem (subset_closure ⟨a, ⟨haB, rfl⟩, rfl⟩)
  exact (dense_biInter_of_isOpen (fun _ _ ↦ isClosed_closure.isOpen_compl)
    hℬ₀_count hdense_compl).mono hsub

/-- **Example (`\label{ex-not-etale}`, `main.tex:872–883`)**: if `f : X → G^{(0)}` is a
continuous map with some non-discrete fiber `f⁻¹(u)` (in particular for a continuous, open
surjection with a non-discrete fiber), then `G[X]` is not étale. -/
theorem not_isEtaleCategory_blowUp_of_not_discreteTopology_fiber
    {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G]
    {X : Type*} [TopologicalSpace X] {f : X → G}
    (hf_cont : Continuous f) {u : G} (hfib : ¬ DiscreteTopology (f ⁻¹' {u})) :
    ¬ CategoryTheory.IsEtaleCategory (BlowUp G f) := by
  intro het
  have := InducedCategory.isTopologicalCategory_of_continuous hf_cont
  have hunit_open : IsOpen (Set.range fun x : BlowUp G f ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total (BlowUp G f))) :=
    (CategoryTheory.IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory
      (C := BlowUp G f)).isOpen_range
  rw [discreteTopology_iff_isOpen_singleton] at hfib
  push Not at hfib
  obtain ⟨x₀, hx₀_not_open⟩ := hfib
  let φ : (f ⁻¹' {u}) → Quiver.Total (BlowUp G f) := fun y ↦
    ⟨y.1, x₀.1, InducedCategory.homMk (eqToHom (y.2.trans x₀.2.symm))⟩
  have hφ_cont : Continuous φ := by
    rw [InducedCategory.continuous_total_iff]
    refine ⟨continuous_subtype_val, continuous_const, ?_⟩
    have hconst : ((inducedFunctor f).toPrefunctor.mapTotal ∘ φ) =
        fun _ : f ⁻¹' {u} ↦ (⟨u, u, 𝟙 u⟩ : Quiver.Total G) := by
      funext y
      have hyu : f y.1 = u := y.2
      have hxu : f x₀.1 = u := x₀.2
      dsimp only [Function.comp_apply, φ]
      apply Quiver.Total.ext hyu hxu
      dsimp only [Prefunctor.mapTotal, Functor.toPrefunctor,
        inducedFunctor, InducedCategory.homMk_hom]
      have h1 : ∀ (a b c : G) (hab : a = b) (hbc : b = c),
          eqToHom hab ≍ (𝟙 c : c ⟶ c) := by rintro _ _ _ rfl rfl; exact HEq.rfl
      exact h1 (f y.1) (f x₀.1) u (hyu.trans hxu.symm) hxu
    rw [hconst]
    exact continuous_const
  have hpre : φ ⁻¹' (Set.range fun x : BlowUp G f ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total (BlowUp G f))) = {x₀} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact Subtype.ext ((congrArg Quiver.Total.left hz).symm.trans
        (congrArg Quiver.Total.right hz))
    · rintro rfl
      refine ⟨y.1, ?_⟩
      apply Quiver.Total.ext rfl rfl
      simp
  exact hx₀_not_open (hpre ▸ hunit_open.preimage hφ_cont)

/-- **Remark (`[Effective]`, `main.tex:887–895`)**: if `G` and `H` are equivalent
second-countable étale groupoids, then `G` is effective if and only if `H` is effective. -/
theorem isEffectiveEtaleGroupoid_iff_of_secondCountable
    {G : Type*} {H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H]
    [SecondCountableTopology (Quiver.Total G)] [SecondCountableTopology (Quiver.Total H)]
    (hetG : IsEtaleGroupoid G) (hetH : IsEtaleGroupoid H) (heq : EquivalentGroupoids G H) :
    IsEffectiveEtaleGroupoid G ↔ IsEffectiveEtaleGroupoid H := by
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := H)
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · exact ((topologically_and_essentially_principal_of_equivalence heq).1.mp
      hG.isTopologicallyPrincipal).isEffectiveEtaleGroupoid hetH
  · exact ((topologically_and_essentially_principal_of_equivalence heq).1.mpr
      hH.isTopologicallyPrincipal).isEffectiveEtaleGroupoid hetG

end Papers.arxiv_2203_15620
