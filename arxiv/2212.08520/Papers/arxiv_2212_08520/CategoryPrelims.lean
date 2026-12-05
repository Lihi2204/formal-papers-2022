module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2212_08520.Defs
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Categorical Preliminaries for `arXiv:2212.08520v1`

This module formalizes Section 2.1 (`Category theory`, lines 64–99, Definitions 2.1–2.5 and
Figure 1 `\label{fig,0}`) of Abha Tripathi and S. P. Tiwari, *On categories of spaces with
$L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras (dialgebras)*
(`arXiv:2212.08520v1`), in standard Lean axioms:

1. **Zero objects and zero morphisms** (Definition 2.1): canonical zero morphisms `zeroHom`
   induced by `CategoryTheory.Limits.IsZero.hasZeroMorphisms`, unique factorization through any
   zero object (`eq_zeroHom`), independence of the chosen zero object (`zeroHom_eq_zeroHom`),
   and absorption under composition (`comp_zeroHom`, `zeroHom_comp`).
2. **Semiadditive categories** (Definition 2.2): `Semiadditive.ofPreadditive` showing every
   `Preadditive` category is `Semiadditive`, together with zero-absorption laws
   (`comp_zero_of_semiadditive`, `zero_comp_of_semiadditive`) under cancellative hom-monoids.
3. **$(F, G)$-dialgebras** (Definition 2.4): the category structure `Dialgebra.instCategory` on
   `Dialgebra F G`, extensionality and composition API (`Dialgebra.hom_ext`, `Dialgebra.id_f`,
   `Dialgebra.comp_f`), and the forgetful functor `Dialgebra.forget`.
4. **Universal-arrow characterization of adjunctions** (Definition 2.5, `\label{adj0}`, Figure 1):
   `Adjunction.isUniversalArrowLeftAdjoint_unit`, `IsUniversalArrowLeftAdjoint.adjunction`,
   `IsUniversalArrowLeftAdjoint.adjunction_unit`, and
   `nonempty_adjunction_iff_exists_isUniversalArrowLeftAdjoint`.
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory

/-! ### 1. Zero Morphisms from Zero Objects -/

section ZeroHom

variable {C : Type*} [Category* C]

/-- Canonical zero morphism `X ⟶ Y` induced by a zero object `Z` via
`Limits.IsZero.hasZeroMorphisms`. -/
@[expose] noncomputable def zeroHom {Z : C} (hZ : Limits.IsZero Z) (X Y : C) : X ⟶ Y :=
  let _ := hZ.hasZeroMorphisms
  (0 : X ⟶ Y)

/-- Definitional unfolding of `zeroHom` as the composite `hZ.from_ X ≫ hZ.to_ Y`. -/
lemma zeroHom_def {Z : C} (hZ : Limits.IsZero Z) (X Y : C) :
    zeroHom hZ X Y = hZ.from_ X ≫ hZ.to_ Y := rfl

/-- Any composite `X ⟶ Z ⟶ Y` factoring through a zero object `Z` equals `zeroHom hZ X Y`. -/
theorem eq_zeroHom {Z : C} (hZ : Limits.IsZero Z) {X Y : C}
    (f : X ⟶ Z) (g : Z ⟶ Y) : f ≫ g = zeroHom hZ X Y := by
  rw [zeroHom_def, hZ.eq_from f, hZ.eq_to g]

/-- The canonical zero morphism `X ⟶ Y` is independent of the choice of zero object. -/
theorem zeroHom_eq_zeroHom {Z₁ Z₂ : C}
    (hZ₁ : Limits.IsZero Z₁) (hZ₂ : Limits.IsZero Z₂) (X Y : C) :
    zeroHom hZ₁ X Y = zeroHom hZ₂ X Y := by
  calc zeroHom hZ₁ X Y
      = hZ₁.from_ X ≫ hZ₁.to_ Y := rfl
    _ = (hZ₁.from_ X ≫ hZ₁.to_ Z₂) ≫ hZ₂.to_ Y := by
        rw [Category.assoc, hZ₁.eq_of_src (hZ₁.to_ Y) (hZ₁.to_ Z₂ ≫ hZ₂.to_ Y)]
    _ = zeroHom hZ₂ X Y := eq_zeroHom hZ₂ _ _

/-- Pre-composing with a morphism preserves `zeroHom`. -/
@[simp] lemma comp_zeroHom {Z : C} (hZ : Limits.IsZero Z) {W X : C}
    (f : W ⟶ X) (Y : C) : f ≫ zeroHom hZ X Y = zeroHom hZ W Y := by
  let _ := hZ.hasZeroMorphisms
  exact Limits.comp_zero

/-- Post-composing with a morphism preserves `zeroHom`. -/
@[simp] lemma zeroHom_comp {Z : C} (hZ : Limits.IsZero Z) (X : C) {Y W : C}
    (g : Y ⟶ W) : zeroHom hZ X Y ≫ g = zeroHom hZ X W := by
  let _ := hZ.hasZeroMorphisms
  exact Limits.zero_comp

/-- When `C` already carries `Limits.HasZeroMorphisms C`, `zeroHom hZ X Y` coincides with `0`. -/
@[simp] theorem zeroHom_eq_zero [Limits.HasZeroMorphisms C] {Z : C} (hZ : Limits.IsZero Z)
    (X Y : C) : zeroHom hZ X Y = 0 := by
  rw [zeroHom_def, hZ.eq_of_src (hZ.to_ Y) 0, Limits.comp_zero]

end ZeroHom

/-! ### 2. Semiadditive Categories -/

section Semiadditive

/-- Every `Preadditive` category is `Semiadditive`. -/
@[instance_reducible, expose] def Semiadditive.ofPreadditive (C : Type*) [Category* C]
    [Preadditive C] : Semiadditive C where
  homAddCommMonoid _ _ := inferInstance
  add_comp _ _ _ f g h := Preadditive.comp_add _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.add_comp _ _ _ f g h

/-- In a semiadditive category with right-cancellative hom-monoids, post-composing with `0`
yields `0`. -/
theorem comp_zero_of_semiadditive {C : Type*} [Category* C] [Semiadditive C]
    {A B : C} (f : A ⟶ B) (D : C) [IsRightCancelAdd (A ⟶ D)] :
    f ≫ (0 : B ⟶ D) = 0 := by
  apply add_right_cancel (b := f ≫ (0 : B ⟶ D))
  rw [← Semiadditive.add_comp_apply, zero_add, zero_add]

/-- In a semiadditive category with right-cancellative hom-monoids, pre-composing with `0`
yields `0`. -/
theorem zero_comp_of_semiadditive {C : Type*} [Category* C] [Semiadditive C]
    (A : C) {B D : C} (g : B ⟶ D) [IsRightCancelAdd (A ⟶ D)] :
    (0 : A ⟶ B) ≫ g = 0 := by
  apply add_right_cancel (b := (0 : A ⟶ B) ≫ g)
  rw [← Semiadditive.comp_add_apply, zero_add, zero_add]

end Semiadditive

/-! ### 3. Category of `(F, G)`-Dialgebras -/

namespace Dialgebra

/-- `(F, G)`-dialgebras and their homomorphisms form a category. -/
instance instCategory {C : Type*} [Category* C] {D : Type*} [Category* D] (F G : C ⥤ D) :
    Category (Dialgebra F G) where
  Hom := Hom
  id X := { f := 𝟙 X.carrier }
  comp α β :=
    { f := α.f ≫ β.f
      comm := by
        rw [F.map_comp, Category.assoc, β.comm, ← Category.assoc, α.comm,
          Category.assoc, ← G.map_comp] }
  id_comp α := Hom.ext (Category.id_comp α.f)
  comp_id α := Hom.ext (Category.comp_id α.f)
  assoc α β γ := Hom.ext (Category.assoc α.f β.f γ.f)

section Category

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F G : C ⥤ D}

/-- Extensionality for `(F, G)`-dialgebra homomorphisms. -/
@[ext] lemma hom_ext {X Y : Dialgebra F G} {α β : X ⟶ Y} (h : α.f = β.f) : α = β :=
  Hom.ext h

/-- Underlying morphism of the identity homomorphism on a dialgebra. -/
@[simp, grind =] lemma id_f (X : Dialgebra F G) : (𝟙 X : X ⟶ X).f = 𝟙 X.carrier := rfl

/-- Underlying morphism of a composite of dialgebra homomorphisms. -/
@[simp, grind =] lemma comp_f {X Y Z : Dialgebra F G} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).f = α.f ≫ β.f := rfl

end Category

/-- The forgetful functor `Dialgebra F G ⥤ C` sending each dialgebra to its carrier. -/
@[expose, simps] def forget {C : Type*} [Category* C] {D : Type*} [Category* D] (F G : C ⥤ D) :
    Dialgebra F G ⥤ C where
  obj X := X.carrier
  map α := α.f

end Dialgebra

/-! ### 4. Universal-Arrow Characterization of Adjunctions -/

section UniversalArrowAdjunction

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- The unit of any adjunction `F ⊣ G` satisfies the universal-arrow property
`IsUniversalArrowLeftAdjoint F G adj.unit`. -/
theorem Adjunction.isUniversalArrowLeftAdjoint_unit {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsUniversalArrowLeftAdjoint F G adj.unit :=
  isUniversalArrowLeftAdjoint_iff.mpr fun X Y f ↦
    ⟨(adj.homEquiv X Y).symm f, (adj.homEquiv X Y).apply_symm_apply f,
      fun _ hg ↦ (adj.homEquiv X Y).eq_symm_apply.mpr hg⟩

/-- A natural transformation `Φ : 𝟭 C ⟶ F ⋙ G` satisfying `IsUniversalArrowLeftAdjoint F G Φ`
determines an adjunction `F ⊣ G`. -/
noncomputable def IsUniversalArrowLeftAdjoint.adjunction {F : C ⥤ D} {G : D ⥤ C}
    {Φ : 𝟭 C ⟶ F ⋙ G} (hΦ : IsUniversalArrowLeftAdjoint F G Φ) : F ⊣ G := by
  have hΦ' := isUniversalArrowLeftAdjoint_iff.mp hΦ
  let e : ∀ (X : C) (Y : D), (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y) := fun X Y ↦
    { toFun := fun g ↦ Φ.app X ≫ G.map g
      invFun := fun f ↦ (hΦ' X Y f).choose
      left_inv := fun g ↦ ((hΦ' X Y (Φ.app X ≫ G.map g)).choose_spec.2 g rfl).symm
      right_inv := fun f ↦ (hΦ' X Y f).choose_spec.1 }
  refine Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {X' X Y} k f ↦ ?_
      homEquiv_naturality_right := fun _ _ ↦ by dsimp [e]; rw [G.map_comp, Category.assoc] }
  apply (e X' Y).injective
  have h1 : e X' Y ((e X' Y).symm (k ≫ f)) = k ≫ f := (e X' Y).apply_symm_apply (k ≫ f)
  have h2 : e X Y ((e X Y).symm f) = f := (e X Y).apply_symm_apply f
  rw [h1]; dsimp [e] at h2 ⊢
  rw [G.map_comp, ← Category.assoc, ← Functor.comp_map, ← Φ.naturality k, Functor.id_map,
    Category.assoc, h2]

/-- Evaluation of `homEquiv` for the adjunction constructed from a universal arrow. -/
@[simp] lemma IsUniversalArrowLeftAdjoint.adjunction_homEquiv_apply {F : C ⥤ D} {G : D ⥤ C}
    {Φ : 𝟭 C ⟶ F ⋙ G} (hΦ : IsUniversalArrowLeftAdjoint F G Φ) (X : C) (Y : D)
    (g : F.obj X ⟶ Y) :
    hΦ.adjunction.homEquiv X Y g = Φ.app X ≫ G.map g := by
  simp [IsUniversalArrowLeftAdjoint.adjunction]

/-- The unit of the adjunction constructed from `Φ` coincides with `Φ`. -/
@[simp] lemma IsUniversalArrowLeftAdjoint.adjunction_unit {F : C ⥤ D} {G : D ⥤ C}
    {Φ : 𝟭 C ⟶ F ⋙ G} (hΦ : IsUniversalArrowLeftAdjoint F G Φ) : hΦ.adjunction.unit = Φ := by
  ext X; simp [IsUniversalArrowLeftAdjoint.adjunction]

/-- Two functors `F : C ⥤ D` and `G : D ⥤ C` admit an adjunction `F ⊣ G` if and only if there
exists a natural transformation `Φ : 𝟭 C ⟶ F ⋙ G` satisfying `IsUniversalArrowLeftAdjoint F G Φ`. -/
theorem nonempty_adjunction_iff_exists_isUniversalArrowLeftAdjoint {F : C ⥤ D} {G : D ⥤ C} :
    Nonempty (F ⊣ G) ↔ ∃ Φ : 𝟭 C ⟶ F ⋙ G, IsUniversalArrowLeftAdjoint F G Φ :=
  ⟨fun ⟨adj⟩ ↦ ⟨adj.unit, Adjunction.isUniversalArrowLeftAdjoint_unit adj⟩,
    fun ⟨_, hΦ⟩ ↦ ⟨hΦ.adjunction⟩⟩

end UniversalArrowAdjunction

end

end Papers.arxiv_2212_08520
