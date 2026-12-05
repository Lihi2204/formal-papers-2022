module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Morehouse, "$2$-Categories from a
   Gray Perspective", arXiv:2203.08783, https://arxiv.org/abs/2203.08783. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08783.GlobalElements
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.Sesquicategory
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoFunctor
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatGray
public import PaperLib.CategoryTheory.Bicategory.Monad
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Lax
public import Mathlib.CategoryTheory.Bicategory.Functor.Oplax
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.Bicategory.Monad.Basic

/-!
# Lax Functors and Bénabou's Monad Observation for $2$-Categories

Formalizes Section 6 Parts 1–2 (*"Lax Functoriality"*) of Edward Morehouse's *"$2$-Categories
from a Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms:

1. **Lax, oplax, pseudo, and strict functors between $2$-categories**: bridges `TwoFunctor C D`
   with `Pseudofunctor`, `LaxFunctor`, and `OplaxFunctor` over `TwoCategory.toBicategory`, extracts
   `θ₀`, `θ₂`, `oplaxθ₀`, `oplaxθ₂`, and proves `\eqref{comparitor unit law}`,
   `\eqref{comparitor associative law}`, `\eqref{comparitor unit naturality}`, and
   `\eqref{comparitor composition naturality}`.
2. **Non-composability of unstratified diagrams and Bénabou's observation**: witnesses composable
   arrows/disks in `NatLeTwoCat` whose naive codomain slices under `natSqLaxFunctor` have distinct
   middle $1$-cell boundaries, builds `benabouTerminalLaxMonadEquiv`, and constructs the
   non-strict lax global element `nonStrictBoolGlobalLax` in `BoolOrTwoCat`.

## Source correspondence

- `content/parts/lax_functoriality.tex` (Section 6, Parts 1–2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Bicategory CategoryTheory.Sesquicategory CategoryTheory.TwoCategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u


/-! ## 1. Lax, Oplax, Pseudo, and Strict Functors Between $2$-Categories -/

section LaxAndStrictFunctors

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

variable {C : Type u₁} [TwoCategory.{w₁, v₁} C] {D : Type u₂} [TwoCategory.{w₂, v₂} D]

/-- Underlying pseudofunctor between strict bicategories induced by a strict $2$-functor. -/
@[expose] def twoFunctorToPseudofunctor (F : TwoFunctor C D) : Pseudofunctor C D :=
  F.toStrictPseudofunctor.toPseudofunctor

/-- Underlying lax functor between $2$-categories induced by a strict $2$-functor. -/
@[expose] def twoFunctorToLaxFunctor (F : TwoFunctor C D) : LaxFunctor C D :=
  (twoFunctorToPseudofunctor F).toLax

/-- Underlying oplax functor between $2$-categories induced by a strict $2$-functor. -/
@[expose] def twoFunctorToOplaxFunctor (F : TwoFunctor C D) : OplaxFunctor C D :=
  F.toOplaxFunctor

/-- Nullary lax comparitor disk `θ₀ F A : 𝟙 (F.obj A) ⟶ F.map (𝟙 A)`. -/
@[expose] def θ₀ (F : LaxFunctor C D) (A : C) : 𝟙 (F.obj A) ⟶ F.map (𝟙 A) := F.mapId A
@[simp, grind =] theorem θ₀_apply (F : LaxFunctor C D) (A : C) : θ₀ F A = F.mapId A := rfl

/-- Binary lax comparitor disk `θ₂ F f g : F.map f ≫ F.map g ⟶ F.map (f ≫ g)`. -/
@[expose] def θ₂ (F : LaxFunctor C D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    F.map f ≫ F.map g ⟶ F.map (f ≫ g) := F.mapComp f g
@[simp, grind =] theorem θ₂_apply (F : LaxFunctor C D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    θ₂ F f g = F.mapComp f g := rfl

/-- Nullary oplax comparitor disk `oplaxθ₀ F A : F.map (𝟙 A) ⟶ 𝟙 (F.obj A)`. -/
@[expose] def oplaxθ₀ (F : OplaxFunctor C D) (A : C) : F.map (𝟙 A) ⟶ 𝟙 (F.obj A) := F.mapId A
@[simp, grind =] theorem oplaxθ₀_apply (F : OplaxFunctor C D) (A : C) :
    oplaxθ₀ F A = F.mapId A := rfl

/-- Binary oplax comparitor disk `oplaxθ₂ F f g : F.map (f ≫ g) ⟶ F.map f ≫ F.map g`. -/
@[expose] def oplaxθ₂ (F : OplaxFunctor C D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    F.map (f ≫ g) ⟶ F.map f ≫ F.map g := F.mapComp f g
@[simp, grind =] theorem oplaxθ₂_apply (F : OplaxFunctor C D) {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) : oplaxθ₂ F f g = F.mapComp f g := rfl

/-- Promote a lax functor with invertible nullary and binary comparitors to a pseudofunctor. -/
noncomputable def pseudofunctorOfLaxIso (F : LaxFunctor C D)
    [∀ A : C, IsIso (θ₀ F A)] [∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), IsIso (θ₂ F f g)] :
    Pseudofunctor C D :=
  let _ : ∀ A : C, IsIso (F.mapId A) := fun A => by
    simpa [θ₀_apply] using inferInstanceAs (IsIso (θ₀ F A))
  let _ : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), IsIso (F.mapComp f g) := fun f g => by
    simpa [θ₂_apply] using inferInstanceAs (IsIso (θ₂ F f g))
  Pseudofunctor.mkOfLax' F

/-- Extensionality for `LaxFunctor` between $2$-categories. -/
theorem laxFunctor_ext {F G : LaxFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {A B : C} (f : A ⟶ B), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {A B : C} {f g : A ⟶ B} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α))
    (hmapId : ∀ A : C, HEq (F.mapId A) (G.mapId A))
    (hmapComp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  rcases F with ⟨⟨⟨⟨Fobj, Fmap⟩, Fmap₂⟩, _, _⟩, Fmid, Fmc, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨⟨Gobj, Gmap⟩, Gmap₂⟩, _, _⟩, Gmid, Gmc, _, _, _, _, _⟩
  dsimp at hobj hmap hmap₂ hmapId hmapComp; subst hobj
  have hm : @Fmap = @Gmap := by funext A B f; exact eq_of_heq (hmap f)
  subst hm
  have hm₂ : @Fmap₂ = @Gmap₂ := by funext A B f g α; exact eq_of_heq (hmap₂ α)
  subst hm₂
  have hmid : @Fmid = @Gmid := by funext A; exact eq_of_heq (hmapId A)
  subst hmid
  have hmc : @Fmc = @Gmc := by funext A B E f g; exact eq_of_heq (hmapComp f g)
  subst hmc; rfl

/-- A lax functor preserving $1$-cell identities and compositions on the nose with canonical
`eqToHom` binary comparitors induces a strict `TwoFunctor`. -/
def twoFunctorOfStrictLaxFunctor (F : LaxFunctor C D)
    (hid : ∀ A : C, F.map (𝟙 A) = 𝟙 (F.obj A))
    (hcomp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), F.map (f ≫ g) = F.map f ≫ F.map g)
    (hθ₂ : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), θ₂ F f g = eqToHom (hcomp f g).symm) :
    TwoFunctor C D where
  obj := F.obj; map := F.map; map₂ := F.map₂
  map_id := hid; map_comp := hcomp; map₂_id := F.map₂_id; map₂_comp := F.map₂_comp
  map₂_whiskerLeft := @fun _ _ _ f g g' β => by
    have hnat := F.mapComp_naturality_right f β
    change F.mapComp f g ≫ F.map₂ (f ◁₂ β) = (F.map f ◁₂ F.map₂ β) ≫ F.mapComp f g' at hnat
    rw [← θ₂_apply, ← θ₂_apply, hθ₂ f g, hθ₂ f g'] at hnat
    simpa [Category.assoc] using eqToHom (hcomp f g) ≫= hnat
  map₂_whiskerRight := @fun _ _ _ f f' α g => by
    have hnat := F.mapComp_naturality_left α g
    change F.mapComp f g ≫ F.map₂ (α ▷₂ g) = (F.map₂ α ▷₂ F.map g) ≫ F.mapComp f' g at hnat
    rw [← θ₂_apply, ← θ₂_apply, hθ₂ f g, hθ₂ f' g] at hnat
    simpa [Category.assoc] using eqToHom (hcomp f g) ≫= hnat

@[simp] theorem twoFunctorOfStrictLaxFunctor_toLaxFunctor (F : TwoFunctor C D) :
    twoFunctorOfStrictLaxFunctor (twoFunctorToLaxFunctor F) F.map_id F.map_comp
      (fun f g => θ₂_apply (twoFunctorToLaxFunctor F) f g) = F :=
  TwoFunctor.ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)

theorem twoFunctorToLaxFunctor_ofStrictLaxFunctor (F : LaxFunctor C D)
    (hid : ∀ A : C, F.map (𝟙 A) = 𝟙 (F.obj A))
    (hcomp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), F.map (f ≫ g) = F.map f ≫ F.map g)
    (hθ₀ : ∀ A : C, θ₀ F A = eqToHom (hid A).symm)
    (hθ₂ : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), θ₂ F f g = eqToHom (hcomp f g).symm) :
    twoFunctorToLaxFunctor (twoFunctorOfStrictLaxFunctor F hid hcomp hθ₂) = F :=
  laxFunctor_ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq ((θ₀_apply F A).symm.trans (hθ₀ A)).symm)
    (fun f g => heq_of_eq ((θ₂_apply F f g).symm.trans (hθ₂ f g)).symm)

/-- Left comparitor unit law in a strict $2$-category. -/
theorem comparitor_left_unit (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    eqToHom (Category.id_comp (F.map f)).symm ≫ (θ₀ F A ·₂ 𝟙 (F.map f)) ≫ θ₂ F (𝟙 A) f ≫
        eqToHom (congrArg F.map (Category.id_comp f)) = 𝟙 (F.map f) := by
  have h := F.map₂_leftUnitor_hom f
  change eqToHom (Category.id_comp (F.map f)) =
    (F.mapId A ▷₂ F.map f) ≫ F.mapComp (𝟙 A) f ≫ F.map₂ (eqToHom (Category.id_comp f)) at h
  rw [PrelaxFunctor.map₂_eqToHom, TwoCategory.hComp₂_id, θ₀_apply, θ₂_apply] at *
  simpa [Category.assoc] using eqToHom (Category.id_comp (F.map f)).symm ≫= h.symm

/-- Unconjugated rewrite form of the left comparitor unit law. -/
theorem comparitor_left_unit_eq (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    (θ₀ F A ▷₂ F.map f) ≫ θ₂ F (𝟙 A) f =
      eqToHom (Category.id_comp (F.map f)) ≫
        eqToHom (congrArg F.map (Category.id_comp f).symm) := by
  have h := F.map₂_leftUnitor f
  change F.map₂ (eqToHom (Category.id_comp f).symm) =
    eqToHom (Category.id_comp (F.map f)).symm ≫ (F.mapId A ▷₂ F.map f) ≫ F.mapComp (𝟙 A) f at h
  rw [PrelaxFunctor.map₂_eqToHom, ← θ₀_apply, ← θ₂_apply] at h
  simpa [Category.assoc] using eqToHom (Category.id_comp (F.map f)) ≫= h.symm

/-- Right comparitor unit law in a strict $2$-category. -/
theorem comparitor_right_unit (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    eqToHom (Category.comp_id (F.map f)).symm ≫ (𝟙 (F.map f) ·₂ θ₀ F B) ≫ θ₂ F f (𝟙 B) ≫
        eqToHom (congrArg F.map (Category.comp_id f)) = 𝟙 (F.map f) := by
  have h := F.map₂_rightUnitor_hom f
  change eqToHom (Category.comp_id (F.map f)) =
    (F.map f ◁₂ F.mapId B) ≫ F.mapComp f (𝟙 B) ≫ F.map₂ (eqToHom (Category.comp_id f)) at h
  rw [PrelaxFunctor.map₂_eqToHom, TwoCategory.id_hComp₂, θ₀_apply, θ₂_apply] at *
  simpa [Category.assoc] using eqToHom (Category.comp_id (F.map f)).symm ≫= h.symm

/-- Unconjugated rewrite form of the right comparitor unit law. -/
theorem comparitor_right_unit_eq (F : LaxFunctor C D) {A B : C} (f : A ⟶ B) :
    (F.map f ◁₂ θ₀ F B) ≫ θ₂ F f (𝟙 B) =
      eqToHom (Category.comp_id (F.map f)) ≫
        eqToHom (congrArg F.map (Category.comp_id f).symm) := by
  have h := F.map₂_rightUnitor f
  change F.map₂ (eqToHom (Category.comp_id f).symm) =
    eqToHom (Category.comp_id (F.map f)).symm ≫ (F.map f ◁₂ F.mapId B) ≫ F.mapComp f (𝟙 B) at h
  rw [PrelaxFunctor.map₂_eqToHom, ← θ₀_apply, ← θ₂_apply] at h
  simpa [Category.assoc] using eqToHom (Category.comp_id (F.map f)) ≫= h.symm

/-- Comparitor associative law in a strict $2$-category. -/
theorem comparitor_assoc (F : LaxFunctor C D) {A B E K : C} (f : A ⟶ B) (g : B ⟶ E) (h : E ⟶ K) :
    ((θ₂ F f g ·₂ 𝟙 (F.map h)) ≫ θ₂ F (f ≫ g) h) ≫ eqToHom (congrArg F.map (Category.assoc f g h)) =
      eqToHom (Category.assoc (F.map f) (F.map g) (F.map h)) ≫
        (𝟙 (F.map f) ·₂ θ₂ F g h) ≫ θ₂ F f (g ≫ h) := by
  have hassoc := F.map₂_associator f g h
  change (F.mapComp f g ▷₂ F.map h) ≫ F.mapComp (f ≫ g) h ≫
      F.map₂ (eqToHom (Category.assoc f g h)) =
    eqToHom (Category.assoc (F.map f) (F.map g) (F.map h)) ≫
      (F.map f ◁₂ F.mapComp g h) ≫ F.mapComp f (g ≫ h) at hassoc
  rw [PrelaxFunctor.map₂_eqToHom] at hassoc
  simpa [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂, θ₂_apply, Category.assoc] using hassoc

/-- Comparitor unit naturality (`θ₀ F A ≫ F.map₂ (𝟙 (𝟙 A)) = θ₀ F A`). -/
theorem comparitor_unit_naturality (F : LaxFunctor C D) (A : C) :
    θ₀ F A ≫ F.map₂ (𝟙 (𝟙 A)) = θ₀ F A := by rw [F.map₂_id, Category.comp_id]

/-- Comparitor composition naturality in a strict $2$-category. -/
theorem comparitor_comp_naturality (F : LaxFunctor C D) {A B E : C}
    {f f' : A ⟶ B} {g g' : B ⟶ E} (φ : f ⟶ f') (ψ : g ⟶ g') :
    θ₂ F f g ≫ F.map₂ (φ ·₂ ψ) = (F.map₂ φ ·₂ F.map₂ ψ) ≫ θ₂ F f' g' := by
  rw [TwoCategory.hComp₂_def, TwoCategory.hComp₂_def, F.map₂_comp, θ₂_apply, θ₂_apply]
  change F.mapComp f g ≫ F.map₂ (φ ▷ g) ≫ F.map₂ (f' ◁ ψ) =
    (F.map₂ φ ▷ F.map g ≫ F.map f' ◁ F.map₂ ψ) ≫ F.mapComp f' g'
  rw [F.mapComp_naturality_left_assoc, F.mapComp_naturality_right, Category.assoc]

/-- Dual oplax comparitor composition naturality in a strict $2$-category. -/
theorem oplax_comparitor_comp_naturality (F : OplaxFunctor C D) {A B E : C}
    {f f' : A ⟶ B} {g g' : B ⟶ E} (φ : f ⟶ f') (ψ : g ⟶ g') :
    F.map₂ (φ ·₂ ψ) ≫ oplaxθ₂ F f' g' = oplaxθ₂ F f g ≫ (F.map₂ φ ·₂ F.map₂ ψ) := by
  rw [TwoCategory.hComp₂_def, TwoCategory.hComp₂_def, F.map₂_comp, oplaxθ₂_apply, oplaxθ₂_apply]
  change (F.map₂ (φ ▷ g) ≫ F.map₂ (f' ◁ ψ)) ≫ F.mapComp f' g' =
    F.mapComp f g ≫ (F.map₂ φ ▷ F.map g ≫ F.map f' ◁ F.map₂ ψ)
  rw [Category.assoc, F.mapComp_naturality_right, F.mapComp_naturality_left_assoc]

end LaxAndStrictFunctors

/-! ## 2. Non-Composability of Unstratified Diagrams and Bénabou's Monad Observation -/

section UnstratifiedAndBenabou

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Vertical domain $1$-cell of a $2$-cell in a $2$-category. -/
@[expose] def cellDom {C : Type u₁} [TwoCategory.{w₁, v₁} C] {A B : C} {u v : A ⟶ B}
    (_ : u ⟶ v) : A ⟶ B := u
/-- Vertical codomain $1$-cell of a $2$-cell in a $2$-category. -/
@[expose] def cellCod {C : Type u₁} [TwoCategory.{w₁, v₁} C] {A B : C} {u v : A ⟶ B}
    (_ : u ⟶ v) : A ⟶ B := v

/-- Domain composite of the unstratified 2-slice diagram `(φ ·₂ 𝟙 h)` and `(𝟙 f ·₂ ψ)`. -/
def unstratifiedDomainComp {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    {A₀ A₁ A₂ A₃ : C} {e : A₀ ⟶ A₂} {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {h : A₂ ⟶ A₃} {i : A₁ ⟶ A₃}
    (φ : e ⟶ f ≫ g) (ψ : g ≫ h ⟶ i) : e ≫ h ⟶ f ≫ i :=
  (φ ·₂ 𝟙 h) ≫ eqToHom (Category.assoc f g h) ≫ (𝟙 f ·₂ ψ)

/-- The naive codomain top slice `F.map₂ φ ·₂ 𝟙 (F.map h)` and bottom slice
`𝟙 (F.map f) ·₂ F.map₂ ψ` match along their middle $1$-cell boundary iff
`F.map (f ≫ g) ≫ F.map h = F.map f ≫ F.map (g ≫ h)`. -/
theorem unstratified_codomain_slice_boundary_iff
    {C : Type u₁} [TwoCategory.{w₁, v₁} C] {D : Type u₂} [TwoCategory.{w₂, v₂} D]
    (F : LaxFunctor C D)
    {A₀ A₁ A₂ A₃ : C} {e : A₀ ⟶ A₂} {f : A₀ ⟶ A₁} {g : A₁ ⟶ A₂} {h : A₂ ⟶ A₃} {i : A₁ ⟶ A₃}
    (φ : e ⟶ f ≫ g) (ψ : g ≫ h ⟶ i) :
    cellCod (F.map₂ φ ·₂ 𝟙 (F.map h)) = cellDom (𝟙 (F.map f) ·₂ F.map₂ ψ) ↔
      F.map (f ≫ g) ≫ F.map h = F.map f ≫ F.map (g ≫ h) := Iff.rfl

/-- One-object $2$-category delooping the ordered additive monoid `(ℕ, +, 0, ≤)`. -/
inductive NatLeTwoCat : Type | pt : NatLeTwoCat deriving DecidableEq

instance instCategoryNatLeTwoCat : Category.{0} NatLeTwoCat where
  Hom _ _ := Nat; id _ := 0; comp m n := m + n
  id_comp := Nat.zero_add; comp_id := Nat.add_zero; assoc := Nat.add_assoc

instance instHomCategoryNatLeTwoCat (X Y : NatLeTwoCat) :
    Category.{0} (@Quiver.Hom NatLeTwoCat instCategoryNatLeTwoCat.toQuiver X Y) where
  Hom (m n : Nat) := PLift (m ≤ n); id m := ⟨Nat.le_refl m⟩
  comp h₁ h₂ := ⟨Nat.le_trans h₁.down h₂.down⟩

instance instTwoCategoryNatLeTwoCat : TwoCategory.{0, 0} NatLeTwoCat where
  toCategory := instCategoryNatLeTwoCat
  homCategory := instHomCategoryNatLeTwoCat
  whiskerLeft := @fun _ _ _ (m : Nat) _ _ h => ⟨Nat.add_le_add_left h.down m⟩
  whiskerRight := @fun _ _ _ _ _ h (n : Nat) => ⟨Nat.add_le_add_right h.down n⟩

/-- Non-strict lax endofunctor `n ↦ n * n` on `NatLeTwoCat`. -/
@[expose] def natSqLaxFunctor : LaxFunctor NatLeTwoCat NatLeTwoCat where
  obj _ := .pt
  map {X Y} (n : X ⟶ Y) : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := Nat.mul (n : Nat) (n : Nat)
  map₂ := @fun _ _ _ _ h => ⟨Nat.mul_le_mul h.down h.down⟩
  mapId _ := ⟨Nat.zero_le _⟩
  mapComp := @fun _ _ _ (m : Nat) (n : Nat) => ⟨by
    calc m * m + n * n ≤ m * m + n * m + (m * n + n * n) :=
          Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      _ = (m + n) * m + (m + n) * n := by rw [Nat.add_mul, Nat.add_mul]
      _ = (m + n) * (m + n) := by rw [← Nat.mul_add]⟩

/-- Concrete witness in `NatLeTwoCat` whose naive codomain top and bottom slices under
`natSqLaxFunctor` have distinct middle $1$-cell boundaries (`8 ≠ 10`). -/
theorem natSqLaxFunctor_unstratified_not_composable :
    ∃ (A₀ A₁ A₂ A₃ : NatLeTwoCat)
      (e : A₀ ⟶ A₂) (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) (i : A₁ ⟶ A₃)
      (φ : e ⟶ f ≫ g) (ψ : g ≫ h ⟶ i),
      e ≠ f ≫ g ∧ g ≫ h ≠ i ∧
      natSqLaxFunctor.map (f ≫ g) ≫ natSqLaxFunctor.map h ≠
        natSqLaxFunctor.map f ≫ natSqLaxFunctor.map (g ≫ h) ∧
      cellCod (natSqLaxFunctor.map₂ φ ·₂ 𝟙 (natSqLaxFunctor.map h)) ≠
        cellDom (𝟙 (natSqLaxFunctor.map f) ·₂ natSqLaxFunctor.map₂ ψ) := by
  let e : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := (1 : Nat)
  let f : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := (1 : Nat)
  let g : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := (1 : Nat)
  let h : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := (2 : Nat)
  let i : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := (4 : Nat)
  have h1 : e ≠ f ≫ g := fun hc => by change (1 : Nat) = 1 + 1 at hc; omega
  have h2 : g ≫ h ≠ i := fun hc => by change (1 + 2 : Nat) = 4 at hc; omega
  have h3 : natSqLaxFunctor.map (f ≫ g) ≫ natSqLaxFunctor.map h ≠
      natSqLaxFunctor.map f ≫ natSqLaxFunctor.map (g ≫ h) := fun hc => by
    change ((1 + 1) * (1 + 1) + 2 * 2 : Nat) = 1 * 1 + (1 + 2) * (1 + 2) at hc; omega
  refine ⟨.pt, .pt, .pt, .pt, e, f, g, h, i, ⟨by decide⟩, ⟨by decide⟩, h1, h2, h3, ?_⟩
  rw [ne_eq, unstratified_codomain_slice_boundary_iff]; exact h3

/-- The unique $1$-cell `𝟙 terminalPt` of `TwoCat.terminal.{u}`. -/
abbrev terminalId : (terminalPt.{u} : TwoCat.terminal.{u}) ⟶ terminalPt.{u} :=
  𝟙 terminalPt.{u}

/-- Every lax functor `F : LaxFunctor TwoCat.terminal.{u} C` equips `F.map terminalId` with a
`Bicategory.Monad` structure on `F.obj terminalPt`. -/
@[instance_reducible]
def monadOfTerminalLax {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    (F : LaxFunctor TwoCat.terminal.{u} C) : Bicategory.Monad (F.map terminalId.{u}) where
  one := F.mapId terminalPt.{u}
  mul := F.mapComp terminalId.{u} terminalId.{u}
  one_mul := by
    have h₁ : (λ_ terminalId.{u}).hom = 𝟙 terminalId.{u} := by
      rcases (λ_ terminalId.{u}).hom with ⟨⟨⟩⟩; rfl
    have h₂ : F.map₂ (λ_ terminalId.{u}).hom = 𝟙 (F.map terminalId.{u}) :=
      (congrArg F.map₂ h₁).trans (F.map₂_id terminalId.{u})
    have h₃ : F.mapComp (𝟙 terminalPt.{u}) terminalId.{u} ≫ F.map₂ (λ_ terminalId.{u}).hom =
        F.mapComp terminalId.{u} terminalId.{u} :=
      (congrArg (F.mapComp (𝟙 terminalPt.{u}) terminalId.{u} ≫ ·) h₂).trans
        (Category.comp_id (F.mapComp terminalId.{u} terminalId.{u}))
    exact (congrArg (fun x => (F.mapId terminalPt.{u} ▷ F.map terminalId.{u}) ≫ x)
      h₃.symm).trans (F.map₂_leftUnitor_hom terminalId.{u}).symm
  mul_one := by
    have h₁ : (ρ_ terminalId.{u}).hom = 𝟙 terminalId.{u} := by
      rcases (ρ_ terminalId.{u}).hom with ⟨⟨⟩⟩; rfl
    have h₂ : F.map₂ (ρ_ terminalId.{u}).hom = 𝟙 (F.map terminalId.{u}) :=
      (congrArg F.map₂ h₁).trans (F.map₂_id terminalId.{u})
    have h₃ : F.mapComp terminalId.{u} (𝟙 terminalPt.{u}) ≫ F.map₂ (ρ_ terminalId.{u}).hom =
        F.mapComp terminalId.{u} terminalId.{u} :=
      (congrArg (F.mapComp terminalId.{u} (𝟙 terminalPt.{u}) ≫ ·) h₂).trans
        (Category.comp_id (F.mapComp terminalId.{u} terminalId.{u}))
    exact (congrArg (fun x => (F.map terminalId.{u} ◁ F.mapId terminalPt.{u}) ≫ x)
      h₃.symm).trans (F.map₂_rightUnitor_hom terminalId.{u}).symm
  mul_assoc := by
    have h₁ : (α_ terminalId.{u} terminalId.{u} terminalId.{u}).hom =
        𝟙 ((terminalId.{u} ≫ terminalId.{u}) ≫ terminalId.{u}) := by
      rcases (α_ terminalId.{u} terminalId.{u} terminalId.{u}).hom with ⟨⟨⟩⟩; rfl
    have h₂ : F.map₂ (α_ terminalId.{u} terminalId.{u} terminalId.{u}).hom =
        𝟙 (F.map ((terminalId.{u} ≫ terminalId.{u}) ≫ terminalId.{u})) :=
      (congrArg F.map₂ h₁).trans (F.map₂_id ((terminalId.{u} ≫ terminalId.{u}) ≫ terminalId.{u}))
    have h₃ : F.mapComp (terminalId.{u} ≫ terminalId.{u}) terminalId.{u} ≫
          F.map₂ (α_ terminalId.{u} terminalId.{u} terminalId.{u}).hom =
        F.mapComp terminalId.{u} terminalId.{u} :=
      (congrArg (F.mapComp (terminalId.{u} ≫ terminalId.{u}) terminalId.{u} ≫ ·) h₂).trans
        (Category.comp_id (F.mapComp terminalId.{u} terminalId.{u}))
    exact (congrArg (fun x => (F.mapComp terminalId.{u} terminalId.{u} ▷ F.map terminalId.{u}) ≫ x)
      h₃.symm).trans (F.map₂_associator terminalId.{u} terminalId.{u} terminalId.{u})

/-- Every `Bicategory.Monad` `t : A ⟶ A` in `C` defines a lax functor `TwoCat.terminal.{u} ⥤ᴸ C`. -/
@[expose]
def terminalLaxOfMonad {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    (A : C) (t : A ⟶ A) [Bicategory.Monad t] : LaxFunctor TwoCat.terminal.{u} C where
  obj _ := A; map _ := t; map₂ _ := 𝟙 t
  mapId _ := Bicategory.Monad.eta (t := t); mapComp _ _ := Bicategory.Monad.mu (t := t)
  map₂_id _ := rfl; map₂_comp _ _ := (Category.id_comp (𝟙 t)).symm
  mapComp_naturality_left := by
    intros; change Bicategory.Monad.mu ≫ 𝟙 t = (𝟙 t ▷ t) ≫ Bicategory.Monad.mu
    rw [Category.comp_id, Bicategory.id_whiskerRight, Category.id_comp]
  mapComp_naturality_right := by
    intros; change Bicategory.Monad.mu ≫ 𝟙 t = (t ◁ 𝟙 t) ≫ Bicategory.Monad.mu
    rw [Category.comp_id, Bicategory.whiskerLeft_id, Category.id_comp]
  map₂_associator := by
    intros; change (Bicategory.Monad.mu ▷ t) ≫ Bicategory.Monad.mu ≫ 𝟙 t =
      (α_ t t t).hom ≫ (t ◁ Bicategory.Monad.mu) ≫ Bicategory.Monad.mu
    rw [Category.comp_id]; exact Bicategory.Monad.mu_assoc t
  map₂_leftUnitor := by
    intros; change 𝟙 t = (λ_ t).inv ≫ (Bicategory.Monad.eta ▷ t) ≫ Bicategory.Monad.mu
    rw [Bicategory.Monad.eta_mu, Iso.inv_hom_id]
  map₂_rightUnitor := by
    intros; change 𝟙 t = (ρ_ t).inv ≫ (t ◁ Bicategory.Monad.eta) ≫ Bicategory.Monad.mu
    rw [Bicategory.Monad.mu_eta, Iso.inv_hom_id]

/-- Bénabou's observation: lax functors `TwoCat.terminal.{u} ⥤ᴸ C` correspond bijectively to
monads `(A : C) × (t : A ⟶ A) × Bicategory.Monad t` in `C`. -/
def benabouTerminalLaxMonadEquiv (C : Type u₁) [TwoCategory.{w₁, v₁} C] :
    LaxFunctor TwoCat.terminal.{u} C ≃ Σ (A : C) (t : A ⟶ A), Bicategory.Monad t where
  toFun F := ⟨F.obj terminalPt.{u}, F.map terminalId.{u}, monadOfTerminalLax F⟩
  invFun M := @terminalLaxOfMonad C _ M.1 M.2.1 M.2.2
  left_inv F := by
    refine laxFunctor_ext (funext fun ⟨_⟩ => rfl) ?_ ?_ ?_ ?_
    · rintro ⟨_⟩ ⟨_⟩ ⟨_⟩; exact HEq.rfl
    · rintro ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩; exact heq_of_eq (F.map₂_id terminalId.{u}).symm
    · rintro ⟨_⟩; exact HEq.rfl
    · rintro ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩; exact HEq.rfl
  right_inv := by rintro ⟨A, t, inst⟩; congr 2

/-- Canonical strict global element `TwoCat.terminal.{u} ⟶ C` picking out `A : C`. -/
@[expose] def strictGlobalTwoFunctor {C : Type u₁} [TwoCategory.{w₁, v₁} C] (A : C) :
    TwoFunctor TwoCat.terminal.{u} C where
  obj _ := A; map _ := 𝟙 A; map₂ _ := 𝟙 (𝟙 A)
  map_id _ := rfl; map_comp _ _ := (Category.id_comp (𝟙 A)).symm

/-- Strict global elements induce the trivial identity monad `Bicategory.Monad.instId` on `A`. -/
theorem benabouTerminalLaxMonadEquiv_strictGlobal {C : Type u₁} [TwoCategory.{w₁, v₁} C] (A : C) :
    benabouTerminalLaxMonadEquiv.{w₁, v₁, u₁, u} C
        (twoFunctorToLaxFunctor (strictGlobalTwoFunctor.{w₁, v₁, u₁, u} A)) =
      ⟨A, 𝟙 A, Bicategory.Monad.instId⟩ := by congr 2

/-- A lax global element factors through `twoFunctorToLaxFunctor` iff its induced monad is
trivial. -/
theorem exists_strictTwoFunctor_of_terminalLax_iff {C : Type u₁} [TwoCategory.{w₁, v₁} C]
    (F : LaxFunctor TwoCat.terminal.{u} C) :
    (∃ G : TwoFunctor TwoCat.terminal.{u} C, twoFunctorToLaxFunctor G = F) ↔
      ∃ h : F.map terminalId.{u} = 𝟙 (F.obj terminalPt.{u}),
        θ₀ F terminalPt.{u} = eqToHom h.symm ∧
          θ₂ F terminalId.{u} terminalId.{u} =
            eqToHom (show F.map terminalId.{u} ≫ F.map terminalId.{u} = F.map terminalId.{u} by
              rw [h, Category.id_comp]) := by
  constructor
  · rintro ⟨G, rfl⟩; exact ⟨G.map_id terminalPt.{u}, θ₀_apply _ _, θ₂_apply _ _ _⟩
  · rintro ⟨h, hθ₀, hθ₂⟩
    have hid : ∀ X : TwoCat.terminal.{u}, F.map (𝟙 X) = 𝟙 (F.obj X) := fun ⟨_⟩ => h
    have hcomp : ∀ {X Y Z : TwoCat.terminal.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
        F.map (f ≫ g) = F.map f ≫ F.map g := by
      rintro ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩
      change F.map terminalId.{u} = F.map terminalId.{u} ≫ F.map terminalId.{u}
      rw [h, Category.id_comp]
    refine ⟨twoFunctorOfStrictLaxFunctor F hid hcomp (by rintro ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩; exact hθ₂),
      twoFunctorToLaxFunctor_ofStrictLaxFunctor F hid hcomp
        (by rintro ⟨_⟩; exact hθ₀) (by rintro ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨_⟩; exact hθ₂)⟩

/-- One-object $2$-category delooping `(Bool, ||, false, ·.toNat ≤ ·.toNat)`. -/
inductive BoolOrTwoCat : Type | pt : BoolOrTwoCat deriving DecidableEq

instance instCategoryBoolOrTwoCat : Category.{0} BoolOrTwoCat where
  Hom _ _ := Bool; id _ := false; comp a b := a || b
  id_comp := Bool.false_or; comp_id := Bool.or_false; assoc := Bool.or_assoc

instance instHomCategoryBoolOrTwoCat (X Y : BoolOrTwoCat) :
    Category.{0} (@Quiver.Hom BoolOrTwoCat instCategoryBoolOrTwoCat.toQuiver X Y) where
  Hom (a b : Bool) := PLift (a.toNat ≤ b.toNat); id a := ⟨Nat.le_refl _⟩
  comp h₁ h₂ := ⟨Nat.le_trans h₁.down h₂.down⟩

instance instTwoCategoryBoolOrTwoCat : TwoCategory.{0, 0} BoolOrTwoCat where
  toCategory := instCategoryBoolOrTwoCat
  homCategory := instHomCategoryBoolOrTwoCat
  whiskerLeft := @fun _ _ _ (a : Bool) (b b' : Bool) h => ⟨by
    change (a || b).toNat ≤ (a || b').toNat
    cases a <;> cases b <;> cases b' <;> first | exact h.down | decide⟩
  whiskerRight := @fun _ _ _ (a a' : Bool) h (b : Bool) => ⟨by
    change (a || b).toNat ≤ (a' || b).toNat
    cases a <;> cases a' <;> cases b <;> first | exact h.down | decide⟩

/-- Concrete non-strict lax global element `TwoCat.terminal.{0} ⥤ᴸ BoolOrTwoCat`. -/
def nonStrictBoolGlobalLax : LaxFunctor TwoCat.terminal.{0} BoolOrTwoCat where
  obj _ := .pt; map _ := (true : Bool); map₂ _ := ⟨Nat.le_refl _⟩
  mapId _ := ⟨by decide⟩; mapComp _ _ := ⟨by decide⟩

/-- `nonStrictBoolGlobalLax` induces a non-trivial monad (`true ≠ false`) and does not factor
through any strict $2$-functor `TwoCat.terminal.{0} ⟶ BoolOrTwoCat`. -/
theorem not_exists_strictTwoFunctor_nonStrictBoolGlobalLax :
    (benabouTerminalLaxMonadEquiv.{0, 0, 0, 0} BoolOrTwoCat nonStrictBoolGlobalLax).2.1 ≠
      𝟙 BoolOrTwoCat.pt ∧
    ¬ ∃ G : TwoFunctor TwoCat.terminal.{0} BoolOrTwoCat,
      twoFunctorToLaxFunctor G = nonStrictBoolGlobalLax := by
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  rw [exists_strictTwoFunctor_of_terminalLax_iff]
  rintro ⟨h, _, _⟩; exact Bool.noConfusion h

end UnstratifiedAndBenabou

end Papers.arxiv_2203_08783
