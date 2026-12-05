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
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatPseudo
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatStrict
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatLax
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Equivalence

/-!
# 2-Dimensional Concentration Functor and Oplax, Lax, Pseudo, and Strict 2-Cones

Formalizes the first half of Section 5 (*"Cones and Limits"*) of Edward Morehouse's
*"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) on `TwoCat` and
`TwoCategory` under standard Lean axioms.

## Source correspondence

- `content/parts/cones.tex` (Section 5, lines 1–562):
  1-dimensional concentration functor, cones, cone morphisms, naturality (`cone₁Postcomp_natural`),
  and limit natural bijection (lines 7–324); 2-dimensional concentration 2-functor and
  precomposition characterization via the terminal 2-functor (lines 326–395); oplax/lax/pseudo/
  strict 2-cones and global-element naturality derivations `\eqref{cone naturality}` and
  `\eqref{cone modification naturality}` (lines 397–562).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.TwoCategory CategoryTheory.BoxCategory

universe u

/-! ## 1-Dimensional Cones and Limits Recapitulation -/

section OneDimCones

/-- The $1$-dimensional concentration functor `Δ : D ⥤ (C ⥤ D)` sending an object `A : D` to the
constant functor `Δ A : C ⥤ D` and a morphism `f : A ⟶ B` to the constant natural transformation
`Δ f : Δ A ⟶ Δ B` (`cones.tex`, lines 7–16). -/
abbrev conc₁ (C D : Type*) [Category C] [Category D] : D ⥤ (C ⥤ D) :=
  Functor.const C

/-- Unique functor from a category `C` to the singleton category `Discrete PUnit`. -/
def toUnitFunctor (C : Type*) [Category C] : C ⥤ Discrete PUnit where
  obj _ := Discrete.mk PUnit.unit
  map _ := 𝟙 (Discrete.mk PUnit.unit)

/-- Global-element functor `Discrete PUnit ⥤ D` picking out an object `A : D`. -/
abbrev globalObj₁ {D : Type*} [Category D] (A : D) : Discrete PUnit ⥤ D :=
  (Functor.const (Discrete PUnit)).obj A

/-- Global-element natural transformation `globalObj₁ A ⟶ globalObj₁ B` picking out
`f : A ⟶ B`. -/
abbrev globalHom₁ {D : Type*} [Category D] {A B : D} (f : A ⟶ B) :
    globalObj₁ A ⟶ globalObj₁ B :=
  (Functor.const (Discrete PUnit)).map f

/-- Any functor `C ⥤ Discrete PUnit` equals `toUnitFunctor C`. -/
theorem toUnitFunctor_unique {C : Type*} [Category C] (F : C ⥤ Discrete PUnit) :
    F = toUnitFunctor C := by
  refine Functor.ext (fun X => ?_) (fun {X Y} f => ?_)
  · rcases F.obj X with ⟨⟨⟩⟩; rfl
  · exact Subsingleton.elim _ _

/-- Precomposition characterization of the $1$-dimensional concentration functor on objects
(`cones.tex`, lines 14–46): `Δ A = ⟨⟩ ⋙ globalObj₁ A`. -/
theorem conc₁_obj_eq_comp_toUnit (C D : Type*) [Category C] [Category D] (A : D) :
    (conc₁ C D).obj A = toUnitFunctor C ⋙ globalObj₁ A :=
  Functor.ext (fun _ => rfl) (fun _ => by simp)

/-- Precomposition characterization of the $1$-dimensional concentration functor on morphisms
(`cones.tex`, lines 17–46): `(conc₁ C D).map f` agrees componentwise with
`Functor.whiskerLeft (toUnitFunctor C) (globalHom₁ f)`. -/
theorem conc₁_map_eq_whiskerLeft_toUnit (C D : Type*) [Category C] [Category D]
    {A B : D} (f : A ⟶ B) :
    (conc₁ C D).map f =
      eqToHom (conc₁_obj_eq_comp_toUnit C D A) ≫
        Functor.whiskerLeft (toUnitFunctor C) (globalHom₁ f) ≫
        eqToHom (conc₁_obj_eq_comp_toUnit C D B).symm := by
  ext X
  simp [conc₁, globalHom₁]

/-- A $1$-dimensional cone over a functor `F : C ⥤ D` (`cones.tex`, lines 48–53): a vertex
`pt : D` together with a natural transformation `nat : (conc₁ C D).obj pt ⟶ F`. -/
@[ext]
structure Cone₁ {C D : Type*} [Category C] [Category D] (F : C ⥤ D) where
  /-- The vertex object `A : D` of the cone. -/
  pt : D
  /-- The cone natural transformation `α : Δ A ⟶ F`. -/
  nat : (conc₁ C D).obj pt ⟶ F

/-- A morphism between $1$-dimensional cones `α` and `β` over `F`
(`\eqref{1-cone morphism string}`, `cones.tex`, lines 54–83): a vertex morphism
`hom : α.pt ⟶ β.pt` satisfying `α.nat = (conc₁ C D).map hom ≫ β.nat`. -/
@[ext]
structure Cone₁Morphism {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (α β : Cone₁ F) where
  /-- The vertex morphism `f : α.pt ⟶ β.pt` in `D`. -/
  hom : α.pt ⟶ β.pt
  /-- The cone factorization law `α = Δ f ≫ β`. -/
  fac : α.nat = (conc₁ C D).map hom ≫ β.nat

/-- Component factorization recovery at any arrow `p : X ⟶ Y` in `C`
(`cones.tex`, lines 161–243): a $1$-cone morphism `m : Cone₁Morphism α β` yields
`α X ≫ F p = α Y`, `α Y = f ≫ β Y`, `α X = f ≫ β X`, and `f ≫ β X ≫ F p = α Y`. -/
theorem cone₁Morphism_component_fac {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {α β : Cone₁ F} (m : Cone₁Morphism α β) {X Y : C} (p : X ⟶ Y) :
    (α.nat.app X ≫ F.map p = α.nat.app Y) ∧
      (α.nat.app Y = m.hom ≫ β.nat.app Y) ∧
      (α.nat.app X = m.hom ≫ β.nat.app X) ∧
      (m.hom ≫ β.nat.app X ≫ F.map p = α.nat.app Y) := by
  have hY : α.nat.app Y = m.hom ≫ β.nat.app Y := congrArg (fun τ => τ.app Y) m.fac
  have hX : α.nat.app X = m.hom ≫ β.nat.app X := congrArg (fun τ => τ.app X) m.fac
  have hαp : α.nat.app X ≫ F.map p = α.nat.app Y := by
    simpa [conc₁] using (α.nat.naturality p).symm
  have hβp : β.nat.app X ≫ F.map p = β.nat.app Y := by
    simpa [conc₁] using (β.nat.naturality p).symm
  refine ⟨hαp, hY, hX, ?_⟩
  rw [hβp, ← hY]

/-- The category `Cone₁ F` of $1$-dimensional cones and cone morphisms (`cones.tex`, lines
245–301). -/
instance instCategoryCone₁ {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    Category (Cone₁ F) where
  Hom α β := Cone₁Morphism α β
  id α := ⟨𝟙 α.pt, by simp⟩
  comp m n := ⟨m.hom ≫ n.hom, by rw [Functor.map_comp, Category.assoc, ← n.fac, m.fac]⟩

@[ext]
theorem cone₁_hom_ext {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {α β : Cone₁ F} {m n : α ⟶ β} (h : m.hom = n.hom) : m = n :=
  Cone₁Morphism.ext h

@[simp]
theorem cone₁_id_hom {C D : Type*} [Category C] [Category D] {F : C ⥤ D} (α : Cone₁ F) :
    (𝟙 α : α ⟶ α).hom = 𝟙 α.pt := by rfl

@[simp]
theorem cone₁_comp_hom {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {α β γ : Cone₁ F} (m : α ⟶ β) (n : β ⟶ γ) :
    (m ≫ n).hom = m.hom ≫ n.hom := by rfl

/-- Equivalence (in fact, strict isomorphism) between `Cone₁ F` and Mathlib's
`CategoryTheory.Limits.Cone F`. -/
def cone₁EquivLimitsCone {C D : Type*} [Category C] [Category D] (F : C ⥤ D) :
    Cone₁ F ≌ Limits.Cone F where
  functor :=
    { obj := fun α => ⟨α.pt, α.nat⟩
      map := fun m => ⟨m.hom, fun X => (congrArg (fun τ => τ.app X) m.fac).symm⟩ }
  inverse :=
    { obj := fun c => ⟨c.pt, c.π⟩
      map := fun f => ⟨f.hom, by ext X; exact (f.w X).symm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Postcomposition map `f ↦ Δ f ≫ ω` from vertex arrows `A ⟶ ω.pt` to $1$-cones with vertex
`A` (`cones.tex`, lines 321–324). -/
def cone₁Postcomp {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (ω : Cone₁ F) (A : D) : (A ⟶ ω.pt) → ((conc₁ C D).obj A ⟶ F) :=
  fun f => (conc₁ C D).map f ≫ ω.nat

/-- Naturality of `cone₁Postcomp ω` in the vertex `A : D` (`cones.tex`, line 323). -/
theorem cone₁Postcomp_natural {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (ω : Cone₁ F) {A' A : D} (h : A' ⟶ A) (f : A ⟶ ω.pt) :
    cone₁Postcomp ω A' (h ≫ f) = (conc₁ C D).map h ≫ cone₁Postcomp ω A f := by
  unfold cone₁Postcomp
  rw [(conc₁ C D).map_comp, Category.assoc]

/-- Characterization of $1$-dimensional limits (`\eqref{limit natural bijection}`, `cones.tex`,
lines 303–324): `ω : Cone₁ F` corresponds to a `Limits.IsLimit` cone if and only if `ω` is
terminal in `Cone₁ F` (`∀ α, Nonempty (Unique (α ⟶ ω))`), if and only if `cone₁Postcomp ω A` is a
bijection for every `A : D`. -/
theorem nonempty_isLimit_iff_terminal_and_bijective
    {C D : Type*} [Category C] [Category D] {F : C ⥤ D} (ω : Cone₁ F) :
    (Nonempty (Limits.IsLimit ((cone₁EquivLimitsCone F).functor.obj ω)) ↔
        ∀ α : Cone₁ F, Nonempty (Unique (α ⟶ ω))) ∧
      ((∀ α : Cone₁ F, Nonempty (Unique (α ⟶ ω))) ↔
        ∀ A : D, Function.Bijective (cone₁Postcomp ω A)) := by
  constructor
  · constructor
    · rintro ⟨hlim⟩ α
      refine ⟨{ default := ⟨hlim.lift ((cone₁EquivLimitsCone F).functor.obj α), ?_⟩
                uniq := fun m => ?_ }⟩
      · ext X
        exact (hlim.fac ((cone₁EquivLimitsCone F).functor.obj α) X).symm
      · apply cone₁_hom_ext
        exact hlim.uniq ((cone₁EquivLimitsCone F).functor.obj α) m.hom
          (fun X => (congrArg (fun τ => τ.app X) m.fac).symm)
    · intro hterm
      refine ⟨{ lift := fun s => (Classical.choice (hterm ⟨s.pt, s.π⟩)).default.hom
                fac := fun s X => ?_
                uniq := fun s m hm => ?_ }⟩
      · exact (congrArg (fun τ => τ.app X)
          (Classical.choice (hterm ⟨s.pt, s.π⟩)).default.fac).symm
      · let mor : (⟨s.pt, s.π⟩ : Cone₁ F) ⟶ ω := ⟨m, by ext X; exact (hm X).symm⟩
        exact congrArg Cone₁Morphism.hom ((Classical.choice (hterm ⟨s.pt, s.π⟩)).uniq mor)
  · constructor
    · intro hterm A
      constructor
      · intro f g hfg
        let α : Cone₁ F := ⟨A, cone₁Postcomp ω A f⟩
        let mf : α ⟶ ω := ⟨f, rfl⟩
        let mg : α ⟶ ω := ⟨g, hfg⟩
        have huniq := Classical.choice (hterm α)
        have hEq : mf = mg := (huniq.uniq mf).trans (huniq.uniq mg).symm
        exact congrArg Cone₁Morphism.hom hEq
      · intro α
        let m := (Classical.choice (hterm ⟨A, α⟩)).default
        exact ⟨m.hom, m.fac.symm⟩
    · intro hbij α
      obtain ⟨f, hf⟩ := (hbij α.pt).2 α.nat
      refine ⟨{ default := ⟨f, hf.symm⟩
                uniq := fun m => ?_ }⟩
      apply cone₁_hom_ext
      exact (hbij α.pt).1 (m.fac.symm.trans hf.symm)

/-- Natural bijection `(A ⟶ ω.pt) ≃ ((conc₁ C D).obj A ⟶ F)` induced by a $1$-limit cone
(`\eqref{limit natural bijection}`, `cones.tex`, lines 310–324). -/
noncomputable def limit₁PostcompEquiv {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {ω : Cone₁ F} (hlim : Limits.IsLimit ((cone₁EquivLimitsCone F).functor.obj ω)) (A : D) :
    (A ⟶ ω.pt) ≃ ((conc₁ C D).obj A ⟶ F) :=
  Equiv.ofBijective (cone₁Postcomp ω A)
    ((nonempty_isLimit_iff_terminal_and_bijective ω).2.mp
      ((nonempty_isLimit_iff_terminal_and_bijective ω).1.mp ⟨hlim⟩) A)

end OneDimCones

/-! ## 2-Dimensional Concentration 2-Functor -/

section ConcentrationTwoFunctor

/-- Componentwise evaluation of the identity modification in `TwoCat`. -/
lemma oplax_mod_id_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    (α : F ⟶ G) (X : C) : (𝟙 α : α ⟶ α).app X = 𝟙 (α.app X) := rfl

/-- Componentwise evaluation of vertical composition of modifications in `TwoCat`. -/
lemma oplax_mod_comp_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    {α β γ : F ⟶ G} (Γ : α ⟶ β) (Δ : β ⟶ γ) (X : C) :
    (Γ ≫ Δ).app X = Γ.app X ≫ Δ.app X := rfl

/-- Componentwise evaluation of `eqToHom` between oplax $2$-natural transformations. -/
lemma oplax_mod_eqToHom_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    {α β : F ⟶ G} (h : α = β) (X : C) :
    (eqToHom h : α ⟶ β).app X = eqToHom (congrArg (fun τ : F ⟶ G => τ.app X) h) := by
  cases h; rfl

/-- Componentwise evaluation of `eqToHom` between strict $2$-functors in `TwoCat`. -/
lemma oplax_trans_eqToHom_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    (h : F = G) (X : C) :
    (eqToHom h : F ⟶ G).app X = eqToHom (congrArg (fun K : C ⟶ D => K.obj X) h) := by
  cases h; rfl

/-- Componentwise evaluation of vertical composition of oplax transformations in `TwoCat`. -/
lemma oplax_trans_comp_app {C D : TwoCat.{u}} {F G H : C ⟶ D}
    (α : F ⟶ G) (β : G ⟶ H) (X : C) : (α ≫ β).app X = α.app X ≫ β.app X := rfl

/-- Framing a $2$-cell by horizontal identity $2$-cells `𝟙 u ·₂ (ψ ·₂ 𝟙 v)` along `eqToHom`. -/
lemma hComp₂_id_framing {P : Type*} [TwoCategory P] {X Y : P}
    {m m' : X ⟶ Y} (u : X ⟶ X) (v : Y ⟶ Y) (hu : u = 𝟙 X) (hv : v = 𝟙 Y)
    (ψ : m ⟶ m') (h1 : m = u ≫ m ≫ v) (h2 : u ≫ m' ≫ v = m') :
    ψ = eqToHom h1 ≫ (𝟙 u ·₂ (ψ ·₂ 𝟙 v)) ≫ eqToHom h2 := by
  subst hu; subst hv
  simp [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id]

/-- Constant strict $2$-functor `Δ A : C ⟶ D` sending every $0$-cell to `A`, every $1$-cell to
`𝟙 A`, and every $2$-cell to `𝟙 (𝟙 A)` (`cones.tex`, lines 326–328). -/
abbrev constTwoFunctor (C : TwoCat.{u}) {D : TwoCat.{u}} (A : D) : C ⟶ D where
  obj _ := A
  map _ := 𝟙 A
  map₂ _ := 𝟙 (𝟙 A)
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 A)).symm
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp (𝟙 (𝟙 A))).symm
  map₂_whiskerLeft _ _ := by simp
  map₂_whiskerRight _ _ := by simp

@[simp]
theorem constTwoFunctor_obj (C : TwoCat.{u}) {D : TwoCat.{u}} (A : D) (X : C) :
    (constTwoFunctor C A).obj X = A := by rfl

@[simp]
theorem constTwoFunctor_map (C : TwoCat.{u}) {D : TwoCat.{u}} (A : D) {X Y : C} (p : X ⟶ Y) :
    (constTwoFunctor C A).map p = 𝟙 A := by rfl

@[simp]
theorem constTwoFunctor_map₂ (C : TwoCat.{u}) {D : TwoCat.{u}} (A : D)
    {X Y : C} {p q : X ⟶ Y} (θ : p ⟶ q) :
    (constTwoFunctor C A).map₂ θ = 𝟙 (𝟙 A) := by rfl

/-- Constant strict $2$-natural transformation `Δ f : Δ A ⟶ Δ B` whose object components are all
`f : A ⟶ B` (`cones.tex`, lines 329–331). -/
@[expose] def constStrictTwoTrans (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} (f : A ⟶ B) :
    StrictTwoTrans (constTwoFunctor C A) (constTwoFunctor C B) where
  app _ := f
  nat_eq _ := (Category.id_comp f).trans (Category.comp_id f).symm
  nat_naturality _ := by
    erw [Sesquicategory.whiskerLeft_id, Sesquicategory.id_whiskerRight]
    simp [Category.comp_id, Category.id_comp]

@[simp]
theorem constStrictTwoTrans_app (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} (f : A ⟶ B) (X : C) :
    (constStrictTwoTrans C f).app X = f := by rfl

/-- Underlying oplax $2$-natural transformation of `constStrictTwoTrans C f`. -/
@[expose] def constOplaxTwoTrans (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} (f : A ⟶ B) :
    constTwoFunctor C A ⟶ constTwoFunctor C B :=
  (constStrictTwoTrans C f).toOplax

@[simp]
theorem constOplaxTwoTrans_app (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} (f : A ⟶ B) (X : C) :
    (constOplaxTwoTrans C f).app X = f := by rfl

@[simp]
theorem constOplaxTwoTrans_nat (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} (f : A ⟶ B)
    {X Y : C} (p : X ⟶ Y) :
    (constOplaxTwoTrans C f).nat p =
      eqToHom ((Category.id_comp f).trans (Category.comp_id f).symm) := by rfl

@[simp]
theorem constStrictTwoTrans_id (C : TwoCat.{u}) {D : TwoCat.{u}} (A : D) :
    constStrictTwoTrans C (𝟙 A) = StrictTwoTrans.id (constTwoFunctor C A) :=
  StrictTwoTrans.ext (fun _ => rfl)

@[simp]
theorem constStrictTwoTrans_comp (C : TwoCat.{u}) {D : TwoCat.{u}} {A B E : D}
    (f : A ⟶ B) (g : B ⟶ E) :
    constStrictTwoTrans C (f ≫ g) =
      (constStrictTwoTrans C f).vcomp (constStrictTwoTrans C g) :=
  StrictTwoTrans.ext (fun _ => rfl)

@[simp]
theorem constOplaxTwoTrans_id (C : TwoCat.{u}) {D : TwoCat.{u}} (A : D) :
    constOplaxTwoTrans C (𝟙 A) = 𝟙 (constTwoFunctor C A) := by
  unfold constOplaxTwoTrans
  rw [constStrictTwoTrans_id, StrictTwoTrans.toOplax_id]
  rfl

@[simp]
theorem constOplaxTwoTrans_comp (C : TwoCat.{u}) {D : TwoCat.{u}} {A B E : D}
    (f : A ⟶ B) (g : B ⟶ E) :
    constOplaxTwoTrans C (f ≫ g) = constOplaxTwoTrans C f ≫ constOplaxTwoTrans C g := by
  unfold constOplaxTwoTrans
  rw [constStrictTwoTrans_comp, StrictTwoTrans.toOplax_vcomp]
  rfl

/-- Constant modification `Δ φ : Δ f ⟶ Δ g` whose object-component $2$-cells are all `φ : f ⟶ g`
(`cones.tex`, lines 332–335). -/
@[expose] def constTwoModification (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} {f g : A ⟶ B}
    (φ : f ⟶ g) : constOplaxTwoTrans C f ⟶ constOplaxTwoTrans C g where
  app _ := φ
  nat _ := by
    erw [Sesquicategory.id_whiskerLeft, Sesquicategory.whiskerRight_id,
      constOplaxTwoTrans_nat, constOplaxTwoTrans_nat, Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
    rfl

@[simp]
theorem constTwoModification_app (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D}
    {f g : A ⟶ B} (φ : f ⟶ g) (X : C) :
    (constTwoModification C φ).app X = φ := by rfl

@[simp]
theorem constTwoModification_id (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} (f : A ⟶ B) :
    constTwoModification C (𝟙 f) = 𝟙 (constOplaxTwoTrans C f) :=
  TwoModification.hom_ext (fun _ => rfl)

@[simp]
theorem constTwoModification_comp (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D}
    {f g h : A ⟶ B} (φ : f ⟶ g) (ψ : g ⟶ h) :
    constTwoModification C (φ ≫ ψ) = constTwoModification C φ ≫ constTwoModification C ψ :=
  TwoModification.hom_ext (fun _ => rfl)

/-- Constant modification viewed as a $3$-cell between `constStrictTwoTrans`. -/
@[expose] def constStrictTwoModification (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D}
    {f g : A ⟶ B} (φ : f ⟶ g) :
    constStrictTwoTrans C f ⟶ constStrictTwoTrans C g :=
  constTwoModification C φ

@[simp]
theorem constStrictTwoModification_app (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D}
    {f g : A ⟶ B} (φ : f ⟶ g) (X : C) :
    (constStrictTwoModification C φ).app X = φ := by rfl

@[simp]
theorem constStrictTwoModification_id (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D} (f : A ⟶ B) :
    constStrictTwoModification C (𝟙 f) = 𝟙 (constStrictTwoTrans C f) :=
  TwoModification.hom_ext (fun _ => rfl)

@[simp]
theorem constStrictTwoModification_comp (C : TwoCat.{u}) {D : TwoCat.{u}} {A B : D}
    {f g h : A ⟶ B} (φ : f ⟶ g) (ψ : g ⟶ h) :
    constStrictTwoModification C (φ ≫ ψ) =
      constStrictTwoModification C φ ≫ constStrictTwoModification C ψ :=
  TwoModification.hom_ext (fun _ => rfl)

/-- `constTwoModification` intertwines horizontal $2$-cell composition `·₂` in `D` with horizontal
$3$-cell composition `·₃` in `TwoCat` along `constOplaxTwoTrans_comp`. -/
theorem constTwoModification_hComp₂ (C : TwoCat.{u}) {D : TwoCat.{u}} {A B E : D}
    {f f' : A ⟶ B} {g g' : B ⟶ E} (φ : f ⟶ f') (ψ : g ⟶ g') :
    constTwoModification C (φ ·₂ ψ) =
      eqToHom (constOplaxTwoTrans_comp C f g) ≫
        (constTwoModification C φ ·₃ constTwoModification C ψ) ≫
        eqToHom (constOplaxTwoTrans_comp C f' g').symm := by
  apply TwoModification.hom_ext
  intro X
  rw [oplax_mod_comp_app, oplax_mod_comp_app, oplax_mod_eqToHom_app, oplax_mod_eqToHom_app,
    TwoCat.hComp₃_twoCat_app]
  change φ ·₂ ψ = eqToHom rfl ≫ (φ ·₂ ψ) ≫ eqToHom rfl
  simp

/-- Bundled hom $2$-category `(C ⟶ D)` with `BoxCategory.homTwoCategory C D` from `TwoCat`. -/
@[expose]
noncomputable def FunTwoCat (C D : TwoCat.{u}) : TwoCat.{u} :=
  @TwoCat.mk (C ⟶ D) (BoxCategory.homTwoCategory C D)

/-- The $2$-dimensional concentration $2$-functor `Δ : D ⟶ FunTwoCat C D` (`cones.tex`, lines
336–339). -/
noncomputable def conc₂ (C D : TwoCat.{u}) : D ⟶ FunTwoCat C D where
  obj A := constTwoFunctor C A
  map f := constOplaxTwoTrans C f
  map₂ φ := constTwoModification C φ
  map_id A := constOplaxTwoTrans_id C A
  map_comp f g := constOplaxTwoTrans_comp C f g
  map₂_id f := constTwoModification_id C f
  map₂_comp φ ψ := constTwoModification_comp C φ ψ
  map₂_whiskerLeft {A B E} f {g₁ g₂} β := by
    change constTwoModification C (f ◁₂ β) =
      eqToHom (constOplaxTwoTrans_comp C f g₁) ≫
        ((𝟙 (constOplaxTwoTrans C f)) ·₃ constTwoModification C β) ≫
        eqToHom (constOplaxTwoTrans_comp C f g₂).symm
    rw [← constTwoModification_id C f, ← constTwoModification_hComp₂ C (𝟙 f) β,
      TwoCategory.id_hComp₂]
  map₂_whiskerRight {A B E} {f₁ f₂} α g := by
    change constTwoModification C (α ▷₂ g) =
      eqToHom (constOplaxTwoTrans_comp C f₁ g) ≫
        (constTwoModification C α ·₃ 𝟙 (constOplaxTwoTrans C g)) ≫
        eqToHom (constOplaxTwoTrans_comp C f₂ g).symm
    rw [← constTwoModification_id C g, ← constTwoModification_hComp₂ C α (𝟙 g),
      TwoCategory.hComp₂_id]

/-- Bundled strict-transformation hom $2$-category `(TwoCatStrict.of C ⟶ TwoCatStrict.of D)`
carrying `BoxCategory.homTwoCategory` from `TwoCatStrict`. -/
@[expose]
noncomputable def StrictHomTwoCat (C D : TwoCat.{u}) : TwoCat.{u} :=
  @TwoCat.mk ((⟨C⟩ : TwoCatStrict.{u}) ⟶ ⟨D⟩)
    (@BoxCategory.homTwoCategory TwoCatStrict.{u} _ ⟨C⟩ ⟨D⟩)

private lemma eqToHom_conj_id {P : Type*} [Category P] {X Y : P}
    (h₁ : X = X) (h₂ : Y = Y) (f : X ⟶ Y) : eqToHom h₁ ≫ f ≫ eqToHom h₂ = f := by simp

private lemma strict_cell_conj {C D : TwoCatStrict.{u}} {F G : C ⟶ D}
    {α β α' β' : F ⟶ G} (h₁ : α = α') (h₂ : β' = β) (Γ : α' ⟶ β') (Δ : α ⟶ β)
    (happ : ∀ A : C.toTwoCat,
      (Δ.app A : α.toOplax.app A ⟶ β.toOplax.app A) =
        eqToHom (congrArg (fun τ : F ⟶ G => τ.toOplax.app A) h₁) ≫
          (Γ.app A : α'.toOplax.app A ⟶ β'.toOplax.app A) ≫
          eqToHom (congrArg (fun τ : F ⟶ G => τ.toOplax.app A) h₂)) :
    Δ = eqToHom h₁ ≫ Γ ≫ eqToHom h₂ := by
  subst h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TwoModification.hom_ext (fun A => (happ A).trans (eqToHom_conj_id _ _ (Γ.app A)))

/-- Strict-$2$-transformation refinement of the concentration $2$-functor into `TwoCatStrict`'s
hom-$2$-category (`cones.tex`, lines 329–338). -/
noncomputable def conc₂Strict (C D : TwoCat.{u}) : D ⟶ StrictHomTwoCat C D where
  obj A := ⟨constTwoFunctor C A⟩
  map f := constStrictTwoTrans C f
  map₂ φ := constStrictTwoModification C φ
  map_id A := constStrictTwoTrans_id C A
  map_comp f g := constStrictTwoTrans_comp C f g
  map₂_id f := constStrictTwoModification_id C f
  map₂_comp φ ψ := constStrictTwoModification_comp C φ ψ
  map₂_whiskerLeft {A B E} f {g₁ g₂} β := by
    refine strict_cell_conj (C := ⟨C⟩) (D := ⟨D⟩)
      (constStrictTwoTrans_comp C f g₁) (constStrictTwoTrans_comp C f g₂).symm
      (StrictTwoTrans.hComp₃ (𝟙 (constStrictTwoTrans C f)) (constStrictTwoModification C β))
      (constStrictTwoModification C (f ◁₂ β)) (fun X => ?_)
    have hinner :
        (StrictTwoTrans.hComp₃ (𝟙 (constStrictTwoTrans C f))
          (constStrictTwoModification C β)).app X = f ◁₂ β := by
      rw [StrictTwoTrans.hComp₃_app, StrictTwoTrans.id_hom_app]
      change 𝟙 f ·₂ β = f ◁₂ β
      exact TwoCategory.id_hComp₂ f β
    rw [hinner]
    change f ◁₂ β = eqToHom _ ≫ (f ◁₂ β) ≫ eqToHom _
    exact (eqToHom_conj_id _ _ (f ◁₂ β)).symm
  map₂_whiskerRight {A B E} {f₁ f₂} α g := by
    refine strict_cell_conj (C := ⟨C⟩) (D := ⟨D⟩)
      (constStrictTwoTrans_comp C f₁ g) (constStrictTwoTrans_comp C f₂ g).symm
      (StrictTwoTrans.hComp₃ (constStrictTwoModification C α) (𝟙 (constStrictTwoTrans C g)))
      (constStrictTwoModification C (α ▷₂ g)) (fun X => ?_)
    have hinner :
        (StrictTwoTrans.hComp₃ (constStrictTwoModification C α)
          (𝟙 (constStrictTwoTrans C g))).app X = α ▷₂ g := by
      rw [StrictTwoTrans.hComp₃_app, StrictTwoTrans.id_hom_app]
      change α ·₂ 𝟙 g = α ▷₂ g
      exact TwoCategory.hComp₂_id α g
    rw [hinner]
    change α ▷₂ g = eqToHom _ ≫ (α ▷₂ g) ≫ eqToHom _
    exact (eqToHom_conj_id _ _ (α ▷₂ g)).symm

/-- Precomposition characterization of `constTwoFunctor` (`cones.tex`, lines 337–395):
`constTwoFunctor C A = TwoCat.terminalFunctor C ≫ globalObj A`. -/
theorem constTwoFunctor_eq_terminalFunctor_comp (C : TwoCat.{u}) {D : TwoCat.{u}} (A : D) :
    constTwoFunctor C A = TwoCat.terminalFunctor C ≫ globalObj A :=
  TwoFunctor.ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)

private lemma whiskerLeft_terminalFunctor_app (C : TwoCat.{u}) {D : TwoCat.{u}}
    {A B : D} (f : A ⟶ B) (X : C) :
    (eqToHom (constTwoFunctor_eq_terminalFunctor_comp C A) ≫
      (TwoCat.terminalFunctor C ◁₂ globalHom f) ≫
      eqToHom (constTwoFunctor_eq_terminalFunctor_comp C B).symm).app X = f := by
  rw [oplax_trans_comp_app, oplax_trans_comp_app, oplax_trans_eqToHom_app,
    oplax_trans_eqToHom_app, TwoCat.whiskerLeft_twoCat_app]
  erw [globalHom_app, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private def IsEqToHom {P : Type*} [Category P] {X Y : P} (f : X ⟶ Y) : Prop :=
  ∃ _ : X = Y, HEq f (𝟙 X)

private lemma isEqToHom_eqToHom {P : Type*} [Category P] {X Y : P} (h : X = Y) :
    IsEqToHom (eqToHom h) := ⟨h, by cases h; rfl⟩

private lemma isEqToHom_comp {P : Type*} [Category P] {X Y Z : P}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsEqToHom f) (hg : IsEqToHom g) : IsEqToHom (f ≫ g) := by
  rcases hf with ⟨rfl, hf⟩; rcases hg with ⟨rfl, hg⟩
  exact ⟨rfl, by rw [eq_of_heq hf, eq_of_heq hg, Category.id_comp]⟩

private lemma isEqToHom_whiskerLeft {P : Type*} [Sesquicategory P]
    {A B E : P} (f : A ⟶ B) {g g' : B ⟶ E} {α : g ⟶ g'} (hα : IsEqToHom α) :
    IsEqToHom (f ◁₂ α) := by
  rcases hα with ⟨rfl, hα⟩; rw [eq_of_heq hα, Sesquicategory.whiskerLeft_id]; exact ⟨rfl, HEq.rfl⟩

private lemma isEqToHom_whiskerRight {P : Type*} [Sesquicategory P]
    {A B E : P} {f f' : A ⟶ B} {α : f ⟶ f'} (hα : IsEqToHom α) (g : B ⟶ E) :
    IsEqToHom (α ▷₂ g) := by
  rcases hα with ⟨rfl, hα⟩; rw [eq_of_heq hα, Sesquicategory.id_whiskerRight]; exact ⟨rfl, HEq.rfl⟩

private lemma eq_of_isEqToHom {P : Type*} [Category P] {X Y : P}
    {f g : X ⟶ Y} (hf : IsEqToHom f) (hg : IsEqToHom g) : f = g := by
  rcases hf with ⟨_, hf⟩; rcases hg with ⟨_, hg⟩; exact eq_of_heq (hf.trans hg.symm)

/-- Precomposition characterization of `constOplaxTwoTrans` (`cones.tex`, lines 337–395):
`constOplaxTwoTrans C f = TwoCat.terminalFunctor C ◁₂ globalHom f`. -/
theorem constOplaxTwoTrans_eq_whiskerLeft_terminalFunctor (C : TwoCat.{u}) {D : TwoCat.{u}}
    {A B : D} (f : A ⟶ B) :
    constOplaxTwoTrans C f =
      eqToHom (constTwoFunctor_eq_terminalFunctor_comp C A) ≫
        (TwoCat.terminalFunctor C ◁₂ globalHom f) ≫
        eqToHom (constTwoFunctor_eq_terminalFunctor_comp C B).symm := by
  refine OplaxTwoTrans.ext (fun X => (whiskerLeft_terminalFunctor_app C f X).symm)
    (fun {X Y} p => ?_)
  have hL : IsEqToHom
      ((eqToHom (constTwoFunctor_eq_terminalFunctor_comp C A) ≫
        (TwoCat.terminalFunctor C ◁₂ globalHom f) ≫
        eqToHom (constTwoFunctor_eq_terminalFunctor_comp C B).symm).nat p) := by
    change IsEqToHom ((OplaxTwoTrans.vcomp (eqToHom (constTwoFunctor_eq_terminalFunctor_comp C A))
      (OplaxTwoTrans.vcomp
        (OplaxTwoTrans.whiskerLeft (TwoCat.terminalFunctor C) (globalHom f))
        (eqToHom (constTwoFunctor_eq_terminalFunctor_comp C B).symm))).nat p)
    rw [OplaxTwoTrans.vcomp_nat, OplaxTwoTrans.vcomp_nat, OplaxTwoTrans.eqToHom_nat,
      OplaxTwoTrans.eqToHom_nat, OplaxTwoTrans.whiskerLeft_nat, globalHom_nat]
    repeat' first
      | apply isEqToHom_comp
      | apply isEqToHom_whiskerLeft
      | apply isEqToHom_whiskerRight
      | apply isEqToHom_eqToHom
  rw [constOplaxTwoTrans_nat]
  exact eq_of_isEqToHom (isEqToHom_eqToHom _)
    (isEqToHom_comp (isEqToHom_eqToHom _) (isEqToHom_comp hL (isEqToHom_eqToHom _)))

/-- Precomposition characterization of `constTwoModification` (`cones.tex`, lines 337–395):
at every object `X : C`, `(constTwoModification C φ).app X` agrees with
`(TwoCat.terminalFunctor C ◁₃ globalCell φ).app X`. -/
theorem constTwoModification_eq_whiskerLeft₃_terminalFunctor (C : TwoCat.{u}) {D : TwoCat.{u}}
    {A B : D} {f g : A ⟶ B} (φ : f ⟶ g) :
    constTwoModification C φ =
      eqToHom (constOplaxTwoTrans_eq_whiskerLeft_terminalFunctor C f) ≫
        ((𝟙 (eqToHom (constTwoFunctor_eq_terminalFunctor_comp C A))) ·₃
          ((TwoCat.terminalFunctor C ◁₃ globalCell φ) ·₃
            𝟙 (eqToHom (constTwoFunctor_eq_terminalFunctor_comp C B).symm))) ≫
        eqToHom (constOplaxTwoTrans_eq_whiskerLeft_terminalFunctor C g).symm := by
  apply TwoModification.hom_ext
  intro X
  rw [oplax_mod_comp_app, oplax_mod_comp_app, oplax_mod_eqToHom_app, oplax_mod_eqToHom_app,
    TwoCat.hComp₃_twoCat_app, TwoCat.hComp₃_twoCat_app, oplax_mod_id_app, oplax_mod_id_app,
    TwoCat.whiskerLeft₃_twoCat_app]
  exact hComp₂_id_framing
    ((eqToHom (constTwoFunctor_eq_terminalFunctor_comp C A)).app X)
    ((eqToHom (constTwoFunctor_eq_terminalFunctor_comp C B).symm).app X)
    ((oplax_trans_eqToHom_app _ _).trans (eqToHom_refl _ _))
    ((oplax_trans_eqToHom_app _ _).trans (eqToHom_refl _ _))
    φ _ _

end ConcentrationTwoFunctor

/-! ## Oplax, Lax, Pseudo, and Strict 2-Cones & Global-Element Naturality -/

section TwoCones

variable {C D : TwoCat.{u}}

/-- An **oplax $2$-cone** over `F : C ⟶ D` with vertex `A : D` (`cones.tex`, lines 397–400):
an oplax $2$-natural transformation `α : constTwoFunctor C A ⟶ F`. -/
abbrev OplaxTwoCone (F : C ⟶ D) (A : D) : Type u :=
  constTwoFunctor C A ⟶ F

/-- A **lax $2$-cone** over `F : C ⟶ D` with vertex `A : D` (`cones.tex`, line 402). -/
abbrev LaxTwoCone (F : C ⟶ D) (A : D) : Type u :=
  LaxTwoTrans (constTwoFunctor C A) F

/-- A **pseudo $2$-cone** over `F : C ⟶ D` with vertex `A : D` (`cones.tex`, line 402). -/
abbrev PseudoTwoCone (F : C ⟶ D) (A : D) : Type u :=
  PseudoTwoTrans (constTwoFunctor C A) F

/-- A **strict $2$-cone** over `F : C ⟶ D` with vertex `A : D` (`cones.tex`, line 402). -/
abbrev StrictTwoCone (F : C ⟶ D) (A : D) : Type u :=
  StrictTwoTrans (constTwoFunctor C A) F

/-- The directed-triangle arrow-component $2$-cell `α Y ⟶ α X ≫ F p` of an oplax cone
`α : OplaxTwoCone F A` at `p : X ⟶ Y` (`cones.tex`, lines 399–400), obtained from
`α.nat p : 𝟙 A ≫ α Y ⟶ α X ≫ F p` by absorbing the strict left unit `𝟙 A ≫ α Y = α Y`. -/
def oplaxConeNat {F : C ⟶ D} {A : D} (α : OplaxTwoCone F A) {X Y : C} (p : X ⟶ Y) :
    (α.app Y : A ⟶ F.obj Y) ⟶ (α.app X : A ⟶ F.obj X) ≫ F.map p :=
  eqToHom (Category.id_comp (α.app Y : A ⟶ F.obj Y)).symm ≫ α.nat p

/-- Unfolding lemma for `oplaxConeNat`. -/
theorem oplaxConeNat_def {F : C ⟶ D} {A : D} (α : OplaxTwoCone F A) {X Y : C} (p : X ⟶ Y) :
    oplaxConeNat α p =
      eqToHom (Category.id_comp (α.app Y : A ⟶ F.obj Y)).symm ≫ α.nat p := by
  unfold oplaxConeNat
  rfl

@[simp]
theorem eqToHom_comp_oplaxConeNat {F : C ⟶ D} {A : D} (α : OplaxTwoCone F A)
    {X Y : C} (p : X ⟶ Y) :
    eqToHom (Category.id_comp (α.app Y : A ⟶ F.obj Y)) ≫ oplaxConeNat α p = α.nat p := by
  unfold oplaxConeNat
  rw [← Category.assoc, eqToHom_trans, eqToHom_refl]
  exact Category.id_comp _

/-- **Cone disk naturality** (`\eqref{cone naturality}`, `cones.tex`, lines 404–481): composing an
oplax cone `α : OplaxTwoCone F A` with the global element `globalCell θ` of a generic $2$-cell
`θ : p ⟶ q` in `C` via `OplaxGrayCategory.interchange_natural_left` in `TwoCat` yields
`α.nat q = α.nat p ≫ (α.app X ◁₂ F.map₂ θ)`. -/
theorem oplaxCone_disk_naturality {F : C ⟶ D} {A : D} (α : OplaxTwoCone F A)
    {X Y : C} {p q : X ⟶ Y} (θ : p ⟶ q) :
    α.nat q = α.nat p ≫ ((α.app X : A ⟶ F.obj X) ◁₂ F.map₂ θ) := by
  have h := congrArg (fun Γ => Γ.app terminalPt)
    (OplaxGrayCategory.interchange_natural_left (C := TwoCat.{u}) (globalCell θ) α)
  rw [oplax_mod_comp_app, oplax_mod_comp_app, TwoCat.hComp₃_twoCat_app, TwoCat.hComp₃_twoCat_app,
    oplax_mod_id_app, oplax_mod_id_app] at h
  let aX : A ⟶ F.obj X := α.app X
  let aY : A ⟶ F.obj Y := α.app Y
  have h' : (𝟙 (𝟙 A) ·₂ 𝟙 aY) ≫ α.nat q = α.nat p ≫ (𝟙 aX ·₂ F.map₂ θ) := h
  rw [TwoCategory.hComp₂_id, Sesquicategory.id_whiskerRight, TwoCategory.id_hComp₂] at h'
  exact (Category.id_comp _).symm.trans h'

/-- Directed-triangle form of `\eqref{cone naturality}` (`cones.tex`, lines 445–480):
`oplaxConeNat α q = oplaxConeNat α p ≫ (α.app X ◁₂ F.map₂ θ)`. -/
theorem oplaxConeNat_disk_naturality {F : C ⟶ D} {A : D} (α : OplaxTwoCone F A)
    {X Y : C} {p q : X ⟶ Y} (θ : p ⟶ q) :
    oplaxConeNat α q = oplaxConeNat α p ≫ ((α.app X : A ⟶ F.obj X) ◁₂ F.map₂ θ) := by
  unfold oplaxConeNat
  rw [oplaxCone_disk_naturality α θ, ← Category.assoc]

/-- **Cone modification naturality** (`\eqref{cone modification naturality}`, `cones.tex`, lines
482–562): composing a modification `Γ : α ⟶ α'` between parallel oplax cones with `globalHom p`
via `OplaxGrayCategory.interchange_natural_right` in `TwoCat` yields both the raw `α.nat`
equation `(𝟙 A ◁₂ Γ.app Y) ≫ α'.nat p = α.nat p ≫ (Γ.app X ▷₂ F.map p)` and the
directed-triangle equation
`Γ.app Y ≫ oplaxConeNat α' p = oplaxConeNat α p ≫ (Γ.app X ▷₂ F.map p)`. -/
theorem oplaxCone_mod_naturality {F : C ⟶ D} {A : D} {α α' : OplaxTwoCone F A}
    (Γ : α ⟶ α') {X Y : C} (p : X ⟶ Y) :
    ((𝟙 A ◁₂ (Γ.app Y : (α.app Y : A ⟶ F.obj Y) ⟶ (α'.app Y : A ⟶ F.obj Y))) ≫ α'.nat p =
        α.nat p ≫ ((Γ.app X : (α.app X : A ⟶ F.obj X) ⟶ (α'.app X : A ⟶ F.obj X)) ▷₂ F.map p)) ∧
      ((Γ.app Y : (α.app Y : A ⟶ F.obj Y) ⟶ (α'.app Y : A ⟶ F.obj Y)) ≫ oplaxConeNat α' p =
        oplaxConeNat α p ≫
          ((Γ.app X : (α.app X : A ⟶ F.obj X) ⟶ (α'.app X : A ⟶ F.obj X)) ▷₂ F.map p)) := by
  have h := congrArg (fun Δ => Δ.app terminalPt)
    (OplaxGrayCategory.interchange_natural_right (C := TwoCat.{u}) (globalHom p) Γ)
  rw [oplax_mod_comp_app, oplax_mod_comp_app, TwoCat.hComp₃_twoCat_app, TwoCat.hComp₃_twoCat_app,
    oplax_mod_id_app, oplax_mod_id_app] at h
  let gY : (α.app Y : A ⟶ F.obj Y) ⟶ (α'.app Y : A ⟶ F.obj Y) := Γ.app Y
  let gX : (α.app X : A ⟶ F.obj X) ⟶ (α'.app X : A ⟶ F.obj X) := Γ.app X
  have h' : (𝟙 (𝟙 A) ·₂ gY) ≫ α'.nat p = α.nat p ≫ (gX ·₂ 𝟙 (F.map p)) := h
  rw [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id] at h'
  refine ⟨h', ?_⟩
  unfold oplaxConeNat
  have hleft := Sesquicategory.id_whiskerLeft gY
  have h1 : gY ≫ eqToHom (Category.id_comp (α'.app Y : A ⟶ F.obj Y)).symm =
      eqToHom (Category.id_comp (α.app Y : A ⟶ F.obj Y)).symm ≫ (𝟙 A ◁₂ gY) := by
    rw [hleft]
    simp
  rw [← Category.assoc, h1, Category.assoc, h', ← Category.assoc]

end TwoCones

end Papers.arxiv_2203_08783
