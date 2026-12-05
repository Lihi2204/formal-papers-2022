module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Univalent typoids",
   arXiv:2205.06651v1, https://arxiv.org/abs/2205.06651. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2205_06651.Univalent

/-!
# Examples of Typoids and Univalent Typoids

This module formalizes the motivating examples from Sections 2 and 4 of Iosif Petrakis,
*Univalent typoids* (`arXiv:2205.06651v1`) in the Hofmann--Streicher groupoid model
(`CategoryTheory.Groupoid`):

1. **Function typoid `Fun(A, B)`** (Example 2.4, `main.tex:1134-1143`, `1541-1548`):
   for groupoids `A` and `B`, functions are functors `f : A ⥤ B` in the functor groupoid
   `A ⥤ B`, equivalences `f ≃ g` are pointwise homotopies `FunHomotopy f g` (natural
   transformations `f ⟶ g`), 2-equivalences `H ≅ G` are pointwise path equalities
   `∀ x, H.app x = G.app x`, and `Typoid.funTypoid A B` is strictly univalent, with
   `idtoEqv` recovering `happly`.
2. **Dependent function typoid `DepFun(A, P)`** (Example 2.4, `main.tex:1144-1146`):
   for a groupoid `A` and a functorial family of groupoids `P : GroupoidFamily A`, dependent
   sections `DepSection P` form a groupoid whose morphisms are natural dependent paths,
   yielding `Typoid.depFunTypoid P` and its strict univalence `Typoid.depFunTypoidIsUnivalent P`,
   specializing to `Typoid.funTypoid` on constant families.
3. **Universal typoid `Uni`** (Example 2.5, `main.tex:1148-1162`, `1315-1326`, `1542-1554`):
   over the core groupoid `Core (Type u)`, equivalences `X ≃_Uni Y` are Voevodsky
   contractible-fiber equivalences `VEquiv X.of Y.of := Σ f : X.of → Y.of, IsEquiv f`
   (HoTT Book Section 2.4 / 4.2), `IsEquiv f` is a subsingleton, `Typoid.univ` is strictly
   univalent, and `Typoid.univ.idtoEqv` agrees pointwise with `p ↦ p.iso.hom`.
4. **Non-UIP non-vacuity witnesses**: explicit non-trivial paths on `Core (Type 0)` and
   `SingleObj (Multiplicative (ZMod 2))` showing that `Typoid.eq`, `Typoid.funTypoid`, and
   `Typoid.univ` instantiate Theorem 4.3, Proposition 4.4, and Corollary 4.5 on genuinely
   non-UIP groupoids.

## Source correspondence

- `main.tex` (`arXiv:2205.06651v1`):
  Example 2.4 (lines 1134-1146, 1541-1548), Example 2.5 (lines 1148-1162, 1315-1326, 1542-1554).
-/

@[expose] public section

namespace Papers.arxiv_2205_06651

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂

/-! ### Example 2.4: Function Typoid `Fun(A, B)` -/

section FunTypoid

/-- A pointwise homotopy `∏_{x : A} f(x) =_B g(x)` between functors `f, g : A ⥤ B` in the
Hofmann--Streicher groupoid model: a family of paths `app x : f.obj x ⟶ g.obj x` satisfying
naturality `f.map p ≫ app y = app x ≫ g.map p`. -/
@[ext]
structure FunHomotopy {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
    (f g : A ⥤ B) : Type (max u₁ v₁ v₂) where
  /-- Pointwise path component `H(x) : f(x) =_B g(x)`. -/
  app : ∀ x : A, f.obj x ⟶ g.obj x
  /-- Naturality of the pointwise homotopy with respect to paths in `A`. -/
  naturality : ∀ {x y : A} (p : x ⟶ y), f.map p ≫ app y = app x ≫ g.map p := by cat_disch

namespace FunHomotopy

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]

/-- Equivalence between `FunHomotopy f g` and morphisms `f ⟶ g` (natural transformations)
in the functor groupoid `A ⥤ B`. -/
def toNatTrans {f g : A ⥤ B} (H : FunHomotopy f g) : f ⟶ g where
  app := H.app
  naturality {_ _} p := H.naturality p

/-- View a path `α : f ⟶ g` in `A ⥤ B` as a pointwise homotopy (`happly`). -/
def ofNatTrans {f g : A ⥤ B} (α : f ⟶ g) : FunHomotopy f g where
  app := α.app
  naturality p := α.naturality p

@[simp]
theorem toNatTrans_app {f g : A ⥤ B} (H : FunHomotopy f g) (x : A) :
    H.toNatTrans.app x = H.app x :=
  rfl

@[simp]
theorem ofNatTrans_app {f g : A ⥤ B} (α : f ⟶ g) (x : A) :
    (ofNatTrans α).app x = α.app x :=
  rfl

@[simp]
theorem ofNatTrans_toNatTrans {f g : A ⥤ B} (H : FunHomotopy f g) :
    ofNatTrans H.toNatTrans = H :=
  rfl

@[simp]
theorem toNatTrans_ofNatTrans {f g : A ⥤ B} (α : f ⟶ g) :
    (ofNatTrans α).toNatTrans = α :=
  rfl

/-- Reflexive pointwise homotopy `eqv_f := fun x ↦ 𝟙 (f.obj x)`. -/
def refl (f : A ⥤ B) : FunHomotopy f f where
  app x := 𝟙 (f.obj x)

@[simp]
theorem refl_app (f : A ⥤ B) (x : A) : (refl f).app x = 𝟙 (f.obj x) :=
  rfl

/-- Pointwise concatenation of homotopies `H * G := fun x ↦ H(x) ≫ G(x)`. -/
def comp {f g h : A ⥤ B} (H : FunHomotopy f g) (G : FunHomotopy g h) : FunHomotopy f h where
  app x := H.app x ≫ G.app x
  naturality {x y} p := by
    rw [← Category.assoc, H.naturality p, Category.assoc, G.naturality p, Category.assoc]

@[simp]
theorem comp_app {f g h : A ⥤ B} (H : FunHomotopy f g) (G : FunHomotopy g h) (x : A) :
    (H.comp G).app x = H.app x ≫ G.app x :=
  rfl

/-- Pointwise inversion of a homotopy `H⁻¹ := fun x ↦ (H(x))⁻¹`. -/
def inv {f g : A ⥤ B} (H : FunHomotopy f g) : FunHomotopy g f where
  app x := Groupoid.inv (H.app x)
  naturality {x y} p := by
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc,
      IsIso.eq_inv_comp]
    exact (H.naturality p).symm

@[simp]
theorem inv_app {f g : A ⥤ B} (H : FunHomotopy f g) (x : A) :
    H.inv.app x = Groupoid.inv (H.app x) :=
  rfl

/-- Transport of a pointwise homotopy `H : f ≃ g` along paths `α : f ⟶ f'` and `β : g ⟶ g'`
in `A ⥤ B`, given pointwise by `x ↦ (α.app x)⁻¹ ≫ H.app x ≫ β.app x`. -/
def transport {f f' g g' : A ⥤ B} (α : f ⟶ f') (β : g ⟶ g') (H : FunHomotopy f g) :
    FunHomotopy f' g' where
  app x := Groupoid.inv (α.app x) ≫ H.app x ≫ β.app x
  naturality {x y} p := by
    have hα := (ofNatTrans α).inv.naturality p
    simp only [inv_app, ofNatTrans_app] at hα
    calc
      f'.map p ≫ Groupoid.inv (α.app y) ≫ H.app y ≫ β.app y
          = (f'.map p ≫ Groupoid.inv (α.app y)) ≫ H.app y ≫ β.app y := by
            simp only [Category.assoc]
      _ = (Groupoid.inv (α.app x) ≫ f.map p) ≫ H.app y ≫ β.app y := by rw [hα]
      _ = Groupoid.inv (α.app x) ≫ (f.map p ≫ H.app y) ≫ β.app y := by
            simp only [Category.assoc]
      _ = Groupoid.inv (α.app x) ≫ (H.app x ≫ g.map p) ≫ β.app y := by
            rw [H.naturality p]
      _ = Groupoid.inv (α.app x) ≫ H.app x ≫ (g.map p ≫ β.app y) := by
            simp only [Category.assoc]
      _ = Groupoid.inv (α.app x) ≫ H.app x ≫ (β.app x ≫ g'.map p) := by
            rw [β.naturality p]
      _ = (Groupoid.inv (α.app x) ≫ H.app x ≫ β.app x) ≫ g'.map p := by
            simp only [Category.assoc]

@[simp]
theorem transport_app {f f' g g' : A ⥤ B} (α : f ⟶ f') (β : g ⟶ g')
    (H : FunHomotopy f g) (x : A) :
    (H.transport α β).app x = Groupoid.inv (α.app x) ≫ H.app x ≫ β.app x :=
  rfl

end FunHomotopy

namespace Typoid

/-- Example 2.4: the function typoid `Fun(A, B)` on the functor groupoid `A ⥤ B`,
where `f ≃ g` is `FunHomotopy f g` (`∏_{x : A} f(x) =_B g(x)`), `eqv f` is pointwise
reflexivity, composition and inversion are pointwise, and `H ≅ G` is
`PLift (∀ x : A, H.app x = G.app x)`. -/
def funTypoid (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B] :
    Typoid.{max u₁ u₂ v₁ v₂, max u₁ v₂, max u₁ v₁ v₂, 0} (A ⥤ B) where
  eqvRel :=
    { obj := fun fg ↦ FunHomotopy fg.1 fg.2
      map := fun αβ ↦ TypeCat.ofHom fun H ↦ H.transport αβ.1 αβ.2
      map_id := fun fg ↦ by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext H
        apply FunHomotopy.ext
        funext x
        change (H.transport (𝟙 fg.1) (𝟙 fg.2)).app x = H.app x
        simp only [FunHomotopy.transport_app, NatTrans.id_app, Groupoid.inv_eq_inv,
          IsIso.inv_id, Category.id_comp, Category.comp_id]
      map_comp := fun αβ₁ αβ₂ ↦ by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext H
        apply FunHomotopy.ext
        funext x
        change (H.transport (αβ₁.1 ≫ αβ₂.1) (αβ₁.2 ≫ αβ₂.2)).app x =
          ((H.transport αβ₁.1 αβ₁.2).transport αβ₂.1 αβ₂.2).app x
        simp only [FunHomotopy.transport_app, NatTrans.comp_app, Groupoid.inv_eq_inv,
          IsIso.inv_comp, Category.assoc] }
  eqv f := FunHomotopy.refl f
  eqv_nat α := by
    apply FunHomotopy.ext
    funext x
    change Groupoid.inv (α.app x) ≫ 𝟙 _ ≫ α.app x = 𝟙 _
    simp only [Groupoid.inv_eq_inv, Category.id_comp, IsIso.inv_hom_id]
  comp H G := H.comp G
  comp_nat α β γ H G := by
    apply FunHomotopy.ext
    funext x
    change Groupoid.inv (α.app x) ≫ (H.app x ≫ G.app x) ≫ γ.app x =
      (Groupoid.inv (α.app x) ≫ H.app x ≫ β.app x) ≫
        (Groupoid.inv (β.app x) ≫ G.app x ≫ γ.app x)
    simp only [Groupoid.inv_eq_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  inv H := H.inv
  inv_nat α β H := by
    apply FunHomotopy.ext
    funext x
    change Groupoid.inv (β.app x) ≫ Groupoid.inv (H.app x) ≫ α.app x =
      Groupoid.inv (Groupoid.inv (α.app x) ≫ H.app x ≫ β.app x)
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc]
  Cong H H' := PLift (∀ x : A, H.app x = H'.app x)
  congMap α β i := ⟨fun x ↦ by
    change Groupoid.inv (α.app x) ≫ _ ≫ β.app x = Groupoid.inv (α.app x) ≫ _ ≫ β.app x
    rw [i.down x]⟩
  congMap_id := fun {f g H H'} i ↦ by
    have aux : ∀ {a b c d : FunHomotopy f g} (ha : a = c) (hb : b = d)
        (u : PLift (∀ x, a.app x = b.app x)) (v : PLift (∀ x, c.app x = d.app x)),
        HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    have h1 : H.transport (𝟙 f) (𝟙 g) = H := by
      ext x
      simp only [FunHomotopy.transport_app, NatTrans.id_app, Groupoid.inv_eq_inv,
        IsIso.inv_id, Category.id_comp, Category.comp_id]
    have h2 : H'.transport (𝟙 f) (𝟙 g) = H' := by
      ext x
      simp only [FunHomotopy.transport_app, NatTrans.id_app, Groupoid.inv_eq_inv,
        IsIso.inv_id, Category.id_comp, Category.comp_id]
    exact aux h1 h2
      ⟨fun x ↦ congrArg (fun r ↦ Groupoid.inv ((𝟙 f : f ⟶ f).app x) ≫ r ≫ (𝟙 g : g ⟶ g).app x)
        (i.down x)⟩ i
  congMap_comp := fun {f f' f'' g g' g'' H H'} α₁ α₂ β₁ β₂ i ↦ by
    have aux : ∀ {a b c d : FunHomotopy f'' g''} (ha : a = c) (hb : b = d)
        (u : PLift (∀ x, a.app x = b.app x)) (v : PLift (∀ x, c.app x = d.app x)),
        HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    have h1 : H.transport (α₁ ≫ α₂) (β₁ ≫ β₂) = (H.transport α₁ β₁).transport α₂ β₂ := by
      ext x
      simp only [FunHomotopy.transport_app, NatTrans.comp_app, Groupoid.inv_eq_inv,
        IsIso.inv_comp, Category.assoc]
    have h2 : H'.transport (α₁ ≫ α₂) (β₁ ≫ β₂) = (H'.transport α₁ β₁).transport α₂ β₂ := by
      ext x
      simp only [FunHomotopy.transport_app, NatTrans.comp_app, Groupoid.inv_eq_inv,
        IsIso.inv_comp, Category.assoc]
    exact aux h1 h2
      (⟨fun x ↦ congrArg (fun r ↦ Groupoid.inv ((α₁ ≫ α₂).app x) ≫ r ≫ (β₁ ≫ β₂).app x)
        (i.down x)⟩ :
        PLift (∀ x, (H.transport (α₁ ≫ α₂) (β₁ ≫ β₂)).app x =
          (H'.transport (α₁ ≫ α₂) (β₁ ≫ β₂)).app x))
      (⟨fun x ↦ congrArg (fun r ↦ Groupoid.inv (α₂.app x) ≫ r ≫ β₂.app x)
        (congrArg (fun r ↦ Groupoid.inv (α₁.app x) ≫ r ≫ β₁.app x) (i.down x))⟩ :
        PLift (∀ x, ((H.transport α₁ β₁).transport α₂ β₂).app x =
          ((H'.transport α₁ β₁).transport α₂ β₂).app x))
  congRefl _ := ⟨fun _ ↦ rfl⟩
  congSymm i := ⟨fun x ↦ (i.down x).symm⟩
  congTrans i j := ⟨fun x ↦ (i.down x).trans (j.down x)⟩
  leftUnit H := ⟨fun x ↦ Category.id_comp (H.app x)⟩
  rightUnit H := ⟨fun x ↦ Category.comp_id (H.app x)⟩
  rightInv H := ⟨fun x ↦ by simp [Groupoid.inv_eq_inv]⟩
  leftInv H := ⟨fun x ↦ by simp [Groupoid.inv_eq_inv]⟩
  assoc H₁ H₂ H₃ := ⟨fun x ↦ Category.assoc (H₁.app x) (H₂.app x) (H₃.app x)⟩
  compCong i j := ⟨fun x ↦ by simp [i.down x, j.down x]⟩

@[simp]
theorem funTypoid_rel (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B]
    (f g : A ⥤ B) :
    (funTypoid A B).Rel f g = FunHomotopy f g :=
  rfl

@[simp]
theorem funTypoid_eqv (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B]
    (f : A ⥤ B) :
    (funTypoid A B).eqv f = FunHomotopy.refl f :=
  rfl

@[simp]
theorem funTypoid_comp (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B]
    {f g h : A ⥤ B} (H : FunHomotopy f g) (G : FunHomotopy g h) :
    (funTypoid A B).comp H G = H.comp G :=
  rfl

@[simp]
theorem funTypoid_inv (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B]
    {f g : A ⥤ B} (H : FunHomotopy f g) :
    (funTypoid A B).inv H = H.inv :=
  rfl

@[simp]
theorem funTypoid_cong (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B]
    {f g : A ⥤ B} (H G : FunHomotopy f g) :
    (funTypoid A B).Cong H G = PLift (∀ x : A, H.app x = G.app x) :=
  rfl

/-- Canonical `idtoEqv` on `Fun(A, B)` is `happly`: it sends a natural transformation `α : f ⟶ g`
to its underlying pointwise homotopy `FunHomotopy.ofNatTrans α`. -/
theorem funTypoid_idtoEqv_phi (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B]
    (f g : A ⥤ B) (α : f ⟶ g) :
    (funTypoid A B).idtoEqv.phi f g α = FunHomotopy.ofNatTrans α := by
  apply FunHomotopy.ext
  funext x
  change Groupoid.inv ((𝟙 f : f ⟶ f).app x) ≫ 𝟙 (f.obj x) ≫ α.app x = α.app x
  simp only [NatTrans.id_app, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp]

/-- The function typoid `Fun(A, B)` is univalent (`main.tex:1541-1548`): function extensionality
`ua f g H := H.toNatTrans` is a strict 2-respecting inverse to `happly`. -/
def funTypoidIsUnivalent (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B] :
    IsUnivalent (funTypoid A B) where
  idtoEqv := (funTypoid A B).idtoEqv
  idtoEqv_strict := (funTypoid A B).idtoEqv_isStrict
  ua _ _ H := H.toNatTrans
  ua₂ i := by
    ext x
    exact i.down x
  ua_idtoEqv f g α := by
    rw [funTypoid_idtoEqv_phi]
    rfl
  idtoEqv_ua f g H := ⟨fun x ↦ by
    change Groupoid.inv ((𝟙 f : f ⟶ f).app x) ≫ 𝟙 (f.obj x) ≫ H.app x = H.app x
    simp only [NatTrans.id_app, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp]⟩

@[simp]
theorem funTypoidIsUnivalent_ua (A : Type u₁) [Groupoid.{v₁} A]
    (B : Type u₂) [Groupoid.{v₂} B] (f g : A ⥤ B) (H : FunHomotopy f g) :
    (funTypoidIsUnivalent A B).ua f g H = H.toNatTrans :=
  rfl

/-- The function typoid `Fun(A, B)` is strictly univalent (`Ua(eqv_f) = 𝟙 f`). -/
theorem funTypoidIsUnivalent_isStrict (A : Type u₁) [Groupoid.{v₁} A]
    (B : Type u₂) [Groupoid.{v₂} B] :
    (funTypoidIsUnivalent A B).IsStrict := by
  intro f
  ext x
  rfl

end Typoid

end FunTypoid

/-! ### Example 2.4 (Dependent Case): Dependent Function Typoid `DepFun(A, P)` -/

section DepFunTypoid

/-- A strict groupoid-valued family `P : A → Grpd` over a groupoid `A`, modeling a dependent
type family `P : A → 𝒰` in the Hofmann--Streicher groupoid model (`main.tex:1144-1146`). -/
structure GroupoidFamily (A : Type u₁) [Groupoid.{v₁} A] :
    Type (max u₁ v₁ (u₂ + 1) (v₂ + 1)) where
  /-- Fiber type `P(x)` over `x : A`. -/
  obj : A → Type u₂
  /-- Each fiber `P(x)` is a groupoid. -/
  grp : ∀ x : A, Groupoid.{v₂} (obj x)
  /-- Reindexing functor `P(p) : P(x) ⥤ P(y)` along a path `p : x ⟶ y`. -/
  map : ∀ {x y : A}, (x ⟶ y) → (obj x ⥤ obj y)
  /-- Reindexing along the identity path is the identity functor. -/
  map_id : ∀ x : A, map (𝟙 x) = 𝟭 (obj x)
  /-- Reindexing preserves path composition strictly. -/
  map_comp : ∀ {x y z : A} (p : x ⟶ y) (q : y ⟶ z), map (p ≫ q) = map p ⋙ map q

attribute [scoped instance] GroupoidFamily.grp

namespace GroupoidFamily

variable {A : Type u₁} [Groupoid.{v₁} A] (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A)

/-- The constant groupoid family `x ↦ B` over `A`. -/
def const (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B] :
    GroupoidFamily.{u₁, v₁, u₂, v₂} A where
  obj _ := B
  grp _ := inferInstance
  map _ := 𝟭 B
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem const_obj (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B] (x : A) :
    (const A B).obj x = B :=
  rfl

@[simp]
theorem const_map (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B]
    {x y : A} (p : x ⟶ y) :
    (const A B).map p = 𝟭 B :=
  rfl

/-- Transport an element `u : P.obj x` along a path `p : x ⟶ y` in `A`. -/
def fiberMap {x y : A} (p : x ⟶ y) : P.obj x ⥤ P.obj y :=
  P.map p

/-- Object reindexing at the identity path `𝟙 x` is the identity on objects. -/
theorem map_obj_id (x : A) (u : P.obj x) : (P.map (𝟙 x)).obj u = u := by
  rw [P.map_id x]
  rfl

/-- Composition law for object reindexing along `p ≫ q`. -/
theorem map_obj_comp {x y z : A} (p : x ⟶ y) (q : y ⟶ z) (u : P.obj x) :
    (P.map (p ≫ q)).obj u = (P.map q).obj ((P.map p).obj u) := by
  rw [P.map_comp p q]
  rfl

end GroupoidFamily

/-- A dependent section `s : ∏_{x : A} P(x)` of a groupoid family `P : GroupoidFamily A` in
the Hofmann--Streicher groupoid model: an object `val x : P.obj x` for every `x : A` together
with functorial transport paths `resp p : (P.map p).obj (val x) ⟶ val y`. -/
structure DepSection {A : Type u₁} [Groupoid.{v₁} A]
    (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A) : Type (max u₁ v₁ u₂ v₂) where
  /-- Pointwise value `s(x) : P(x)`. -/
  val : ∀ x : A, P.obj x
  /-- Transport path `p_* (s(x)) ⟶ s(y)` witnessing invariance along `p : x ⟶ y`. -/
  resp : ∀ {x y : A} (p : x ⟶ y), (P.map p).obj (val x) ⟶ val y
  /-- Coherence at identity paths. -/
  resp_id : ∀ x : A, resp (𝟙 x) = eqToHom (P.map_obj_id x (val x))
  /-- Coherence at composite paths. -/
  resp_comp : ∀ {x y z : A} (p : x ⟶ y) (q : y ⟶ z),
    resp (p ≫ q) = eqToHom (P.map_obj_comp p q (val x)) ≫ (P.map q).map (resp p) ≫ resp q

/-- A morphism (dependent homotopy) `α : s ⟶ t` between dependent sections `s, t : DepSection P`,
consisting of fiberwise paths `app x : s.val x ⟶ t.val x` commuting with transport. -/
@[ext]
structure DepHomotopy {A : Type u₁} [Groupoid.{v₁} A]
    {P : GroupoidFamily.{u₁, v₁, u₂, v₂} A} (s t : DepSection P) :
    Type (max u₁ v₁ v₂) where
  /-- Pointwise fiber path `H(x) : s(x) =_{P(x)} t(x)`. -/
  app : ∀ x : A, s.val x ⟶ t.val x
  /-- Naturality of `H` with respect to reindexing along `p : x ⟶ y`. -/
  naturality : ∀ {x y : A} (p : x ⟶ y),
    (P.map p).map (app x) ≫ t.resp p = s.resp p ≫ app y

namespace DepSection

variable {A : Type u₁} [Groupoid.{v₁} A] {P : GroupoidFamily.{u₁, v₁, u₂, v₂} A}

/-- The identity dependent homotopy on a section `s`. -/
def idHom (s : DepSection P) : DepHomotopy s s where
  app x := 𝟙 (s.val x)
  naturality {x y} p := by
    rw [(P.map p).map_id, Category.id_comp, Category.comp_id]

/-- Composition of dependent homotopies. -/
def compHom {s t u : DepSection P} (α : DepHomotopy s t) (β : DepHomotopy t u) :
    DepHomotopy s u where
  app x := α.app x ≫ β.app x
  naturality {x y} p := by
    rw [Functor.map_comp, Category.assoc, β.naturality p, ← Category.assoc, α.naturality p,
      Category.assoc]

/-- Inversion of a dependent homotopy. -/
def invHom {s t : DepSection P} (α : DepHomotopy s t) : DepHomotopy t s where
  app x := Groupoid.inv (α.app x)
  naturality {x y} p := by
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Functor.map_inv, IsIso.inv_comp_eq,
      ← Category.assoc, IsIso.eq_comp_inv]
    exact (α.naturality p).symm

/-- Groupoid structure on the type of dependent sections `DepSection P`. -/
scoped instance instGroupoidDepSection : Groupoid.{max u₁ v₁ v₂} (DepSection P) where
  Hom s t := DepHomotopy s t
  id := idHom
  comp := compHom
  inv := invHom
  id_comp α := by ext x; exact Category.id_comp (α.app x)
  comp_id α := by ext x; exact Category.comp_id (α.app x)
  assoc α β γ := by ext x; exact Category.assoc (α.app x) (β.app x) (γ.app x)
  inv_comp α := by
    ext x
    change Groupoid.inv (α.app x) ≫ α.app x = 𝟙 _
    simp only [Groupoid.inv_eq_inv, IsIso.inv_hom_id]
  comp_inv α := by
    ext x
    change α.app x ≫ Groupoid.inv (α.app x) = 𝟙 _
    simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id]

@[simp]
theorem id_app (s : DepSection P) (x : A) : (𝟙 s : s ⟶ s).app x = 𝟙 (s.val x) :=
  rfl

@[simp]
theorem comp_app {s t u : DepSection P} (α : s ⟶ t) (β : t ⟶ u) (x : A) :
    (α ≫ β).app x = α.app x ≫ β.app x :=
  rfl

@[simp]
theorem inv_app {s t : DepSection P} (α : s ⟶ t) (x : A) :
    (Groupoid.inv α).app x = Groupoid.inv (α.app x) :=
  rfl

/-- On a constant groupoid family `GroupoidFamily.const A B`, a functor `f : A ⥤ B` defines a
canonical dependent section. -/
def ofFunctor (B : Type u₂) [Groupoid.{v₂} B] (f : A ⥤ B) :
    DepSection (GroupoidFamily.const A B) where
  val := f.obj
  resp p := f.map p
  resp_id x := by
    change f.map (𝟙 x) = eqToHom rfl
    simp only [f.map_id, eqToHom_refl]
  resp_comp p q := by
    change f.map (p ≫ q) = eqToHom rfl ≫ f.map p ≫ f.map q
    simp only [f.map_comp, eqToHom_refl, Category.id_comp]

/-- On a constant groupoid family `GroupoidFamily.const A B`, a dependent section yields a
functor `A ⥤ B`. -/
def toFunctor {B : Type u₂} [Groupoid.{v₂} B]
    (s : DepSection (GroupoidFamily.const A B)) : A ⥤ B where
  obj := s.val
  map p := s.resp p
  map_id x := (s.resp_id x).trans (by change 𝟙 (s.val x) = 𝟙 (s.val x); rfl)
  map_comp p q := (s.resp_comp p q).trans (by
    change 𝟙 (s.val _) ≫ s.resp p ≫ s.resp q = s.resp p ≫ s.resp q
    exact Category.id_comp _)

@[simp]
theorem toFunctor_obj {B : Type u₂} [Groupoid.{v₂} B]
    (s : DepSection (GroupoidFamily.const A B)) (x : A) :
    s.toFunctor.obj x = s.val x :=
  rfl

@[simp]
theorem toFunctor_map {B : Type u₂} [Groupoid.{v₂} B]
    (s : DepSection (GroupoidFamily.const A B)) {x y : A} (p : x ⟶ y) :
    s.toFunctor.map p = s.resp p :=
  rfl

@[simp]
theorem ofFunctor_val {B : Type u₂} [Groupoid.{v₂} B] (f : A ⥤ B) (x : A) :
    (ofFunctor B f).val x = f.obj x :=
  rfl

@[simp]
theorem ofFunctor_resp {B : Type u₂} [Groupoid.{v₂} B] (f : A ⥤ B) {x y : A} (p : x ⟶ y) :
    (ofFunctor B f).resp p = f.map p :=
  rfl

end DepSection

section TypoidDep

open DepSection

namespace Typoid

/-- Example 2.4 (dependent case, `main.tex:1144-1146`): the dependent function typoid
`DepFun(A, P)` on `DepSection P`, with `s ≃ t := DepHomotopy s t` and pointwise 2-level
equivalence `H ≅ G := PLift (∀ x : A, H.app x = G.app x)`. -/
def depFunTypoid {A : Type u₁} [Groupoid.{v₁} A] (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A) :
    Typoid.{max u₁ v₁ u₂ v₂, max u₁ v₁ v₂, max u₁ v₁ v₂, 0} (DepSection P) where
  eqvRel := (Typoid.eq (DepSection P)).eqvRel
  eqv := (Typoid.eq (DepSection P)).eqv
  eqv_nat := (Typoid.eq (DepSection P)).eqv_nat
  comp := (Typoid.eq (DepSection P)).comp
  comp_nat := (Typoid.eq (DepSection P)).comp_nat
  inv := (Typoid.eq (DepSection P)).inv
  inv_nat := (Typoid.eq (DepSection P)).inv_nat
  Cong H G := PLift (∀ x : A, H.app x = G.app x)
  congMap α β i := ⟨fun x ↦ by
    change Groupoid.inv (α.app x) ≫ _ ≫ β.app x = Groupoid.inv (α.app x) ≫ _ ≫ β.app x
    rw [i.down x]⟩
  congMap_id {s t H G} i := by
    have aux : ∀ {a b c d : s ⟶ t} (ha : a = c) (hb : b = d)
        (u : PLift (∀ x, a.app x = b.app x)) (v : PLift (∀ x, c.app x = d.app x)),
        HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    exact aux
      ((Typoid.eq (DepSection P)).toSetoid₁.transport_id H)
      ((Typoid.eq (DepSection P)).toSetoid₁.transport_id G) _ i
  congMap_comp {s s' s'' t t' t'' H G} α₁ α₂ β₁ β₂ i := by
    have aux : ∀ {a b c d : s'' ⟶ t''} (ha : a = c) (hb : b = d)
        (u : PLift (∀ x, a.app x = b.app x)) (v : PLift (∀ x, c.app x = d.app x)),
        HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    exact aux
      ((Typoid.eq (DepSection P)).toSetoid₁.transport_comp α₁ α₂ β₁ β₂ H)
      ((Typoid.eq (DepSection P)).toSetoid₁.transport_comp α₁ α₂ β₁ β₂ G) _ _
  congRefl _ := ⟨fun _ ↦ rfl⟩
  congSymm i := ⟨fun x ↦ (i.down x).symm⟩
  congTrans i j := ⟨fun x ↦ (i.down x).trans (j.down x)⟩
  leftUnit H := ⟨fun x ↦ Category.id_comp (H.app x)⟩
  rightUnit H := ⟨fun x ↦ Category.comp_id (H.app x)⟩
  rightInv H := ⟨fun x ↦ by
    change H.app x ≫ Groupoid.inv (H.app x) = 𝟙 _
    simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id]⟩
  leftInv H := ⟨fun x ↦ by
    change Groupoid.inv (H.app x) ≫ H.app x = 𝟙 _
    simp only [Groupoid.inv_eq_inv, IsIso.inv_hom_id]⟩
  assoc H₁ H₂ H₃ := ⟨fun x ↦ Category.assoc (H₁.app x) (H₂.app x) (H₃.app x)⟩
  compCong i j := ⟨fun x ↦ by
    change _ ≫ _ = _ ≫ _
    rw [i.down x, j.down x]⟩

@[simp]
theorem depFunTypoid_rel {A : Type u₁} [Groupoid.{v₁} A]
    (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A) (s t : DepSection P) :
    (depFunTypoid P).Rel s t = DepHomotopy s t :=
  rfl

@[simp]
theorem depFunTypoid_cong {A : Type u₁} [Groupoid.{v₁} A]
    (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A) {s t : DepSection P} (H G : DepHomotopy s t) :
    (depFunTypoid P).Cong H G = PLift (∀ x : A, H.app x = G.app x) :=
  rfl

/-- Canonical `idtoEqv` on `DepFun(A, P)` agrees pointwise with the identity (`happly`). -/
theorem depFunTypoid_idtoEqv_phi {A : Type u₁} [Groupoid.{v₁} A]
    (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A) (s t : DepSection P) (α : s ⟶ t) :
    (depFunTypoid P).idtoEqv.phi s t α = α := by
  apply DepHomotopy.ext
  funext x
  change Groupoid.inv ((𝟙 s : s ⟶ s).app x) ≫ 𝟙 (s.val x) ≫ α.app x = α.app x
  simp only [DepSection.id_app, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp]

/-- The dependent function typoid `DepFun(A, P)` is univalent (Example 2.4), with `ua₂` given by
dependent function extensionality (`DepHomotopy.ext`). -/
def depFunTypoidIsUnivalent {A : Type u₁} [Groupoid.{v₁} A]
    (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A) :
    IsUnivalent (depFunTypoid P) where
  idtoEqv := (depFunTypoid P).idtoEqv
  idtoEqv_strict := (depFunTypoid P).idtoEqv_isStrict
  ua _ _ H := H
  ua₂ i := DepHomotopy.ext (funext i.down)
  ua_idtoEqv s t α := depFunTypoid_idtoEqv_phi P s t α
  idtoEqv_ua s t H := ⟨fun x ↦ congrArg (fun α : s ⟶ t ↦ α.app x)
    (depFunTypoid_idtoEqv_phi P s t H)⟩

/-- The dependent function typoid `DepFun(A, P)` is strictly univalent. -/
theorem depFunTypoidIsUnivalent_isStrict {A : Type u₁} [Groupoid.{v₁} A]
    (P : GroupoidFamily.{u₁, v₁, u₂, v₂} A) :
    (depFunTypoidIsUnivalent P).IsStrict :=
  fun _ ↦ rfl

/-- Functor embedding `(A ⥤ B) ⥤ DepSection (GroupoidFamily.const A B)` witnessing that
`Fun(A, B)` is the constant-family specialization of `DepFun(A, P)`. -/
def funToDepSection (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B] :
    (A ⥤ B) ⥤ DepSection (GroupoidFamily.const A B) where
  obj := DepSection.ofFunctor B
  map α :=
    { app := α.app
      naturality := fun p ↦ (α.naturality p).symm }

/-- Inverse functor `DepSection (GroupoidFamily.const A B) ⥤ (A ⥤ B)` recovering a functor
from a dependent section of a constant groupoid family. -/
def depSectionToFun (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B] :
    DepSection (GroupoidFamily.const A B) ⥤ (A ⥤ B) where
  obj := DepSection.toFunctor
  map {s t} α :=
    { app := α.app
      naturality := fun {x y} p ↦ by
        change s.resp p ≫ α.app y = α.app x ≫ t.resp p
        exact (α.naturality p).symm }

/-- Equivalence `(A ⥤ B) ≌ DepSection (GroupoidFamily.const A B)` showing that `DepFun(A, P)`
specializes to `Fun(A, B)` on constant groupoid families. -/
def funEquivDepSection (A : Type u₁) [Groupoid.{v₁} A] (B : Type u₂) [Groupoid.{v₂} B] :
    (A ⥤ B) ≌ DepSection (GroupoidFamily.const A B) where
  functor := funToDepSection A B
  inverse := depSectionToFun A B
  unitIso := NatIso.ofComponents
    (fun f ↦
      { hom :=
          { app := fun x ↦ 𝟙 (f.obj x)
            naturality := fun {_ _} p ↦ by
              change f.map p ≫ 𝟙 _ = 𝟙 _ ≫ f.map p
              simp only [Category.comp_id, Category.id_comp] }
        inv :=
          { app := fun x ↦ 𝟙 (f.obj x)
            naturality := fun {_ _} p ↦ by
              change f.map p ≫ 𝟙 _ = 𝟙 _ ≫ f.map p
              simp only [Category.comp_id, Category.id_comp] }
        hom_inv_id := by
          ext x
          exact Category.comp_id (𝟙 (f.obj x))
        inv_hom_id := by
          ext x
          exact Category.comp_id (𝟙 (f.obj x)) })
    (fun {f g} α ↦ by
      ext x
      exact (Category.comp_id (α.app x)).trans (Category.id_comp (α.app x)).symm)
  counitIso := NatIso.ofComponents
    (fun s ↦
      { hom :=
          { app := fun x ↦ 𝟙 (s.val x)
            naturality := fun {x y} p ↦ by
              change (𝟙 (s.val x) : s.val x ⟶ s.val x) ≫ s.resp p =
                s.resp p ≫ (𝟙 (s.val y) : s.val y ⟶ s.val y)
              exact (Category.id_comp (s.resp p)).trans (Category.comp_id (s.resp p)).symm }
        inv :=
          { app := fun x ↦ 𝟙 (s.val x)
            naturality := fun {x y} p ↦ by
              change (𝟙 (s.val x) : s.val x ⟶ s.val x) ≫ s.resp p =
                s.resp p ≫ (𝟙 (s.val y) : s.val y ⟶ s.val y)
              exact (Category.id_comp (s.resp p)).trans (Category.comp_id (s.resp p)).symm }
        hom_inv_id := by
          apply DepHomotopy.ext
          funext x
          exact Category.id_comp (𝟙 (s.val x))
        inv_hom_id := by
          apply DepHomotopy.ext
          funext x
          exact Category.id_comp (𝟙 (s.val x)) })
    (fun {s t} α ↦ by
      apply DepHomotopy.ext
      funext x
      exact (Category.comp_id (α.app x)).trans (Category.id_comp (α.app x)).symm)
  functor_unitIso_comp f := by
    apply DepHomotopy.ext
    funext x
    exact Category.comp_id (𝟙 (f.obj x))

end Typoid

end TypoidDep

end DepFunTypoid

/-! ### Example 2.5: The Universal Typoid `Uni` on `Core (Type u)` -/

section UniversalTypoid

/-- Homotopy fiber `fib_f(y) := { x : α // f x = y }` of a map `f : α → β` over `y : β`
(HoTT Book Section 4.2). -/
def Fiber {α β : Type u} (f : α → β) (y : β) : Type u :=
  { x : α // f x = y }

/-- Contractibility of a type `X : Type u` (`isContr(X) := { c : X // ∀ x : X, c = x }`). -/
def IsContr (X : Type u) : Type u :=
  { c : X // ∀ x : X, c = x }

/-- In Lean's set-level universe `Type u` (with proof irrelevance on `Eq`), `IsContr X` is a
mere proposition (`Subsingleton`). -/
instance instSubsingletonIsContr (X : Type u) : Subsingleton (IsContr X) where
  allEq a b := Subtype.ext (a.2 b.1)

/-- Voevodsky's contractible-fibers predicate `isequiv(f) := ∀ y : β, IsContr (Fiber f y)`
(HoTT Book Section 2.4 / 4.2, cited in Example 2.5). -/
def IsEquiv {α β : Type u} (f : α → β) : Type u :=
  ∀ y : β, IsContr (Fiber f y)

/-- Fact cited in `main.tex:1160, 1553`: all terms of type `IsEquiv f` are equal. -/
instance instSubsingletonIsEquiv {α β : Type u} (f : α → β) : Subsingleton (IsEquiv f) :=
  Pi.instSubsingleton

/-- Voevodsky equivalences `A ≃_Uni B := Σ (f : A → B), IsEquiv f` (`main.tex:1153`). -/
abbrev VEquiv (α β : Type u) : Type u :=
  Σ f : α → β, IsEquiv f

namespace VEquiv

/-- Inverse function `f⁻¹ : β → α` extracted from the center of contraction of `Fiber f y`. -/
def invFun {α β : Type u} {f : α → β} (hf : IsEquiv f) (y : β) : α :=
  (hf y).1.1

/-- Right inverse law `f (f⁻¹ y) = y`. -/
theorem right_inv {α β : Type u} {f : α → β} (hf : IsEquiv f) (y : β) :
    f (invFun hf y) = y :=
  (hf y).1.2

/-- Left inverse law `f⁻¹ (f x) = x`. -/
theorem left_inv {α β : Type u} {f : α → β} (hf : IsEquiv f) (x : α) :
    invFun hf (f x) = x :=
  congrArg Subtype.val ((hf (f x)).2 ⟨x, rfl⟩)

/-- Convert a Voevodsky equivalence `VEquiv α β` to a Mathlib equivalence `α ≃ β`. -/
def toEquiv {α β : Type u} (e : VEquiv α β) : α ≃ β where
  toFun := e.1
  invFun := invFun e.2
  left_inv := left_inv e.2
  right_inv := right_inv e.2

/-- Convert a Mathlib equivalence `α ≃ β` to a Voevodsky equivalence `VEquiv α β`. -/
def ofEquiv {α β : Type u} (e : α ≃ β) : VEquiv α β :=
  ⟨e, fun y ↦ ⟨⟨e.symm y, e.apply_symm_apply y⟩, fun ⟨x, hx⟩ ↦ by
    apply Subtype.ext
    dsimp
    rw [← hx, e.symm_apply_apply]⟩⟩

@[simp]
theorem toEquiv_apply {α β : Type u} (e : VEquiv α β) (x : α) :
    e.toEquiv x = e.1 x :=
  rfl

@[simp]
theorem ofEquiv_fst {α β : Type u} (e : α ≃ β) :
    (ofEquiv e).1 = e :=
  rfl

@[simp]
theorem toEquiv_ofEquiv {α β : Type u} (e : α ≃ β) :
    (ofEquiv e).toEquiv = e := by
  ext x
  rfl

@[simp]
theorem ofEquiv_toEquiv {α β : Type u} (e : VEquiv α β) :
    ofEquiv e.toEquiv = e := by
  rcases e with ⟨f, hf⟩
  refine Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- Equivalence between `VEquiv α β` and `α ≃ β`. -/
def equivEquiv (α β : Type u) : VEquiv α β ≃ (α ≃ β) where
  toFun := toEquiv
  invFun := ofEquiv
  left_inv := ofEquiv_toEquiv
  right_inv := toEquiv_ofEquiv

/-- Identity Voevodsky equivalence `eqv_A := (id_A, i)` (`main.tex:1156`). -/
def refl (α : Type u) : VEquiv α α :=
  ⟨id, fun y ↦ ⟨⟨y, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm⟩⟩

@[simp]
theorem refl_fst (α : Type u) : (refl α).1 = id :=
  rfl

/-- Composition of Voevodsky equivalences `(f, u) * (g, v) := (g ∘ f, w)` (`main.tex:1154`). -/
def trans {α β γ : Type u} (e₁ : VEquiv α β) (e₂ : VEquiv β γ) : VEquiv α γ :=
  ⟨e₂.1 ∘ e₁.1, fun z ↦
    let e := e₁.toEquiv.trans e₂.toEquiv
    ⟨⟨e.symm z, e.apply_symm_apply z⟩, fun ⟨x, hx⟩ ↦ by
      apply Subtype.ext
      dsimp
      have heq : (e : α → γ) x = z := hx
      rw [← heq]
      exact e.symm_apply_apply x⟩⟩

@[simp]
theorem trans_fst {α β γ : Type u} (e₁ : VEquiv α β) (e₂ : VEquiv β γ) :
    (e₁.trans e₂).1 = e₂.1 ∘ e₁.1 :=
  rfl

/-- Inverse Voevodsky equivalence `(f, u)⁻¹ := (f⁻¹, u⁻¹)` (`main.tex:1155`). -/
def symm {α β : Type u} (e : VEquiv α β) : VEquiv β α :=
  ⟨invFun e.2, fun x ↦ ⟨⟨e.1 x, left_inv e.2 x⟩, fun ⟨y, hy⟩ ↦ by
    apply Subtype.ext
    dsimp
    have hinv : invFun e.2 y = x := hy
    rw [← hinv, right_inv e.2 y]⟩⟩

@[simp]
theorem symm_fst {α β : Type u} (e : VEquiv α β) :
    e.symm.1 = invFun e.2 :=
  rfl

/-- Two Voevodsky equivalences `e, d : VEquiv α β` with pointwise equal underlying functions
are propositionally equal, using `funext` and `Subsingleton (IsEquiv f)` (`main.tex:1549-1553`). -/
theorem ext {α β : Type u} {e d : VEquiv α β} (h : ∀ x : α, e.1 x = d.1 x) : e = d := by
  rcases e with ⟨f, hf⟩
  rcases d with ⟨g, hg⟩
  have hfg : f = g := funext h
  subst hfg
  exact congrArg (Sigma.mk f) (Subsingleton.elim hf hg)

/-- Transport of a Voevodsky equivalence `e : VEquiv X.of Y.of` along isomorphisms
`p : X ⟶ X'` and `q : Y ⟶ Y'` in `Core (Type u)`. -/
def coreTransport {X X' Y Y' : Core (Type u)} (p : X ⟶ X') (q : Y ⟶ Y')
    (e : VEquiv X.of Y.of) : VEquiv X'.of Y'.of :=
  ofEquiv ((p.iso.toEquiv.symm.trans e.toEquiv).trans q.iso.toEquiv)

@[simp]
theorem coreTransport_fst_apply {X X' Y Y' : Core (Type u)} (p : X ⟶ X') (q : Y ⟶ Y')
    (e : VEquiv X.of Y.of) (x : X'.of) :
    (coreTransport p q e).1 x = q.iso.hom (e.1 (p.iso.inv x)) :=
  rfl

end VEquiv

namespace Typoid

/-- Example 2.5: the universal typoid `Uni` on the core groupoid `Core (Type u)`,
where `X ≃_Uni Y := Σ (f : X.of → Y.of), IsEquiv f`, composition is `VEquiv.trans`,
inversion is `VEquiv.symm`, identity is `(id, i)`, and
`(f, u) ≅ (f', u') := PLift (∀ x, f x = f' x)`. -/
def univ : Typoid.{u + 1, u, u, 0} (Core (Type u)) where
  eqvRel :=
    { obj := fun XY ↦ VEquiv XY.1.of XY.2.of
      map := fun pq ↦ TypeCat.ofHom fun e ↦ VEquiv.coreTransport pq.1 pq.2 e
      map_id := fun XY ↦ by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext e
        apply VEquiv.ext
        intro x
        change (VEquiv.coreTransport (𝟙 XY.1) (𝟙 XY.2) e).1 x = e.1 x
        simp only [VEquiv.coreTransport_fst_apply, coreCategory_id_iso, Iso.refl_inv,
          Iso.refl_hom, types_id_apply]
      map_comp := fun pq₁ pq₂ ↦ by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext e
        apply VEquiv.ext
        intro x
        change (VEquiv.coreTransport (pq₁.1 ≫ pq₂.1) (pq₁.2 ≫ pq₂.2) e).1 x =
          (VEquiv.coreTransport pq₂.1 pq₂.2
            (VEquiv.coreTransport pq₁.1 pq₁.2 e)).1 x
        simp only [VEquiv.coreTransport_fst_apply, coreCategory_comp_iso, Iso.trans_inv,
          Iso.trans_hom, types_comp_apply] }
  eqv X := VEquiv.refl X.of
  eqv_nat p := by
    apply VEquiv.ext
    intro x
    change (VEquiv.coreTransport p p (VEquiv.refl _)).1 x = (VEquiv.refl _).1 x
    simp only [VEquiv.coreTransport_fst_apply, VEquiv.refl_fst, id_eq]
    exact Iso.inv_hom_id_apply p.iso x
  comp e₁ e₂ := e₁.trans e₂
  comp_nat p q r e₁ e₂ := by
    apply VEquiv.ext
    intro x
    change (VEquiv.coreTransport p r (e₁.trans e₂)).1 x =
      ((VEquiv.coreTransport p q e₁).trans (VEquiv.coreTransport q r e₂)).1 x
    simp only [VEquiv.coreTransport_fst_apply, VEquiv.trans_fst, Function.comp_apply,
      Iso.hom_inv_id_apply]
  inv e := e.symm
  inv_nat p q e := by
    apply VEquiv.ext
    intro x
    change p.iso.hom (VEquiv.invFun e.2 (q.iso.inv x)) =
      VEquiv.invFun (VEquiv.coreTransport p q e).2 x
    have hfx : (VEquiv.coreTransport p q e).1
        (p.iso.hom (VEquiv.invFun e.2 (q.iso.inv x))) = x := by
      simp only [VEquiv.coreTransport_fst_apply, Iso.hom_inv_id_apply, VEquiv.right_inv,
        Iso.inv_hom_id_apply]
    exact (VEquiv.left_inv (VEquiv.coreTransport p q e).2
        (p.iso.hom (VEquiv.invFun e.2 (q.iso.inv x)))).symm.trans
      (congrArg (VEquiv.invFun (VEquiv.coreTransport p q e).2) hfx)
  Cong e d := PLift (∀ x : _, e.1 x = d.1 x)
  congMap p q i := ⟨fun x ↦ by
    change (VEquiv.coreTransport p q _).1 x = (VEquiv.coreTransport p q _).1 x
    simp only [VEquiv.coreTransport_fst_apply]
    exact congrArg q.iso.hom (i.down (p.iso.inv x))⟩
  congMap_id := fun {X Y e d} i ↦ by
    have aux : ∀ {a b c f : VEquiv X.of Y.of} (ha : a = c) (hb : b = f)
        (u : PLift (∀ x, a.1 x = b.1 x)) (v : PLift (∀ x, c.1 x = f.1 x)),
        HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    have h1 : VEquiv.coreTransport (𝟙 X) (𝟙 Y) e = e := VEquiv.ext fun x ↦ by
      simp only [VEquiv.coreTransport_fst_apply, coreCategory_id_iso, Iso.refl_inv,
        Iso.refl_hom, types_id_apply]
    have h2 : VEquiv.coreTransport (𝟙 X) (𝟙 Y) d = d := VEquiv.ext fun x ↦ by
      simp only [VEquiv.coreTransport_fst_apply, coreCategory_id_iso, Iso.refl_inv,
        Iso.refl_hom, types_id_apply]
    exact aux h1 h2
      ⟨fun x ↦ congrArg (𝟙 Y : Y ⟶ Y).iso.hom (i.down ((𝟙 X : X ⟶ X).iso.inv x))⟩ i
  congMap_comp := fun {X X' X'' Y Y' Y'' e d} p₁ p₂ q₁ q₂ i ↦ by
    have aux : ∀ {a b c f : VEquiv X''.of Y''.of} (ha : a = c) (hb : b = f)
        (u : PLift (∀ x, a.1 x = b.1 x)) (v : PLift (∀ x, c.1 x = f.1 x)),
        HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    have h1 : VEquiv.coreTransport (p₁ ≫ p₂) (q₁ ≫ q₂) e =
        VEquiv.coreTransport p₂ q₂ (VEquiv.coreTransport p₁ q₁ e) := VEquiv.ext fun x ↦ by
      simp only [VEquiv.coreTransport_fst_apply, coreCategory_comp_iso, Iso.trans_inv,
        Iso.trans_hom, types_comp_apply]
    have h2 : VEquiv.coreTransport (p₁ ≫ p₂) (q₁ ≫ q₂) d =
        VEquiv.coreTransport p₂ q₂ (VEquiv.coreTransport p₁ q₁ d) := VEquiv.ext fun x ↦ by
      simp only [VEquiv.coreTransport_fst_apply, coreCategory_comp_iso, Iso.trans_inv,
        Iso.trans_hom, types_comp_apply]
    exact aux h1 h2
      ⟨fun x ↦ congrArg (q₁ ≫ q₂).iso.hom (i.down ((p₁ ≫ p₂).iso.inv x))⟩
      ⟨fun x ↦ congrArg q₂.iso.hom (congrArg q₁.iso.hom (i.down (p₁.iso.inv (p₂.iso.inv x))))⟩
  congRefl _ := ⟨fun _ ↦ rfl⟩
  congSymm i := ⟨fun x ↦ (i.down x).symm⟩
  congTrans i j := ⟨fun x ↦ (i.down x).trans (j.down x)⟩
  leftUnit e := ⟨fun _ ↦ rfl⟩
  rightUnit e := ⟨fun _ ↦ rfl⟩
  rightInv e := ⟨fun x ↦ VEquiv.left_inv e.2 x⟩
  leftInv e := ⟨fun x ↦ VEquiv.right_inv e.2 x⟩
  assoc _ _ _ := ⟨fun _ ↦ rfl⟩
  compCong {X Y Z e₁ d₁ e₂ d₂} i j := ⟨fun x ↦ by
    change e₂.1 (e₁.1 x) = d₂.1 (d₁.1 x)
    rw [i.down x, j.down (d₁.1 x)]⟩

@[simp]
theorem univ_rel (X Y : Core (Type u)) :
    Typoid.univ.Rel X Y = VEquiv X.of Y.of :=
  rfl

@[simp]
theorem univ_eqv (X : Core (Type u)) :
    Typoid.univ.eqv X = VEquiv.refl X.of :=
  rfl

@[simp]
theorem univ_comp {X Y Z : Core (Type u)} (e₁ : VEquiv X.of Y.of) (e₂ : VEquiv Y.of Z.of) :
    Typoid.univ.comp e₁ e₂ = e₁.trans e₂ :=
  rfl

@[simp]
theorem univ_inv {X Y : Core (Type u)} (e : VEquiv X.of Y.of) :
    Typoid.univ.inv e = e.symm :=
  rfl

@[simp]
theorem univ_cong {X Y : Core (Type u)} (e d : VEquiv X.of Y.of) :
    Typoid.univ.Cong e d = PLift (∀ x : X.of, e.1 x = d.1 x) :=
  rfl

/-- Comparison between `Typoid.univ.idtoEqv` and the canonical `idtoeqv(p) := p.iso.hom`
(`main.tex:1315-1326`): they agree pointwise on all elements of `X.of`. -/
theorem univ_idtoEqv_phi_apply (X Y : Core (Type u)) (p : X ⟶ Y) (x : X.of) :
    (Typoid.univ.idtoEqv.phi X Y p).1 x = p.iso.hom x := by
  change (VEquiv.coreTransport (𝟙 X) p (VEquiv.refl X.of)).1 x = p.iso.hom x
  simp only [VEquiv.coreTransport_fst_apply, coreCategory_id_iso, Iso.refl_inv,
    types_id_apply, VEquiv.refl_fst, id_eq]

/-- Pointwise equality between `Typoid.univ.idtoEqv` and `p ↦ VEquiv.ofEquiv p.iso.toEquiv`
(`main.tex:1315-1326`). -/
theorem univ_idtoEqv_phi_eq (X Y : Core (Type u)) (p : X ⟶ Y) :
    Typoid.univ.idtoEqv.phi X Y p = VEquiv.ofEquiv p.iso.toEquiv :=
  VEquiv.ext (univ_idtoEqv_phi_apply X Y p)

/-- The universal typoid `Uni` on `Core (Type u)` is univalent (`main.tex:1542-1554`):
`ua X Y e` sends a Voevodsky equivalence `e : VEquiv X.of Y.of` to the corresponding
isomorphism `CoreHom.mk e.toEquiv.toIso` in `Core (Type u)`, and `ua₂` uses `VEquiv.ext`
(from `funext` and `Subsingleton (IsEquiv f)`). -/
def univIsUnivalent : IsUnivalent (Typoid.univ.{u}) where
  idtoEqv := Typoid.univ.idtoEqv
  idtoEqv_strict := Typoid.univ.idtoEqv_isStrict
  ua _ _ e := CoreHom.mk e.toEquiv.toIso
  ua₂ {X Y e d} i := by
    have hed : e = d := VEquiv.ext i.down
    subst hed
    rfl
  ua_idtoEqv X Y p := by
    apply Core.hom_ext
    ext x
    change (Typoid.univ.idtoEqv.phi X Y p).1 x = p.iso.hom x
    exact univ_idtoEqv_phi_apply X Y p x
  idtoEqv_ua X Y e := ⟨fun x ↦ by
    change (Typoid.univ.idtoEqv.phi X Y (CoreHom.mk e.toEquiv.toIso)).1 x = e.1 x
    rw [univ_idtoEqv_phi_apply]
    rfl⟩

@[simp]
theorem univIsUnivalent_ua (X Y : Core (Type u)) (e : VEquiv X.of Y.of) :
    univIsUnivalent.ua X Y e = CoreHom.mk e.toEquiv.toIso :=
  rfl

/-- The universal typoid `Uni` is strictly univalent (`Ua(eqv_X) = 𝟙 X`). -/
theorem univIsUnivalent_isStrict : univIsUnivalent.{u}.IsStrict := by
  intro X
  apply Core.hom_ext
  ext x
  rfl

end Typoid

end UniversalTypoid

/-! ### Non-UIP Non-Vacuity Witnesses -/

section NonUIPWitnesses

/-- Boolean negation as an equivalence `Bool ≃ Bool`. -/
def boolNotEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- The nontrivial automorphism `Bool.not` as a path `Core.mk Bool ⟶ Core.mk Bool` in
`Core (Type 0)`. -/
def boolNotHom : Core.mk Bool ⟶ Core.mk Bool :=
  CoreHom.mk boolNotEquiv.toIso

/-- The corresponding Voevodsky equivalence `boolNotVEquiv : VEquiv Bool Bool` in `Uni`. -/
def boolNotVEquiv : VEquiv Bool Bool :=
  VEquiv.ofEquiv boolNotEquiv

/-- `Core (Type 0)` is genuinely non-UIP: `boolNotHom ≠ 𝟙 (Core.mk Bool)`. -/
theorem boolNotHom_ne_id : boolNotHom ≠ 𝟙 (Core.mk Bool) := by
  intro h
  have hfalse : boolNotHom.iso.hom false =
      (𝟙 (Core.mk Bool) : Core.mk Bool ⟶ Core.mk Bool).iso.hom false :=
    congrArg (fun p ↦ p.iso.hom false) h
  change Bool.not false = false at hfalse
  exact Bool.noConfusion hfalse

/-- `Typoid.univ` is genuinely non-trivial: `univIsUnivalent.ua` sends `boolNotVEquiv` to the
non-identity path `boolNotHom ≠ 𝟙 (Core.mk Bool)`. -/
theorem univIsUnivalent_ua_boolNot :
    Typoid.univIsUnivalent.ua (Core.mk Bool) (Core.mk Bool) boolNotVEquiv = boolNotHom := by
  apply Core.hom_ext
  ext b
  rfl

/-- `Typoid.univIsUnivalent.ua` separates `boolNotVEquiv` from `Typoid.univ.eqv (Core.mk Bool)`. -/
theorem univIsUnivalent_ua_boolNot_ne_id :
    Typoid.univIsUnivalent.ua (Core.mk Bool) (Core.mk Bool) boolNotVEquiv ≠ 𝟙 (Core.mk Bool) := by
  rw [univIsUnivalent_ua_boolNot]
  exact boolNotHom_ne_id

/-- Non-UIP single-object groupoid `ℤ/2ℤ` (`SingleObj (Multiplicative (ZMod 2))`). -/
abbrev Z2Groupoid : Type := SingleObj (Multiplicative (ZMod 2))

/-- The non-identity loop `(1 : ZMod 2)` in `Z2Groupoid`. -/
def z2Flip : SingleObj.star (Multiplicative (ZMod 2)) ⟶
    SingleObj.star (Multiplicative (ZMod 2)) :=
  Multiplicative.ofAdd (1 : ZMod 2)

/-- `Z2Groupoid` is genuinely non-UIP (`z2Flip ≠ 𝟙`). -/
theorem z2Flip_ne_id : z2Flip ≠ 𝟙 (SingleObj.star (Multiplicative (ZMod 2))) := by
  intro h
  have h' : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
  exact one_ne_zero h'

/-- Functor `Z2Groupoid ⥤ Core (Type 0)` sending the unique object to `Bool` and `z2Flip` to
`boolNotHom`. -/
def z2ToCore : Z2Groupoid ⥤ Core (Type 0) where
  obj _ := Core.mk Bool
  map { _ _ } g :=
    if Multiplicative.toAdd g = 0 then 𝟙 (Core.mk Bool) else boolNotHom
  map_id _ := by
    simp only [SingleObj.id_as_one]
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then 𝟙 (Core.mk Bool)
      else boolNotHom) = 𝟙 (Core.mk Bool)
    simp only [toAdd_one, ↓reduceIte]
  map_comp { _ _ _ } g₁ g₂ := by
    let a₁ : ZMod 2 := Multiplicative.toAdd (g₁ : Multiplicative (ZMod 2))
    let a₂ : ZMod 2 := Multiplicative.toAdd (g₂ : Multiplicative (ZMod 2))
    have hmul : Multiplicative.toAdd ((g₁ ≫ g₂ : SingleObj.star (Multiplicative (ZMod 2)) ⟶
        SingleObj.star (Multiplicative (ZMod 2))) : Multiplicative (ZMod 2)) = a₂ + a₁ :=
      toAdd_mul (g₂ : Multiplicative (ZMod 2)) (g₁ : Multiplicative (ZMod 2))
    change (if Multiplicative.toAdd ((g₁ ≫ g₂ : SingleObj.star (Multiplicative (ZMod 2)) ⟶
        SingleObj.star (Multiplicative (ZMod 2))) : Multiplicative (ZMod 2)) = 0 then
        𝟙 (Core.mk Bool) else boolNotHom) =
      (if a₁ = 0 then 𝟙 (Core.mk Bool) else boolNotHom) ≫
        (if a₂ = 0 then 𝟙 (Core.mk Bool) else boolNotHom)
    rw [hmul]
    have hz₁ : a₁ = 0 ∨ a₁ = 1 := by
      have hlt : a₁.val < 2 := a₁.isLt
      have : a₁.val = 0 ∨ a₁.val = 1 := by omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    have hz₂ : a₂ = 0 ∨ a₂ = 1 := by
      have hlt : a₂.val < 2 := a₂.isLt
      have : a₂.val = 0 ∨ a₂.val = 1 := by omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2
    · simp only [h1, h2, add_zero, ↓reduceIte, Category.id_comp]
    · simp only [h1, h2, add_zero, one_ne_zero, ↓reduceIte, Category.id_comp]
    · simp only [h1, h2, zero_add, one_ne_zero, ↓reduceIte, Category.comp_id]
    · simp only [h1, h2, one_ne_zero, ↓reduceIte]
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h11 hne)]
      apply Core.hom_ext
      ext b
      cases b <;> rfl

/-- End-to-end non-vacuity check instantiating Theorem 4.3, Proposition 4.4, and Corollary 4.5 on
the non-UIP domain `Typoid.eq Z2Groupoid` and codomain `Typoid.univ`, tracking `z2Flip ≠ 𝟙` to
`boolNotHom ≠ 𝟙`. -/
theorem z2ToCore_univalent_witness :
    Typoid.univIsUnivalent.ua (z2ToCore.obj (SingleObj.star (Multiplicative (ZMod 2))))
        (z2ToCore.obj (SingleObj.star (Multiplicative (ZMod 2))))
        (((Typoid.eqIsUnivalent Z2Groupoid).typoidFunOfFunctor Typoid.univ z2ToCore).phi
          (SingleObj.star (Multiplicative (ZMod 2)))
          (SingleObj.star (Multiplicative (ZMod 2))) z2Flip) =
      boolNotHom := by
  rw [IsUnivalent.ua_typoidFunOfFunctor_eq_map_ua
    (Typoid.eqIsUnivalent Z2Groupoid) Typoid.univIsUnivalent z2ToCore]
  simp only [Typoid.eqIsUnivalent_ua]
  change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
    𝟙 (Core.mk Bool) else boolNotHom) = boolNotHom
  simp only [toAdd_ofAdd, one_ne_zero, ↓reduceIte]

/-- End-to-end non-vacuity check on `Typoid.funTypoid` between non-UIP groupoids: a constant
natural transformation flipping via `boolNotHom` is distinct from `𝟙 z2ToCore` and is
mapped to itself by `(Typoid.funTypoidIsUnivalent Z2Groupoid (Core (Type 0))).ua`. -/
def z2FlipNatTrans : z2ToCore ⟶ z2ToCore where
  app _ := boolNotHom
  naturality { _ _ } g := by
    change (if Multiplicative.toAdd g = 0 then 𝟙 (Core.mk Bool) else boolNotHom) ≫
        boolNotHom =
      boolNotHom ≫ (if Multiplicative.toAdd g = 0 then 𝟙 (Core.mk Bool) else boolNotHom)
    by_cases h : Multiplicative.toAdd g = 0
    · simp only [h, ↓reduceIte, Category.id_comp, Category.comp_id]
    · simp only [h, ↓reduceIte]

/-- `z2FlipNatTrans` is a non-identity automorphism in the functor groupoid
`Z2Groupoid ⥤ Core (Type 0)`. -/
theorem z2FlipNatTrans_ne_id : z2FlipNatTrans ≠ 𝟙 z2ToCore := by
  intro h
  have happ : z2FlipNatTrans.app (SingleObj.star (Multiplicative (ZMod 2))) =
      (𝟙 z2ToCore : z2ToCore ⟶ z2ToCore).app (SingleObj.star (Multiplicative (ZMod 2))) :=
    congrArg (fun α ↦ α.app (SingleObj.star (Multiplicative (ZMod 2)))) h
  exact boolNotHom_ne_id happ

/-- `Typoid.funTypoidIsUnivalent` maps `FunHomotopy.ofNatTrans z2FlipNatTrans` to the
non-identity path `z2FlipNatTrans ≠ 𝟙 z2ToCore`. -/
theorem funTypoid_nonUIP_witness :
    (Typoid.funTypoidIsUnivalent Z2Groupoid (Core (Type 0))).ua z2ToCore z2ToCore
        (FunHomotopy.ofNatTrans z2FlipNatTrans) ≠
      𝟙 z2ToCore := by
  rw [Typoid.funTypoidIsUnivalent_ua]
  exact z2FlipNatTrans_ne_id

/-- End-to-end witness for Proposition 4.4 and Corollary 4.5 on `Typoid.funTypoid`: evaluation at
`SingleObj.star` defines a functor `(Z2Groupoid ⥤ Core (Type 0)) ⥤ Core (Type 0)` whose
induced typoid function maps `z2FlipNatTrans` to the non-identity path `boolNotHom ≠ 𝟙`. -/
def evalStarFunctor : (Z2Groupoid ⥤ Core (Type 0)) ⥤ Core (Type 0) where
  obj f := f.obj (SingleObj.star (Multiplicative (ZMod 2)))
  map α := α.app (SingleObj.star (Multiplicative (ZMod 2)))

/-- Corollary 4.5 applied to `evalStarFunctor : Fun(Z2Groupoid, Core (Type 0)) → Uni` sends the
non-trivial homotopy `FunHomotopy.ofNatTrans z2FlipNatTrans` to `boolNotHom ≠ 𝟙`. -/
theorem evalStarFunctor_nonUIP_witness :
    Typoid.univIsUnivalent.ua (evalStarFunctor.obj z2ToCore) (evalStarFunctor.obj z2ToCore)
        (((Typoid.funTypoidIsUnivalent Z2Groupoid (Core (Type 0))).typoidFunOfFunctor
          Typoid.univ evalStarFunctor).phi z2ToCore z2ToCore
          (FunHomotopy.ofNatTrans z2FlipNatTrans)) =
      boolNotHom := by
  have h := IsUnivalent.ua_typoidFunOfFunctor_eq_map_ua
    (Typoid.funTypoidIsUnivalent Z2Groupoid (Core (Type 0)))
    Typoid.univIsUnivalent evalStarFunctor z2ToCore z2ToCore
    (FunHomotopy.ofNatTrans z2FlipNatTrans)
  exact h.trans rfl

end NonUIPWitnesses

end Papers.arxiv_2205_06651
