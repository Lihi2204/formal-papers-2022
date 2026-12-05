module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Univalent typoids",
   arXiv:2205.06651v1, https://arxiv.org/abs/2205.06651. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Typoids and Typoid Functions

This module formalizes Section 2 ("Typoids and typoid functions") of Iosif Petrakis,
*Univalent typoids* (`arXiv:2205.06651v1`), inside the Hofmann--Streicher groupoid model of
Martin-L\"of intensional type theory (`CategoryTheory.Groupoid`).

In the groupoid model, types are groupoids `A`, functions are functors `f : A ⥤ B`,
1-paths `x =_A y` are groupoid morphisms `x ⟶ y` (so UIP fails and path identities are
genuinely non-trivial), and dependent type families are functors into `Type`.

## Main declarations

- `Setoid₁`: 1-typoid (setoid) structure on a groupoid (Definition 2.1).
- `Typoid`: 2-typoid structure on a groupoid (Definition 2.1).
- `Typoid.eqv_inv_cong`, `Typoid.inv_inv_cong`, `Typoid.inv_cong`: inversion laws
  (Proposition 2.2).
- `Typoid.eq`: the equality typoid `𝒜₀` on a groupoid (Example 2.3).
- `SetoidFun`, `TypoidFun`, `TypoidFun.IsStrict`: setoid and typoid functions and strictness
  (Definition 2.6).
- `TypoidFun.map_inv_cong`: preservation of inverses up to `≅` (Proposition 2.7).
- `TypoidFun.ofEqFun`: every functor induces a strict typoid function `𝒜₀ → ℬ₀`
  (Example 2.8).
- `TypoidFun.comp`, `TypoidFun.comp_isStrict`: composition of typoid functions (Proposition 2.9).
- `Typoid.idtoEqv`, `Typoid.idtoEqv_isStrict`: canonical strict typoid function `𝒜₀ → 𝒜`
  (Proposition 2.10), together with its uniqueness among strict 1-associates of `id_A` and
  comparison with the identity on `𝒜₀`.

## Source correspondence

- `main.tex` (`arXiv:2205.06651v1`), Section 2:
  Definitions 2.1, 2.6; Propositions 2.2, 2.7, 2.9, 2.10; Examples 2.3, 2.8.
-/

@[expose] public section

namespace Papers.arxiv_2205_06651

open CategoryTheory

universe u v w w' u' v' u₁ v₁ w₁ w₁' u₂ v₂ w₂ w₂' u₃ v₃ w₃ w₃'

/-- The functor category `A ⥤ B` into a groupoid `B` is a groupoid whose morphisms are
natural isomorphisms. -/
scoped instance instGroupoidFunctor {A : Type u} [Category.{v} A] {B : Type u'}
    [Groupoid.{v'} B] : Groupoid.{max u v'} (A ⥤ B) where
  inv α :=
    { app := fun x ↦ Groupoid.inv (α.app x)
      naturality := fun {x y} p ↦ by
        rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.comp_inv_eq, Category.assoc,
          IsIso.eq_inv_comp]
        exact (α.naturality p).symm }
  inv_comp α := by
    ext x
    simp only [NatTrans.comp_app, NatTrans.id_app, Groupoid.inv_eq_inv, IsIso.inv_hom_id]
  comp_inv α := by
    ext x
    simp only [NatTrans.comp_app, NatTrans.id_app, Groupoid.inv_eq_inv, IsIso.hom_inv_id]

/-- Pointwise evaluation of the inverse natural transformation in the functor groupoid. -/
@[simp]
theorem functorGroupoid_inv_app {A : Type u} [Category.{v} A] {B : Type u'}
    [Groupoid.{v'} B] {f g : A ⥤ B} (α : f ⟶ g) (x : A) :
    (Groupoid.inv α).app x = Groupoid.inv (α.app x) :=
  rfl

/-- A 1-typoid (setoid) structure on a groupoid `A` in the Hofmann--Streicher groupoid model,
corresponding to Definition 2.1 of `arXiv:2205.06651v1`. It consists of a functorial type family
`eqvRel : A × A ⥤ Type w` equipped with natural reflexivity, composition, and inversion. -/
structure Setoid₁ (A : Type u) [Groupoid.{v} A] : Type (max u v (w + 1)) where
  /-- The equivalence type family `(x, y) ↦ (x ≃ y)` as a functor on `A × A`. -/
  eqvRel : A × A ⥤ Type w
  /-- Reflexivity witness `eqv_x : x ≃ x`. -/
  eqv : ∀ x : A, eqvRel.obj (x, x)
  /-- Naturality of `eqv` with respect to paths in `A`. -/
  eqv_nat : ∀ {x y : A} (p : x ⟶ y), eqvRel.map (p, p) (eqv x) = eqv y
  /-- Transitivity / composition `e₁ * e₂ : x ≃ z`. -/
  comp : ∀ {x y z : A}, eqvRel.obj (x, y) → eqvRel.obj (y, z) → eqvRel.obj (x, z)
  /-- Naturality of `comp` with respect to paths in `A`. -/
  comp_nat : ∀ {x x' y y' z z' : A} (p : x ⟶ x') (q : y ⟶ y') (r : z ⟶ z')
      (e₁ : eqvRel.obj (x, y)) (e₂ : eqvRel.obj (y, z)),
      eqvRel.map (p, r) (comp e₁ e₂) =
        comp (eqvRel.map (p, q) e₁) (eqvRel.map (q, r) e₂)
  /-- Symmetry / inversion `e⁻¹ : y ≃ x`. -/
  inv : ∀ {x y : A}, eqvRel.obj (x, y) → eqvRel.obj (y, x)
  /-- Naturality of `inv` with respect to paths in `A`. -/
  inv_nat : ∀ {x x' y y' : A} (p : x ⟶ x') (q : y ⟶ y') (e : eqvRel.obj (x, y)),
      eqvRel.map (q, p) (inv e) = inv (eqvRel.map (p, q) e)

namespace Setoid₁

variable {A : Type u} [Groupoid.{v} A] (𝒮 : Setoid₁.{u, v, w} A)

/-- The type of equivalences `x ≃_𝒮 y` between elements `x, y : A`. -/
abbrev Rel (x y : A) : Type w := 𝒮.eqvRel.obj (x, y)

/-- Transport of an equivalence `e : x ≃_𝒮 y` along paths `p : x ⟶ x'` and `q : y ⟶ y'`. -/
def transport {x x' y y' : A} (p : x ⟶ x') (q : y ⟶ y') (e : 𝒮.Rel x y) :
    𝒮.Rel x' y' :=
  𝒮.eqvRel.map (p, q) e

theorem transport_def {x x' y y' : A} (p : x ⟶ x') (q : y ⟶ y') (e : 𝒮.Rel x y) :
    𝒮.transport p q e = 𝒮.eqvRel.map (p, q) e :=
  rfl

@[simp]
theorem transport_id {x y : A} (e : 𝒮.Rel x y) :
    𝒮.transport (𝟙 x) (𝟙 y) e = e := by
  change 𝒮.eqvRel.map (𝟙 (x, y)) e = e
  rw [Functor.map_id]
  rfl

@[simp]
theorem transport_comp {x x' x'' y y' y'' : A}
    (p₁ : x ⟶ x') (p₂ : x' ⟶ x'') (q₁ : y ⟶ y') (q₂ : y' ⟶ y'') (e : 𝒮.Rel x y) :
    𝒮.transport (p₁ ≫ p₂) (q₁ ≫ q₂) e =
      𝒮.transport p₂ q₂ (𝒮.transport p₁ q₁ e) := by
  let f₁ : (x, y) ⟶ (x', y') := (p₁, q₁)
  let f₂ : (x', y') ⟶ (x'', y'') := (p₂, q₂)
  change 𝒮.eqvRel.map (f₁ ≫ f₂) e = 𝒮.eqvRel.map f₂ (𝒮.eqvRel.map f₁ e)
  rw [Functor.map_comp]
  rfl

@[simp]
theorem transport_eqv {x y : A} (p : x ⟶ y) :
    𝒮.transport p p (𝒮.eqv x) = 𝒮.eqv y :=
  𝒮.eqv_nat p

theorem transport_comp_rel {x x' y y' z z' : A}
    (p : x ⟶ x') (q : y ⟶ y') (r : z ⟶ z') (e₁ : 𝒮.Rel x y) (e₂ : 𝒮.Rel y z) :
    𝒮.transport p r (𝒮.comp e₁ e₂) =
      𝒮.comp (𝒮.transport p q e₁) (𝒮.transport q r e₂) :=
  𝒮.comp_nat p q r e₁ e₂

theorem transport_inv {x x' y y' : A} (p : x ⟶ x') (q : y ⟶ y') (e : 𝒮.Rel x y) :
    𝒮.transport q p (𝒮.inv e) = 𝒮.inv (𝒮.transport p q e) :=
  𝒮.inv_nat p q e

end Setoid₁

/-- A 2-typoid (simply *typoid*) structure on a groupoid `A`, corresponding to Definition 2.1
of `arXiv:2205.06651v1`. It equips a 1-typoid with a functorial 2-level equivalence relation
`Cong` (`≅`) satisfying the weak groupoid axioms `(Typ₁)`--`(Typ₄)`. -/
structure Typoid (A : Type u) [Groupoid.{v} A] : Type (max u v (w + 1) (w' + 1))
    extends Setoid₁.{u, v, w} A where
  /-- The 2-level equivalence relation `e ≅ d` on `x ≃ y`. -/
  Cong : ∀ {x y : A}, eqvRel.obj (x, y) → eqvRel.obj (x, y) → Type w'
  /-- Functorial transport of 2-level equivalences along paths `(p, q)` in `A × A`. -/
  congMap : ∀ {x x' y y' : A} {e d : eqvRel.obj (x, y)}
      (p : x ⟶ x') (q : y ⟶ y'),
      Cong e d → Cong (eqvRel.map (p, q) e) (eqvRel.map (p, q) d)
  /-- Transport of `Cong` along identity paths is the identity (heterogeneously). -/
  congMap_id : ∀ {x y : A} {e d : eqvRel.obj (x, y)} (i : Cong e d),
      HEq (congMap (𝟙 x) (𝟙 y) i) i
  /-- Transport of `Cong` respects path composition (heterogeneously). -/
  congMap_comp : ∀ {x x' x'' y y' y'' : A} {e d : eqvRel.obj (x, y)}
      (p₁ : x ⟶ x') (p₂ : x' ⟶ x'') (q₁ : y ⟶ y') (q₂ : y' ⟶ y'')
      (i : Cong e d),
      HEq (congMap (p₁ ≫ p₂) (q₁ ≫ q₂) i) (congMap p₂ q₂ (congMap p₁ q₁ i))
  /-- Reflexivity of `≅`. -/
  congRefl : ∀ {x y : A} (e : eqvRel.obj (x, y)), Cong e e
  /-- Symmetry of `≅`. -/
  congSymm : ∀ {x y : A} {e d : eqvRel.obj (x, y)}, Cong e d → Cong d e
  /-- Transitivity of `≅`. -/
  congTrans : ∀ {x y : A} {e d f : eqvRel.obj (x, y)},
      Cong e d → Cong d f → Cong e f
  /-- `(Typ₁)` left unit: `eqv_x * e ≅ e`. -/
  leftUnit : ∀ {x y : A} (e : eqvRel.obj (x, y)), Cong (comp (eqv x) e) e
  /-- `(Typ₁)` right unit: `e * eqv_y ≅ e`. -/
  rightUnit : ∀ {x y : A} (e : eqvRel.obj (x, y)), Cong (comp e (eqv y)) e
  /-- `(Typ₂)` right inverse: `e * e⁻¹ ≅ eqv_x`. -/
  rightInv : ∀ {x y : A} (e : eqvRel.obj (x, y)), Cong (comp e (inv e)) (eqv x)
  /-- `(Typ₂)` left inverse: `e⁻¹ * e ≅ eqv_y`. -/
  leftInv : ∀ {x y : A} (e : eqvRel.obj (x, y)), Cong (comp (inv e) e) (eqv y)
  /-- `(Typ₃)` associativity: `(e₁ * e₂) * e₃ ≅ e₁ * (e₂ * e₃)`. -/
  assoc : ∀ {x y z w : A} (e₁ : eqvRel.obj (x, y)) (e₂ : eqvRel.obj (y, z))
      (e₃ : eqvRel.obj (z, w)),
      Cong (comp (comp e₁ e₂) e₃) (comp e₁ (comp e₂ e₃))
  /-- `(Typ₄)` congruence of composition with respect to `≅`. -/
  compCong : ∀ {x y z : A} {e₁ d₁ : eqvRel.obj (x, y)} {e₂ d₂ : eqvRel.obj (y, z)},
      Cong e₁ d₁ → Cong e₂ d₂ → Cong (comp e₁ e₂) (comp d₁ d₂)

namespace Typoid

variable {A : Type u} [Groupoid.{v} A] (𝒜 : Typoid.{u, v, w, w'} A)

/-- Proposition 2.2 (i): `(eqv_x)⁻¹ ≅ eqv_x`. -/
def eqv_inv_cong (x : A) : 𝒜.Cong (𝒜.inv (𝒜.eqv x)) (𝒜.eqv x) :=
  𝒜.congTrans
    (𝒜.congSymm (𝒜.leftUnit (𝒜.inv (𝒜.eqv x))))
    (𝒜.rightInv (𝒜.eqv x))

/-- Proposition 2.2 (ii): `(e⁻¹)⁻¹ ≅ e`. -/
def inv_inv_cong {x y : A} (e : 𝒜.Rel x y) :
    𝒜.Cong (𝒜.inv (𝒜.inv e)) e := by
  have h₁ : 𝒜.Cong (𝒜.comp (𝒜.comp (𝒜.inv (𝒜.inv e)) (𝒜.inv e)) e)
      (𝒜.comp (𝒜.eqv x) e) :=
    𝒜.compCong (𝒜.leftInv (𝒜.inv e)) (𝒜.congRefl e)
  have h₂ : 𝒜.Cong (𝒜.comp (𝒜.inv (𝒜.inv e)) (𝒜.comp (𝒜.inv e) e))
      (𝒜.comp (𝒜.inv (𝒜.inv e)) (𝒜.eqv y)) :=
    𝒜.compCong (𝒜.congRefl (𝒜.inv (𝒜.inv e))) (𝒜.leftInv e)
  have h₃ : 𝒜.Cong (𝒜.comp (𝒜.inv (𝒜.inv e)) (𝒜.eqv y))
      (𝒜.comp (𝒜.eqv x) e) :=
    𝒜.congTrans (𝒜.congSymm h₂) (𝒜.congTrans (𝒜.congSymm (𝒜.assoc _ _ _)) h₁)
  exact 𝒜.congTrans (𝒜.congSymm (𝒜.rightUnit _)) (𝒜.congTrans h₃ (𝒜.leftUnit e))

/-- Proposition 2.2 (iii): if `e ≅ d`, then `e⁻¹ ≅ d⁻¹`. -/
def inv_cong {x y : A} {e d : 𝒜.Rel x y} (i : 𝒜.Cong e d) :
    𝒜.Cong (𝒜.inv e) (𝒜.inv d) := by
  have h₁ : 𝒜.Cong (𝒜.comp (𝒜.inv e) d) (𝒜.eqv y) :=
    𝒜.congTrans (𝒜.congSymm (𝒜.compCong (𝒜.congRefl (𝒜.inv e)) i)) (𝒜.leftInv e)
  have h₂ : 𝒜.Cong (𝒜.comp (𝒜.comp (𝒜.inv e) d) (𝒜.inv d))
      (𝒜.comp (𝒜.eqv y) (𝒜.inv d)) :=
    𝒜.compCong h₁ (𝒜.congRefl (𝒜.inv d))
  have h₃ : 𝒜.Cong (𝒜.comp (𝒜.inv e) (𝒜.comp d (𝒜.inv d)))
      (𝒜.comp (𝒜.inv e) (𝒜.eqv x)) :=
    𝒜.compCong (𝒜.congRefl (𝒜.inv e)) (𝒜.rightInv d)
  have h₄ : 𝒜.Cong (𝒜.comp (𝒜.inv e) (𝒜.eqv x)) (𝒜.comp (𝒜.eqv y) (𝒜.inv d)) :=
    𝒜.congTrans (𝒜.congSymm h₃) (𝒜.congTrans (𝒜.congSymm (𝒜.assoc _ _ _)) h₂)
  exact 𝒜.congTrans (𝒜.congSymm (𝒜.rightUnit _))
    (𝒜.congTrans h₄ (𝒜.leftUnit (𝒜.inv d)))

/-- Example 2.3: the equality typoid `𝒜₀` on any groupoid `A`, with
`x ≃_{𝒜₀} y := (x ⟶ y)` and `p ≅_{𝒜₀} q := PLift (p = q)`. -/
@[implicit_reducible]
def eq (A : Type u) [Groupoid.{v} A] : Typoid.{u, v, v, 0} A where
  eqvRel :=
    { obj := fun xy ↦ xy.1 ⟶ xy.2
      map := fun {xy xy'} pq ↦ TypeCat.ofHom fun r ↦ Groupoid.inv pq.1 ≫ r ≫ pq.2
      map_id := fun xy ↦ by
        ext r
        change Groupoid.inv (𝟙 xy.1) ≫ r ≫ 𝟙 xy.2 = r
        simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]
      map_comp := fun pq₁ pq₂ ↦ by
        ext r
        change Groupoid.inv (pq₁.1 ≫ pq₂.1) ≫ r ≫ (pq₁.2 ≫ pq₂.2) =
          Groupoid.inv pq₂.1 ≫ (Groupoid.inv pq₁.1 ≫ r ≫ pq₁.2) ≫ pq₂.2
        simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc] }
  eqv x := 𝟙 x
  eqv_nat p := by
    change Groupoid.inv p ≫ 𝟙 _ ≫ p = 𝟙 _
    simp only [Groupoid.inv_eq_inv, Category.id_comp, IsIso.inv_hom_id]
  comp p q := p ≫ q
  comp_nat p q r e₁ e₂ := by
    change Groupoid.inv p ≫ (e₁ ≫ e₂) ≫ r =
      (Groupoid.inv p ≫ e₁ ≫ q) ≫ (Groupoid.inv q ≫ e₂ ≫ r)
    simp only [Groupoid.inv_eq_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  inv p := Groupoid.inv p
  inv_nat p q e := by
    change Groupoid.inv q ≫ Groupoid.inv e ≫ p =
      Groupoid.inv (Groupoid.inv p ≫ e ≫ q)
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc]
  Cong p q := PLift (p = q)
  congMap := fun p q i ↦ ⟨by
    change Groupoid.inv p ≫ _ ≫ q = Groupoid.inv p ≫ _ ≫ q
    rw [i.down]⟩
  congMap_id := fun {x y e d} i ↦ by
    have aux : ∀ {a b c f : x ⟶ y} (ha : a = c) (hb : b = f)
        (u : PLift (a = b)) (v : PLift (c = f)), HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    exact aux
      (by
        change Groupoid.inv (𝟙 x) ≫ e ≫ 𝟙 y = e
        simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id])
      (by
        change Groupoid.inv (𝟙 x) ≫ d ≫ 𝟙 y = d
        simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id])
      _ i
  congMap_comp := fun {x x' x'' y y' y'' e d} p₁ p₂ q₁ q₂ i ↦ by
    have aux : ∀ {a b c f : x'' ⟶ y''} (ha : a = c) (hb : b = f)
        (u : PLift (a = b)) (v : PLift (c = f)), HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    exact aux
      (by
        change Groupoid.inv (p₁ ≫ p₂) ≫ e ≫ (q₁ ≫ q₂) =
          Groupoid.inv p₂ ≫ (Groupoid.inv p₁ ≫ e ≫ q₁) ≫ q₂
        simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc])
      (by
        change Groupoid.inv (p₁ ≫ p₂) ≫ d ≫ (q₁ ≫ q₂) =
          Groupoid.inv p₂ ≫ (Groupoid.inv p₁ ≫ d ≫ q₁) ≫ q₂
        simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc])
      _ _
  congRefl _ := ⟨rfl⟩
  congSymm i := ⟨i.down.symm⟩
  congTrans i j := ⟨i.down.trans j.down⟩
  leftUnit p := ⟨Category.id_comp p⟩
  rightUnit p := ⟨Category.comp_id p⟩
  rightInv p := ⟨by simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id]⟩
  leftInv p := ⟨by simp only [Groupoid.inv_eq_inv, IsIso.inv_hom_id]⟩
  assoc p q r := ⟨Category.assoc p q r⟩
  compCong i j := ⟨by rw [i.down, j.down]⟩

@[simp]
theorem eq_rel (A : Type u) [Groupoid.{v} A] (x y : A) :
    (Typoid.eq A).Rel x y = (x ⟶ y) :=
  rfl

@[simp]
theorem eq_eqv (A : Type u) [Groupoid.{v} A] (x : A) :
    (Typoid.eq A).eqv x = 𝟙 x :=
  rfl

@[simp]
theorem eq_comp (A : Type u) [Groupoid.{v} A] {x y z : A} (p : x ⟶ y) (q : y ⟶ z) :
    (Typoid.eq A).comp p q = p ≫ q :=
  rfl

@[simp]
theorem eq_inv (A : Type u) [Groupoid.{v} A] {x y : A} (p : x ⟶ y) :
    (Typoid.eq A).inv p = Groupoid.inv p :=
  rfl

@[simp]
theorem eq_transport (A : Type u) [Groupoid.{v} A] {x x' y y' : A}
    (p : x ⟶ x') (q : y ⟶ y') (r : x ⟶ y) :
    (Typoid.eq A).transport p q r = Groupoid.inv p ≫ r ≫ q :=
  rfl

@[simp]
theorem eq_cong (A : Type u) [Groupoid.{v} A] {x y : A} (p q : x ⟶ y) :
    (Typoid.eq A).Cong p q = PLift (p = q) :=
  rfl

end Typoid

/-- A setoid function (morphism of 1-typoids) witnessing that a functor `f : A ⥤ B`
preserves the 1-typoid equivalences naturally. -/
structure SetoidFun {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
    (𝒮₁ : Setoid₁.{u₁, v₁, w₁} A) (𝒮₂ : Setoid₁.{u₂, v₂, w₂} B) (f : A ⥤ B) :
    Type (max u₁ v₁ w₁ w₂) where
  /-- The 1-associate `Φ_f : (x ≃ y) → (f(x) ≃ f(y))`. -/
  phi : ∀ (x y : A), 𝒮₁.Rel x y → 𝒮₂.Rel (f.obj x) (f.obj y)
  /-- Naturality of `Φ_f` with respect to paths in `A`. -/
  phi_nat : ∀ {x x' y y' : A} (p : x ⟶ x') (q : y ⟶ y') (e : 𝒮₁.Rel x y),
      phi x' y' (𝒮₁.transport p q e) =
        𝒮₂.transport (f.map p) (f.map q) (phi x y e)

/-- A typoid function witness on a functor `f : A ⥤ B`, corresponding to Definition 2.6 of
`arXiv:2205.06651v1`. It consists of a 1-associate `Φ_f`, a 2-associate `Φ_f²`, and
preservation of reflexivity and composition up to `≅_ℬ`. -/
structure TypoidFun {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
    (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) (f : A ⥤ B) :
    Type (max u₁ v₁ w₁ w₁' w₂ w₂')
    extends SetoidFun 𝒜.toSetoid₁ ℬ.toSetoid₁ f where
  /-- The 2-associate `Φ_f² : (e ≅ d) → (Φ_f e ≅ Φ_f d)`. -/
  phi₂ : ∀ {x y : A} {e d : 𝒜.Rel x y},
      𝒜.Cong e d → ℬ.Cong (phi x y e) (phi x y d)
  /-- Preservation of reflexivity: `Φ_f(x, x, eqv_x) ≅ eqv_{f(x)}`. -/
  mapEqv : ∀ x : A, ℬ.Cong (phi x x (𝒜.eqv x)) (ℬ.eqv (f.obj x))
  /-- Preservation of composition: `Φ_f(e₁ * e₂) ≅ Φ_f(e₁) * Φ_f(e₂)`. -/
  mapComp : ∀ {x y z : A} (e₁ : 𝒜.Rel x y) (e₂ : 𝒜.Rel y z),
      ℬ.Cong (phi x z (𝒜.comp e₁ e₂)) (ℬ.comp (phi x y e₁) (phi y z e₂))

namespace TypoidFun

section Basic

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable {C : Type u₃} [Groupoid.{v₃} C]
variable {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}
variable {𝒞 : Typoid.{u₃, v₃, w₃, w₃'} C}

/-- Strictness of a typoid function (Definition 2.6): `Φ_f(x, x, eqv_x) = eqv_{f(x)}`. -/
def IsStrict {f : A ⥤ B} (F : TypoidFun 𝒜 ℬ f) : Prop :=
  ∀ x : A, F.phi x x (𝒜.eqv x) = ℬ.eqv (f.obj x)

theorem isStrict_def {f : A ⥤ B} (F : TypoidFun 𝒜 ℬ f) :
    F.IsStrict ↔ ∀ x : A, F.phi x x (𝒜.eqv x) = ℬ.eqv (f.obj x) :=
  Iff.rfl

/-- Proposition 2.7: every typoid function preserves inverses up to `≅_ℬ`, i.e.
`Φ_f(y, x, e⁻¹) ≅ (Φ_f(x, y, e))⁻¹`. -/
def map_inv_cong {f : A ⥤ B} (F : TypoidFun 𝒜 ℬ f) {x y : A} (e : 𝒜.Rel x y) :
    ℬ.Cong (F.phi y x (𝒜.inv e)) (ℬ.inv (F.phi x y e)) := by
  have h₁ : ℬ.Cong (ℬ.comp (F.phi x y e) (F.phi y x (𝒜.inv e)))
      (ℬ.eqv (f.obj x)) :=
    ℬ.congTrans (ℬ.congSymm (F.mapComp e (𝒜.inv e)))
      (ℬ.congTrans (F.phi₂ (𝒜.rightInv e)) (F.mapEqv x))
  have h₂ : ℬ.Cong
      (ℬ.comp (ℬ.inv (F.phi x y e)) (ℬ.comp (F.phi x y e) (F.phi y x (𝒜.inv e))))
      (ℬ.comp (ℬ.inv (F.phi x y e)) (ℬ.eqv (f.obj x))) :=
    ℬ.compCong (ℬ.congRefl _) h₁
  have h₃ : ℬ.Cong
      (ℬ.comp (ℬ.comp (ℬ.inv (F.phi x y e)) (F.phi x y e)) (F.phi y x (𝒜.inv e)))
      (ℬ.comp (ℬ.eqv (f.obj y)) (F.phi y x (𝒜.inv e))) :=
    ℬ.compCong (ℬ.leftInv (F.phi x y e)) (ℬ.congRefl _)
  have h₄ : ℬ.Cong
      (ℬ.comp (ℬ.eqv (f.obj y)) (F.phi y x (𝒜.inv e)))
      (ℬ.comp (ℬ.inv (F.phi x y e)) (ℬ.eqv (f.obj x))) :=
    ℬ.congTrans (ℬ.congSymm h₃) (ℬ.congTrans (ℬ.assoc _ _ _) h₂)
  exact ℬ.congTrans (ℬ.congSymm (ℬ.leftUnit _))
    (ℬ.congTrans h₄ (ℬ.rightUnit _))

/-- Example 2.8: any functor `f : A ⥤ B` is a typoid function from `𝒜₀` to `ℬ₀`
with 1-associate `ap_f := f.map` and 2-associate `ap_f²`. -/
def ofEqFun (f : A ⥤ B) : TypoidFun (Typoid.eq A) (Typoid.eq B) f where
  phi _ _ p := f.map p
  phi_nat p q r := by
    simp only [Typoid.eq_transport, Groupoid.inv_eq_inv, Functor.map_comp,
      Functor.map_inv]
  phi₂ i := ⟨congrArg f.map i.down⟩
  mapEqv x := ⟨f.map_id x⟩
  mapComp p q := ⟨f.map_comp p q⟩

@[simp]
theorem ofEqFun_phi (f : A ⥤ B) (x y : A) (p : x ⟶ y) :
    (ofEqFun f).phi x y p = f.map p :=
  rfl

/-- Example 2.8: `ofEqFun f` is strict (`ap_f(refl_x) = refl_{f(x)}`). -/
theorem ofEqFun_isStrict (f : A ⥤ B) : (ofEqFun f).IsStrict :=
  fun x ↦ f.map_id x

/-- Proposition 2.9: composition of typoid functions `f : 𝒜 → ℬ` and `g : ℬ → 𝒞`
is a typoid function `g ∘ f : 𝒜 → 𝒞`. -/
def comp {f : A ⥤ B} {g : B ⥤ C} (F : TypoidFun 𝒜 ℬ f) (G : TypoidFun ℬ 𝒞 g) :
    TypoidFun 𝒜 𝒞 (f ⋙ g) where
  phi x y e := G.phi (f.obj x) (f.obj y) (F.phi x y e)
  phi_nat p q e := by
    simp only [Functor.comp_map]
    rw [F.phi_nat p q e, G.phi_nat (f.map p) (f.map q) (F.phi _ _ e)]
  phi₂ i := G.phi₂ (F.phi₂ i)
  mapEqv x := 𝒞.congTrans (G.phi₂ (F.mapEqv x)) (G.mapEqv (f.obj x))
  mapComp e₁ e₂ :=
    𝒞.congTrans (G.phi₂ (F.mapComp e₁ e₂)) (G.mapComp (F.phi _ _ e₁) (F.phi _ _ e₂))

@[simp]
theorem comp_phi {f : A ⥤ B} {g : B ⥤ C} (F : TypoidFun 𝒜 ℬ f) (G : TypoidFun ℬ 𝒞 g)
    (x y : A) (e : 𝒜.Rel x y) :
    (F.comp G).phi x y e = G.phi (f.obj x) (f.obj y) (F.phi x y e) :=
  rfl

@[simp]
theorem comp_phi₂ {f : A ⥤ B} {g : B ⥤ C} (F : TypoidFun 𝒜 ℬ f) (G : TypoidFun ℬ 𝒞 g)
    {x y : A} {e d : 𝒜.Rel x y} (i : 𝒜.Cong e d) :
    (F.comp G).phi₂ i = G.phi₂ (F.phi₂ i) :=
  rfl

/-- Proposition 2.9: composition preserves strictness of typoid functions. -/
theorem comp_isStrict {f : A ⥤ B} {g : B ⥤ C} {F : TypoidFun 𝒜 ℬ f}
    {G : TypoidFun ℬ 𝒞 g} (hF : F.IsStrict) (hG : G.IsStrict) :
    (F.comp G).IsStrict := by
  intro x
  simp only [comp_phi, hF x, hG (f.obj x), Functor.comp_obj]

end Basic

end TypoidFun

namespace Typoid

variable {A : Type u} [Groupoid.{v} A] (𝒜 : Typoid.{u, v, w, w'} A)

/-- Proposition 2.10: for any typoid `𝒜`, the identity functor `id_A` is a
typoid function from `𝒜₀` to `𝒜` with 1-associate `idtoEqv_𝒜(x, y, p) := p_*^{P_x}(eqv_x)`. -/
def idtoEqv : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A) where
  phi x _ p := 𝒜.transport (𝟙 x) p (𝒜.eqv x)
  phi_nat {x x' y y'} r s p := by
    simp only [Typoid.eq_transport, Functor.id_map]
    calc
      𝒜.transport (𝟙 x') (Groupoid.inv r ≫ p ≫ s) (𝒜.eqv x')
        = 𝒜.transport (𝟙 x') (Groupoid.inv r ≫ p ≫ s)
            (𝒜.transport r r (𝒜.eqv x)) := by rw [Setoid₁.transport_eqv]
      _ = 𝒜.transport (r ≫ 𝟙 x') (r ≫ (Groupoid.inv r ≫ p ≫ s)) (𝒜.eqv x) := by
            rw [Setoid₁.transport_comp]
      _ = 𝒜.transport (𝟙 x ≫ r) (p ≫ s) (𝒜.eqv x) := by
            simp only [Category.comp_id, Category.id_comp, Groupoid.inv_eq_inv,
              IsIso.hom_inv_id_assoc]
      _ = 𝒜.transport r s (𝒜.transport (𝟙 x) p (𝒜.eqv x)) := by
            rw [Setoid₁.transport_comp]
  phi₂ {x y p q} i := by
    cases i with
    | up h =>
      cases h
      exact 𝒜.congRefl _
  mapEqv x := by
    rw [eq_eqv, Setoid₁.transport_id]
    exact 𝒜.congRefl _
  mapComp {x y z} p q := by
    have hcomp :
        𝒜.comp (𝒜.eqv x) (𝒜.transport (𝟙 x) (p ≫ q) (𝒜.eqv x)) =
          𝒜.comp (𝒜.transport (𝟙 x) p (𝒜.eqv x)) (𝒜.transport (𝟙 y) q (𝒜.eqv y)) := by
      have hnat := 𝒜.toSetoid₁.transport_comp_rel (𝟙 x) p (𝟙 z) (𝒜.eqv x)
        (𝒜.transport (𝟙 x) (p ≫ q) (𝒜.eqv x))
      rw [Setoid₁.transport_id] at hnat
      rw [hnat]
      congr 1
      calc
        𝒜.transport p (𝟙 z) (𝒜.transport (𝟙 x) (p ≫ q) (𝒜.eqv x))
          = 𝒜.transport (𝟙 x ≫ p) ((p ≫ q) ≫ 𝟙 z) (𝒜.eqv x) := by
              rw [Setoid₁.transport_comp]
        _ = 𝒜.transport (p ≫ 𝟙 y) (p ≫ q) (𝒜.eqv x) := by
              simp only [Category.id_comp, Category.comp_id]
        _ = 𝒜.transport (𝟙 y) q (𝒜.transport p p (𝒜.eqv x)) := by
              rw [Setoid₁.transport_comp]
        _ = 𝒜.transport (𝟙 y) q (𝒜.eqv y) := by
              rw [Setoid₁.transport_eqv]
    rw [← hcomp]
    exact 𝒜.congSymm (𝒜.leftUnit _)

@[simp]
theorem idtoEqv_phi (x y : A) (p : x ⟶ y) :
    𝒜.idtoEqv.phi x y p = 𝒜.transport (𝟙 x) p (𝒜.eqv x) :=
  rfl

/-- Proposition 2.10: `idtoEqv_𝒜` is strict (`idtoEqv_𝒜(x, x, refl_x) = eqv_x`). -/
theorem idtoEqv_isStrict : 𝒜.idtoEqv.IsStrict := by
  intro x
  exact Setoid₁.transport_id 𝒜.toSetoid₁ (𝒜.eqv x)

/-- Uniqueness of strict 1-associates of `id_A : 𝒜₀ → 𝒜` (footnote to Definition 4.1):
any strict typoid function `F : 𝒜₀ → 𝒜` over `id_A` agrees pointwise with `idtoEqv_𝒜`. -/
theorem strict_idtoEqv_phi_eq (F : TypoidFun (Typoid.eq A) 𝒜 (𝟭 A)) (hF : F.IsStrict)
    (x y : A) (p : x ⟶ y) :
    F.phi x y p = 𝒜.idtoEqv.phi x y p := by
  have h1 : (Typoid.eq A).transport (𝟙 x) p (𝟙 x) = p := by
    simp only [eq_transport, Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp]
  have hnat := F.phi_nat (𝟙 x) p ((Typoid.eq A).eqv x)
  rw [hF x] at hnat
  simpa only [eq_eqv, h1, Functor.id_map, Functor.id_obj, idtoEqv_phi] using hnat

/-- Section 2 remark (`main.tex:1312-1315`): on the equality typoid `𝒜₀`, `idtoEqv_{𝒜₀}`
agrees pointwise with the identity on `x ⟶ y`. -/
theorem idtoEqv_eq_self (A : Type u) [Groupoid.{v} A] (x y : A) (p : x ⟶ y) :
    (Typoid.eq A).idtoEqv.phi x y p = p := by
  simp only [idtoEqv_phi, eq_transport, eq_eqv, Groupoid.inv_eq_inv, IsIso.inv_id,
    Category.id_comp]

/-- Transporting an equivalence `e : x ≃ y` along `(p, q)` is `≅`-equivalent to
conjugation `(idtoEqv p)⁻¹ * e * idtoEqv q`. -/
def transport_cong {x x' y y' : A} (p : x ⟶ x') (q : y ⟶ y') (e : 𝒜.Rel x y) :
    𝒜.Cong (𝒜.transport p q e)
      (𝒜.comp (𝒜.inv (𝒜.idtoEqv.phi x x' p)) (𝒜.comp e (𝒜.idtoEqv.phi y y' q))) := by
  have hL : 𝒜.Cong (𝒜.comp (𝒜.inv (𝒜.eqv x)) (𝒜.comp e (𝒜.eqv y))) e :=
    𝒜.congTrans
      (𝒜.compCong (𝒜.eqv_inv_cong x) (𝒜.rightUnit e))
      (𝒜.leftUnit e)
  have hmap := 𝒜.congMap p q (𝒜.congSymm hL)
  have hrhs :
      𝒜.transport p q (𝒜.comp (𝒜.inv (𝒜.eqv x)) (𝒜.comp e (𝒜.eqv y))) =
        𝒜.comp (𝒜.inv (𝒜.idtoEqv.phi x x' p))
          (𝒜.comp e (𝒜.idtoEqv.phi y y' q)) := by
    have h1 := 𝒜.toSetoid₁.transport_comp_rel p (𝟙 x) q (𝒜.inv (𝒜.eqv x))
      (𝒜.comp e (𝒜.eqv y))
    have h2 := 𝒜.toSetoid₁.transport_comp_rel (𝟙 x) (𝟙 y) q e (𝒜.eqv y)
    have h3 : 𝒜.transport p (𝟙 x) (𝒜.inv (𝒜.eqv x)) =
        𝒜.inv (𝒜.idtoEqv.phi x x' p) := by
      rw [Setoid₁.transport_inv]
      rfl
    change 𝒜.transport p q _ = _
    rw [h1, h2, h3, Setoid₁.transport_id]
    rfl
  exact hrhs ▸ hmap

end Typoid

end Papers.arxiv_2205_06651
