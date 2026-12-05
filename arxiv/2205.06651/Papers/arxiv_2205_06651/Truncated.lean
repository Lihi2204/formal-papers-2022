module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Univalent typoids",
   arXiv:2205.06651v1, https://arxiv.org/abs/2205.06651. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2205_06651.Univalent

/-!
# Truncated Typoids

This module formalizes Section 6 ("Truncated typoids") of Iosif Petrakis, *Univalent typoids*
(`arXiv:2205.06651v1`), inside the Hofmann--Streicher groupoid model (`CategoryTheory.Groupoid`).

Starting from any groupoid `A`, its truncated typoid `𝒜^t` keeps the same underlying groupoid
`A` while replacing the equivalence family with the constant unit functor `(x, y) ↦ PUnit`,
interpreting propositional truncation in the theory of typoids.

## Main declarations

- `IsProp`, `IsSet`, `IsProp.toIsSet`: homotopy propositions (natural families of paths
  `∏_{x, y : A} (x =_A y)`), homotopy sets (`∀ x y (p q : x ⟶ y), p = q`), and the
  groupoid-model proof of HoTT Book Lemma 3.3.4 (`isProp(A) → isSet(A)`).
- `Typoid.trunc`: truncated typoid `𝒜^t` on any groupoid `A` (Definition 6.1).
- `TypoidFun.toTrunc`, `TypoidFun.toTrunc_isStrict`: every functor `f : B ⥤ A` is a strict
  typoid function `ℬ → 𝒜^t` (Proposition 6.2).
- `TypoidFun.truncMap`, `TypoidFun.truncMap_isStrict`: `f^t : ℬ^t → 𝒜^t` (Corollary 6.3).
- `Typoid.truncIsUnivalentWith`, `Typoid.truncIsUnivalent`, `Typoid.truncIsUnivalent_isStrict`:
  if `IsProp A`, then `𝒜^t` is strictly univalent (Proposition 6.4).
- `TypoidFun.ofTruncProp`, `TypoidFun.ofTruncProp_isStrict`: if `IsProp A`, every functor
  `f : A ⥤ B` is a strict typoid function `𝒜^t → ℬ` (Corollary 6.5).
- `TypoidFun.ofTruncCodomainProp`, `TypoidFun.ofTruncCodomainProp_isStrict`: if `IsProp B`,
  every functor `f : A ⥤ B` is a strict typoid function `𝒜^t → ℬ` (Proposition 6.6).
- Positive and negative witnesses showing `IsProp` is genuinely inhabited by multi-object
  groupoids (`Codiscrete Bool`) and is sharp for Proposition 6.4
  (`SingleObj (Multiplicative (ZMod 2))`).

## Source correspondence

- `main.tex` (`arXiv:2205.06651v1`), Section 6:
  Definition 6.1; Propositions 6.2, 6.4, 6.6; Corollaries 6.3, 6.5.
-/

@[expose] public section

namespace Papers.arxiv_2205_06651

open CategoryTheory

universe u v w w' u₁ v₁ w₁ w₁' u₂ v₂ w₂ w₂'

/-! ### Propositions and sets in the groupoid model (`main.tex:2126`, `2160`, `2181`) -/

/-- Homotopy proposition `isProp(A)` in the Hofmann--Streicher groupoid model (`main.tex:2126`):
a natural dependent function `Ω : ∏_{x, y : A} (x ⟶ y)` connecting every pair of objects. -/
structure IsProp (A : Type u) [Groupoid.{v} A] : Type (max u v) where
  /-- Chosen path `Ω(x, y) : x ⟶ y` for all `x, y : A`. -/
  hom : ∀ x y : A, x ⟶ y
  /-- Naturality of `Ω` with respect to paths in `A × A`. -/
  hom_nat : ∀ {x x' y y' : A} (p : x ⟶ x') (q : y ⟶ y'),
    hom x' y' = Groupoid.inv p ≫ hom x y ≫ q

/-- Homotopy set `isSet(A)` in the Hofmann--Streicher groupoid model (`main.tex:2160`):
all parallel paths `p, q : x ⟶ y` in `A` are equal. -/
def IsSet (A : Type u) [Groupoid.{v} A] : Prop :=
  ∀ (x y : A) (p q : x ⟶ y), p = q

/-- Definitional characterization of `IsSet`. -/
theorem isSet_def (A : Type u) [Groupoid.{v} A] :
    IsSet A ↔ ∀ (x y : A) (p q : x ⟶ y), p = q :=
  Iff.rfl

/-- Groupoid-model version of HoTT Book Lemma 3.3.4 (`main.tex:2181`):
if `A` is a homotopy proposition (`Ω : IsProp A`), then `A` is a homotopy set (`IsSet A`). -/
theorem IsProp.toIsSet {A : Type u} [Groupoid.{v} A] (Ω : IsProp A) : IsSet A := by
  intro x y p q
  have hp : Ω.hom x y = Groupoid.inv (𝟙 x) ≫ Ω.hom x x ≫ p := Ω.hom_nat (𝟙 x) p
  have hq : Ω.hom x y = Groupoid.inv (𝟙 x) ≫ Ω.hom x x ≫ q := Ω.hom_nat (𝟙 x) q
  simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp] at hp hq
  have hcomp : Ω.hom x x ≫ p = Ω.hom x x ≫ q := hp.symm.trans hq
  exact (cancel_epi (Ω.hom x x)).mp hcomp

/-- A single-element discrete/codiscrete unit groupoid `PUnit` is a homotopy proposition
(`isProp(1)`, `main.tex:2126`) in the groupoid model. -/
scoped instance instGroupoidCodiscrete {α : Type u} : Groupoid.{0} (Codiscrete α) :=
  Groupoid.ofHomUnique fun {x y} ↦ Codiscrete.uniqueHom x y

/-- Any codiscrete groupoid `Codiscrete α` is a homotopy proposition. -/
def isPropCodiscrete (α : Type u) : IsProp (Codiscrete α) where
  hom x y := (Codiscrete.iso x y).hom
  hom_nat _ _ := Subsingleton.elim _ _

/-- The unit groupoid `Codiscrete PUnit` is a homotopy proposition (`isProp(1)`). -/
def isPropPUnit : IsProp (Codiscrete PUnit.{u + 1}) :=
  isPropCodiscrete PUnit.{u + 1}

/-- Evaluation of `hom` for `isPropCodiscrete`. -/
@[simp]
theorem isPropCodiscrete_hom (α : Type u) (x y : Codiscrete α) :
    (isPropCodiscrete α).hom x y = (Codiscrete.iso x y).hom :=
  rfl

/-! ### Truncated typoid (Definition 6.1, `main.tex:2114-2127`) -/

namespace Typoid

/-- Definition 6.1: the truncated typoid `𝒜^t` on a groupoid `A`, with
`x ≃_{𝒜^t} y := PUnit`, `eqv_x := PUnit.unit`, `e * d := PUnit.unit`, `e⁻¹ := PUnit.unit`,
and `e ≅_{𝒜^t} e' := PLift (e = e')`. -/
@[implicit_reducible]
def trunc (A : Type u) [Groupoid.{v} A] : Typoid.{u, v, 0, 0} A where
  eqvRel :=
    { obj := fun _ ↦ PUnit
      map := fun _ ↦ TypeCat.ofHom id }
  eqv _ := PUnit.unit
  eqv_nat _ := rfl
  comp _ _ := PUnit.unit
  comp_nat _ _ _ _ _ := rfl
  inv _ := PUnit.unit
  inv_nat _ _ _ := rfl
  Cong e e' := PLift (e = e')
  congMap _ _ i := ⟨Subsingleton.elim _ _⟩
  congMap_id i := heq_of_eq (Subsingleton.elim _ _)
  congMap_comp _ _ _ _ i := heq_of_eq (Subsingleton.elim _ _)
  congRefl _ := ⟨rfl⟩
  congSymm i := ⟨i.down.symm⟩
  congTrans i j := ⟨i.down.trans j.down⟩
  leftUnit _ := ⟨Subsingleton.elim _ _⟩
  rightUnit _ := ⟨Subsingleton.elim _ _⟩
  rightInv _ := ⟨Subsingleton.elim _ _⟩
  leftInv _ := ⟨Subsingleton.elim _ _⟩
  assoc _ _ _ := ⟨Subsingleton.elim _ _⟩
  compCong _ _ := ⟨Subsingleton.elim _ _⟩

/-- Simplification of the equivalence type `x ≃_{𝒜^t} y`. -/
@[simp]
theorem trunc_rel (A : Type u) [Groupoid.{v} A] (x y : A) :
    (Typoid.trunc A).Rel x y = PUnit :=
  rfl

/-- Simplification of reflexivity `eqv_x` on `𝒜^t`. -/
@[simp]
theorem trunc_eqv (A : Type u) [Groupoid.{v} A] (x : A) :
    (Typoid.trunc A).eqv x = PUnit.unit :=
  rfl

/-- Simplification of composition on `𝒜^t`. -/
@[simp]
theorem trunc_comp (A : Type u) [Groupoid.{v} A] {x y z : A}
    (e : (Typoid.trunc A).Rel x y) (d : (Typoid.trunc A).Rel y z) :
    (Typoid.trunc A).comp e d = PUnit.unit :=
  rfl

/-- Simplification of inversion on `𝒜^t`. -/
@[simp]
theorem trunc_inv (A : Type u) [Groupoid.{v} A] {x y : A}
    (e : (Typoid.trunc A).Rel x y) :
    (Typoid.trunc A).inv e = PUnit.unit :=
  rfl

/-- Simplification of transport on `𝒜^t`. -/
@[simp]
theorem trunc_transport (A : Type u) [Groupoid.{v} A] {x x' y y' : A}
    (p : x ⟶ x') (q : y ⟶ y') (e : (Typoid.trunc A).Rel x y) :
    (Typoid.trunc A).transport p q e = e :=
  rfl

/-- Simplification of the 2-level equivalence `Cong` on `𝒜^t`. -/
@[simp]
theorem trunc_cong (A : Type u) [Groupoid.{v} A] {x y : A}
    (e e' : (Typoid.trunc A).Rel x y) :
    (Typoid.trunc A).Cong e e' = PLift (e = e') :=
  rfl

end Typoid

/-! ### Typoid functions into and between truncated typoids (Proposition 6.2, Corollary 6.3) -/

namespace TypoidFun

/-- Proposition 6.2: for any typoid `ℬ` on `B`, any groupoid `A`, and any functor
`f : B ⥤ A`, `f` is a typoid function from `ℬ` to `Typoid.trunc A` with `Φ_f := 0_1`
and `Φ_f² := refl_{0_1}`. -/
def toTrunc {B : Type u₁} [Groupoid.{v₁} B] (ℬ : Typoid.{u₁, v₁, w₁, w₁'} B)
    (A : Type u₂) [Groupoid.{v₂} A] (f : B ⥤ A) :
    TypoidFun ℬ (Typoid.trunc A) f where
  phi _ _ _ := PUnit.unit
  phi_nat _ _ _ := rfl
  phi₂ _ := ⟨rfl⟩
  mapEqv _ := ⟨rfl⟩
  mapComp _ _ := ⟨rfl⟩

/-- Evaluation of the 1-associate of `toTrunc`. -/
@[simp]
theorem toTrunc_phi {B : Type u₁} [Groupoid.{v₁} B] (ℬ : Typoid.{u₁, v₁, w₁, w₁'} B)
    (A : Type u₂) [Groupoid.{v₂} A] (f : B ⥤ A) (x y : B) (e : ℬ.Rel x y) :
    (toTrunc ℬ A f).phi x y e = PUnit.unit :=
  rfl

/-- Evaluation of the 2-associate of `toTrunc`. -/
@[simp]
theorem toTrunc_phi₂ {B : Type u₁} [Groupoid.{v₁} B] (ℬ : Typoid.{u₁, v₁, w₁, w₁'} B)
    (A : Type u₂) [Groupoid.{v₂} A] (f : B ⥤ A) {x y : B} {e d : ℬ.Rel x y}
    (i : ℬ.Cong e d) :
    (toTrunc ℬ A f).phi₂ i = ⟨rfl⟩ :=
  rfl

/-- `toTrunc ℬ A f` is strict. -/
theorem toTrunc_isStrict {B : Type u₁} [Groupoid.{v₁} B]
    (ℬ : Typoid.{u₁, v₁, w₁, w₁'} B) (A : Type u₂) [Groupoid.{v₂} A] (f : B ⥤ A) :
    (toTrunc ℬ A f).IsStrict :=
  fun _ ↦ rfl

/-- Corollary 6.3: for any groupoids `B` and `A`, every functor `f : B ⥤ A` is a
typoid function `f^t` from `Typoid.trunc B` to `Typoid.trunc A`. -/
def truncMap {B : Type u₁} [Groupoid.{v₁} B] {A : Type u₂} [Groupoid.{v₂} A]
    (f : B ⥤ A) : TypoidFun (Typoid.trunc B) (Typoid.trunc A) f :=
  toTrunc (Typoid.trunc B) A f

/-- Evaluation of the 1-associate of `truncMap`. -/
@[simp]
theorem truncMap_phi {B : Type u₁} [Groupoid.{v₁} B] {A : Type u₂} [Groupoid.{v₂} A]
    (f : B ⥤ A) (x y : B) (e : (Typoid.trunc B).Rel x y) :
    (truncMap f).phi x y e = PUnit.unit :=
  rfl

/-- Evaluation of the 2-associate of `truncMap`. -/
@[simp]
theorem truncMap_phi₂ {B : Type u₁} [Groupoid.{v₁} B] {A : Type u₂} [Groupoid.{v₂} A]
    (f : B ⥤ A) {x y : B} {e d : (Typoid.trunc B).Rel x y}
    (i : (Typoid.trunc B).Cong e d) :
    (truncMap f).phi₂ i = ⟨rfl⟩ :=
  rfl

/-- `truncMap f` is strict. -/
theorem truncMap_isStrict {B : Type u₁} [Groupoid.{v₁} B] {A : Type u₂} [Groupoid.{v₂} A]
    (f : B ⥤ A) : (truncMap f).IsStrict :=
  toTrunc_isStrict (Typoid.trunc B) A f

end TypoidFun

/-! ### Univalence of truncated typoids (Propositions 6.4, 6.6; Corollary 6.5) -/

namespace Typoid

/-- Proposition 6.4, parameterized over an arbitrary strict 1-associate
`idtoEqvA` of `id_A : 𝒜₀ → 𝒜^t`: if `Ω : IsProp A`, then `Typoid.trunc A` is univalent
with `Ua_{𝒜^t}(x, y, d) := Ω.hom x y` and `Ua_{𝒜^t}^2 := refl_{Ω(x, y)}`. -/
def truncIsUnivalentWith {A : Type u} [Groupoid.{v} A] (Ω : IsProp A)
    (idtoEqvA : TypoidFun (Typoid.eq A) (Typoid.trunc A) (𝟭 A))
    (hStrict : idtoEqvA.IsStrict) :
    IsUnivalent (Typoid.trunc A) where
  idtoEqv := idtoEqvA
  idtoEqv_strict := hStrict
  ua x y _ := Ω.hom x y
  ua₂ _ := rfl
  ua_idtoEqv x y p := Ω.toIsSet x y (Ω.hom x y) p
  idtoEqv_ua _ _ _ := ⟨Subsingleton.elim _ _⟩

/-- Evaluation of `ua` on `truncIsUnivalentWith`. -/
@[simp]
theorem truncIsUnivalentWith_ua {A : Type u} [Groupoid.{v} A] (Ω : IsProp A)
    (idtoEqvA : TypoidFun (Typoid.eq A) (Typoid.trunc A) (𝟭 A))
    (hStrict : idtoEqvA.IsStrict) (x y : A) (d : (Typoid.trunc A).Rel x y) :
    (truncIsUnivalentWith Ω idtoEqvA hStrict).ua x y d = Ω.hom x y :=
  rfl

/-- `truncIsUnivalentWith` is strictly univalent (`Ua(x, x, eqv_x) = 𝟙 x`). -/
theorem truncIsUnivalentWith_isStrict {A : Type u} [Groupoid.{v} A] (Ω : IsProp A)
    (idtoEqvA : TypoidFun (Typoid.eq A) (Typoid.trunc A) (𝟭 A))
    (hStrict : idtoEqvA.IsStrict) :
    (truncIsUnivalentWith Ω idtoEqvA hStrict).IsStrict :=
  fun x ↦ Ω.toIsSet x x (Ω.hom x x) (𝟙 x)

/-- Proposition 6.4 (canonical form): if `Ω : IsProp A`, then `Typoid.trunc A` is
univalent. -/
def truncIsUnivalent {A : Type u} [Groupoid.{v} A] (Ω : IsProp A) :
    IsUnivalent (Typoid.trunc A) :=
  truncIsUnivalentWith Ω (Typoid.trunc A).idtoEqv (Typoid.trunc A).idtoEqv_isStrict

/-- Evaluation of `ua` on `truncIsUnivalent`. -/
@[simp]
theorem truncIsUnivalent_ua {A : Type u} [Groupoid.{v} A] (Ω : IsProp A)
    (x y : A) (d : (Typoid.trunc A).Rel x y) :
    (truncIsUnivalent Ω).ua x y d = Ω.hom x y :=
  rfl

/-- `truncIsUnivalent Ω` is strictly univalent. -/
theorem truncIsUnivalent_isStrict {A : Type u} [Groupoid.{v} A] (Ω : IsProp A) :
    (truncIsUnivalent Ω).IsStrict :=
  truncIsUnivalentWith_isStrict Ω (Typoid.trunc A).idtoEqv (Typoid.trunc A).idtoEqv_isStrict

end Typoid

namespace TypoidFun

/-- Corollary 6.5: if `Ω : IsProp A`, `ℬ` is a typoid on `B`, and `f : A ⥤ B`, then
`f` is a typoid function from `Typoid.trunc A` to `ℬ` (via Theorem 4.3 and Proposition 6.4). -/
def ofTruncProp {A : Type u₁} [Groupoid.{v₁} A] (Ω : IsProp A)
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (f : A ⥤ B) : TypoidFun (Typoid.trunc A) ℬ f :=
  (Typoid.truncIsUnivalent Ω).typoidFunOfFunctor ℬ f

/-- Evaluation of the 1-associate of `ofTruncProp`. -/
@[simp]
theorem ofTruncProp_phi {A : Type u₁} [Groupoid.{v₁} A] (Ω : IsProp A)
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (f : A ⥤ B) (x y : A) (e : (Typoid.trunc A).Rel x y) :
    (ofTruncProp Ω ℬ f).phi x y e = ℬ.idtoEqv.phi (f.obj x) (f.obj y) (f.map (Ω.hom x y)) :=
  rfl

/-- Evaluation of the 2-associate of `ofTruncProp`. -/
@[simp]
theorem ofTruncProp_phi₂ {A : Type u₁} [Groupoid.{v₁} A] (Ω : IsProp A)
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (f : A ⥤ B) {x y : A} {e d : (Typoid.trunc A).Rel x y}
    (i : (Typoid.trunc A).Cong e d) :
    (ofTruncProp Ω ℬ f).phi₂ i = ℬ.idtoEqv.phi₂ ⟨rfl⟩ :=
  rfl

/-- Corollary 6.5: `ofTruncProp Ω ℬ f` is a strict typoid function. -/
theorem ofTruncProp_isStrict {A : Type u₁} [Groupoid.{v₁} A] (Ω : IsProp A)
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (f : A ⥤ B) : (ofTruncProp Ω ℬ f).IsStrict :=
  (Typoid.truncIsUnivalent Ω).typoidFunOfFunctor_isStrict
    (Typoid.truncIsUnivalent_isStrict Ω) ℬ f

/-- Proposition 6.6: if `A` is a groupoid, `ℬ` is a typoid on `B` with
`Ω : IsProp B`, and `f : A ⥤ B`, then `f` is a typoid function from `Typoid.trunc A` to `ℬ`.
Following `main.tex:2202-2205`, this is obtained by composing `f^t : 𝒜^t → ℬ^t` (Corollary 6.3)
with `id_B : ℬ^t → ℬ` (Corollary 6.5) via Proposition 2.9. -/
def ofTruncCodomainProp {A : Type u₁} [Groupoid.{v₁} A]
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (Ω : IsProp B) (f : A ⥤ B) : TypoidFun (Typoid.trunc A) ℬ f :=
  let compFun : TypoidFun (Typoid.trunc A) ℬ (f ⋙ 𝟭 B) :=
    (truncMap f).comp (ofTruncProp Ω ℬ (𝟭 B))
  { phi := fun x y e ↦ compFun.phi x y e
    phi_nat := fun p q e ↦ compFun.phi_nat p q e
    phi₂ := fun i ↦ compFun.phi₂ i
    mapEqv := fun x ↦ compFun.mapEqv x
    mapComp := fun e₁ e₂ ↦ compFun.mapComp e₁ e₂ }

/-- Evaluation of the 1-associate of `ofTruncCodomainProp`, showing it equals the 1-associate
of `truncMap f` composed with `ofTruncProp Ω ℬ (𝟭 B)`. -/
@[simp]
theorem ofTruncCodomainProp_phi {A : Type u₁} [Groupoid.{v₁} A]
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (Ω : IsProp B) (f : A ⥤ B) (x y : A) (e : (Typoid.trunc A).Rel x y) :
    (ofTruncCodomainProp ℬ Ω f).phi x y e =
      ℬ.idtoEqv.phi (f.obj x) (f.obj y) (Ω.hom (f.obj x) (f.obj y)) :=
  rfl

/-- Evaluation of the 2-associate of `ofTruncCodomainProp`. -/
@[simp]
theorem ofTruncCodomainProp_phi₂ {A : Type u₁} [Groupoid.{v₁} A]
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (Ω : IsProp B) (f : A ⥤ B) {x y : A} {e d : (Typoid.trunc A).Rel x y}
    (i : (Typoid.trunc A).Cong e d) :
    (ofTruncCodomainProp ℬ Ω f).phi₂ i = ℬ.idtoEqv.phi₂ ⟨rfl⟩ :=
  rfl

/-- `ofTruncCodomainProp ℬ Ω f` is a strict typoid function (by Proposition 2.9, Corollary 6.3,
and Corollary 6.5). -/
theorem ofTruncCodomainProp_isStrict {A : Type u₁} [Groupoid.{v₁} A]
    {B : Type u₂} [Groupoid.{v₂} B] (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (Ω : IsProp B) (f : A ⥤ B) : (ofTruncCodomainProp ℬ Ω f).IsStrict :=
  fun x ↦ comp_isStrict (truncMap_isStrict f) (ofTruncProp_isStrict Ω ℬ (𝟭 B)) x

end TypoidFun

/-! ### Non-vacuity and sharpness witnesses (`Codiscrete Bool` vs `SingleObj (ZMod 2)`) -/

section Witnesses

/-- Positive multi-object witness: `Codiscrete Bool` has two distinct objects
`⟨false⟩ ≠ ⟨true⟩`, yet satisfies `IsProp (Codiscrete Bool)`, hence `Typoid.trunc (Codiscrete Bool)`
is strictly univalent (Proposition 6.4). -/
theorem codiscreteBool_nontrivial_objects :
    (Codiscrete.mk false : Codiscrete Bool) ≠ Codiscrete.mk true := by
  intro h
  cases h

/-- `Typoid.trunc (Codiscrete Bool)` is strictly univalent (Proposition 6.4). -/
def truncCodiscreteBoolIsUnivalent : IsUnivalent (Typoid.trunc (Codiscrete Bool)) :=
  Typoid.truncIsUnivalent (isPropCodiscrete Bool)

/-- Strictness of `truncCodiscreteBoolIsUnivalent`. -/
theorem truncCodiscreteBoolIsUnivalent_isStrict :
    truncCodiscreteBoolIsUnivalent.IsStrict :=
  Typoid.truncIsUnivalent_isStrict (isPropCodiscrete Bool)

/-- Negative witness (sharpness of `IsProp` in Proposition 6.4 and naturality in `IsProp`):
`SingleObj (Multiplicative (ZMod 2))` is a connected groupoid with a morphism between every
pair of objects, yet it is neither a homotopy set nor a homotopy proposition, and its
truncated typoid is NOT univalent. -/
theorem singleObjZMod2_not_isSet :
    ¬ IsSet (SingleObj (Multiplicative (ZMod 2))) := by
  intro hSet
  have h : (𝟙 (SingleObj.star (Multiplicative (ZMod 2)))) =
      (Multiplicative.ofAdd (1 : ZMod 2) :
        SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star (Multiplicative (ZMod 2))) :=
    hSet (SingleObj.star _) (SingleObj.star _) (𝟙 _) (Multiplicative.ofAdd (1 : ZMod 2))
  rw [SingleObj.id_as_one] at h
  have h' : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h
  exact zero_ne_one h'

/-- `SingleObj (Multiplicative (ZMod 2))` admits no `IsProp` structure (showing that the
naturality condition `hom_nat` in `IsProp` cannot be dropped). -/
theorem singleObjZMod2_isEmpty_isProp :
    IsEmpty (IsProp (SingleObj (Multiplicative (ZMod 2)))) :=
  ⟨fun Ω ↦ singleObjZMod2_not_isSet Ω.toIsSet⟩

/-- `Typoid.trunc (SingleObj (Multiplicative (ZMod 2)))` cannot be univalent, witnessing that
the `IsProp A` hypothesis in Proposition 6.4 is sharp. -/
theorem truncSingleObjZMod2_isEmpty_isUnivalent :
    IsEmpty (IsUnivalent (Typoid.trunc (SingleObj (Multiplicative (ZMod 2))))) := by
  refine ⟨fun hU ↦ singleObjZMod2_not_isSet ?_⟩
  intro x y p q
  have h1 : hU.idtoEqv.phi x y p = PUnit.unit := rfl
  have h2 : hU.idtoEqv.phi x y q = PUnit.unit := rfl
  have hp : hU.ua x y (hU.idtoEqv.phi x y p) = p := hU.ua_idtoEqv x y p
  have hq : hU.ua x y (hU.idtoEqv.phi x y q) = q := hU.ua_idtoEqv x y q
  rw [h1] at hp
  rw [h2] at hq
  exact hp.symm.trans hq

end Witnesses

end Papers.arxiv_2205_06651
