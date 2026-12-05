module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "Elliptic groups and rings",
   arXiv:2201.05553 (source dated 2022-01-14), https://arxiv.org/abs/2201.05553. Original paper
   copyright (c) 2022 Ilia Pirashvili, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import «Papers».arxiv_2201_05553.CategoryFlex

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Elliptic Rings, Endomorphism Rings, and Elliptic Matrices

Formalization of Section 13 (introduction) and Section 13.1 of Ilia Pirashvili, *Elliptic groups
and rings* (`arXiv:2201.05553`):

1. **Elliptic rings and morphisms** (`EllipticGroup.EllipticRing`,
   `EllipticGroup.IsCommEllipticRing`, `EllipticGroup.EllipticRing.Hom`,
   `EllipticGroup.EllipticRing.Equiv`): associative and commutative elliptic rings
   `(A, ⋆, ∨ₑ, e)` (using `∨ₑ` for elliptic multiplication `\vee` so logical `∨` is unshadowed)
   with morphisms (`→ₑᵣ`) and isomorphisms (`≃ₑᵣ`).
2. **Endomorphism rings** (`EllipticGroup.Hom.instEllipticRing`,
   `EllipticGroup.endShiftOneIntEquiv`, `EllipticGroup.endShiftZeroIntEquiv`): `S →ₑ S` under
   pointwise `⋆` and composition, and identifications for `_1 ℤ` and `_0 ℤ`.
3. **Ring-induced elliptic rings & initiality** (`EllipticGroup.EllOne`, `EllipticGroup.EllZero`,
   `EllipticGroup.EllOne.initialHom`, `EllipticGroup.existsUnique_hom_from_ellOneInt`): `Ell₁(R)`
   and `Ell₀(R)` for any ring `R` (commutative if `R` is commutative), and `Ell₁(ℤ)` initiality.
4. **Affine and elliptic matrices** (`EllipticGroup.AffMatrix`, `EllipticGroup.EllMatrix`,
   `EllipticGroup.ellMatrixEquivEnd`): affine matrix monoid `Aff_n(R)`, the repaired elliptic ring
   `Ell.Mat_n(ℤ) ≃ₑᵣ End(_{e₁} ℤ^n)`, and `n = 2` counterexamples for source typos.

## Main declarations

- `EllipticGroup.EllipticRing`, `EllipticGroup.IsCommEllipticRing`,
  `EllipticGroup.EllipticRing.Hom`, `EllipticGroup.EllipticRing.Equiv`.
- `EllipticGroup.Hom.instEllipticRing`, `EllipticGroup.endShiftOneIntEquiv`,
  `EllipticGroup.endShiftZeroIntEquiv`.
- `EllipticGroup.EllOne`, `EllipticGroup.EllZero`, `EllipticGroup.EllOne.initialHom`,
  `EllipticGroup.existsUnique_hom_from_ellOneInt`.
- `EllipticGroup.AffMatrix`, `EllipticGroup.IsEllMatrix`, `EllipticGroup.EllMatrix`,
  `EllipticGroup.ellMatrixEquivEnd`, `EllipticGroup.AffMatrix.literalComp_ne_self_one`,
  `EllipticGroup.AffMatrix.literalComp_not_assoc`,
  `EllipticGroup.AffMatrix.literalOp_one_one_not_isEllMatrix`,
  `EllipticGroup.AffMatrix.literalOp_not_right_distrib`.

## Source correspondence

- Section 13, Definition: `EllipticGroup.EllipticRing`, `EllipticGroup.IsCommEllipticRing`.
- Section 13 & 13.2 (initiality): `EllipticGroup.EllOne.initialHom`,
  `EllipticGroup.existsUnique_hom_from_ellOneInt`.
- Section 13.1 (i): `EllipticGroup.Hom.instEllipticRing`, `EllipticGroup.endShiftOneIntEquiv`,
  `EllipticGroup.endShiftZeroIntEquiv`.
- Section 13.1, Lemma: `EllipticGroup.EllOne`, `EllipticGroup.EllZero`.
- Section 13.1 (matrices): `EllipticGroup.AffMatrix`, `EllipticGroup.EllMatrix`,
  `EllipticGroup.ellMatrixEquivEnd`.

## Formalization notes

1. Section 13.1 (i) writes `g_a ∘ g_b = f_{ab}` instead of `g_{ab}` for `_0 ℤ`.
2. Section 13.1 writes `(v, A) ∘ (w, B) = (v + Av, AB)` instead of `(v + Aw, AB)`; the literal
   formula fails right identity and associativity (`AffMatrix.literalComp_ne_self_one`,
   `AffMatrix.literalComp_not_assoc`).
3. Section 13.1 describes `⋆` on `Aff_n(ℤ)` / `Ell.Mat_n(ℤ)` as `(n + 1)` copies of `_{e₁} ℤ^n`
   (`1 - a_{1j} - b_{1j}` on row 1, plus a `b_{12}` typo in entry `(2, 1)` for `n = 2`), whereas
   pointwise `⋆` of affine endomorphisms requires `(u, A) ⋆ (v, B) = (e₁ - u - v, -A - B)`. The
   literal top-row-shifted operation fails closure on `Ell.Mat₂(ℤ)` at `(0, 1) ⋆ (0, 1)` and fails
   right distributivity (`AffMatrix.literalOp_one_one_not_isEllMatrix`,
   `AffMatrix.literalOp_not_right_distrib`).
-/

public section

namespace Papers.arxiv_2201_05553

namespace EllipticGroup

open scoped EllipticGroup Matrix

/-! ### Elliptic Rings, Commutativity, Morphisms, and Isomorphisms -/

/-- An associative **elliptic ring** `(A, ⋆, ∨ₑ, e)` is an elliptic group `(A, ⋆)` equipped with
a bilinear associative multiplication `emul` (`∨ₑ`, `\vee` in source) and unit `eone`. -/
class EllipticRing (A : Type*) extends EllipticGroup A where
  /-- The elliptic multiplication `x ∨ₑ y` on `A`. -/
  emul : A → A → A
  /-- The multiplicative unit `e` of `A`. -/
  eone : A
  /-- Left distributivity of `emul` over `op`. -/
  left_distrib_op : ∀ x y z : A, emul x (y ⋆ z) = (emul x y) ⋆ (emul x z)
  /-- Right distributivity of `emul` over `op`. -/
  right_distrib_op : ∀ x y z : A, emul (x ⋆ y) z = (emul x z) ⋆ (emul y z)
  /-- Associativity of `emul`. -/
  emul_assoc : ∀ x y z : A, emul (emul x y) z = emul x (emul y z)
  /-- Left unit law for `eone`. -/
  eone_emul : ∀ x : A, emul eone x = x
  /-- Right unit law for `eone`. -/
  emul_eone : ∀ x : A, emul x eone = x

/-- Scoped infix notation `x ∨ₑ y` for `EllipticRing.emul x y` (unshadowing logical `∨`). -/
scoped infixl:75 " ∨ₑ " => EllipticRing.emul

/-- A **commutative elliptic ring** is an elliptic ring whose multiplication `∨ₑ` commutes. -/
class IsCommEllipticRing (A : Type*) [EllipticRing A] : Prop where
  /-- Commutativity of `emul`. -/
  emul_comm : ∀ x y : A, x ∨ₑ y = y ∨ₑ x

namespace EllipticRing

attribute [simp, grind =] eone_emul emul_eone

/-- Commutativity of multiplication in a commutative elliptic ring. -/
theorem emul_comm {A : Type*} [EllipticRing A] [IsCommEllipticRing A] (x y : A) :
    x ∨ₑ y = y ∨ₑ x :=
  IsCommEllipticRing.emul_comm x y

/-- The underlying multiplicative monoid `(A, ∨ₑ, eone)` of an elliptic ring. -/
@[instance_reducible]
def toMonoid (A : Type*) [EllipticRing A] : Monoid A where
  mul := emul
  one := eone
  mul_assoc := emul_assoc
  one_mul := eone_emul
  mul_one := emul_eone

/-- A **morphism of elliptic rings** `f : A →ₑᵣ B` preserves `⋆`, `∨ₑ`, and `eone`. -/
@[ext]
structure Hom (A B : Type*) [EllipticRing A] [EllipticRing B] where
  /-- The underlying function of an elliptic ring morphism. -/
  toFun : A → B
  /-- Compatibility with the elliptic group operation `⋆`. -/
  map_op' : ∀ x y : A, toFun (x ⋆ y) = toFun x ⋆ toFun y
  /-- Compatibility with the elliptic ring multiplication `∨ₑ`. -/
  map_emul' : ∀ x y : A, toFun (x ∨ₑ y) = toFun x ∨ₑ toFun y
  /-- Preservation of the elliptic unit `eone`. -/
  map_eone' : toFun eone = eone

/-- An **isomorphism of elliptic rings** `e : A ≃ₑᵣ B` is a bijective elliptic ring morphism. -/
@[ext]
structure Equiv (A B : Type*) [EllipticRing A] [EllipticRing B] where
  /-- The forward function of an elliptic ring isomorphism. -/
  toFun : A → B
  /-- The inverse function of an elliptic ring isomorphism. -/
  invFun : B → A
  /-- Left-inverse proof. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right-inverse proof. -/
  right_inv : Function.RightInverse invFun toFun
  /-- Compatibility of the forward map with `⋆`. -/
  map_op' : ∀ x y : A, toFun (x ⋆ y) = toFun x ⋆ toFun y
  /-- Compatibility of the forward map with `∨ₑ`. -/
  map_emul' : ∀ x y : A, toFun (x ∨ₑ y) = toFun x ∨ₑ toFun y
  /-- Preservation of the elliptic unit `eone`. -/
  map_eone' : toFun eone = eone

end EllipticRing

/-- Scoped notation `A →ₑᵣ B` for morphisms of elliptic rings. -/
scoped infixr:25 " →ₑᵣ " => EllipticRing.Hom

/-- Scoped notation `A ≃ₑᵣ B` for isomorphisms of elliptic rings. -/
scoped infixl:25 " ≃ₑᵣ " => EllipticRing.Equiv

namespace EllipticRing

namespace Hom

/-- The identity morphism on an elliptic ring. -/
protected def id (A : Type*) [EllipticRing A] : A →ₑᵣ A where
  toFun x := x
  map_op' _ _ := rfl
  map_emul' _ _ := rfl
  map_eone' := rfl

section API

variable {A B C D : Type*} [EllipticRing A] [EllipticRing B] [EllipticRing C] [EllipticRing D]

instance instFunLike : FunLike (A →ₑᵣ B) A B where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Definitional evaluation of `EllipticRing.Hom`. -/
theorem coe_mk (f : A → B) (hop : ∀ x y : A, f (x ⋆ y) = f x ⋆ f y)
    (hemul : ∀ x y : A, f (x ∨ₑ y) = f x ∨ₑ f y) (heone : f eone = eone) :
    ((⟨f, hop, hemul, heone⟩ : A →ₑᵣ B) : A → B) = f := rfl

theorem ext_apply {f g : A →ₑᵣ B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_op (f : A →ₑᵣ B) (x y : A) : f (x ⋆ y) = f x ⋆ f y := f.map_op' x y

@[simp, grind =]
theorem map_emul (f : A →ₑᵣ B) (x y : A) : f (x ∨ₑ y) = f x ∨ₑ f y := f.map_emul' x y

@[simp, grind =] theorem map_eone (f : A →ₑᵣ B) : f eone = eone := f.map_eone'

/-- Forget multiplication to view an elliptic ring morphism as an elliptic group morphism. -/
def toEllipticGroupHom (f : A →ₑᵣ B) : A →ₑ B where toFun := f; map_op' := f.map_op

@[simp, grind =]
theorem toEllipticGroupHom_apply (f : A →ₑᵣ B) (x : A) : f.toEllipticGroupHom x = f x := by
  simp only [toEllipticGroupHom]; rfl

@[simp]
theorem id_apply (x : A) : Hom.id A x = x := by simp only [Hom.id]; rfl

/-- Composition of morphisms of elliptic rings. -/
def comp (g : B →ₑᵣ C) (f : A →ₑᵣ B) : A →ₑᵣ C where
  toFun x := g (f x)
  map_op' x y := by rw [f.map_op, g.map_op]
  map_emul' x y := by rw [f.map_emul, g.map_emul]
  map_eone' := by rw [f.map_eone, g.map_eone]

@[simp]
theorem comp_apply (g : B →ₑᵣ C) (f : A →ₑᵣ B) (x : A) : g.comp f x = g (f x) := by
  simp only [comp]; rfl

@[simp] theorem comp_id (f : A →ₑᵣ B) : f.comp (Hom.id A) = f := DFunLike.ext _ _ fun _ ↦ by simp
@[simp] theorem id_comp (f : A →ₑᵣ B) : (Hom.id B).comp f = f := DFunLike.ext _ _ fun _ ↦ by simp

theorem comp_assoc (h : C →ₑᵣ D) (g : B →ₑᵣ C) (f : A →ₑᵣ B) :
    (h.comp g).comp f = h.comp (g.comp f) := DFunLike.ext _ _ fun _ ↦ by simp

end API

end Hom

namespace Equiv

/-- Reflexivity isomorphism `A ≃ₑᵣ A`. -/
def refl (A : Type*) [EllipticRing A] : A ≃ₑᵣ A where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  map_op' _ _ := rfl; map_emul' _ _ := rfl; map_eone' := rfl

section API

variable {A B C : Type*} [EllipticRing A] [EllipticRing B] [EllipticRing C]

instance instEquivLike : EquivLike (A ≃ₑᵣ B) A B where
  coe := Equiv.toFun
  inv := Equiv.invFun
  left_inv := Equiv.left_inv
  right_inv := Equiv.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by cases e₁; cases e₂; simp_all

/-- Pointwise extensionality for elliptic ring isomorphisms. -/
theorem ext_apply {e₁ e₂ : A ≃ₑᵣ B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `Equiv` forgetting the elliptic ring structure. -/
def toEquiv (e : A ≃ₑᵣ B) : A ≃ B := ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

/-- Underlying `EllipticRing.Hom` of an isomorphism. -/
def toHom (e : A ≃ₑᵣ B) : A →ₑᵣ B := ⟨e.toFun, e.map_op', e.map_emul', e.map_eone'⟩

/-- Underlying `EllipticGroup.Equiv` forgetting multiplication and unit. -/
def toEllipticGroupEquiv (e : A ≃ₑᵣ B) : A ≃ₑ B :=
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv, e.map_op'⟩

@[simp, grind =] theorem map_op (e : A ≃ₑᵣ B) (x y : A) : e (x ⋆ y) = e x ⋆ e y := e.map_op' x y

@[simp, grind =]
theorem map_emul (e : A ≃ₑᵣ B) (x y : A) : e (x ∨ₑ y) = e x ∨ₑ e y := e.map_emul' x y

@[simp, grind =] theorem map_eone (e : A ≃ₑᵣ B) : e eone = eone := e.map_eone'
@[simp] theorem coe_toHom (e : A ≃ₑᵣ B) (x : A) : e.toHom x = e x := by simp only [toHom]; rfl

@[simp]
theorem coe_toEquiv (e : A ≃ₑᵣ B) (x : A) : e.toEquiv x = e x := by simp only [toEquiv]; rfl

@[simp]
theorem coe_toEllipticGroupEquiv (e : A ≃ₑᵣ B) (x : A) : e.toEllipticGroupEquiv x = e x := by
  simp only [toEllipticGroupEquiv]; rfl

@[simp] theorem refl_apply (x : A) : refl A x = x := by simp only [refl]; rfl

/-- Inverse isomorphism `e.symm : B ≃ₑᵣ A`. -/
def symm (e : A ≃ₑᵣ B) : B ≃ₑᵣ A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_op' y₁ y₂ := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun (y₁ ⋆ y₂)) = e.toFun (e.invFun y₁ ⋆ e.invFun y₂)
    rw [e.map_op', e.right_inv, e.right_inv, e.right_inv]
  map_emul' y₁ y₂ := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun (y₁ ∨ₑ y₂)) = e.toFun (e.invFun y₁ ∨ₑ e.invFun y₂)
    rw [e.map_emul', e.right_inv, e.right_inv, e.right_inv]
  map_eone' := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun eone) = e.toFun eone
    rw [e.right_inv, e.map_eone']

@[simp] theorem apply_symm_apply (e : A ≃ₑᵣ B) (y : B) : e (e.symm y) = y := by
  simp only [symm]; exact e.right_inv y

@[simp] theorem symm_apply_apply (e : A ≃ₑᵣ B) (x : A) : e.symm (e x) = x := by
  simp only [symm]; exact e.left_inv x

@[simp] theorem symm_symm (e : A ≃ₑᵣ B) : e.symm.symm = e := by cases e; simp only [symm]

theorem symm_apply_eq (e : A ≃ₑᵣ B) {x : B} {y : A} : e.symm x = y ↔ x = e y :=
  ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩

theorem apply_eq_iff_eq_symm_apply (e : A ≃ₑᵣ B) {x : A} {y : B} : e x = y ↔ x = e.symm y :=
  ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩

protected theorem bijective (e : A ≃ₑᵣ B) : Function.Bijective e := e.toEquiv.bijective
protected theorem injective (e : A ≃ₑᵣ B) : Function.Injective e := e.toEquiv.injective
protected theorem surjective (e : A ≃ₑᵣ B) : Function.Surjective e := e.toEquiv.surjective

/-- Transitivity of elliptic ring isomorphisms. -/
def trans (e₁ : A ≃ₑᵣ B) (e₂ : B ≃ₑᵣ C) : A ≃ₑᵣ C where
  toFun x := e₂ (e₁ x)
  invFun z := e₁.symm (e₂.symm z)
  left_inv x := by simp
  right_inv z := by simp
  map_op' x y := by rw [e₁.map_op, e₂.map_op]
  map_emul' x y := by rw [e₁.map_emul, e₂.map_emul]
  map_eone' := by rw [e₁.map_eone, e₂.map_eone]

@[simp]
theorem trans_apply (e₁ : A ≃ₑᵣ B) (e₂ : B ≃ₑᵣ C) (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := by
  simp only [trans]; rfl

/-- Construct an isomorphism from a bijective elliptic ring morphism. -/
noncomputable def ofBijective (f : A →ₑᵣ B) (hf : Function.Bijective f) : A ≃ₑᵣ B :=
  let eqv := _root_.Equiv.ofBijective f hf
  { toFun := f, invFun := eqv.symm, left_inv := eqv.left_inv, right_inv := eqv.right_inv,
    map_op' := f.map_op, map_emul' := f.map_emul, map_eone' := f.map_eone }

@[simp]
theorem coe_ofBijective (f : A →ₑᵣ B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := by simp only [ofBijective]; rfl

end API

end Equiv

end EllipticRing

/-! ### Endomorphism Elliptic Ring `S →ₑ S` (Section 13.1 (i)) -/

/-- **Section 13.1 (i)**: For any elliptic group `S`, the endomorphisms `S →ₑ S` form an
elliptic ring under pointwise `⋆`, composition `g.comp f`, and identity `Hom.id S`. -/
instance Hom.instEllipticRing {S : Type*} [EllipticGroup S] : EllipticRing (S →ₑ S) where
  emul g f := g.comp f
  eone := Hom.id S
  left_distrib_op g f₁ f₂ := Hom.ext <| funext fun s ↦ by
    change g (f₁ s ⋆ f₂ s) = g (f₁ s) ⋆ g (f₂ s)
    exact g.map_op (f₁ s) (f₂ s)
  right_distrib_op _ _ _ := Hom.ext <| funext fun _ ↦ rfl
  emul_assoc _ _ _ := rfl
  eone_emul _ := rfl
  emul_eone _ := rfl

/-- Definitional unfolding of multiplication in `S →ₑ S` as composition. -/
theorem Hom.emul_def {S : Type*} [EllipticGroup S] (g f : S →ₑ S) : g ∨ₑ f = g.comp f := rfl

@[simp, grind =]
theorem Hom.emul_apply {S : Type*} [EllipticGroup S] (g f : S →ₑ S) (s : S) :
    (g ∨ₑ f) s = g (f s) := rfl

/-- Definitional unfolding of the elliptic unit in `S →ₑ S` as `Hom.id S`. -/
theorem Hom.eone_def {S : Type*} [EllipticGroup S] :
    (EllipticRing.eone : S →ₑ S) = Hom.id S := rfl

@[simp, grind =]
theorem Hom.eone_apply {S : Type*} [EllipticGroup S] (s : S) :
    (EllipticRing.eone : S →ₑ S) s = s := rfl

/-! ### Elliptic Rings `Ell₁(R)` and `Ell₀(R)` from Associative Rings (Section 13.1 Lemma) -/

/-- Type wrapper equipping an associative ring `R` with `Ell₁(R)`:
`r ⋆ s = 1 - r - s`, `r ∨ₑ s = r + s - 3rs`, and elliptic unit `0`. -/
@[ext]
structure EllOne (R : Type*) where
  /-- Embed an element `r : R` into `Ell₁(R)`. -/
  ofRing ::
  /-- Extract the underlying element of `R`. -/
  val : R
  deriving DecidableEq

namespace EllOne

/-- Equivalence between `R` and the carrier of `EllOne R`. -/
def equiv (R : Type*) : R ≃ EllOne R where
  toFun := ofRing; invFun := val; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem equiv_apply {R : Type*} (x : R) : equiv R x = ofRing x := by
  simp only [equiv]; rfl

@[simp] theorem equiv_symm_apply {R : Type*} (x : EllOne R) : (equiv R).symm x = x.val := by
  simp only [equiv]; rfl

@[simp] theorem val_ofRing {R : Type*} (x : R) : (ofRing x).val = x := rfl
@[simp] theorem ofRing_val {R : Type*} (x : EllOne R) : ofRing x.val = x := rfl

/-- **Section 13.1, Lemma (i)**: Any associative ring `R` defines an elliptic ring `Ell₁(R)` with
`r ⋆ s = 1 - r - s`, `r ∨ₑ s = r + s - 3rs`, and unit `0`. -/
instance instEllipticRing (R : Type*) [Ring R] : EllipticRing (EllOne R) where
  op x y := ⟨1 - x.val - y.val⟩
  op_comm x y := EllOne.ext (by dsimp only; rw [sub_sub, add_comm x.val y.val, ← sub_sub])
  op_op_left x y := EllOne.ext (by dsimp only; abel)
  op_entropic x y z w := EllOne.ext (by dsimp only; abel)
  emul x y := ⟨x.val + y.val - 3 * x.val * y.val⟩
  eone := ⟨0⟩
  left_distrib_op x y z := EllOne.ext (by dsimp only; noncomm_ring)
  right_distrib_op x y z := EllOne.ext (by dsimp only; noncomm_ring)
  emul_assoc x y z := EllOne.ext (by dsimp only; noncomm_ring)
  eone_emul x := EllOne.ext (by dsimp only; simp)
  emul_eone x := EllOne.ext (by dsimp only; simp)

/-- Canonical elliptic group isomorphism between `Ell₁(R)` and `Shift (1 : R)`. -/
def shiftEquiv (R : Type*) [Ring R] : EllOne R ≃ₑ Shift (1 : R) where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_op' _ _ := rfl

section API

variable {R : Type*} [Ring R]

@[simp, grind =] theorem val_op (x y : EllOne R) : (x ⋆ y).val = 1 - x.val - y.val := rfl

@[simp, grind =]
theorem val_emul (x y : EllOne R) : (x ∨ₑ y).val = x.val + y.val - 3 * x.val * y.val := rfl

@[simp, grind =] theorem val_eone : (EllipticRing.eone : EllOne R).val = 0 := rfl
@[simp, grind =] theorem op_ofRing (x y : R) : ofRing x ⋆ ofRing y = ofRing (1 - x - y) := rfl

@[simp, grind =]
theorem emul_ofRing (x y : R) : ofRing x ∨ₑ ofRing y = ofRing (x + y - 3 * x * y) := rfl

/-- Definitional characterization of the elliptic unit in `Ell₁(R)`. -/
theorem eone_def : (EllipticRing.eone : EllOne R) = ofRing 0 := rfl

@[simp, grind =]
theorem shiftEquiv_apply (x : EllOne R) : shiftEquiv R x = ⟨x.val⟩ := by
  simp only [shiftEquiv]; rfl

@[simp, grind =]
theorem shiftEquiv_symm_apply (y : Shift (1 : R)) : (shiftEquiv R).symm y = ⟨y.val⟩ := by
  simp only [shiftEquiv]; rfl

end API

instance instIsCommEllipticRing (R : Type*) [CommRing R] : IsCommEllipticRing (EllOne R) where
  emul_comm x y := EllOne.ext (by simp only [val_emul]; ring)

end EllOne

/-- Type wrapper equipping an associative ring `R` with `Ell₀(R)`:
`r ⋆ s = -r - s`, `r ∨ₑ s = rs`, and elliptic unit `1`. -/
@[ext]
structure EllZero (R : Type*) where
  /-- Embed an element `r : R` into `Ell₀(R)`. -/
  ofRing ::
  /-- Extract the underlying element of `R`. -/
  val : R
  deriving DecidableEq

namespace EllZero

/-- Equivalence between `R` and the carrier of `EllZero R`. -/
def equiv (R : Type*) : R ≃ EllZero R where
  toFun := ofRing; invFun := val; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem equiv_apply {R : Type*} (x : R) : equiv R x = ofRing x := by
  simp only [equiv]; rfl

@[simp] theorem equiv_symm_apply {R : Type*} (x : EllZero R) : (equiv R).symm x = x.val := by
  simp only [equiv]; rfl

@[simp] theorem val_ofRing {R : Type*} (x : R) : (ofRing x).val = x := rfl
@[simp] theorem ofRing_val {R : Type*} (x : EllZero R) : ofRing x.val = x := rfl

/-- **Section 13.1, Lemma (ii)**: Any associative ring `R` defines an elliptic ring `Ell₀(R)` with
`r ⋆ s = -r - s`, `r ∨ₑ s = rs`, and unit `1`. -/
instance instEllipticRing (R : Type*) [Ring R] : EllipticRing (EllZero R) where
  op x y := ⟨-x.val - y.val⟩
  op_comm x y := EllZero.ext (by dsimp only; abel)
  op_op_left x y := EllZero.ext (by dsimp only; abel)
  op_entropic x y z w := EllZero.ext (by dsimp only; abel)
  emul x y := ⟨x.val * y.val⟩
  eone := ⟨1⟩
  left_distrib_op x y z := EllZero.ext (by dsimp only; noncomm_ring)
  right_distrib_op x y z := EllZero.ext (by dsimp only; noncomm_ring)
  emul_assoc x y z := EllZero.ext (by dsimp only; noncomm_ring)
  eone_emul x := EllZero.ext (by dsimp only; simp)
  emul_eone x := EllZero.ext (by dsimp only; simp)

/-- Canonical elliptic group isomorphism between `Ell₀(R)` and `Shift (0 : R)`. -/
def shiftEquiv (R : Type*) [Ring R] : EllZero R ≃ₑ Shift (0 : R) where
  toFun x := ⟨x.val⟩; invFun y := ⟨y.val⟩; left_inv _ := rfl; right_inv _ := rfl
  map_op' x y := Shift.ext (by
    change (-x.val - y.val) = (0 : R) - x.val - y.val
    rw [zero_sub])

section API

variable {R : Type*} [Ring R]

@[simp, grind =] theorem val_op (x y : EllZero R) : (x ⋆ y).val = -x.val - y.val := rfl
@[simp, grind =] theorem val_emul (x y : EllZero R) : (x ∨ₑ y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_eone : (EllipticRing.eone : EllZero R).val = 1 := rfl
@[simp, grind =] theorem op_ofRing (x y : R) : ofRing x ⋆ ofRing y = ofRing (-x - y) := rfl
@[simp, grind =] theorem emul_ofRing (x y : R) : ofRing x ∨ₑ ofRing y = ofRing (x * y) := rfl

/-- Definitional characterization of the elliptic unit in `Ell₀(R)`. -/
theorem eone_def : (EllipticRing.eone : EllZero R) = ofRing 1 := rfl

@[simp, grind =]
theorem shiftEquiv_apply (x : EllZero R) : shiftEquiv R x = ⟨x.val⟩ := by
  simp only [shiftEquiv]; rfl

@[simp, grind =]
theorem shiftEquiv_symm_apply (y : Shift (0 : R)) : (shiftEquiv R).symm y = ⟨y.val⟩ := by
  simp only [shiftEquiv]; rfl

end API

instance instIsCommEllipticRing (R : Type*) [CommRing R] : IsCommEllipticRing (EllZero R) where
  emul_comm x y := EllZero.ext (by simp only [val_emul]; ring)

end EllZero

/-! ### Endomorphism Rings of `_1 ℤ` and `_0 ℤ` (Section 13.1 (i)) -/

/-- **Section 13.1 (i)**: `End(_1 ℤ)` is isomorphic as an elliptic ring to `Ell₁(ℤ)`, sending
`φ ↦ φ(0)` with inverse `a ↦ (x ↦ a + (1 - 3a) x)`. -/
def endShiftOneIntEquiv : (Shift (1 : ℤ) →ₑ Shift (1 : ℤ)) ≃ₑᵣ EllOne ℤ where
  toFun φ := ⟨(φ ⟨0⟩).val⟩
  invFun a :=
    { toFun n := ⟨a.val + n.val * (1 - 3 * a.val)⟩
      map_op' x y := Shift.ext (by simp only [Shift.op_val]; ring) }
  left_inv φ := by
    have h := (Shift.homShiftOneIntEquiv (1 : ℤ)).left_inv φ
    simpa [Shift.homShiftOneIntEquiv] using h
  right_inv a := EllOne.ext (by change a.val + (0 : ℤ) * (1 - 3 * a.val) = a.val; simp)
  map_op' φ₁ φ₂ := EllOne.ext (by simp)
  map_emul' φ₁ φ₂ := EllOne.ext <| by
    have h₁ := congrArg (fun f : Shift (1 : ℤ) →ₑ Shift (1 : ℤ) ↦ (f (φ₂ ⟨0⟩)).val)
      ((Shift.homShiftOneIntEquiv (1 : ℤ)).left_inv φ₁)
    change (φ₁ (φ₂ ⟨0⟩)).val = (φ₁ ⟨0⟩).val + (φ₂ ⟨0⟩).val - 3 * (φ₁ ⟨0⟩).val * (φ₂ ⟨0⟩).val
    rw [← h₁]
    change (φ₁ ⟨0⟩).val + (φ₂ ⟨0⟩).val • ((1 : ℤ) - 3 • (φ₁ ⟨0⟩).val) =
      (φ₁ ⟨0⟩).val + (φ₂ ⟨0⟩).val - 3 * (φ₁ ⟨0⟩).val * (φ₂ ⟨0⟩).val
    simp only [smul_eq_mul]; ring
  map_eone' := EllOne.ext rfl

@[simp, grind =]
theorem endShiftOneIntEquiv_apply (φ : Shift (1 : ℤ) →ₑ Shift (1 : ℤ)) :
    endShiftOneIntEquiv φ = ⟨(φ ⟨0⟩).val⟩ := by simp only [endShiftOneIntEquiv]; rfl

@[simp, grind =]
theorem endShiftOneIntEquiv_symm_apply (a : EllOne ℤ) (x : Shift (1 : ℤ)) :
    (endShiftOneIntEquiv.symm a x).val = a.val + x.val * (1 - 3 * a.val) := by
  simp only [endShiftOneIntEquiv]; rfl

private theorem endShiftZero_val_zero (φ : Shift (0 : ℤ) →ₑ Shift (0 : ℤ)) :
    (φ ⟨0⟩).val = 0 := by
  have hc := Shift.hom_compat φ
  simp only [sub_self, add_zero, nsmul_eq_mul] at hc
  exact (Int.mul_eq_zero.mp hc).resolve_left (by decide)

private theorem endShiftZero_apply_eq (φ : Shift (0 : ℤ) →ₑ Shift (0 : ℤ)) (n : ℤ) :
    (φ ⟨n⟩).val = (φ ⟨1⟩).val * n := by
  let f₁ : ℤ →+ ℤ := AddMonoidHom.mk' (fun m ↦ (φ ⟨m⟩).val - (φ ⟨0⟩).val) (Shift.hom_linear_add φ)
  have hf : f₁ n = n • f₁ 1 := by rw [← map_zsmul f₁ n 1, smul_eq_mul, mul_one]
  simpa [f₁, endShiftZero_val_zero φ, mul_comm] using hf

/-- **Section 13.1 (i)**: `End(_0 ℤ)` is isomorphic as an elliptic ring to `Ell₀(ℤ)`, sending
`φ ↦ φ(1)` with inverse `a ↦ (x ↦ a x)`. -/
def endShiftZeroIntEquiv : (Shift (0 : ℤ) →ₑ Shift (0 : ℤ)) ≃ₑᵣ EllZero ℤ where
  toFun φ := ⟨(φ ⟨1⟩).val⟩
  invFun a :=
    { toFun n := ⟨a.val * n.val⟩
      map_op' x y := Shift.ext (by simp only [Shift.op_val]; ring) }
  left_inv φ := by ext ⟨n⟩; exact (endShiftZero_apply_eq φ n).symm
  right_inv a := EllZero.ext (by change a.val * (1 : ℤ) = a.val; simp)
  map_op' φ₁ φ₂ := EllZero.ext (by simp)
  map_emul' φ₁ φ₂ := EllZero.ext <| by
    simp only [Hom.emul_apply, EllZero.val_emul]; exact endShiftZero_apply_eq φ₁ (φ₂ ⟨1⟩).val
  map_eone' := EllZero.ext rfl

@[simp, grind =]
theorem endShiftZeroIntEquiv_apply (φ : Shift (0 : ℤ) →ₑ Shift (0 : ℤ)) :
    endShiftZeroIntEquiv φ = ⟨(φ ⟨1⟩).val⟩ := by simp only [endShiftZeroIntEquiv]; rfl

@[simp, grind =]
theorem endShiftZeroIntEquiv_symm_apply (a : EllZero ℤ) (x : Shift (0 : ℤ)) :
    (endShiftZeroIntEquiv.symm a x).val = a.val * x.val := by
  simp only [endShiftZeroIntEquiv]; rfl

/-! ### Initiality of `Ell₁(ℤ)` in the Category of Elliptic Rings (Section 13 & 13.2) -/

section InitialObject

private theorem assocAdd_eone_emul_left {A : Type*} [EllipticRing A] (u v w : A) :
    (⟨assocAdd EllipticRing.eone u v ∨ₑ w⟩ : AssocAdd A EllipticRing.eone) =
      ⟨u ∨ₑ w⟩ + ⟨v ∨ₑ w⟩ - ⟨w⟩ := by
  let e : A := EllipticRing.eone; let c₁ : AssocAdd A e := ⟨e ⋆ e⟩
  apply AssocAdd.ext
  have h1 : assocAdd e u v ∨ₑ w = w ⋆ ((u ∨ₑ w) ⋆ (v ∨ₑ w)) := by
    rw [assocAdd_def, EllipticRing.right_distrib_op, EllipticRing.right_distrib_op,
      EllipticRing.eone_emul]
  have h2 : (u ∨ₑ w) ⋆ (v ∨ₑ w) = (c₁ - ⟨u ∨ₑ w⟩ - ⟨v ∨ₑ w⟩).val := by
    simpa only [AssocAdd.val_sub, c₁] using op_eq_assocSub_assocSub e (u ∨ₑ w) (v ∨ₑ w)
  have h3 : w ⋆ ((u ∨ₑ w) ⋆ (v ∨ₑ w)) = (c₁ - ⟨w⟩ - ⟨(u ∨ₑ w) ⋆ (v ∨ₑ w)⟩).val := by
    simpa only [AssocAdd.val_sub, c₁] using op_eq_assocSub_assocSub e w ((u ∨ₑ w) ⋆ (v ∨ₑ w))
  rw [h1, h3, show (⟨(u ∨ₑ w) ⋆ (v ∨ₑ w)⟩ : AssocAdd A e) = c₁ - ⟨u ∨ₑ w⟩ - ⟨v ∨ₑ w⟩ from
    AssocAdd.ext h2]
  exact congrArg AssocAdd.val (by abel : c₁ - ⟨w⟩ - (c₁ - ⟨u ∨ₑ w⟩ - ⟨v ∨ₑ w⟩) = _)

private theorem assocAdd_eone_emul_right {A : Type*} [EllipticRing A] (u v w : A) :
    (⟨u ∨ₑ assocAdd EllipticRing.eone v w⟩ : AssocAdd A EllipticRing.eone) =
      ⟨u ∨ₑ v⟩ + ⟨u ∨ₑ w⟩ - ⟨u⟩ := by
  let e : A := EllipticRing.eone; let c₁ : AssocAdd A e := ⟨e ⋆ e⟩
  apply AssocAdd.ext
  have h1 : u ∨ₑ assocAdd e v w = u ⋆ ((u ∨ₑ v) ⋆ (u ∨ₑ w)) := by
    rw [assocAdd_def, EllipticRing.left_distrib_op, EllipticRing.left_distrib_op,
      EllipticRing.emul_eone]
  have h2 : (u ∨ₑ v) ⋆ (u ∨ₑ w) = (c₁ - ⟨u ∨ₑ v⟩ - ⟨u ∨ₑ w⟩).val := by
    simpa only [AssocAdd.val_sub, c₁] using op_eq_assocSub_assocSub e (u ∨ₑ v) (u ∨ₑ w)
  have h3 : u ⋆ ((u ∨ₑ v) ⋆ (u ∨ₑ w)) = (c₁ - ⟨u⟩ - ⟨(u ∨ₑ v) ⋆ (u ∨ₑ w)⟩).val := by
    simpa only [AssocAdd.val_sub, c₁] using op_eq_assocSub_assocSub e u ((u ∨ₑ v) ⋆ (u ∨ₑ w))
  rw [h1, h3, show (⟨(u ∨ₑ v) ⋆ (u ∨ₑ w)⟩ : AssocAdd A e) = c₁ - ⟨u ∨ₑ v⟩ - ⟨u ∨ₑ w⟩ from
    AssocAdd.ext h2]
  exact congrArg AssocAdd.val (by abel : c₁ - ⟨u⟩ - (c₁ - ⟨u ∨ₑ v⟩ - ⟨u ∨ₑ w⟩) = _)

private def emulRightShiftHom {A : Type*} [EllipticRing A] (w : A) :
    AssocAdd A EllipticRing.eone →+ AssocAdd A EllipticRing.eone where
  toFun u := ⟨u.val ∨ₑ w⟩ - ⟨w⟩
  map_zero' := by
    change (⟨EllipticRing.eone ∨ₑ w⟩ : AssocAdd A EllipticRing.eone) - ⟨w⟩ = 0
    rw [EllipticRing.eone_emul, sub_self]
  map_add' u v := by
    change (⟨assocAdd EllipticRing.eone u.val v.val ∨ₑ w⟩ :
      AssocAdd A EllipticRing.eone) - ⟨w⟩ = _
    rw [assocAdd_eone_emul_left]; abel

private def emulLeftShiftHom {A : Type*} [EllipticRing A] (u : A) :
    AssocAdd A EllipticRing.eone →+ AssocAdd A EllipticRing.eone where
  toFun v := ⟨u ∨ₑ v.val⟩ - ⟨u⟩
  map_zero' := by
    change (⟨u ∨ₑ EllipticRing.eone⟩ : AssocAdd A EllipticRing.eone) - ⟨u⟩ = 0
    rw [EllipticRing.emul_eone, sub_self]
  map_add' v w := by
    change (⟨u ∨ₑ assocAdd EllipticRing.eone v.val w.val⟩ :
      AssocAdd A EllipticRing.eone) - ⟨u⟩ = _
    rw [assocAdd_eone_emul_right]; abel

/-- **Section 13 & 13.2**: The unique morphism `Ell₁(ℤ) →ₑᵣ A` into any elliptic ring `A`,
sending `n : ℤ` to `(n • ⟨e ⋆ e⟩).val` in the associated abelian group `(A, +_e)`. -/
def EllOne.initialHom (A : Type*) [EllipticRing A] : EllOne ℤ →ₑᵣ A where
  toFun n := (n.val • (⟨EllipticRing.eone ⋆ EllipticRing.eone⟩ :
    AssocAdd A EllipticRing.eone)).val
  map_op' x y := by
    let e : A := EllipticRing.eone; let c₁ : AssocAdd A e := ⟨e ⋆ e⟩
    change ((1 - x.val - y.val) • c₁).val = (x.val • c₁).val ⋆ (y.val • c₁).val
    rw [op_eq_assocSub_assocSub e (x.val • c₁).val (y.val • c₁).val]
    change ((1 - x.val - y.val) • c₁).val = (c₁ - x.val • c₁ - y.val • c₁).val
    exact congrArg AssocAdd.val (by rw [sub_zsmul, sub_zsmul, one_zsmul]; abel)
  map_emul' x y := by
    let e : A := EllipticRing.eone; let c₁ : AssocAdd A e := ⟨e ⋆ e⟩
    change ((x.val + y.val - 3 * x.val * y.val) • c₁).val = (x.val • c₁).val ∨ₑ (y.val • c₁).val
    have hc₁ : (⟨c₁.val ∨ₑ c₁.val⟩ : AssocAdd A e) = -c₁ := AssocAdd.ext <| by
      have hmul : (e ⋆ e) ∨ₑ (e ⋆ e) = (e ⋆ e) ⋆ (e ⋆ e) := by
        rw [EllipticRing.left_distrib_op, EllipticRing.emul_eone]
      change (e ⋆ e) ∨ₑ (e ⋆ e) = (-c₁ : AssocAdd A e).val
      rw [hmul, op_eq_assocSub_assocSub e (e ⋆ e) (e ⋆ e)]
      exact congrArg AssocAdd.val (by abel : c₁ - c₁ - c₁ = -c₁)
    have hleft : (⟨(x.val • c₁).val ∨ₑ c₁.val⟩ : AssocAdd A e) = (1 - 2 * x.val) • c₁ := by
      have hmap : emulRightShiftHom c₁.val (x.val • c₁) = x.val • emulRightShiftHom c₁.val c₁ :=
        map_zsmul (emulRightShiftHom c₁.val) x.val c₁
      change (⟨(x.val • c₁).val ∨ₑ c₁.val⟩ : AssocAdd A e) - c₁ =
        x.val • (⟨c₁.val ∨ₑ c₁.val⟩ - c₁) at hmap
      rw [hc₁] at hmap
      have hsub := eq_add_of_sub_eq' hmap
      have h2 : (-c₁ - c₁ : AssocAdd A e) = (-2 : ℤ) • c₁ := by
        rw [show (-2 : ℤ) = -(2 : ℤ) by rfl, neg_zsmul, two_zsmul]; abel
      have hc1 : c₁ = (1 : ℤ) • c₁ := (one_zsmul c₁).symm
      rw [hsub, h2, ← mul_zsmul]; conv_lhs => arg 1; rw [hc1]
      rw [← add_zsmul]; congr 1; ring
    have hboth : (⟨(x.val • c₁).val ∨ₑ (y.val • c₁).val⟩ : AssocAdd A e) =
        (x.val + y.val - 3 * x.val * y.val) • c₁ := by
      have hmap : emulLeftShiftHom (x.val • c₁).val (y.val • c₁) =
          y.val • emulLeftShiftHom (x.val • c₁).val c₁ :=
        map_zsmul (emulLeftShiftHom (x.val • c₁).val) y.val c₁
      change (⟨(x.val • c₁).val ∨ₑ (y.val • c₁).val⟩ : AssocAdd A e) - x.val • c₁ =
        y.val • (⟨(x.val • c₁).val ∨ₑ c₁.val⟩ - x.val • c₁) at hmap
      have hd : (1 - 2 * x.val) • c₁ - x.val • c₁ = (1 - 2 * x.val - x.val) • c₁ :=
        (sub_zsmul c₁ (1 - 2 * x.val) x.val).symm
      rw [hleft, hd] at hmap
      rw [eq_add_of_sub_eq' hmap, ← mul_zsmul, ← add_zsmul]; congr 1; ring
    exact (congrArg AssocAdd.val hboth).symm
  map_eone' := by
    change ((0 : ℤ) • (⟨EllipticRing.eone ⋆ EllipticRing.eone⟩ :
      AssocAdd A EllipticRing.eone)).val = EllipticRing.eone
    rw [zero_zsmul, AssocAdd.val_zero]

@[simp, grind =]
theorem EllOne.initialHom_apply (A : Type*) [EllipticRing A] (n : EllOne ℤ) :
    EllOne.initialHom A n =
      (n.val • (⟨EllipticRing.eone ⋆ EllipticRing.eone⟩ : AssocAdd A EllipticRing.eone)).val := by
  simp only [EllOne.initialHom]; rfl

/-- Any elliptic ring morphism `Ell₁(ℤ) →ₑᵣ A` equals `EllOne.initialHom A`. -/
theorem EllOne.hom_eq_initialHom {A : Type*} [EllipticRing A] (φ : EllOne ℤ →ₑᵣ A) :
    φ = EllOne.initialHom A := by
  let e : A := EllipticRing.eone; let c₁ : AssocAdd A e := ⟨e ⋆ e⟩
  let g : ℤ →+ AssocAdd A e :=
    { toFun n := ⟨φ ⟨n⟩⟩
      map_zero' := AssocAdd.ext (by change φ (EllipticRing.eone : EllOne ℤ) = e; exact φ.map_eone)
      map_add' m n := AssocAdd.ext <| by
        have hsum : (⟨m + n⟩ : EllOne ℤ) = ⟨0⟩ ⋆ (⟨m⟩ ⋆ ⟨n⟩) :=
          EllOne.ext (by simp only [EllOne.val_op]; ring)
        change φ ⟨m + n⟩ = assocAdd e (φ ⟨m⟩) (φ ⟨n⟩)
        rw [hsum, φ.map_op, φ.map_op, show φ ⟨0⟩ = e from φ.map_eone, assocAdd_def] }
  have hg1 : g 1 = c₁ := AssocAdd.ext <| by
    have h1 : (⟨1⟩ : EllOne ℤ) = (⟨0⟩ : EllOne ℤ) ⋆ ⟨0⟩ := EllOne.ext (by simp)
    change φ ⟨1⟩ = e ⋆ e; rw [h1, φ.map_op, show φ ⟨0⟩ = e from φ.map_eone]
  ext n
  have hn : g n.val = n.val • g 1 := by rw [← map_zsmul g n.val 1, smul_eq_mul, mul_one]
  rw [hg1] at hn; exact congrArg AssocAdd.val hn

/-- **Section 13 & 13.2**: `Ell₁(ℤ)` is the initial object in the category of elliptic rings. -/
theorem existsUnique_hom_from_ellOneInt (A : Type*) [EllipticRing A] :
    ∃! _φ : EllOne ℤ →ₑᵣ A, True :=
  ⟨EllOne.initialHom A, trivial, fun ψ _ ↦ EllOne.hom_eq_initialHom ψ⟩

end InitialObject

/-! ### Affine and Elliptic Matrices (Section 13.1, Repaired + Counterexamples) -/

/-- The affine matrix pair `(u, A) ∈ R^n × Mat_n(R)` representing `x ↦ u + A x`. -/
@[ext]
structure AffMatrix (n : ℕ) (R : Type*) where
  /-- The translation vector `u ∈ R^n`. -/
  vec : Fin n → R
  /-- The linear matrix part `A ∈ Mat_n(R)`. -/
  mat : Matrix (Fin n) (Fin n) R

namespace AffMatrix

/-- Affine matrix composition `(u, A) ∘ (v, B) = (u + A v, A B)`. -/
def comp {n : ℕ} {R : Type*} [Ring R] (x y : AffMatrix n R) : AffMatrix n R :=
  ⟨x.vec + x.mat *ᵥ y.vec, x.mat * y.mat⟩

/-- **Section 13.1**: `Aff_n(R)` is a multiplicative monoid under
`(u, A) * (v, B) = (u + A v, A B)` with identity `(0, 1)`. -/
instance instMonoid (n : ℕ) (R : Type*) [Ring R] : Monoid (AffMatrix n R) where
  mul := comp
  one := ⟨0, 1⟩
  mul_assoc x y z := by
    change comp (comp x y) z = comp x (comp y z)
    apply AffMatrix.ext
    · simp only [comp, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
    · simp only [comp, Matrix.mul_assoc]
  one_mul x := by
    change comp ⟨0, 1⟩ x = x
    apply AffMatrix.ext
    · simp only [comp, Matrix.one_mulVec, zero_add]
    · simp only [comp, Matrix.one_mul]
  mul_one x := by
    change comp x ⟨0, 1⟩ = x
    apply AffMatrix.ext
    · simp only [comp, Matrix.mulVec_zero, add_zero]
    · simp only [comp, Matrix.mul_one]

section Monoid

variable {n : ℕ} {R : Type*} [Ring R]

@[simp, grind =]
theorem vec_mul (x y : AffMatrix n R) : (x * y).vec = x.vec + x.mat *ᵥ y.vec := by
  change (comp x y).vec = _; simp only [comp]

@[simp, grind =]
theorem mat_mul (x y : AffMatrix n R) : (x * y).mat = x.mat * y.mat := by
  change (comp x y).mat = _; simp only [comp]

@[simp, grind =] theorem vec_one : (1 : AffMatrix n R).vec = 0 := rfl
@[simp, grind =] theorem mat_one : (1 : AffMatrix n R).mat = 1 := rfl

end Monoid

/-- Repaired elliptic group structure on `Aff_n(ℤ)` (`[NeZero n]`):
`(u, A) ⋆ (v, B) = (e₁ - u - v, -A - B)`, matching pointwise `⋆` of affine maps. -/
instance instEllipticGroup (n : ℕ) [NeZero n] : EllipticGroup (AffMatrix n ℤ) where
  op x y := ⟨Pi.single 0 1 - x.vec - y.vec, -x.mat - y.mat⟩
  op_comm x y := AffMatrix.ext
    (by dsimp only; rw [sub_sub, add_comm x.vec y.vec, ← sub_sub]) (by dsimp only; abel)
  op_op_left _ _ := AffMatrix.ext (by dsimp only; abel) (by dsimp only; abel)
  op_entropic _ _ _ _ := AffMatrix.ext (by dsimp only; abel) (by dsimp only; abel)

@[simp, grind =]
theorem vec_op {n : ℕ} [NeZero n] (x y : AffMatrix n ℤ) :
    (x ⋆ y).vec = Pi.single 0 1 - x.vec - y.vec := rfl

@[simp, grind =]
theorem mat_op {n : ℕ} [NeZero n] (x y : AffMatrix n ℤ) : (x ⋆ y).mat = -x.mat - y.mat := rfl

/-- Right distributivity holds on all of `Aff_n(ℤ)` for the repaired `⋆` and `*`. -/
theorem right_distrib_op {n : ℕ} [NeZero n] (x y z : AffMatrix n ℤ) :
    (x ⋆ y) * z = (x * z) ⋆ (y * z) := AffMatrix.ext
  (by simp only [vec_mul, vec_op, mat_op, Matrix.sub_mulVec, Matrix.neg_mulVec]; abel)
  (by simp only [mat_mul, mat_op, Matrix.sub_mul, Matrix.neg_mul])

end AffMatrix

/-- Predicate characterizing **elliptic matrices** `(u, A) ∈ Aff_n(ℤ)`: `A e₁ = e₁ - 3 u`. -/
def IsEllMatrix {n : ℕ} [NeZero n] (M : AffMatrix n ℤ) : Prop :=
  M.mat *ᵥ Pi.single 0 1 = Pi.single 0 1 - 3 • M.vec

/-- Entrywise characterization of `IsEllMatrix`: `a₀₀ = 1 - 3 u₀` and `a_{k,0} = -3 u_k` for
`k ≠ 0` (0-indexed form of `a₁₁ = 1 - 3 u₁` and `a_{k1} = -3 u_k`, `2 ≤ k ≤ n`). -/
theorem isEllMatrix_iff_entries {n : ℕ} [NeZero n] (M : AffMatrix n ℤ) :
    IsEllMatrix M ↔
      M.mat 0 0 = 1 - 3 * M.vec 0 ∧ ∀ k : Fin n, k ≠ 0 → M.mat k 0 = -3 * M.vec k := by
  rw [IsEllMatrix, Matrix.mulVec_single_one]
  constructor
  · intro h
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simpa [Matrix.col_apply, zsmul_eq_mul] using congrFun h 0
    · simpa [Matrix.col_apply, Pi.single_apply, hk, zsmul_eq_mul] using congrFun h k
  · rintro ⟨h0, hk⟩
    ext i
    by_cases hi : i = 0
    · subst hi; simpa [Matrix.col_apply, zsmul_eq_mul] using h0
    · simpa [Matrix.col_apply, Pi.single_apply, hi, zsmul_eq_mul] using hk i hi

/-- An **elliptic matrix** in `Ell.Mat_n(ℤ)` is `(u, A) ∈ Aff_n(ℤ)` with `A e₁ = e₁ - 3 u`. -/
@[ext]
structure EllMatrix (n : ℕ) [NeZero n] where
  /-- The underlying affine matrix `(u, A) ∈ Aff_n(ℤ)`. -/
  toAff : AffMatrix n ℤ
  /-- Elliptic matrix condition `A e₁ = e₁ - 3 u`. -/
  compat : IsEllMatrix toAff

namespace EllMatrix

/-- The translation vector `u ∈ ℤ^n` of an elliptic matrix. -/
abbrev vec {n : ℕ} [NeZero n] (M : EllMatrix n) : Fin n → ℤ := M.toAff.vec

/-- The linear matrix `A ∈ Mat_n(ℤ)` of an elliptic matrix. -/
abbrev mat {n : ℕ} [NeZero n] (M : EllMatrix n) : Matrix (Fin n) (Fin n) ℤ := M.toAff.mat

/-- **Section 13.1**: `Ell.Mat_n(ℤ)` forms an elliptic ring under the repaired operation
`(u, A) ⋆ (v, B) = (e₁ - u - v, -A - B)`, composition `(u, A) ∨ₑ (v, B) = (u + Av, AB)`, and
unit `(0, 1)`. -/
instance instEllipticRing (n : ℕ) [NeZero n] : EllipticRing (EllMatrix n) where
  op x y :=
    { toAff := x.toAff ⋆ y.toAff
      compat := by
        rw [IsEllMatrix, AffMatrix.mat_op, AffMatrix.vec_op, Matrix.sub_mulVec,
          Matrix.neg_mulVec, x.compat, y.compat]
        simp only [smul_sub]; abel }
  op_comm x y := EllMatrix.ext (op_comm x.toAff y.toAff)
  op_op_left x y := EllMatrix.ext (op_op_left x.toAff y.toAff)
  op_entropic x y z w := EllMatrix.ext (op_entropic x.toAff y.toAff z.toAff w.toAff)
  emul x y :=
    { toAff := x.toAff * y.toAff
      compat := by
        rw [IsEllMatrix, AffMatrix.mat_mul, AffMatrix.vec_mul, ← Matrix.mulVec_mulVec, y.compat,
          Matrix.mulVec_sub, Matrix.mulVec_smul, x.compat]
        simp only [smul_add]; abel }
  eone :=
    { toAff := 1
      compat := by
        rw [IsEllMatrix, AffMatrix.mat_one, AffMatrix.vec_one, Matrix.one_mulVec, smul_zero,
          sub_zero] }
  left_distrib_op x y z := EllMatrix.ext <| AffMatrix.ext
    (by
      ext i
      have hc : (x.mat *ᵥ Pi.single (0 : Fin n) (1 : ℤ)) i =
          (Pi.single (0 : Fin n) (1 : ℤ) : Fin n → ℤ) i - 3 * x.vec i := by
        simpa [nsmul_eq_mul] using congrFun x.compat i
      simp only [AffMatrix.vec_mul, AffMatrix.vec_op, Matrix.mulVec_sub, Pi.sub_apply,
        Pi.add_apply]
      rw [hc]; ring)
    (by simp only [AffMatrix.mat_mul, AffMatrix.mat_op, Matrix.mul_sub, Matrix.mul_neg])
  right_distrib_op x y z := EllMatrix.ext (AffMatrix.right_distrib_op x.toAff y.toAff z.toAff)
  emul_assoc x y z := EllMatrix.ext (mul_assoc x.toAff y.toAff z.toAff)
  eone_emul x := EllMatrix.ext (one_mul x.toAff)
  emul_eone x := EllMatrix.ext (mul_one x.toAff)

section API

variable {n : ℕ} [NeZero n]

@[simp, grind =] theorem toAff_op (x y : EllMatrix n) : (x ⋆ y).toAff = x.toAff ⋆ y.toAff := rfl

@[simp, grind =]
theorem toAff_emul (x y : EllMatrix n) : (x ∨ₑ y).toAff = x.toAff * y.toAff := rfl

@[simp, grind =] theorem toAff_eone : (EllipticRing.eone : EllMatrix n).toAff = 1 := rfl
@[simp, grind =]
theorem vec_op (x y : EllMatrix n) : (x ⋆ y).vec = Pi.single 0 1 - x.vec - y.vec := rfl
@[simp, grind =] theorem mat_op (x y : EllMatrix n) : (x ⋆ y).mat = -x.mat - y.mat := rfl

@[simp, grind =]
theorem vec_emul (x y : EllMatrix n) : (x ∨ₑ y).vec = x.vec + x.mat *ᵥ y.vec := by
  simp only [vec, toAff_emul, AffMatrix.vec_mul]

@[simp, grind =]
theorem mat_emul (x y : EllMatrix n) : (x ∨ₑ y).mat = x.mat * y.mat := by
  simp only [mat, toAff_emul, AffMatrix.mat_mul]

@[simp, grind =] theorem vec_eone : (EllipticRing.eone : EllMatrix n).vec = 0 := rfl
@[simp, grind =] theorem mat_eone : (EllipticRing.eone : EllMatrix n).mat = 1 := rfl

/-- Entrywise compatibility conditions of an elliptic matrix: `a₀₀ = 1 - 3 u₀` and
`a_{k,0} = -3 u_k` for `k ≠ 0`. -/
theorem compat_entries (M : EllMatrix n) :
    M.mat 0 0 = 1 - 3 * M.vec 0 ∧ ∀ k : Fin n, k ≠ 0 → M.mat k 0 = -3 * M.vec k :=
  (isEllMatrix_iff_entries M.toAff).mp M.compat

end API

end EllMatrix

private theorem end_shift_e1_mulVec_eq {n : ℕ} [NeZero n]
    (φ : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ))
    (v : Fin n → ℤ) :
    (Matrix.of fun i j ↦ (φ ⟨Pi.single j 1⟩).val i - (φ ⟨0⟩).val i) *ᵥ v =
      (φ ⟨v⟩).val - (φ ⟨0⟩).val := by
  let f₁ : (Fin n → ℤ) →+ (Fin n → ℤ) :=
    AddMonoidHom.mk' (fun x ↦ (φ ⟨x⟩).val - (φ ⟨0⟩).val) (Shift.hom_linear_add φ)
  have hf : f₁ v = ∑ j : Fin n, v j • f₁ (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_zsmul f₁ (v j) (Pi.single j 1)
  ext i
  change (∑ j : Fin n, ((φ ⟨Pi.single j 1⟩).val i - (φ ⟨0⟩).val i) * v j) = (f₁ v) i
  rw [hf, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ (v j)

/-- **Section 13.1**: Explicit elliptic ring isomorphism between `Ell.Mat_n(ℤ)` and
`End(_{e₁} ℤ^n)`. -/
def ellMatrixEquivEnd (n : ℕ) [NeZero n] :
    EllMatrix n ≃ₑᵣ (Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ
      Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ)) where
  toFun M :=
    { toFun x := ⟨M.vec + M.mat *ᵥ x.val⟩
      map_op' x y := Shift.ext <| by
        ext i
        have hc : (M.mat *ᵥ Pi.single (0 : Fin n) (1 : ℤ)) i =
            (Pi.single (0 : Fin n) (1 : ℤ) : Fin n → ℤ) i - 3 * M.vec i := by
          simpa [nsmul_eq_mul] using congrFun M.compat i
        simp only [Shift.op_val, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply]
        rw [hc]; ring }
  invFun φ :=
    let u : Fin n → ℤ := (φ ⟨0⟩).val
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ (φ ⟨Pi.single j 1⟩).val i - u i
    { toAff := ⟨u, A⟩
      compat := by
        rw [IsEllMatrix, end_shift_e1_mulVec_eq φ (Pi.single 0 1)]
        exact eq_sub_of_add_eq' (Shift.hom_compat φ) }
  left_inv M := by
    apply EllMatrix.ext; apply AffMatrix.ext
    · change M.vec + M.mat *ᵥ 0 = M.vec; simp [Matrix.mulVec_zero]
    · ext i j; change (M.vec + M.mat *ᵥ Pi.single j 1) i - (M.vec + M.mat *ᵥ 0) i = M.mat i j
      simp [Matrix.col_apply]
  right_inv φ := by
    apply EllipticGroup.Hom.ext; funext ⟨v⟩; apply Shift.ext; funext i
    have hv := congrFun (end_shift_e1_mulVec_eq φ v) i
    change (φ ⟨0⟩).val i +
      ((Matrix.of fun r c ↦ (φ ⟨Pi.single c 1⟩).val r - (φ ⟨0⟩).val r) *ᵥ v) i = (φ ⟨v⟩).val i
    rw [hv]; simp
  map_op' M₁ M₂ := by
    apply EllipticGroup.Hom.ext; funext ⟨v⟩; apply Shift.ext; funext i
    change ((M₁ ⋆ M₂).vec + (M₁ ⋆ M₂).mat *ᵥ v) i =
      ((Pi.single (0 : Fin n) (1 : ℤ) : Fin n → ℤ) -
        (M₁.vec + M₁.mat *ᵥ v) - (M₂.vec + M₂.mat *ᵥ v)) i
    simp only [EllMatrix.vec_op, EllMatrix.mat_op, Matrix.sub_mulVec, Matrix.neg_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    abel
  map_emul' M₁ M₂ := by
    apply EllipticGroup.Hom.ext; funext ⟨v⟩; apply Shift.ext; funext i
    change ((M₁ ∨ₑ M₂).vec + (M₁ ∨ₑ M₂).mat *ᵥ v) i =
      (M₁.vec + M₁.mat *ᵥ (M₂.vec + M₂.mat *ᵥ v)) i
    simp only [EllMatrix.vec_emul, EllMatrix.mat_emul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      add_assoc]
  map_eone' := by
    apply EllipticGroup.Hom.ext; funext ⟨v⟩; apply Shift.ext; funext i
    change ((EllipticRing.eone : EllMatrix n).vec +
      (EllipticRing.eone : EllMatrix n).mat *ᵥ v) i = v i
    simp [Matrix.one_mulVec]

@[simp, grind =]
theorem ellMatrixEquivEnd_apply {n : ℕ} [NeZero n] (M : EllMatrix n)
    (x : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ)) :
    (ellMatrixEquivEnd n M x).val = M.vec + M.mat *ᵥ x.val := by
  simp only [ellMatrixEquivEnd]; rfl

@[simp, grind =]
theorem ellMatrixEquivEnd_symm_vec {n : ℕ} [NeZero n]
    (φ : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ)) :
    ((ellMatrixEquivEnd n).symm φ).vec = (φ ⟨0⟩).val := by simp only [ellMatrixEquivEnd]; rfl

@[simp, grind =]
theorem ellMatrixEquivEnd_symm_mat {n : ℕ} [NeZero n]
    (φ : Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ) →ₑ Shift (Pi.single 0 (1 : ℤ) : Fin n → ℤ))
    (i j : Fin n) :
    ((ellMatrixEquivEnd n).symm φ).mat i j = (φ ⟨Pi.single j 1⟩).val i - (φ ⟨0⟩).val i := by
  simp only [ellMatrixEquivEnd]; rfl

/-! ### Source Discrepancy Counterexamples for `Aff_n(ℤ)` and `Ell.Mat_n(ℤ)` -/

namespace AffMatrix

/-- The literal composition formula `(v, A) ∘_lit (w, B) = (v + A v, A B)` in Section 13.1
(a typo for `(v + A w, A B)`). -/
def literalComp {n : ℕ} {R : Type*} [Ring R] (x y : AffMatrix n R) : AffMatrix n R :=
  ⟨x.vec + x.mat *ᵥ x.vec, x.mat * y.mat⟩

/-- Counterexample showing `literalComp` fails the right unit law at `(e₁, 1) ∘_lit (0, 1)`. -/
theorem literalComp_ne_self_one :
    literalComp (⟨Pi.single 0 (1 : ℤ), 1⟩ : AffMatrix 2 ℤ) 1 ≠ ⟨Pi.single 0 1, 1⟩ := by
  intro h
  have h0 := congrFun (congrArg AffMatrix.vec h) 0
  simp [literalComp] at h0

/-- Counterexample showing `literalComp` fails associativity on `Aff_2(ℤ)`. -/
theorem literalComp_not_assoc :
    ∃ x y z : AffMatrix 2 ℤ,
      literalComp (literalComp x y) z ≠ literalComp x (literalComp y z) := by
  refine ⟨⟨Pi.single 0 1, 1⟩, 1, 1, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg AffMatrix.vec h) 0
  simp [literalComp] at h0

/-- The literal top-row-shifted operation on `Aff_n(ℤ)` corresponding to `(n + 1)` copies of
`_{e₁} ℤ^n` (`1 - a_{1j} - b_{1j}` on row `0`, `-a_{ij} - b_{ij}` on rows `i ≠ 0`). -/
def literalOp (n : ℕ) [NeZero n] (x y : AffMatrix n ℤ) : AffMatrix n ℤ :=
  ⟨Pi.single 0 1 - x.vec - y.vec,
    Matrix.of fun i j ↦ if i = 0 then 1 - x.mat i j - y.mat i j else -x.mat i j - y.mat i j⟩

/-- The unit `(0, 1)` is an elliptic matrix. -/
theorem one_isEllMatrix (n : ℕ) [NeZero n] : IsEllMatrix (1 : AffMatrix n ℤ) := by
  rw [IsEllMatrix, mat_one, vec_one, Matrix.one_mulVec, smul_zero, sub_zero]

/-- Counterexample (`n = 2`): `(0, 1) ⋆_lit (0, 1)` has `(0, 0)`-entry `-1` while
`(e₁ - 3 • u) 0 = -2`, so `Ell.Mat₂(ℤ)` is not closed under `literalOp`. -/
theorem literalOp_one_one_not_isEllMatrix :
    ¬ IsEllMatrix (literalOp 2 (1 : AffMatrix 2 ℤ) 1) := by
  intro h
  have h00 := ((isEllMatrix_iff_entries _).mp h).1
  have hl : (literalOp 2 (1 : AffMatrix 2 ℤ) 1).mat 0 0 = -1 := by simp [literalOp]
  have hr : 1 - 3 * (literalOp 2 (1 : AffMatrix 2 ℤ) 1).vec 0 = -2 := by simp [literalOp]
  rw [hl, hr] at h00
  omega

/-- Counterexample (`n = 2`): `literalOp` fails right distributivity even when all three inputs
are elliptic matrices. -/
theorem literalOp_not_right_distrib :
    ∃ x y z : AffMatrix 2 ℤ, IsEllMatrix x ∧ IsEllMatrix y ∧ IsEllMatrix z ∧
      literalOp 2 x y * z ≠ literalOp 2 (x * z) (y * z) := by
  let zMat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-2, 0], ![0, 0]]
  let z : AffMatrix 2 ℤ := ⟨Pi.single 0 1, zMat⟩
  have hz : IsEllMatrix z := by
    rw [isEllMatrix_iff_entries]
    refine ⟨by decide, fun k hk ↦ ?_⟩
    fin_cases k
    · exact absurd rfl hk
    · decide
  refine ⟨1, 1, z, one_isEllMatrix 2, one_isEllMatrix 2, hz, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : AffMatrix 2 ℤ ↦ M.mat 0 0) h
  have hl : ((literalOp 2 (1 : AffMatrix 2 ℤ) 1) * z).mat 0 0 = 2 := by
    simp [literalOp, z, zMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : (literalOp 2 ((1 : AffMatrix 2 ℤ) * z) ((1 : AffMatrix 2 ℤ) * z)).mat 0 0 = 5 := by
    simp [literalOp, z, zMat]
  rw [hl, hr] at h00
  omega

end AffMatrix

end EllipticGroup

end Papers.arxiv_2201_05553
