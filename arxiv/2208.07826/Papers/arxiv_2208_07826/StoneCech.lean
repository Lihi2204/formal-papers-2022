module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Papers.arxiv_2208_07826.CompletelySeparated

/-!
# A Set-Theoretic Stone-Čech Theorem

This module formalizes Section 6 of Iosif Petrakis, *Sets completely
separated by functions in Bishop Set Theory* (`arXiv:2208.07826`): the category
`\mathbf{FunSpace}` of function spaces and affine maps, the set-theoretic
Stone-Čech reflection `\rho_F \mathbf{X}` and its universal property,
idempotence `\rho(\mathrm{Emb}(\mathbf{X})) \cong \mathbf{X}` on `\mathbf{SetComplSep}`, the
adjunction `\rho \dashv \mathrm{Emb}` and binary product preservation, the compiling errata
refuting global `\mathrm{Emb} \dashv \rho` (both with empty and with inhabited constant function
sets), and the repaired bilateral adjunction on separating function spaces `SepFunctionSpace`.

## Main declarations

- `FunctionSpace`, `FunctionSpace.AffineFun`, `FunctionSpace.Hom`,
  `FunctionSpace.instCategory`, `FunctionSpace.prod`, `FunctionSpace.prodIsLimit`: function
  spaces, affine maps, and categorical binary products in `\mathbf{FunSpace}`.
- `stoneCechFunSet`, `stoneCechObj`, `tauMap`, `tauStarFun`, `rhoSetFun`, `tauStarRhoSetIso`,
  `stoneCechFunSet_isStronglyExtensional`, `rhoLift`, `rhoLift_comp`, `rhoLift_unique`: the
  Stone-Čech reflection `\rho_F \mathbf{X}` and universal property.
- `stoneCechComplSepIso`: idempotence `\rho(\mathrm{Emb}(\mathbf{X})) \cong \mathbf{X}` for
  every completely separated set `\mathbf{X}` (`main.tex:2786`).
- `rhoFunctor`, `embFunctor`, `rhoEmbAdjunction`, `stoneCechProdIso`: `\rho \dashv \mathrm{Emb}`
  and `\rho_{F \otimes G}(\mathbf{X} \times \mathbf{Y}) \cong \rho_F(\mathbf{X}) \times
  \rho_G(\mathbf{Y})`.
- `not_nonempty_embRhoAdjunction`, `not_isBishopFun_boolTriv_to_bool`,
  `boolConstFunSpace`, `boolConstFunSpace_funSet_nonempty`,
  `not_isBishopFun_boolTriv_to_boolConst`, `not_equiv_hom_emb_rho_boolConst`:
  counterexamples refuting global `\mathrm{Emb} \dashv \rho` in `README.md#formalization-notes`.
- `SepFunctionSpace`, `rhoSepFunctor`, `embSepFunctor`, `embSepRhoSepAdjunction`,
  `rhoSepEmbSepAdjunction`: repaired right-adjointness of `\rho` on separating function spaces.

## Source correspondence

-  (`main.tex:2648-2653, 2888-2889`): `FunctionSpace`,
  `FunctionSpace.AffineFun`, `FunctionSpace.instCategory`, `FunctionSpace.prod`,
  `FunctionSpace.prodIsLimit`.
-  (`main.tex:2661-2775`): `stoneCechObj` (`\rho_F \mathbf{X}`), `tauMap`
  (`\tau_X`), `tauStarFun` (`\tau_X^*`), `rhoSetFun` (`\rho_X`), `tauStarRhoSetIso` (`(i)`),
  `stoneCechFunSet_isStronglyExtensional` (`(i)`), `rhoLift`, `rhoLift_comp`, `rhoLift_unique`
  (`(ii)`).
- `main.tex:2786`: `stoneCechComplSepIso`, `stoneCechRealIso`.
-  (`main.tex:2789-2890`): `rhoFunctor`, `embFunctor`, `rhoEmbAdjunction`,
  `stoneCechProdIso`, `not_nonempty_embRhoAdjunction`, `not_isBishopFun_boolTriv_to_bool`,
  `not_isBishopFun_boolTriv_to_boolConst`, `not_equiv_hom_emb_rho_boolConst`, `SepFunctionSpace`,
  `embSepRhoSepAdjunction`.

## Formalization Notes

- Proposition 6.3 (, `main.tex:2822, 2829-2882`): the second claim that
  `\mathrm{Emb} \dashv \rho` holds globally fails when `Y` is not separating: for
  `X = (\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})` and `Y = (\mathrm{Bool}, =; \emptyset)`,
  `\mathrm{Hom}_{\mathbf{FunSpace}}(\mathrm{Emb}(X), Y)` has at least two morphisms while
  `\mathrm{Hom}_{\mathbf{SetAffine}}(X, \rho(Y))` is a subsingleton, refuting any adjunction
  (`not_nonempty_embRhoAdjunction`), and the same failure occurs for the inhabited constant
  function space `Y = (\mathrm{Bool}, =; \mathrm{Const}(\mathrm{Bool}))`
  (`not_equiv_hom_emb_rho_boolConst`); moreover, at `main.tex:2835-2836`,
  `\mathrm{id}_{\mathrm{Bool}}` is affine `boolTrivComplSepSet → \rho(Y)` yet fails equality
  preservation into `(\mathrm{Bool}, =)` (`not_isBishopFun_boolTriv_to_bool`,
  `not_isBishopFun_boolTriv_to_boolConst`). Repaired on the full subcategory `SepFunctionSpace`
  of separating function spaces (`embSepRhoSepAdjunction`).
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. Definition : function spaces and `\mathbf{FunSpace}` -/

/-- A function space `(X, =_X; F)`: a Bishop set equipped with an
extensional subset `F ⊆ \mathbb{F}(X)`. -/
@[ext]
structure FunctionSpace : Type (u + 1) where
  /-- The underlying Bishop set `(X, =_X)`. -/
  toBishopSet : BishopSet.{u}
  /-- The extensional subset `F ⊆ \mathbb{F}(X)`. -/
  funSet : RealFunSet toBishopSet

/-- Coercion from a `FunctionSpace` to its underlying carrier type. -/
instance : CoeSort FunctionSpace.{u} (Type u) := ⟨fun X ↦ X.toBishopSet⟩

/-- The `Setoid` equality relation carried by a `FunctionSpace`. -/
instance (X : FunctionSpace.{u}) : Setoid X := X.toBishopSet.setoid

/-- Canonical `FunctionSpace` underlying a completely separated set. -/
def ComplSepSet.toFunctionSpace (X : ComplSepSet.{u}) : FunctionSpace.{u} where
  toBishopSet := X.toIneqSet.toBishopSet
  funSet := X.sepSet

namespace FunctionSpace

/-- Affinity of a Bishop function between function spaces: `∀ g ∈ G, g ∘ h ∈ F`. -/
def IsAffine {X : FunctionSpace.{u}} {Y : FunctionSpace.{v}}
    (h : BishopFun X.toBishopSet Y.toBishopSet) : Prop :=
  ∀ g ∈ Y.funSet, g.comp h ∈ X.funSet

@[simp]
lemma isAffine_iff {X : FunctionSpace.{u}} {Y : FunctionSpace.{v}}
    (h : BishopFun X.toBishopSet Y.toBishopSet) :
    IsAffine h ↔ ∀ g ∈ Y.funSet, g.comp h ∈ X.funSet := Iff.rfl

/-- An affine map `(X, =_X; F) → (Y, =_Y; G)` between function spaces. -/
@[ext]
structure AffineFun (X : FunctionSpace.{u}) (Y : FunctionSpace.{v}) : Type (max u v) where
  /-- The underlying equality-preserving function. -/
  toBishopFun : BishopFun X.toBishopSet Y.toBishopSet
  /-- Pullback property `∀ g ∈ G, g ∘ h ∈ F`. -/
  affine' : ∀ g ∈ Y.funSet, g.comp toBishopFun ∈ X.funSet

/-- Coercion and extensionality of `FunctionSpace.AffineFun` as a `FunLike` map. -/
instance {X : FunctionSpace.{u}} {Y : FunctionSpace.{v}} :
    FunLike (AffineFun X Y) X.toBishopSet.carrier Y.toBishopSet.carrier where
  coe f := f.toBishopFun
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.ext _ _ (congrFun h)

namespace AffineFun

variable {X : FunctionSpace.{u}} {Y : FunctionSpace.{v}} {Z : FunctionSpace.{w}}

@[simp]
lemma coe_toBishopFun (f : AffineFun X Y) (x : X) : f.toBishopFun x = f x := rfl

lemma map_rel (f : AffineFun X Y) {x x' : X} (h : x ≈ x') : f x ≈ f x' :=
  f.toBishopFun.map_rel h

lemma affine (f : AffineFun X Y) {g : BishopFun Y.toBishopSet BishopSet.real}
    (hg : g ∈ Y.funSet) : g.comp f.toBishopFun ∈ X.funSet :=
  f.affine' g hg

/-- Pointwise setoid on `FunctionSpace.AffineFun X Y`. -/
instance instSetoid : Setoid (AffineFun X Y) :=
  Setoid.comap AffineFun.toBishopFun BishopFun.instSetoid

@[simp]
lemma rel_iff (f g : AffineFun X Y) : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Identity affine map on a function space. -/
def id (X : FunctionSpace.{u}) : AffineFun X X where
  toBishopFun := BishopFun.id X.toBishopSet
  affine' _ hg := hg

@[simp]
lemma id_apply (X : FunctionSpace.{u}) (x : X) : id X x = x := rfl

/-- Composition of affine maps between function spaces. -/
def comp (g : AffineFun Y Z) (f : AffineFun X Y) : AffineFun X Z where
  toBishopFun := g.toBishopFun.comp f.toBishopFun
  affine' k hk := by
    have h1 : k.comp (g.toBishopFun.comp f.toBishopFun) =
        (k.comp g.toBishopFun).comp f.toBishopFun := rfl
    rw [h1]
    exact f.affine (g.affine hk)

@[simp]
lemma comp_apply (g : AffineFun Y Z) (f : AffineFun X Y) (x : X) :
    g.comp f x = g (f x) := rfl

end AffineFun

/-- Morphisms in `\mathbf{FunSpace}`: affine maps modulo pointwise equivalence. -/
abbrev Hom (X Y : FunctionSpace.{u}) : Type u :=
  Quotient (AffineFun.instSetoid (X := X) (Y := Y))

namespace Hom

/-- Quotient representative of a `FunctionSpace.AffineFun`. -/
def mk {X Y : FunctionSpace.{u}} (f : AffineFun X Y) : Hom X Y :=
  Quotient.mk AffineFun.instSetoid f

@[simp]
lemma mk_eq_mk {X Y : FunctionSpace.{u}} (f g : AffineFun X Y) :
    mk f = mk g ↔ ∀ x : X, f x ≈ g x :=
  Quotient.eq (r := AffineFun.instSetoid)

/-- Composition of `FunctionSpace.Hom` morphisms. -/
def comp {X Y Z : FunctionSpace.{u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.liftOn₂ f g (fun f' g' ↦ mk (g'.comp f')) fun f₁ _g₁ _f₂ g₂ hf hg ↦
    Quotient.sound fun x ↦ Setoid.trans (hg (f₁ x)) (g₂.map_rel (hf x))

@[simp]
lemma comp_mk {X Y Z : FunctionSpace.{u}} (f : AffineFun X Y) (g : AffineFun Y Z) :
    comp (mk f) (mk g) = mk (g.comp f) := rfl

end Hom

/-- The category `\mathbf{FunSpace}` of function spaces and affine maps. -/
instance instCategory : CategoryTheory.Category.{u, u + 1} FunctionSpace.{u} where
  Hom := Hom
  id X := Hom.mk (AffineFun.id X)
  comp := Hom.comp
  id_comp f := Quotient.inductionOn f fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ rfl

/-- Tensor function set `F \otimes G` on `X × Y` (`main.tex:2888-2889`). -/
def tensorProd (X : FunctionSpace.{u}) (Y : FunctionSpace.{v}) :
    RealFunSet (X.toBishopSet.prod Y.toBishopSet) :=
  RealFunSet.ofSet
    {h | (∃ f ∈ X.funSet, h = f.comp (BishopFun.fst _ _)) ∨
      (∃ g ∈ Y.funSet, h = g.comp (BishopFun.snd _ _))}

@[simp]
lemma mem_tensorProd {X : FunctionSpace.{u}} {Y : FunctionSpace.{v}}
    {h : BishopFun (X.toBishopSet.prod Y.toBishopSet) BishopSet.real} :
    h ∈ tensorProd X Y ↔
      (∃ f ∈ X.funSet, h = f.comp (BishopFun.fst _ _)) ∨
        (∃ g ∈ Y.funSet, h = g.comp (BishopFun.snd _ _)) := Iff.rfl

/-- Product function space `(X × Y, =_{X × Y}; F \otimes G)` (`main.tex:2888-2889`). -/
def prod (X : FunctionSpace.{u}) (Y : FunctionSpace.{v}) : FunctionSpace.{max u v} where
  toBishopSet := X.toBishopSet.prod Y.toBishopSet
  funSet := tensorProd X Y

/-- First projection `(X × Y; F \otimes G) → (X; F)` in `\mathbf{FunSpace}`. -/
def affineFst (X : FunctionSpace.{u}) (Y : FunctionSpace.{v}) : AffineFun (prod X Y) X where
  toBishopFun := BishopFun.fst X.toBishopSet Y.toBishopSet
  affine' f hf := Or.inl ⟨f, hf, rfl⟩

/-- Second projection `(X × Y; F \otimes G) → (Y; G)` in `\mathbf{FunSpace}`. -/
def affineSnd (X : FunctionSpace.{u}) (Y : FunctionSpace.{v}) : AffineFun (prod X Y) Y where
  toBishopFun := BishopFun.snd X.toBishopSet Y.toBishopSet
  affine' g hg := Or.inr ⟨g, hg, rfl⟩

/-- Categorical binary product universal property for `prod` in `\mathbf{FunSpace}`
(`main.tex:2888-2889`). -/
def prodIsLimit (X Y : FunctionSpace.{u}) :
    CategoryTheory.Limits.IsLimit
      (CategoryTheory.Limits.BinaryFan.mk
        (P := prod X Y) (Hom.mk (affineFst X Y)) (Hom.mk (affineSnd X Y))) := by
  refine CategoryTheory.Limits.BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ Quotient.liftOn₂ f g
      (fun f' g' ↦ Hom.mk
        { toBishopFun :=
            { toFun := fun t ↦ (f' t, g' t)
              map_rel' := fun _ _ ht ↦ ⟨f'.map_rel ht, g'.map_rel ht⟩ }
          affine' := fun h hh ↦ by
            rcases hh with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
            · exact f'.affine hk
            · exact g'.affine hk })
      (fun f₁ _g₁ _f₂ g₂ hf hg ↦ Quotient.sound fun t ↦ ⟨hf t, hg t⟩))
    (fun {T} f g ↦ by
      induction f using Quotient.inductionOn with | _ f' =>
      induction g using Quotient.inductionOn with | _ g' =>
      exact Quotient.sound fun t ↦ Setoid.refl _)
    (fun {T} f g ↦ by
      induction f using Quotient.inductionOn with | _ f' =>
      induction g using Quotient.inductionOn with | _ g' =>
      exact Quotient.sound fun t ↦ Setoid.refl _)
    (fun {T} f g m hm₁ hm₂ ↦ by
      induction f using Quotient.inductionOn with | _ f' =>
      induction g using Quotient.inductionOn with | _ g' =>
      induction m using Quotient.inductionOn with | _ m' =>
      have h1 : ∀ t, (m' t).1 ≈ f' t := Quotient.exact hm₁
      have h2 : ∀ t, (m' t).2 ≈ g' t := Quotient.exact hm₂
      exact Quotient.sound fun t ↦ ⟨h1 t, h2 t⟩)

end FunctionSpace

/-! ### 2. Theorem : Stone-Čech theorem for function spaces -/

section StoneCechTheorem

/-- Canonical function `\tau_X : X → (X, =_{(X, F)})` given by the identity rule
(`(i)`). -/
def tauMap (X : FunctionSpace.{u}) :
    BishopFun X.toBishopSet (bishopSetInducedBy X.toBishopSet X.funSet) where
  toFun := id
  map_rel' _ _ h := inducedEq_of_rel X.funSet h

@[simp]
lemma tauMap_apply (X : FunctionSpace.{u}) (x : X) : tauMap X x = x := rfl

/-- The Stone-Čech separating set `\rho F := \{f : (X, =_F) → ℝ \mid f \circ \tau_X ∈ F\}`
(`(i)`). -/
def stoneCechFunSet (X : FunctionSpace.{u}) :
    RealFunSet (bishopSetInducedBy X.toBishopSet X.funSet) :=
  RealFunSet.ofSet {f | f.comp (tauMap X) ∈ X.funSet}

@[simp]
lemma mem_stoneCechFunSet (X : FunctionSpace.{u})
    (f : BishopFun (bishopSetInducedBy X.toBishopSet X.funSet) BishopSet.real) :
    f ∈ stoneCechFunSet X ↔ f.comp (tauMap X) ∈ X.funSet := Iff.rfl

/-- Lift an element `f ∈ F` to `(X, =_{(X, F)}) → ℝ` (`(i)`). -/
def liftToStoneCech {X : FunctionSpace.{u}}
    (f : BishopFun X.toBishopSet BishopSet.real) (hf : f ∈ X.funSet) :
    BishopFun (bishopSetInducedBy X.toBishopSet X.funSet) BishopSet.real where
  toFun := f
  map_rel' _ _ h := h f hf

/-- Theorem `(i)`: the completely separated reflection
`\rho_F \mathbf{X} := (X, =_{(X, F)}, \neq_{(X, F)}; \rho F)`. -/
def stoneCechObj (X : FunctionSpace.{u}) : ComplSepSet.{u} where
  toIneqSet := IneqSet.inducedByInduced X.toBishopSet (Y := IneqSet.real) X.funSet
  sepSet := stoneCechFunSet X
  ne_iff_induced' x x' := by
    constructor
    · rintro ⟨f, hf, hne⟩
      exact ⟨liftToStoneCech f hf, hf, hne⟩
    · rintro ⟨f, hf, hne⟩
      exact ⟨f.comp (tauMap X), hf, hne⟩
  tight_induced' x x' heq f hf :=
    heq (liftToStoneCech f hf) hf

@[simp]
lemma stoneCechObj_rel_iff (X : FunctionSpace.{u}) (x x' : stoneCechObj X) :
    x ≈ x' ↔ inducedEq X.toBishopSet X.funSet x x' := Iff.rfl

@[simp]
lemma stoneCechObj_ne_iff (X : FunctionSpace.{u}) (x x' : stoneCechObj X) :
    (stoneCechObj X).toIneqSet.ne x x' ↔
      inducedNe X.toBishopSet (Y := IneqSet.real) X.funSet x x' := Iff.rfl

/-- Pullback map `\tau_X^* : \rho F → F`, `g ↦ g \circ \tau_X` (`(i)`). -/
def tauStarFun (X : FunctionSpace.{u}) :
    BishopFun
      ((stoneCechFunSet X).asIneqSet _ IneqSet.real).toBishopSet
      (X.funSet.asIneqSet X.toBishopSet IneqSet.real).toBishopSet where
  toFun g := ⟨g.1.comp (tauMap X), g.2⟩
  map_rel' _ _ h x := h x

/-- Canonical inclusion `\rho_X : F → \rho F`, `f ↦ f` (`(i)`). -/
def rhoSetFun (X : FunctionSpace.{u}) :
    BishopFun
      (X.funSet.asIneqSet X.toBishopSet IneqSet.real).toBishopSet
      ((stoneCechFunSet X).asIneqSet _ IneqSet.real).toBishopSet where
  toFun f := ⟨liftToStoneCech f.1 f.2, f.2⟩
  map_rel' _ _ h x := h x

/-- Theorem `(i)`: `(\tau_X^*, \rho_X)` witnesses `F =_{\mathbb{V}_0} \rho F`
(left inverse). -/
lemma rhoSetFun_tauStarFun (X : FunctionSpace.{u})
    (g : (stoneCechFunSet X).asIneqSet _ IneqSet.real) :
    rhoSetFun X (tauStarFun X g) ≈ g :=
  fun _ ↦ rfl

/-- Theorem `(i)`: `(\tau_X^*, \rho_X)` witnesses `F =_{\mathbb{V}_0} \rho F`
(right inverse). -/
lemma tauStarFun_rhoSetFun (X : FunctionSpace.{u})
    (f : X.funSet.asIneqSet X.toBishopSet IneqSet.real) :
    tauStarFun X (rhoSetFun X f) ≈ f :=
  fun _ ↦ rfl

/-- Bundled isomorphism `\rho F \cong F` in `\mathbf{Set}` witnessing `(\tau_X^*, \rho_X)`. -/
def tauStarRhoSetIso (X : FunctionSpace.{u}) :
    ((stoneCechFunSet X).asIneqSet _ IneqSet.real).toBishopSet ≅
      (X.funSet.asIneqSet X.toBishopSet IneqSet.real).toBishopSet where
  hom := BishopHom.mk (tauStarFun X)
  inv := BishopHom.mk (rhoSetFun X)
  hom_inv_id := Quotient.sound fun g ↦ rhoSetFun_tauStarFun X g
  inv_hom_id := Quotient.sound fun f ↦ tauStarFun_rhoSetFun X f

/-- Theorem `(i)`: every `f ∈ \rho F` is strongly extensional on
`\rho_F \mathbf{X}`. -/
theorem stoneCechFunSet_isStronglyExtensional (X : FunctionSpace.{u})
    {f : BishopFun (stoneCechObj X).toIneqSet.toBishopSet BishopSet.real}
    (hf : f ∈ stoneCechFunSet X) :
    IsStronglyExtensional (X := (stoneCechObj X).toIneqSet) (Y := IneqSet.real) f :=
  (stoneCechObj X).sepFun_isStronglyExtensional hf

/-- Theorem `(ii)`: universal affine lift `\rho h : \rho_F \mathbf{X} → \mathbf{Y}`
associated to an affine map `h : (X, =_X; F) → (Y, =_Y; G)`. -/
def rhoLift {X : FunctionSpace.{u}} {Y : ComplSepSet.{v}}
    (h : FunctionSpace.AffineFun X Y.toFunctionSpace) :
    AffineFun (stoneCechObj X) Y where
  toBishopFun :=
    { toFun := h
      map_rel' := fun _ _ hxx' ↦ Y.isSeparating fun g hg ↦ hxx' (g.comp h.toBishopFun)
        (h.affine hg) }
  affine' _ hg := h.affine hg

@[simp]
lemma rhoLift_apply {X : FunctionSpace.{u}} {Y : ComplSepSet.{v}}
    (h : FunctionSpace.AffineFun X Y.toFunctionSpace) (x : X) :
    rhoLift h x = h x := rfl

/-- Commutativity of `\rho h \circ \tau_X = h` (`(ii)`). -/
theorem rhoLift_comp {X : FunctionSpace.{u}} {Y : ComplSepSet.{v}}
    (h : FunctionSpace.AffineFun X Y.toFunctionSpace) :
    (rhoLift h).toBishopFun.comp (tauMap X) = h.toBishopFun := rfl

/-- Uniqueness of `\rho h` in `\mathbf{SetAffine}` (`(ii)`). -/
theorem rhoLift_unique {X : FunctionSpace.{u}} {Y : ComplSepSet.{v}}
    (h : FunctionSpace.AffineFun X Y.toFunctionSpace) (k : AffineFun (stoneCechObj X) Y)
    (hk : k.toBishopFun.comp (tauMap X) ≈ h.toBishopFun) :
    k ≈ rhoLift h :=
  fun x ↦ hk x

end StoneCechTheorem

/-! ### 3. Proposition : functors `\rho`, `\mathrm{Emb}`, adjunction, erratum -/

/-- Canonical affine map `\tau_X : X → \mathrm{Emb}(\rho_F \mathbf{X})` in `\mathbf{FunSpace}`. -/
def tauAffine (X : FunctionSpace.{u}) :
    FunctionSpace.AffineFun X (stoneCechObj X).toFunctionSpace where
  toBishopFun := tauMap X
  affine' _ hg := hg

/-- The Stone-Čech reflection functor `\rho : \mathbf{FunSpace} → \mathbf{SetAffine}`. -/
def rhoFunctor : CategoryTheory.Functor FunctionSpace.{u} AffineSet.{u} where
  obj X := AffineSet.mk (stoneCechObj X)
  map h := Quotient.liftOn h
    (fun h' ↦ AffineHom.mk (rhoLift ((tauAffine _).comp h')))
    (fun _ _ hr ↦ Quotient.sound fun x ↦ inducedEq_of_rel _ (hr x))
  map_id _ := Quotient.sound fun _ ↦ Setoid.refl _
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _

/-- The embedding functor `\mathrm{Emb} : \mathbf{SetAffine} → \mathbf{FunSpace}`. -/
def embFunctor : CategoryTheory.Functor AffineSet.{u} FunctionSpace.{u} where
  obj X := X.toComplSepSet.toFunctionSpace
  map h := Quotient.liftOn h
    (fun h' ↦ FunctionSpace.Hom.mk ⟨h'.toBishopFun, h'.affine'⟩)
    (fun _ _ hr ↦ Quotient.sound hr)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ rfl

/-- Idempotence of the Stone-Čech reflection on `\mathbf{SetComplSep}` (`main.tex:2786`):
if `\mathbf{X}` is completely separated, `\rho(\mathrm{Emb}(\mathbf{X})) \cong \mathbf{X}` in
`\mathbf{SetAffine}`. -/
def stoneCechComplSepIso (X : ComplSepSet.{u}) :
    rhoFunctor.obj X.toFunctionSpace ≅ AffineSet.mk X where
  hom := (AffineHom.mk (rhoLift (FunctionSpace.AffineFun.id X.toFunctionSpace)) :
    AffineHom (stoneCechObj X.toFunctionSpace) X)
  inv := (AffineHom.mk
    { toBishopFun := tauMap X.toFunctionSpace
      affine' := fun _ hg ↦ hg } :
    AffineHom X (stoneCechObj X.toFunctionSpace))
  hom_inv_id := Quotient.sound fun x ↦ Setoid.refl x
  inv_hom_id := Quotient.sound fun x ↦ Setoid.refl x

/-- Proposition  (part 1): `\rho` is left adjoint to `\mathrm{Emb}`. -/
def rhoEmbAdjunction : rhoFunctor.{u} ⊣ embFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun (k : AffineHom (stoneCechObj X) Y.toComplSepSet) ↦
            Quotient.liftOn k
              (fun k' ↦ FunctionSpace.Hom.mk
                { toBishopFun := k'.toBishopFun.comp (tauMap X)
                  affine' := fun _ hg ↦ k'.affine hg })
              (fun _ _ hk ↦ Quotient.sound fun x ↦ hk x)
          invFun := fun (h : FunctionSpace.Hom X Y.toComplSepSet.toFunctionSpace) ↦
            Quotient.liftOn h
              (fun h' ↦ AffineHom.mk (rhoLift h'))
              (fun _ _ hh ↦ Quotient.sound fun x ↦ hh x)
          left_inv := fun (k : AffineHom (stoneCechObj X) Y.toComplSepSet) ↦
            Quotient.inductionOn k fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
          right_inv := fun (h : FunctionSpace.Hom X Y.toComplSepSet.toFunctionSpace) ↦
            Quotient.inductionOn h fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _ }
      homEquiv_naturality_left_symm := fun f g ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
      homEquiv_naturality_right := fun f g ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _ }

/-- Concrete formula `main.tex:2888-2890`: `\rho_{F \otimes G}(\mathbf{X} \times \mathbf{Y})
\cong \rho_F(\mathbf{X}) \times \rho_G(\mathbf{Y})` in `\mathbf{SetAffine}`. -/
def stoneCechProdIso (X Y : FunctionSpace.{u}) :
    rhoFunctor.obj (X.prod Y) ≅
      AffineSet.mk ((stoneCechObj X).prod (stoneCechObj Y)) where
  hom := AffineHom.mk
    ({ toBishopFun :=
         { toFun := fun p ↦ p
           map_rel' := fun _ _ hpq ↦
             ⟨fun f hf ↦ hpq (f.comp (BishopFun.fst _ _)) (Or.inl ⟨f, hf, rfl⟩),
              fun g hg ↦ hpq (g.comp (BishopFun.snd _ _)) (Or.inr ⟨g, hg, rfl⟩)⟩ }
       affine' := fun h hh ↦ by
         rcases hh with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
         · exact Or.inl ⟨f.comp (tauMap X), hf, rfl⟩
         · exact Or.inr ⟨g.comp (tauMap Y), hg, rfl⟩ } :
      AffineFun (stoneCechObj (X.prod Y)) ((stoneCechObj X).prod (stoneCechObj Y)))
  inv := AffineHom.mk
    ({ toBishopFun :=
         { toFun := fun p ↦ p
           map_rel' := fun _ _ hpq h hh ↦ by
             rcases hh with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
             · exact hpq.1 f hf
             · exact hpq.2 g hg }
       affine' := fun h hh ↦ by
         rcases hh with ⟨f, hf, hEq⟩ | ⟨g, hg, hEq⟩
         · exact Or.inl ⟨liftToStoneCech f hf, hf,
             DFunLike.ext _ _ fun p ↦ DFunLike.congr_fun hEq p⟩
         · exact Or.inr ⟨liftToStoneCech g hg, hg,
             DFunLike.ext _ _ fun p ↦ DFunLike.congr_fun hEq p⟩ } :
      AffineFun ((stoneCechObj X).prod (stoneCechObj Y)) (stoneCechObj (X.prod Y)))
  hom_inv_id := Quotient.sound fun p ↦ Setoid.refl p
  inv_hom_id := Quotient.sound fun p ↦ ⟨Setoid.refl p.1, Setoid.refl p.2⟩

/-! ### 4. Errata witnesses for  (part 2: `\mathrm{Emb} \dashv \rho`) -/

/-- The discrete two-point function space `(\mathrm{Bool}, =; \emptyset)`. -/
abbrev boolEmptyFunSpace : FunctionSpace.{0} where
  toBishopSet := BishopSet.ofType Bool
  funSet := RealFunSet.ofSet ∅

/-- The indiscrete completely separated set `(\mathrm{Bool}, \top, \bot; \mathrm{Const})`. -/
abbrev boolTrivComplSepSet : ComplSepSet.{0} where
  toIneqSet :=
    { toBishopSet :=
        BishopSet.mk Bool ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial,
          fun _ _ ↦ trivial⟩⟩
      neRel := ∅
      irrefl' := fun _ _ _ h ↦ h }
  sepSet := RealFunSet.constSet _
  ne_iff_induced' x y := by
    constructor
    · intro h; exact False.elim h
    · rintro ⟨f, ⟨c, hc⟩, hne⟩
      have hne' := (IneqSet.real_ne (f x) (f y)).mp hne
      rw [hc x, hc y, sub_self, abs_zero] at hne'
      exact lt_irrefl 0 hne'
  tight_induced' _ _ _ := trivial

/-- Proof-step obstruction (`main.tex:2835-2836`): `\mathrm{id}_{\mathrm{Bool}}` is affine from
`boolTrivComplSepSet` into `\rho(\mathrm{Bool}, =; \emptyset)`, yet is not equality-preserving
from `boolTrivComplSepSet` into `(\mathrm{Bool}, =)`. -/
theorem not_isBishopFun_boolTriv_to_bool :
    (∃ h : AffineFun boolTrivComplSepSet (stoneCechObj boolEmptyFunSpace),
      ∀ b : Bool, h b = b) ∧
    (¬ ∃ f : BishopFun boolTrivComplSepSet.toIneqSet.toBishopSet boolEmptyFunSpace.toBishopSet,
      ∀ b : Bool, f b = b) := by
  refine ⟨⟨{
    toBishopFun :=
      { toFun := id
        map_rel' := fun _ _ _ _ hg ↦ False.elim hg }
    affine' := fun _ hg ↦ False.elim hg }, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨f, hf⟩
  have hrel : f true = f false := f.map_rel trivial
  rw [hf true, hf false] at hrel
  exact Bool.noConfusion hrel

/-- Hom-set cardinality obstruction (, part 2): for
`X = (\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})` and `Y = (\mathrm{Bool}, =; \emptyset)`,
`\mathrm{Hom}(\mathrm{Emb}(X), Y)` has distinct morphisms while
`\mathrm{Hom}(X, \rho(Y))` is a subsingleton, refuting any adjunction `\mathrm{Emb} \dashv \rho`. -/
theorem not_nonempty_embRhoAdjunction :
    ¬ Nonempty (embFunctor.{0} ⊣ rhoFunctor.{0}) := by
  rintro ⟨adj⟩
  let X : AffineSet.{0} := AffineSet.mk ComplSepSet.real
  let Y : FunctionSpace.{0} := boolEmptyFunSpace
  have hsub : Subsingleton (X ⟶ rhoFunctor.obj Y) := ⟨fun f g ↦ by
    induction f using Quotient.inductionOn with | _ f' =>
    induction g using Quotient.inductionOn with | _ g' =>
    exact Quotient.sound fun _ _ h ↦ False.elim h⟩
  let cTrue : FunctionSpace.Hom (embFunctor.obj X) Y := FunctionSpace.Hom.mk
    { toBishopFun := BishopFun.constFun _ true
      affine' := fun _ hg ↦ False.elim hg }
  let cFalse : FunctionSpace.Hom (embFunctor.obj X) Y := FunctionSpace.Hom.mk
    { toBishopFun := BishopFun.constFun _ false
      affine' := fun _ hg ↦ False.elim hg }
  have hne : cTrue ≠ cFalse := by
    intro heq
    have h0 : (true : Bool) = false := Quotient.exact heq (0 : ℝ)
    exact Bool.noConfusion h0
  have heq : cTrue = cFalse :=
    (adj.homEquiv X Y).injective (Subsingleton.elim _ _)
  exact hne heq

/-- Two-point discrete function space equipped with the inhabited set
`\mathrm{Const}(\mathrm{Bool})` of constant real-valued functions (`main.tex:1719`). -/
abbrev boolConstFunSpace : FunctionSpace.{0} where
  toBishopSet := BishopSet.ofType Bool
  funSet := RealFunSet.constSet (BishopSet.ofType Bool)

/-- Witness that `boolConstFunSpace.funSet` is nonempty. -/
theorem boolConstFunSpace_funSet_nonempty :
    (boolConstFunSpace.funSet :
      Set (BishopFun (BishopSet.ofType Bool) BishopSet.real)).Nonempty :=
  ⟨BishopFun.const (BishopSet.ofType Bool) (0 : ℝ), ⟨0, fun _ ↦ rfl⟩⟩

/-- Proof-step obstruction (`main.tex:2835-2836`) with inhabited function set
`\mathrm{Const}(\mathrm{Bool})`: `\mathrm{id}_{\mathrm{Bool}}` is affine from
`boolTrivComplSepSet` into `\rho(\mathrm{Bool}, =; \mathrm{Const}(\mathrm{Bool}))`, yet fails
equality preservation into `(\mathrm{Bool}, =)`. -/
theorem not_isBishopFun_boolTriv_to_boolConst :
    (∃ h : AffineFun boolTrivComplSepSet (stoneCechObj boolConstFunSpace),
      ∀ b : Bool, h b = b) ∧
    (¬ ∃ f : BishopFun boolTrivComplSepSet.toIneqSet.toBishopSet boolConstFunSpace.toBishopSet,
      ∀ b : Bool, f b = b) := by
  refine ⟨⟨{
    toBishopFun :=
      { toFun := id
        map_rel' := fun x y _ g hg ↦ by
          rcases hg with ⟨c, hc⟩
          change g (tauMap boolConstFunSpace x) = g (tauMap boolConstFunSpace y)
          rw [hc _, hc _] }
    affine' := fun g hg ↦ by
      rcases hg with ⟨c, hc⟩
      exact ⟨c, fun b ↦ hc b⟩ }, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨f, hf⟩
  have hrel : f true = f false := f.map_rel trivial
  rw [hf true, hf false] at hrel
  exact Bool.noConfusion hrel

/-- Inhabited-function-set hom-equivalence obstruction (, part 2): for
`X = (\mathrm{Bool}, \top, \bot; \mathrm{Const})` and
`Y = (\mathrm{Bool}, =; \mathrm{Const}(\mathrm{Bool}))`,
`\mathrm{Hom}_{\mathbf{FunSpace}}(\mathrm{Emb}(X), Y)` has distinct constant morphisms while
`\mathrm{Hom}_{\mathbf{SetAffine}}(X, \rho(Y))` is a subsingleton. -/
theorem not_equiv_hom_emb_rho_boolConst :
    IsEmpty
      ((embFunctor.obj (AffineSet.mk boolTrivComplSepSet) ⟶ boolConstFunSpace) ≃
        (AffineSet.mk boolTrivComplSepSet ⟶ rhoFunctor.obj boolConstFunSpace)) := by
  refine ⟨fun e ↦ ?_⟩
  let X : AffineSet.{0} := AffineSet.mk boolTrivComplSepSet
  let Y : FunctionSpace.{0} := boolConstFunSpace
  have hsub : Subsingleton (X ⟶ rhoFunctor.obj Y) := ⟨fun f g ↦ by
    induction f using Quotient.inductionOn with | _ f' =>
    induction g using Quotient.inductionOn with | _ g' =>
    refine Quotient.sound fun x f hf ↦ ?_
    rcases hf with ⟨c, hc⟩
    change f (tauMap Y (f' x)) = f (tauMap Y (g' x))
    rw [hc _, hc _]⟩
  let cTrue : FunctionSpace.Hom (embFunctor.obj X) Y := FunctionSpace.Hom.mk
    { toBishopFun := BishopFun.constFun boolTrivComplSepSet.toIneqSet.toBishopSet true
      affine' := fun g hg ↦ by
        rcases hg with ⟨c, hc⟩
        exact ⟨c, fun _ ↦ hc true⟩ }
  let cFalse : FunctionSpace.Hom (embFunctor.obj X) Y := FunctionSpace.Hom.mk
    { toBishopFun := BishopFun.constFun boolTrivComplSepSet.toIneqSet.toBishopSet false
      affine' := fun g hg ↦ by
        rcases hg with ⟨c, hc⟩
        exact ⟨c, fun _ ↦ hc false⟩ }
  have hne : cTrue ≠ cFalse := by
    intro heq
    have h0 : (true : Bool) = false := Quotient.exact heq true
    exact Bool.noConfusion h0
  have heq : cTrue = cFalse := e.injective (Subsingleton.elim _ _)
  exact hne heq

/-! ### 5. Repaired adjunction on separating function spaces (`SepFunctionSpace`) -/

/-- A separating function space: a function space `(X, =_X; F)` whose separating set `F`
separates points (`x =_{(X, F)} x' → x =_X x'`). -/
@[ext]
structure SepFunctionSpace : Type (u + 1) where
  /-- The underlying function space. -/
  toFunctionSpace : FunctionSpace.{u}
  /-- Point separation property: `=_{(X, F)} → =_X`. -/
  isSeparating' : toFunctionSpace.funSet.IsSeparating

/-- Coercion from a `SepFunctionSpace` to its underlying carrier type. -/
instance : CoeSort SepFunctionSpace.{u} (Type u) := ⟨fun X ↦ X.toFunctionSpace⟩

/-- The `Setoid` equality relation carried by a `SepFunctionSpace`. -/
instance (X : SepFunctionSpace.{u}) : Setoid X := X.toFunctionSpace.toBishopSet.setoid

/-- Full subcategory structure on separating function spaces `SepFunctionSpace`. -/
instance SepFunctionSpace.instCategory :
    CategoryTheory.Category.{u, u + 1} SepFunctionSpace.{u} where
  Hom X Y := FunctionSpace.Hom X.toFunctionSpace Y.toFunctionSpace
  id X := FunctionSpace.Hom.mk (FunctionSpace.AffineFun.id X.toFunctionSpace)
  comp f g := FunctionSpace.Hom.comp f g
  id_comp f := Quotient.inductionOn f fun _ ↦ rfl
  comp_id f := Quotient.inductionOn f fun _ ↦ rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ rfl

/-- Restriction of `\rho` to separating function spaces `SepFunctionSpace → \mathbf{SetAffine}`. -/
def rhoSepFunctor : CategoryTheory.Functor SepFunctionSpace.{u} AffineSet.{u} where
  obj X := rhoFunctor.obj X.toFunctionSpace
  map {X Y} (h : FunctionSpace.Hom X.toFunctionSpace Y.toFunctionSpace) := rhoFunctor.map h
  map_id X := rhoFunctor.map_id X.toFunctionSpace
  map_comp {X Y Z} (f : FunctionSpace.Hom X.toFunctionSpace Y.toFunctionSpace)
      (g : FunctionSpace.Hom Y.toFunctionSpace Z.toFunctionSpace) := rhoFunctor.map_comp f g

/-- Canonical embedding `\mathrm{Emb} : \mathbf{SetAffine} → SepFunctionSpace`. -/
def embSepFunctor : CategoryTheory.Functor AffineSet.{u} SepFunctionSpace.{u} where
  obj X := ⟨embFunctor.obj X, X.toComplSepSet.isSeparating⟩
  map {_X _Y} h := (embFunctor.map h : FunctionSpace.Hom _ _)
  map_id X := embFunctor.map_id X
  map_comp f g := embFunctor.map_comp f g

/-- Repaired  (part 2): on separating function spaces, `\mathrm{Emb}` is
left adjoint to `\rho`. -/
def embSepRhoSepAdjunction : embSepFunctor.{u} ⊣ rhoSepFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun (h : FunctionSpace.Hom X.toComplSepSet.toFunctionSpace Y.toFunctionSpace) ↦
            Quotient.liftOn h
              (fun h' ↦ (AffineHom.mk
                { toBishopFun :=
                    { toFun := h'
                      map_rel' := fun _ _ hrel ↦ inducedEq_of_rel Y.toFunctionSpace.funSet
                        (h'.map_rel hrel) }
                  affine' := fun _ hg ↦ h'.affine hg } :
                AffineHom X.toComplSepSet (stoneCechObj Y.toFunctionSpace)))
              (fun _ _ hh ↦ Quotient.sound fun x ↦ inducedEq_of_rel _ (hh x))
          invFun := fun (k : AffineHom X.toComplSepSet (stoneCechObj Y.toFunctionSpace)) ↦
            Quotient.liftOn k
              (fun k' ↦ (FunctionSpace.Hom.mk
                { toBishopFun :=
                    { toFun := k'
                      map_rel' := fun _ _ hrel ↦ Y.isSeparating' (k'.map_rel hrel) }
                  affine' := fun g hg ↦ k'.affine (g := liftToStoneCech g hg) hg } :
                FunctionSpace.Hom X.toComplSepSet.toFunctionSpace Y.toFunctionSpace))
              (fun _ _ hk ↦ Quotient.sound fun x ↦ Y.isSeparating' (hk x))
          left_inv := fun (h : FunctionSpace.Hom _ _) ↦
            Quotient.inductionOn h fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
          right_inv := fun (k : AffineHom _ _) ↦
            Quotient.inductionOn k fun _ ↦ Quotient.sound fun _ _ _ ↦ rfl }
      homEquiv_naturality_left_symm := fun {_X' X Y} f
          (g : AffineHom X.toComplSepSet (stoneCechObj Y.toFunctionSpace)) ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
      homEquiv_naturality_right := fun {X Y Y'}
          (f : FunctionSpace.Hom X.toComplSepSet.toFunctionSpace Y.toFunctionSpace)
          (g : FunctionSpace.Hom Y.toFunctionSpace Y'.toFunctionSpace) ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ _ _ ↦ rfl }

/-- Repaired  (part 1) on `SepFunctionSpace`: `\rho` is also left adjoint to
`\mathrm{Emb}`. -/
def rhoSepEmbSepAdjunction : rhoSepFunctor.{u} ⊣ embSepFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        (rhoEmbAdjunction.homEquiv X.toFunctionSpace Y :
          (rhoSepFunctor.obj X ⟶ Y) ≃ (X ⟶ embSepFunctor.obj Y))
      homEquiv_naturality_left_symm := fun {X' X Y}
          (f : FunctionSpace.Hom X'.toFunctionSpace X.toFunctionSpace)
          (g : FunctionSpace.Hom X.toFunctionSpace Y.toComplSepSet.toFunctionSpace) ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
      homEquiv_naturality_right := fun {X Y _Y'}
          (f : AffineHom (stoneCechObj X.toFunctionSpace) Y.toComplSepSet) g ↦
        Quotient.inductionOn₂ f g fun _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _ }

/-! ### 6. Concrete intended-domain witness on `ℝ` -/

/-- Stone-Čech reflection of `(\mathbb{R}, =_{\mathbb{R}}; \{\mathrm{id}_{\mathbb{R}}\})` is
isomorphic to `ComplSepSet.real` in `\mathbf{SetAffine}`. -/
def stoneCechRealIso :
    rhoFunctor.obj ComplSepSet.real.toFunctionSpace ≅ AffineSet.mk ComplSepSet.real :=
  stoneCechComplSepIso ComplSepSet.real

end Papers.arxiv_2208_07826
