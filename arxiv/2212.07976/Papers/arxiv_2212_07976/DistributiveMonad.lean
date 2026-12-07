module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v4), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.DistributiveLaw
public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import PaperLib.GroupTheory.Factorization.ZappaSzep
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Action.Hom

/-!
# Group Actions, Group Distributive Laws, and Bi-invariance Algebras

Algebraic and monadic foundations for bi-invariance from Hugo Paquet,
"Bi-invariance for Uniform Strategies on Event Structures" (`arXiv:2212.07976v4`):

1. **Group monad algebras and left actions**: the category `TypeAction G` of sets with a left
   `G`-action is equivalent to the Eilenberg--Moore category `(writerTypeMonad G).Algebra` of the
   writer monad `X ↦ G × X`, and left `G`-actions on `X` are in bijection with homomorphisms
   `G →* Equiv.Perm X` (with faithfulness corresponding to injectivity).
2. **Group distributive law combinators**: `GroupDistLaw N P` packages combinators
   `N × P → P × N` satisfying the two unit and two multiplication cocycle axioms. These are in
   bijection both with matched pairs `MatchedPair P N` (yielding the Zappa--Szép knit product
   `ZappaSzepProduct`) and with Beck distributive laws
   `DistributiveLaw (writerTypeMonad N) (writerTypeMonad P)` (since any natural transformation
   `writerTypeMonad P ⋙ writerTypeMonad N ⟶ writerTypeMonad N ⋙ writerTypeMonad P` is uniquely
   determined by its component at `PUnit`). Basic combinators include `trivial`, the involutive
   inverse `dual` (shown to be the two-sided inverse via `ZappaSzepProduct`), `prod`, and the
   canonical distributive law `ofPermutingSubgroups` of two disjoint permuting subgroups.
3. **Lifted monad on the Kleisli category and bi-invariance algebras**: for
   `lam : GroupDistLaw N P`, the lifted monad `lam.toDistributiveLaw.kleisliMonad` on
   `Kleisli (writerTypeMonad P)` has Eilenberg--Moore category equivalent to
   `BiInvariantAlgebra lam`, whose objects are sets `X` with `act : N × X → P × X` satisfying the
   concrete unit and distributive-associativity axioms.

## Main declarations

- `Papers.«arxiv-2212.07976».TypeAction`, `Papers.«arxiv-2212.07976».writerAlgebraEquivTypeAction`,
  `Papers.«arxiv-2212.07976».mulActionEquivMonoidHom`,
  `Papers.«arxiv-2212.07976».faithfulSMul_iff_injective_toPermHom`.
- `Papers.«arxiv-2212.07976».GroupDistLaw`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.equivMatchedPair`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.writerNatTransEquiv`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.equivDistributiveLaw`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.trivial`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.dual`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.toEquiv`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.prod`,
  `Papers.«arxiv-2212.07976».GroupDistLaw.ofPermutingSubgroups`.
- `Papers.«arxiv-2212.07976».BiInvariantAlgebra`,
  `Papers.«arxiv-2212.07976».kleisliMonadAlgebraEquivBiInvariantAlgebra`,
  `Papers.«arxiv-2212.07976».BiInvariantAlgebra.ofTypeAction`.
- Non-vacuity benchmarks: `Papers.«arxiv-2212.07976».permFinFourGroupDistLaw`,
  `Papers.«arxiv-2212.07976».intMultiplicativeBiInvariantWitness`.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v4`):
- `§2` (group monad algebras and `G → \mathrm{Aut}(A)`): `TypeAction`,
  `writerAlgebraEquivTypeAction`, `mulActionEquivMonoidHom`,
  `faithfulSMul_iff_injective_toPermHom`.
- `§2.2` (distributive laws between groups, permuting subgroups, duals, parallel products):
  `GroupDistLaw`, `GroupDistLaw.equivMatchedPair`, `GroupDistLaw.writerNatTransEquiv`,
  `GroupDistLaw.equivDistributiveLaw`, `GroupDistLaw.trivial`, `GroupDistLaw.dual`,
  `GroupDistLaw.toEquiv`, `GroupDistLaw.prod`, `GroupDistLaw.ofPermutingSubgroups`.
- `§4.2` (lifted monad on Kleisli category and algebras for bi-invariance):
  `BiInvariantAlgebra`, `kleisliMonadAlgebraEquivBiInvariantAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

open CategoryTheory
open CategoryTheory.Monad (writerTypeMonad DistributiveLaw)

universe u

section GroupActions

/-- A set in `Type u` equipped with a left action of a group `G`. -/
structure TypeAction (G : Type u) [Group G] : Type (u + 1) where
  /-- The underlying carrier set. -/
  carrier : Type u
  /-- The left action of `G` on `carrier`. -/
  [mulAction : MulAction G carrier]

namespace TypeAction

/-- Recover the bundled `MulAction G A.carrier` instance on a `TypeAction G` object. -/
instance instMulActionCarrier {G : Type u} [Group G] (A : TypeAction G) :
    MulAction G A.carrier :=
  A.mulAction

/-- An equivariant morphism between left `G`-sets in `TypeAction G`. -/
@[ext]
structure Hom {G : Type u} [Group G] (A B : TypeAction G) : Type u where
  /-- The underlying function between carrier sets. -/
  toFun : A.carrier → B.carrier
  /-- Equivariance with respect to the left action of `G`. -/
  map_smul' : ∀ (g : G) (x : A.carrier), toFun (g • x) = g • toFun x

/-- Coerce a `TypeAction.Hom` to its underlying function. -/
instance instFunLikeHom {G : Type u} [Group G] (A B : TypeAction G) :
    FunLike (Hom A B) A.carrier B.carrier where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- `TypeAction.Hom` satisfies `MulActionHomClass`. -/
instance instMulActionHomClassHom {G : Type u} [Group G] (A B : TypeAction G) :
    MulActionHomClass (Hom A B) G A.carrier B.carrier where
  map_smulₛₗ := Hom.map_smul'

/-- Category instance on `TypeAction G` with equivariant functions as morphisms. -/
@[simps]
instance instCategory {G : Type u} [Group G] : Category (TypeAction G) where
  Hom := Hom
  id A := { toFun := _root_.id, map_smul' := fun _ _ ↦ rfl }
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_smul' := fun h x ↦ by simp only [Function.comp_apply, f.map_smul', g.map_smul'] }

attribute [local grind =] id_toFun comp_toFun

/-- Extensionality for morphisms in `TypeAction G` via pointwise equality of underlying maps. -/
@[ext]
lemma hom_ext {G : Type u} [Group G] {A B : TypeAction G} {f g : A ⟶ B}
    (h : ∀ x : A.carrier, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

/-- Equivariance of morphisms in `TypeAction G`. -/
@[simp, grind =]
lemma hom_map_smul {G : Type u} [Group G] {A B : TypeAction G} (f : A ⟶ B) (g : G)
    (x : A.carrier) : f.toFun (g • x) = g • f.toFun x :=
  f.map_smul' g x

/-- Construct an isomorphism in `TypeAction G` from an equivariant bijection of carriers. -/
@[simps]
def isoMk {G : Type u} [Group G] {A B : TypeAction G} (e : A.carrier ≃ B.carrier)
    (he : ∀ (g : G) (x : A.carrier), e (g • x) = g • e x) : A ≅ B where
  hom := { toFun := e, map_smul' := he }
  inv :=
    { toFun := e.symm
      map_smul' := fun g y ↦ by
        apply e.injective
        rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply] }
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

attribute [local grind =] isoMk_hom_toFun isoMk_inv_toFun

/-- The forgetful functor `TypeAction G ⥤ Type u` sending a `G`-set to its underlying carrier. -/
@[simps]
def forget (G : Type u) [Group G] : TypeAction G ⥤ Type u where
  obj A := A.carrier
  map f := ↾f.toFun

attribute [local grind =] forget_obj forget_map

/-- Identification between `TypeAction.Hom A B` and Mathlib's `A.carrier →[G] B.carrier`. -/
def equivMulActionHom {G : Type u} [Group G] (A B : TypeAction G) :
    (A ⟶ B) ≃ (A.carrier →[G] B.carrier) where
  toFun f := { toFun := f.toFun, map_smul' := f.map_smul' }
  invFun f := { toFun := f, map_smul' := f.map_smul' }
  left_inv _ := rfl
  right_inv _ := rfl

end TypeAction

/-- Equivalence of categories between Eilenberg--Moore algebras `(writerTypeMonad G).Algebra`
and the category `TypeAction G` of sets equipped with a left `G`-action. -/
@[simps! functor_obj_carrier functor_map_toFun inverse_obj_A inverse_obj_a inverse_map_f]
def writerAlgebraEquivTypeAction (G : Type u) [Group G] :
    (writerTypeMonad G).Algebra ≌ TypeAction G :=
  Equivalence.mk'
    { obj A :=
        { carrier := A.A
          mulAction :=
            { smul := fun g x ↦ A.a (g, x)
              one_smul := fun x ↦ by
                let x' : (𝟭 (Type u)).obj A.A := x
                have h := congrArg (fun φ ↦ φ x') A.unit
                have hlhs : ((writerTypeMonad G).η.app A.A ≫ A.a) x' = A.a (1, x) := rfl
                have hrhs : (𝟙 A.A) x' = x := rfl
                exact (hlhs.symm.trans h).trans hrhs
              mul_smul := fun g₁ g₂ x ↦ by
                let p : ((writerTypeMonad G).toFunctor ⋙
                    (writerTypeMonad G).toFunctor).obj A.A :=
                  (g₁, (g₂, x))
                have h := congrArg (fun φ ↦ φ p) A.assoc
                have hlhs : ((writerTypeMonad G).μ.app A.A ≫ A.a) p = A.a (g₁ * g₂, x) := rfl
                have hrhs : ((writerTypeMonad G).map A.a ≫ A.a) p =
                    A.a (g₁, A.a (g₂, x)) :=
                  rfl
                exact (hlhs.symm.trans h).trans hrhs } }
      map {X Y} f :=
        { toFun := f.f
          map_smul' := fun g x ↦ by
            let p : (writerTypeMonad G).obj X.A := (g, x)
            have h := congrArg (fun φ ↦ φ p) f.h
            have hlhs : ((writerTypeMonad G).map f.f ≫ Y.a) p = Y.a (g, f.f x) := rfl
            have hrhs : (X.a ≫ f.f) p = f.f (X.a (g, x)) := rfl
            exact ((hlhs.symm.trans h).trans hrhs).symm } }
    { obj B :=
        { A := B.carrier
          a := ↾fun p ↦ p.1 • p.2
          unit := by
            refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext ?_))
            change ∀ x : B.carrier, (1 : G) • x = x
            exact one_smul G
          assoc := by
            refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext ?_))
            change ∀ p : G × (G × B.carrier), (p.1 * p.2.1) • p.2.2 = p.1 • (p.2.1 • p.2.2)
            exact fun ⟨g₁, g₂, x⟩ ↦ mul_smul g₁ g₂ x }
      map f :=
        { f := ↾f.toFun
          h := by ext ⟨g, x⟩; exact (f.map_smul' g x).symm } }
    (NatIso.ofComponents
      (fun A ↦ CategoryTheory.Monad.Algebra.isoMk (Iso.refl A.A) (by ext ⟨g, x⟩; rfl))
      (fun f ↦ by ext x; rfl))
    (NatIso.ofComponents
      (fun B ↦ TypeAction.isoMk (Equiv.refl B.carrier) (fun _ _ ↦ rfl))
      (fun f ↦ by ext x; rfl))
    (fun A ↦ by ext x; rfl)

attribute [local grind =] writerAlgebraEquivTypeAction_functor_obj_carrier
  writerAlgebraEquivTypeAction_functor_map_toFun writerAlgebraEquivTypeAction_inverse_obj_A
  writerAlgebraEquivTypeAction_inverse_obj_a writerAlgebraEquivTypeAction_inverse_map_f

/-- Scalar action formula on the `TypeAction G` object associated to a `writerTypeMonad G` algebra.
-/
@[simp, grind =]
lemma writerAlgebraEquivTypeAction_functor_obj_smul (G : Type u) [Group G]
    (A : (writerTypeMonad G).Algebra) (g : G)
    (x : ((writerAlgebraEquivTypeAction G).functor.obj A).carrier) :
    g • x = A.a (g, (x : A.A)) :=
  rfl

/-- The forward functor of `writerAlgebraEquivTypeAction G` commutes strictly with forgetful
functors to `Type u`. -/
@[simp, grind =]
lemma writerAlgebraEquivTypeAction_functor_comp_forget (G : Type u) [Group G] :
    (writerAlgebraEquivTypeAction G).functor ⋙ TypeAction.forget G =
      (writerTypeMonad G).forget :=
  rfl

/-- The inverse functor of `writerAlgebraEquivTypeAction G` commutes strictly with forgetful
functors to `Type u`. -/
@[simp, grind =]
lemma writerAlgebraEquivTypeAction_inverse_comp_forget (G : Type u) [Group G] :
    (writerAlgebraEquivTypeAction G).inverse ⋙ (writerTypeMonad G).forget =
      TypeAction.forget G :=
  rfl

/-- Equivalence between left `G`-actions on `X` and group homomorphisms `G →* Equiv.Perm X`. -/
def mulActionEquivMonoidHom (G X : Type u) [Group G] :
    MulAction G X ≃ (G →* Equiv.Perm X) where
  toFun inst := @MulAction.toPermHom G X _ inst
  invFun φ := MulAction.compHom X φ
  left_inv inst := by ext g x; rfl
  right_inv φ := by ext g x; rfl

/-- Evaluating `mulActionEquivMonoidHom G X` on a `MulAction` yields `MulAction.toPermHom G X`. -/
@[simp, grind =]
lemma mulActionEquivMonoidHom_apply (G X : Type u) [Group G] (inst : MulAction G X) :
    mulActionEquivMonoidHom G X inst = @MulAction.toPermHom G X _ inst :=
  rfl

/-- Evaluating `(mulActionEquivMonoidHom G X).symm φ` recovers `MulAction.compHom X φ`. -/
@[simp, grind =]
lemma mulActionEquivMonoidHom_symm_apply (G X : Type u) [Group G] (φ : G →* Equiv.Perm X) :
    (mulActionEquivMonoidHom G X).symm φ = MulAction.compHom X φ :=
  rfl

/-- Scalar action induced by `(mulActionEquivMonoidHom G X).symm φ` evaluates as `φ g x`. -/
lemma mulActionEquivMonoidHom_symm_apply_smul (G X : Type u) [Group G] (φ : G →* Equiv.Perm X)
    (g : G) (x : X) :
    let _ := (mulActionEquivMonoidHom G X).symm φ
    g • x = φ g x :=
  rfl

/-- A left `G`-action on `X` is faithful if and only if the induced homomorphism
`MulAction.toPermHom G X : G →* Equiv.Perm X` is injective. -/
theorem faithfulSMul_iff_injective_toPermHom (G X : Type u) [Group G] [MulAction G X] :
    FaithfulSMul G X ↔ Function.Injective (MulAction.toPermHom G X) := by
  refine ⟨fun _ ↦ MulAction.toPerm_injective, fun hinj ↦ ?_⟩
  exact ⟨fun {g₁ g₂} h ↦ hinj (Equiv.ext h)⟩

end GroupActions

section GroupDistributiveLaws

/-- A distributive law combinator `N × P → P × N` between two groups `N` and `P`, capturing a
Beck distributive law between the writer monads `writerTypeMonad N` and `writerTypeMonad P`. -/
@[ext]
structure GroupDistLaw (N P : Type u) [Group N] [Group P] : Type u where
  /-- The underlying map `N × P → P × N`. -/
  toFun : N × P → P × N
  /-- Left unit law: `toFun (1, β) = (β, 1)`. -/
  unit_left : ∀ β : P, toFun (1, β) = (β, 1)
  /-- Right unit law: `toFun (α, 1) = (1, α)`. -/
  unit_right : ∀ α : N, toFun (α, 1) = (1, α)
  /-- Left multiplication cocycle law for `N`. -/
  mul_left : ∀ (α₁ α₂ : N) (β : P),
    let r₁ := toFun (α₂, β)
    let r₂ := toFun (α₁, r₁.1)
    toFun (α₁ * α₂, β) = (r₂.1, r₂.2 * r₁.2)
  /-- Right multiplication cocycle law for `P`. -/
  mul_right : ∀ (α : N) (β₁ β₂ : P),
    let r₁ := toFun (α, β₁)
    let r₂ := toFun (r₁.2, β₂)
    toFun (α, β₁ * β₂) = (r₁.1 * r₂.1, r₂.2)

namespace GroupDistLaw

section BasicAPI

variable {N P : Type u} [Group N] [Group P]

/-- `DFunLike` instance allowing `lam : GroupDistLaw N P` to be applied directly as a function
`N × P → P × N`. -/
instance instDFunLike : DFunLike (GroupDistLaw N P) (N × P) (fun _ ↦ P × N) where
  coe := GroupDistLaw.toFun
  coe_injective lam₁ lam₂ h := by cases lam₁; cases lam₂; congr

/-- Pointwise extensionality for `GroupDistLaw N P`. -/
@[ext]
lemma ext_apply {lam₁ lam₂ : GroupDistLaw N P} (h : ∀ p : N × P, lam₁ p = lam₂ p) :
    lam₁ = lam₂ :=
  DFunLike.ext lam₁ lam₂ h

/-- Definitional rewriting of the `toFun` field to function coercion. -/
theorem toFun_eq_coe (lam : GroupDistLaw N P) : lam.toFun = lam :=
  rfl

/-- Applying a `GroupDistLaw` constructed via `mk` reduces to its underlying function. -/
@[simp]
lemma coe_mk (f : N × P → P × N) (h1 h2 h3 h4) :
    ⇑(⟨f, h1, h2, h3, h4⟩ : GroupDistLaw N P) = f :=
  rfl

/-- Left unit law in function-application form. -/
@[simp, grind =]
lemma apply_one_left (lam : GroupDistLaw N P) (β : P) : lam (1, β) = (β, 1) :=
  lam.unit_left β

/-- Right unit law in function-application form. -/
@[simp, grind =]
lemma apply_one_right (lam : GroupDistLaw N P) (α : N) : lam (α, 1) = (1, α) :=
  lam.unit_right α

/-- Left multiplication cocycle law in function-application form. -/
lemma apply_mul_left (lam : GroupDistLaw N P) (α₁ α₂ : N) (β : P) :
    let r₁ := lam (α₂, β)
    let r₂ := lam (α₁, r₁.1)
    lam (α₁ * α₂, β) = (r₂.1, r₂.2 * r₁.2) :=
  lam.mul_left α₁ α₂ β

/-- Right multiplication cocycle law in function-application form. -/
lemma apply_mul_right (lam : GroupDistLaw N P) (α : N) (β₁ β₂ : P) :
    let r₁ := lam (α, β₁)
    let r₂ := lam (r₁.2, β₂)
    lam (α, β₁ * β₂) = (r₁.1 * r₂.1, r₂.2) :=
  lam.mul_right α β₁ β₂

end BasicAPI

section MatchedPairBridge

section

variable {N P : Type u} [Group N] [Group P]

/-- Convert `lam : GroupDistLaw N P` into a matched pair `MatchedPair P N` with
`actLeft α β = (lam (α, β)).1` and `actRight α β = (lam (α, β)).2`. -/
def toMatchedPair (lam : GroupDistLaw N P) : MatchedPair P N where
  actLeft α β := (lam (α, β)).1
  actRight α β := (lam (α, β)).2
  one_actLeft β := congrArg Prod.fst (lam.apply_one_left β)
  mul_actLeft α₁ α₂ β := by
    have h := lam.apply_mul_left α₁ α₂ β
    dsimp only at h
    exact (Prod.ext_iff.mp h).1
  actRight_one α := congrArg Prod.snd (lam.apply_one_right α)
  actRight_mul α β₁ β₂ := by
    have h := lam.apply_mul_right α β₁ β₂
    dsimp only at h
    exact (Prod.ext_iff.mp h).2
  actLeft_mul α β₁ β₂ := by
    have h := lam.apply_mul_right α β₁ β₂
    dsimp only at h
    exact (Prod.ext_iff.mp h).1
  mul_actRight α₁ α₂ β := by
    have h := lam.apply_mul_left α₁ α₂ β
    dsimp only at h
    exact (Prod.ext_iff.mp h).2

/-- Left action of `lam.toMatchedPair`. -/
@[simp, grind =]
lemma toMatchedPair_actLeft (lam : GroupDistLaw N P) (α : N) (β : P) :
    lam.toMatchedPair.actLeft α β = (lam (α, β)).1 :=
  rfl

/-- Right action of `lam.toMatchedPair`. -/
@[simp, grind =]
lemma toMatchedPair_actRight (lam : GroupDistLaw N P) (α : N) (β : P) :
    lam.toMatchedPair.actRight α β = (lam (α, β)).2 :=
  rfl

/-- Construct a `GroupDistLaw N P` from a matched pair `M : MatchedPair P N`. -/
def ofMatchedPair (M : MatchedPair P N) : GroupDistLaw N P where
  toFun p := (M.actLeft p.1 p.2, M.actRight p.1 p.2)
  unit_left β := Prod.ext (M.one_actLeft β) (M.one_actRight β)
  unit_right α := Prod.ext (M.actLeft_one α) (M.actRight_one α)
  mul_left α₁ α₂ β := Prod.ext (M.mul_actLeft α₁ α₂ β) (M.mul_actRight α₁ α₂ β)
  mul_right α β₁ β₂ := Prod.ext (M.actLeft_mul α β₁ β₂) (M.actRight_mul α β₁ β₂)

/-- Evaluation of `ofMatchedPair M` on `(α, β)`. -/
@[simp, grind =]
lemma ofMatchedPair_apply (M : MatchedPair P N) (α : N) (β : P) :
    ofMatchedPair M (α, β) = (M.actLeft α β, M.actRight α β) :=
  rfl

/-- Cross-commutation relation in the Zappa--Szép knit product `ZappaSzepProduct lam.toMatchedPair`:
`α * β = β' * α'` where `(β', α') = lam (α, β)`. -/
theorem inr_mul_inl_toMatchedPair (lam : GroupDistLaw N P) (α : N) (β : P) :
    ZappaSzepProduct.inr lam.toMatchedPair α * ZappaSzepProduct.inl lam.toMatchedPair β =
      ZappaSzepProduct.inl lam.toMatchedPair (lam (α, β)).1 *
        ZappaSzepProduct.inr lam.toMatchedPair (lam (α, β)).2 :=
  ZappaSzepProduct.inr_mul_inl lam.toMatchedPair α β

end

/-- Equivalence between `GroupDistLaw N P` and `MatchedPair P N`. -/
def equivMatchedPair (N P : Type u) [Group N] [Group P] :
    GroupDistLaw N P ≃ MatchedPair P N where
  toFun := toMatchedPair
  invFun := ofMatchedPair
  left_inv lam := by ext ⟨α, β⟩ <;> rfl
  right_inv M := by ext α β <;> rfl

/-- Forward application of `equivMatchedPair N P`. -/
@[simp, grind =]
lemma equivMatchedPair_apply {N P : Type u} [Group N] [Group P] (lam : GroupDistLaw N P) :
    equivMatchedPair N P lam = lam.toMatchedPair :=
  rfl

/-- Inverse application of `equivMatchedPair N P`. -/
@[simp, grind =]
lemma equivMatchedPair_symm_apply {N P : Type u} [Group N] [Group P] (M : MatchedPair P N) :
    (equivMatchedPair N P).symm M = ofMatchedPair M :=
  rfl

end MatchedPairBridge

section MonadDistributiveLawBridge

/-- Any natural transformation
`writerTypeMonad P ⋙ writerTypeMonad N ⟶ writerTypeMonad N ⋙ writerTypeMonad P` is uniquely
determined at every type `X` by its component at `PUnit`. -/
theorem writerNatTrans_app_eq {N P : Type u} [Group N] [Group P]
    (τ : ((writerTypeMonad P : Type u ⥤ Type u) ⋙ (writerTypeMonad N : Type u ⥤ Type u)) ⟶
      ((writerTypeMonad N : Type u ⥤ Type u) ⋙ (writerTypeMonad P : Type u ⥤ Type u)))
    (X : Type u) (α : N) (β : P) (x : X) :
    τ.app X (α, (β, x)) =
      let r := τ.app PUnit.{u + 1} (α, (β, PUnit.unit))
      (r.1, (r.2.1, x)) := by
  let p : ((writerTypeMonad P : Type u ⥤ Type u) ⋙
      (writerTypeMonad N : Type u ⥤ Type u)).obj PUnit.{u + 1} :=
    (α, (β, PUnit.unit))
  have hnat := congrArg (fun φ ↦ φ p) (τ.naturality (↾fun _ : PUnit.{u + 1} ↦ x))
  have hlhs : ((writerTypeMonad N).map ((writerTypeMonad P).map
      (↾fun _ : PUnit.{u + 1} ↦ x)) ≫ τ.app X) p = τ.app X (α, (β, x)) :=
    rfl
  have hrhs : (τ.app PUnit.{u + 1} ≫ (writerTypeMonad P).map ((writerTypeMonad N).map
      (↾fun _ : PUnit.{u + 1} ↦ x))) p =
      let r := τ.app PUnit.{u + 1} (α, (β, PUnit.unit))
      (r.1, (r.2.1, x)) :=
    rfl
  exact (hlhs.symm.trans hnat).trans hrhs

/-- Equivalence between natural transformations
`writerTypeMonad P ⋙ writerTypeMonad N ⟶ writerTypeMonad N ⋙ writerTypeMonad P` and
combinators `N × P → P × N` via evaluation at `PUnit`. -/
def writerNatTransEquiv (N P : Type u) [Group N] [Group P] :
    (((writerTypeMonad P : Type u ⥤ Type u) ⋙ (writerTypeMonad N : Type u ⥤ Type u)) ⟶
      ((writerTypeMonad N : Type u ⥤ Type u) ⋙ (writerTypeMonad P : Type u ⥤ Type u))) ≃
      (N × P → P × N) where
  toFun τ p :=
    let r := τ.app PUnit.{u + 1} (p.1, (p.2, PUnit.unit))
    (r.1, r.2.1)
  invFun f :=
    { app := fun X ↦ ↾fun q ↦
        let r := f (q.1, q.2.1)
        (r.1, (r.2, q.2.2))
      naturality := fun _ _ _ ↦ by ext; rfl }
  left_inv τ := by
    ext X ⟨α, β, x⟩
    exact (writerNatTrans_app_eq τ X α β x).symm
  right_inv f := by ext ⟨α, β⟩ <;> rfl

/-- Evaluation of `(writerNatTransEquiv N P).symm f` at any type `X`. -/
@[simp, grind =]
lemma writerNatTransEquiv_symm_app_apply {N P : Type u} [Group N] [Group P] (f : N × P → P × N)
    (X : Type u) (α : N) (β : P) (x : X) :
    (dsimp% (((writerNatTransEquiv N P).symm f).app X (α, (β, x)))) =
      ((f (α, β)).1, ((f (α, β)).2, x)) :=
  rfl

/-- Convert a group distributive law combinator `lam : GroupDistLaw N P` into a Beck distributive
law between `writerTypeMonad N` and `writerTypeMonad P`. -/
def toDistributiveLaw {N P : Type u} [Group N] [Group P] (lam : GroupDistLaw N P) :
    DistributiveLaw (writerTypeMonad N) (writerTypeMonad P) where
  toNatTrans := (writerNatTransEquiv N P).symm lam
  unit_left X := by
    ext ⟨β, x⟩
    change ((lam (1, β)).1, ((lam (1, β)).2, x)) = (β, (1, x))
    rw [lam.apply_one_left]
  unit_right X := by
    ext ⟨α, x⟩
    change ((lam (α, 1)).1, ((lam (α, 1)).2, x)) = (1, (α, x))
    rw [lam.apply_one_right]
  mul_left X := by
    ext ⟨α₁, α₂, β, x⟩
    change ((lam (α₁ * α₂, β)).1, ((lam (α₁ * α₂, β)).2, x)) =
      let r₁ := lam (α₂, β)
      let r₂ := lam (α₁, r₁.1)
      (r₂.1, (r₂.2 * r₁.2, x))
    rw [lam.apply_mul_left]
  mul_right X := by
    ext ⟨α, β₁, β₂, x⟩
    change ((lam (α, β₁ * β₂)).1, ((lam (α, β₁ * β₂)).2, x)) =
      let r₁ := lam (α, β₁)
      let r₂ := lam (r₁.2, β₂)
      (r₁.1 * r₂.1, (r₂.2, x))
    rw [lam.apply_mul_right]

/-- Evaluation of `lam.toDistributiveLaw.app X` at `(α, (β, x))`. -/
@[simp, grind =]
lemma toDistributiveLaw_app_apply {N P : Type u} [Group N] [Group P] (lam : GroupDistLaw N P)
    (X : Type u) (α : N) (β : P) (x : X) :
    (dsimp% (lam.toDistributiveLaw.app X (α, (β, x)))) = ((lam (α, β)).1, ((lam (α, β)).2, x)) :=
  rfl

/-- Extract a `GroupDistLaw N P` combinator from any Beck distributive law
`DistributiveLaw (writerTypeMonad N) (writerTypeMonad P)` by evaluating at `PUnit`. -/
def ofDistributiveLaw {N P : Type u} [Group N] [Group P]
    (l : DistributiveLaw (writerTypeMonad N) (writerTypeMonad P)) :
    GroupDistLaw N P where
  toFun := writerNatTransEquiv N P l.toNatTrans
  unit_left β := by
    let p : (writerTypeMonad P : Type u ⥤ Type u).obj PUnit.{u + 1} := (β, PUnit.unit)
    have h := congrArg (fun φ ↦ φ p) (l.unit_left PUnit.{u + 1})
    have hlhs : ((writerTypeMonad N).η.app ((writerTypeMonad P).obj PUnit.{u + 1}) ≫
        l.app PUnit.{u + 1}) p = l.app PUnit.{u + 1} (1, (β, PUnit.unit)) :=
      rfl
    have hrhs : ((writerTypeMonad P).map ((writerTypeMonad N).η.app PUnit.{u + 1})) p =
        (β, (1, PUnit.unit)) :=
      rfl
    have h' := (hlhs.symm.trans h).trans hrhs
    exact Prod.ext (Prod.ext_iff.mp h').1 (Prod.ext_iff.mp (Prod.ext_iff.mp h').2).1
  unit_right α := by
    let p : (writerTypeMonad N : Type u ⥤ Type u).obj PUnit.{u + 1} := (α, PUnit.unit)
    have h := congrArg (fun φ ↦ φ p) (l.unit_right PUnit.{u + 1})
    have hlhs : ((writerTypeMonad N).map ((writerTypeMonad P).η.app PUnit.{u + 1}) ≫
        l.app PUnit.{u + 1}) p = l.app PUnit.{u + 1} (α, (1, PUnit.unit)) :=
      rfl
    have hrhs : ((writerTypeMonad P).η.app ((writerTypeMonad N).obj PUnit.{u + 1})) p =
        (1, (α, PUnit.unit)) :=
      rfl
    have h' := (hlhs.symm.trans h).trans hrhs
    exact Prod.ext (Prod.ext_iff.mp h').1 (Prod.ext_iff.mp (Prod.ext_iff.mp h').2).1
  mul_left α₁ α₂ β := by
    let p : ((writerTypeMonad N).toFunctor ⋙ (writerTypeMonad N).toFunctor).obj
        ((writerTypeMonad P).obj PUnit.{u + 1}) :=
      (α₁, (α₂, (β, PUnit.unit)))
    have h := congrArg (fun φ ↦ φ p) (l.mul_left PUnit.{u + 1})
    have hlhs : ((writerTypeMonad N).μ.app ((writerTypeMonad P).obj PUnit.{u + 1}) ≫
        l.app PUnit.{u + 1}) p =
        l.app PUnit.{u + 1} (α₁ * α₂, (β, PUnit.unit)) :=
      rfl
    have hrhs : ((writerTypeMonad N).map (l.app PUnit.{u + 1}) ≫
        l.app ((writerTypeMonad N).obj PUnit.{u + 1}) ≫
        (writerTypeMonad P).map ((writerTypeMonad N).μ.app PUnit.{u + 1})) p =
        let r₁ := l.app PUnit.{u + 1} (α₂, (β, PUnit.unit))
        let r₂ := l.app PUnit.{u + 1} (α₁, (r₁.1, PUnit.unit))
        (r₂.1, (r₂.2.1 * r₁.2.1, PUnit.unit)) := by
      rw [types_comp_apply, types_comp_apply]
      have h1 : l.app ((writerTypeMonad N).obj PUnit.{u + 1})
          (((writerTypeMonad N).map (l.app PUnit.{u + 1})) p) =
          let r₁ := l.app PUnit.{u + 1} (α₂, (β, PUnit.unit))
          let r₂ := l.app PUnit.{u + 1} (α₁, (r₁.1, PUnit.unit))
          (r₂.1, (r₂.2.1, r₁.2)) :=
        writerNatTrans_app_eq l.toNatTrans ((writerTypeMonad N).obj PUnit.{u + 1}) α₁ _ _
      rw [h1]
      rfl
    rw [hlhs, hrhs] at h
    exact Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
  mul_right α β₁ β₂ := by
    let p : (writerTypeMonad N).obj
        (((writerTypeMonad P).toFunctor ⋙ (writerTypeMonad P).toFunctor).obj PUnit.{u + 1}) :=
      (α, (β₁, (β₂, PUnit.unit)))
    have h := congrArg (fun φ ↦ φ p) (l.mul_right PUnit.{u + 1})
    have hlhs : ((writerTypeMonad N).map ((writerTypeMonad P).μ.app PUnit.{u + 1}) ≫
        l.app PUnit.{u + 1}) p =
        l.app PUnit.{u + 1} (α, (β₁ * β₂, PUnit.unit)) :=
      rfl
    have hrhs : (l.app ((writerTypeMonad P).obj PUnit.{u + 1}) ≫
        (writerTypeMonad P).map (l.app PUnit.{u + 1}) ≫
        (writerTypeMonad P).μ.app ((writerTypeMonad N).obj PUnit.{u + 1})) p =
        let r₁ := l.app PUnit.{u + 1} (α, (β₁, PUnit.unit))
        let r₂ := l.app PUnit.{u + 1} (r₁.2.1, (β₂, PUnit.unit))
        (r₁.1 * r₂.1, (r₂.2.1, PUnit.unit)) := by
      rw [types_comp_apply, types_comp_apply]
      have h1 : l.app ((writerTypeMonad P).obj PUnit.{u + 1}) p =
          let r₁ := l.app PUnit.{u + 1} (α, (β₁, PUnit.unit))
          (r₁.1, (r₁.2.1, (β₂, PUnit.unit))) := by
        exact writerNatTrans_app_eq l.toNatTrans ((writerTypeMonad P).obj PUnit.{u + 1})
          α β₁ (β₂, PUnit.unit)
      rw [h1]
      rfl
    rw [hlhs, hrhs] at h
    exact Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1

/-- Evaluation of `ofDistributiveLaw l` on `(α, β)`. -/
@[simp, grind =]
lemma ofDistributiveLaw_apply {N P : Type u} [Group N] [Group P]
    (l : DistributiveLaw (writerTypeMonad N) (writerTypeMonad P)) (α : N) (β : P) :
    ofDistributiveLaw l (α, β) =
      let r := l.app PUnit.{u + 1} (α, (β, PUnit.unit))
      (r.1, r.2.1) :=
  rfl

/-- Equivalence between group distributive law combinators `GroupDistLaw N P` and Beck
distributive laws `DistributiveLaw (writerTypeMonad N) (writerTypeMonad P)`. -/
def equivDistributiveLaw (N P : Type u) [Group N] [Group P] :
    GroupDistLaw N P ≃ DistributiveLaw (writerTypeMonad N) (writerTypeMonad P) where
  toFun := toDistributiveLaw
  invFun := ofDistributiveLaw
  left_inv lam := by
    refine GroupDistLaw.ext_apply fun ⟨α, β⟩ ↦ ?_
    exact Prod.eta (lam (α, β))
  right_inv l := by
    apply DistributiveLaw.ext
    funext X
    exact NatTrans.congr_app ((writerNatTransEquiv N P).left_inv l.toNatTrans) X

/-- Forward application of `equivDistributiveLaw N P`. -/
@[simp, grind =]
lemma equivDistributiveLaw_apply {N P : Type u} [Group N] [Group P] (lam : GroupDistLaw N P) :
    equivDistributiveLaw N P lam = lam.toDistributiveLaw :=
  rfl

/-- Inverse application of `equivDistributiveLaw N P`. -/
@[simp, grind =]
lemma equivDistributiveLaw_symm_apply {N P : Type u} [Group N] [Group P]
    (l : DistributiveLaw (writerTypeMonad N) (writerTypeMonad P)) :
    (equivDistributiveLaw N P).symm l = ofDistributiveLaw l :=
  rfl

end MonadDistributiveLawBridge

section Constructions

/-- The trivial group distributive law `N × P → P × N` swapping the two components. -/
def trivial (N P : Type u) [Group N] [Group P] : GroupDistLaw N P where
  toFun p := (p.2, p.1)
  unit_left _ := rfl
  unit_right _ := rfl
  mul_left _ _ _ := rfl
  mul_right _ _ _ := rfl

/-- Evaluation of `GroupDistLaw.trivial N P`. -/
@[simp, grind =]
lemma trivial_apply (N P : Type u) [Group N] [Group P] (α : N) (β : P) :
    trivial N P (α, β) = (β, α) :=
  rfl

/-- Every pair of groups admits at least the trivial group distributive law. -/
instance instInhabited (N P : Type u) [Group N] [Group P] : Inhabited (GroupDistLaw N P) :=
  ⟨trivial N P⟩

/-- `GroupDistLaw.trivial N P` corresponds to `MatchedPair.trivial P N`. -/
@[simp]
lemma toMatchedPair_trivial (N P : Type u) [Group N] [Group P] :
    (trivial N P).toMatchedPair = MatchedPair.trivial P N := by
  ext <;> simp

/-- The invert-and-swap bijection `(a, b) ↦ (b⁻¹, a⁻¹)`. -/
def invSwap {A B : Type u} [Inv A] [Inv B] (p : A × B) : B × A :=
  (p.2⁻¹, p.1⁻¹)

/-- Component evaluation of `invSwap`. -/
@[simp, grind =]
lemma invSwap_apply {A B : Type u} [Inv A] [Inv B] (a : A) (b : B) :
    invSwap (a, b) = (b⁻¹, a⁻¹) :=
  rfl

/-- `invSwap` is an involution on `A × B` for involutive inversions. -/
@[simp, grind =]
lemma invSwap_invSwap {A B : Type u} [InvolutiveInv A] [InvolutiveInv B] (p : A × B) :
    invSwap (invSwap p) = p := by
  ext <;> simp [invSwap]

section Dual

section

variable {N P : Type u} [Group N] [Group P]

private lemma invSwap_apply_invSwap_apply (lam : GroupDistLaw N P) (α : N) (β : P) :
    invSwap (lam (invSwap (lam (α, β)))) = (α, β) := by
  let M := lam.toMatchedPair
  let x : ZappaSzepProduct M := ZappaSzepProduct.inr M α * ZappaSzepProduct.inl M β
  have hx : x = ⟨(lam (α, β)).1, (lam (α, β)).2⟩ := by
    change ZappaSzepProduct.inr M α * ZappaSzepProduct.inl M β = _
    rw [ZappaSzepProduct.inr_mul_inl, ZappaSzepProduct.inl_mul_inr]
    rfl
  have hxinv1 : x⁻¹ = ⟨β⁻¹, α⁻¹⟩ := by
    calc
      x⁻¹ = (ZappaSzepProduct.inr M α * ZappaSzepProduct.inl M β)⁻¹ := rfl
      _ = (ZappaSzepProduct.inl M β)⁻¹ * (ZappaSzepProduct.inr M α)⁻¹ := mul_inv_rev _ _
      _ = ZappaSzepProduct.inl M β⁻¹ * ZappaSzepProduct.inr M α⁻¹ := by rw [← map_inv, ← map_inv]
      _ = ⟨β⁻¹, α⁻¹⟩ := ZappaSzepProduct.inl_mul_inr M β⁻¹ α⁻¹
  have hxinv2 : x⁻¹ = ⟨(lam (invSwap (lam (α, β)))).1, (lam (invSwap (lam (α, β)))).2⟩ := by
    rw [hx, ZappaSzepProduct.inv_mk]
    rfl
  have heq : lam (invSwap (lam (α, β))) = (β⁻¹, α⁻¹) := by
    have hprod := hxinv2.symm.trans hxinv1
    exact Prod.ext (congrArg ZappaSzepProduct.fst hprod) (congrArg ZappaSzepProduct.snd hprod)
  rw [heq, invSwap_apply, inv_inv, inv_inv]

private lemma apply_invSwap_apply_invSwap (lam : GroupDistLaw N P) (β : P) (α : N) :
    lam (invSwap (lam (invSwap (β, α)))) = (β, α) := by
  let M := lam.toMatchedPair
  let p : N × P := invSwap (lam (invSwap (β, α)))
  have hp0 : p = invSwap (lam (α⁻¹, β⁻¹)) := rfl
  have hp : lam (α⁻¹, β⁻¹) = (p.2⁻¹, p.1⁻¹) :=
    (invSwap_invSwap (lam (α⁻¹, β⁻¹))).symm.trans (congrArg (invSwap (A := N) (B := P)) hp0).symm
  have hinv : ZappaSzepProduct.inr M α⁻¹ * ZappaSzepProduct.inl M β⁻¹ =
      ZappaSzepProduct.inl M p.2⁻¹ * ZappaSzepProduct.inr M p.1⁻¹ := by
    rw [ZappaSzepProduct.inr_mul_inl, ZappaSzepProduct.inl_mul_inr,
      ZappaSzepProduct.inl_mul_inr]
    exact ZappaSzepProduct.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  have hprod : ZappaSzepProduct.inr M p.1 * ZappaSzepProduct.inl M p.2 =
      ZappaSzepProduct.inl M β * ZappaSzepProduct.inr M α := by
    have h := (congrArg Inv.inv hinv).symm
    rw [mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv, ← map_inv, ← map_inv,
      inv_inv, inv_inv, inv_inv, inv_inv] at h
    exact h
  rw [ZappaSzepProduct.inr_mul_inl, ZappaSzepProduct.inl_mul_inr,
    ZappaSzepProduct.inl_mul_inr] at hprod
  exact Prod.ext (congrArg ZappaSzepProduct.fst hprod) (congrArg ZappaSzepProduct.snd hprod)

private lemma zappa_eq_iff_dual_fn (lam : GroupDistLaw N P) (α : N) (β : P) (β₀ : P) (α₀ : N) :
    ZappaSzepProduct.inr lam.toMatchedPair α * ZappaSzepProduct.inl lam.toMatchedPair β =
      ZappaSzepProduct.inl lam.toMatchedPair β₀ * ZappaSzepProduct.inr lam.toMatchedPair α₀ ↔
      invSwap (lam (invSwap (β₀, α₀))) = (α, β) := by
  rw [ZappaSzepProduct.inr_mul_inl, ZappaSzepProduct.inl_mul_inr, ZappaSzepProduct.inl_mul_inr]
  constructor
  · intro h
    have hlam : lam (α, β) = (β₀, α₀) :=
      Prod.ext (congrArg ZappaSzepProduct.fst h) (congrArg ZappaSzepProduct.snd h)
    rw [← hlam]
    exact invSwap_apply_invSwap_apply lam α β
  · intro h
    have hlam : lam (α, β) = (β₀, α₀) := by
      rw [← h]
      exact apply_invSwap_apply_invSwap lam β₀ α₀
    exact ZappaSzepProduct.ext (congrArg Prod.fst hlam) (congrArg Prod.snd hlam)

/-- The dual group distributive law `lam.dual : GroupDistLaw P N` defined by
`invSwap ∘ lam ∘ invSwap`, which is also the two-sided set-theoretic inverse of `lam`. -/
def dual (lam : GroupDistLaw N P) : GroupDistLaw P N where
  toFun p := invSwap (lam (invSwap p))
  unit_left α := by simp [invSwap]
  unit_right β := by simp [invSwap]
  mul_left β₁ β₂ α := by
    let f : P × N → N × P := fun p ↦ invSwap (lam (invSwap p))
    let r₁ := f (β₂, α)
    let r₂ := f (β₁, r₁.1)
    have h₁ : ZappaSzepProduct.inr lam.toMatchedPair r₁.1 *
        ZappaSzepProduct.inl lam.toMatchedPair r₁.2 =
        ZappaSzepProduct.inl lam.toMatchedPair β₂ *
          ZappaSzepProduct.inr lam.toMatchedPair α :=
      (zappa_eq_iff_dual_fn lam r₁.1 r₁.2 β₂ α).mpr rfl
    have h₂ : ZappaSzepProduct.inr lam.toMatchedPair r₂.1 *
        ZappaSzepProduct.inl lam.toMatchedPair r₂.2 =
        ZappaSzepProduct.inl lam.toMatchedPair β₁ *
          ZappaSzepProduct.inr lam.toMatchedPair r₁.1 :=
      (zappa_eq_iff_dual_fn lam r₂.1 r₂.2 β₁ r₁.1).mpr rfl
    have heq : ZappaSzepProduct.inr lam.toMatchedPair r₂.1 *
        ZappaSzepProduct.inl lam.toMatchedPair (r₂.2 * r₁.2) =
        ZappaSzepProduct.inl lam.toMatchedPair (β₁ * β₂) *
          ZappaSzepProduct.inr lam.toMatchedPair α := by
      calc
        ZappaSzepProduct.inr lam.toMatchedPair r₂.1 *
            ZappaSzepProduct.inl lam.toMatchedPair (r₂.2 * r₁.2)
            = (ZappaSzepProduct.inr lam.toMatchedPair r₂.1 *
                ZappaSzepProduct.inl lam.toMatchedPair r₂.2) *
                ZappaSzepProduct.inl lam.toMatchedPair r₁.2 := by
              rw [map_mul, mul_assoc]
        _ = ZappaSzepProduct.inl lam.toMatchedPair β₁ *
              (ZappaSzepProduct.inr lam.toMatchedPair r₁.1 *
                ZappaSzepProduct.inl lam.toMatchedPair r₁.2) := by
              rw [h₂, mul_assoc]
        _ = ZappaSzepProduct.inl lam.toMatchedPair (β₁ * β₂) *
              ZappaSzepProduct.inr lam.toMatchedPair α := by
              rw [h₁, ← mul_assoc, ← map_mul]
    exact (zappa_eq_iff_dual_fn lam r₂.1 (r₂.2 * r₁.2) (β₁ * β₂) α).mp heq
  mul_right β α₁ α₂ := by
    let f : P × N → N × P := fun p ↦ invSwap (lam (invSwap p))
    let r₁ := f (β, α₁)
    let r₂ := f (r₁.2, α₂)
    have h₁ : ZappaSzepProduct.inr lam.toMatchedPair r₁.1 *
        ZappaSzepProduct.inl lam.toMatchedPair r₁.2 =
        ZappaSzepProduct.inl lam.toMatchedPair β *
          ZappaSzepProduct.inr lam.toMatchedPair α₁ :=
      (zappa_eq_iff_dual_fn lam r₁.1 r₁.2 β α₁).mpr rfl
    have h₂ : ZappaSzepProduct.inr lam.toMatchedPair r₂.1 *
        ZappaSzepProduct.inl lam.toMatchedPair r₂.2 =
        ZappaSzepProduct.inl lam.toMatchedPair r₁.2 *
          ZappaSzepProduct.inr lam.toMatchedPair α₂ :=
      (zappa_eq_iff_dual_fn lam r₂.1 r₂.2 r₁.2 α₂).mpr rfl
    have heq : ZappaSzepProduct.inr lam.toMatchedPair (r₁.1 * r₂.1) *
        ZappaSzepProduct.inl lam.toMatchedPair r₂.2 =
        ZappaSzepProduct.inl lam.toMatchedPair β *
          ZappaSzepProduct.inr lam.toMatchedPair (α₁ * α₂) := by
      calc
        ZappaSzepProduct.inr lam.toMatchedPair (r₁.1 * r₂.1) *
            ZappaSzepProduct.inl lam.toMatchedPair r₂.2
            = ZappaSzepProduct.inr lam.toMatchedPair r₁.1 *
                (ZappaSzepProduct.inr lam.toMatchedPair r₂.1 *
                  ZappaSzepProduct.inl lam.toMatchedPair r₂.2) := by
              rw [map_mul, mul_assoc]
        _ = (ZappaSzepProduct.inr lam.toMatchedPair r₁.1 *
              ZappaSzepProduct.inl lam.toMatchedPair r₁.2) *
              ZappaSzepProduct.inr lam.toMatchedPair α₂ := by
              rw [h₂, ← mul_assoc]
        _ = ZappaSzepProduct.inl lam.toMatchedPair β *
              ZappaSzepProduct.inr lam.toMatchedPair (α₁ * α₂) := by
              rw [h₁, mul_assoc, ← map_mul]
    exact (zappa_eq_iff_dual_fn lam (r₁.1 * r₂.1) r₂.2 β (α₁ * α₂)).mp heq

/-- Definitional formula for `GroupDistLaw.dual`. -/
lemma dual_apply (lam : GroupDistLaw N P) (p : P × N) :
    lam.dual p = invSwap (lam (invSwap p)) :=
  rfl

/-- Applying `lam.dual` after `lam` recovers the input pair. -/
@[simp, grind =]
lemma dual_apply_apply (lam : GroupDistLaw N P) (p : N × P) : lam.dual (lam p) = p :=
  invSwap_apply_invSwap_apply lam p.1 p.2

/-- Applying `lam` after `lam.dual` recovers the input pair. -/
@[simp, grind =]
lemma apply_dual_apply (lam : GroupDistLaw N P) (p : P × N) : lam (lam.dual p) = p :=
  apply_invSwap_apply_invSwap lam p.1 p.2

/-- Dualizing twice recovers the original group distributive law. -/
@[simp, grind =]
lemma dual_dual (lam : GroupDistLaw N P) : lam.dual.dual = lam := by
  refine GroupDistLaw.ext_apply fun p ↦ ?_
  simp [dual_apply]

/-- View `lam : GroupDistLaw N P` as a bijection `N × P ≃ P × N` with inverse `lam.dual`. -/
@[simps]
def toEquiv (lam : GroupDistLaw N P) : N × P ≃ P × N where
  toFun := lam
  invFun := lam.dual
  left_inv := lam.dual_apply_apply
  right_inv := lam.apply_dual_apply

/-- Every group distributive law combinator `N × P → P × N` is bijective. -/
theorem bijective (lam : GroupDistLaw N P) : Function.Bijective lam :=
  lam.toEquiv.bijective

end

/-- Equivalence between `GroupDistLaw N P` and `GroupDistLaw P N` via `dual`. -/
@[simps]
def dualEquiv (N P : Type u) [Group N] [Group P] :
    GroupDistLaw N P ≃ GroupDistLaw P N where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual

/-- Dualizing the trivial distributive law gives the trivial distributive law on swapped groups. -/
@[simp]
lemma dual_trivial (N P : Type u) [Group N] [Group P] :
    (trivial N P).dual = trivial P N := by
  ext ⟨β, α⟩ <;> simp [dual_apply]

end Dual

section Product

section

variable {N₁ P₁ N₂ P₂ : Type u} [Group N₁] [Group P₁] [Group N₂] [Group P₂]

/-- Product of two group distributive laws `lam₁ : GroupDistLaw N₁ P₁` and
`lam₂ : GroupDistLaw N₂ P₂` acting componentwise on `(N₁ × N₂) × (P₁ × P₂)`. -/
def prod (lam₁ : GroupDistLaw N₁ P₁) (lam₂ : GroupDistLaw N₂ P₂) :
    GroupDistLaw (N₁ × N₂) (P₁ × P₂) where
  toFun p :=
    (((lam₁ (p.1.1, p.2.1)).1, (lam₂ (p.1.2, p.2.2)).1),
     ((lam₁ (p.1.1, p.2.1)).2, (lam₂ (p.1.2, p.2.2)).2))
  unit_left _ := by simp
  unit_right _ := by simp
  mul_left α₁ α₂ β := by
    have h₁ := lam₁.apply_mul_left α₁.1 α₂.1 β.1
    have h₂ := lam₂.apply_mul_left α₁.2 α₂.2 β.2
    dsimp only at h₁ h₂
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul]
    · exact (Prod.ext_iff.mp h₁).1
    · exact (Prod.ext_iff.mp h₂).1
    · exact (Prod.ext_iff.mp h₁).2
    · exact (Prod.ext_iff.mp h₂).2
  mul_right α β₁ β₂ := by
    have h₁ := lam₁.apply_mul_right α.1 β₁.1 β₂.1
    have h₂ := lam₂.apply_mul_right α.2 β₁.2 β₂.2
    dsimp only at h₁ h₂
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul]
    · exact (Prod.ext_iff.mp h₁).1
    · exact (Prod.ext_iff.mp h₂).1
    · exact (Prod.ext_iff.mp h₁).2
    · exact (Prod.ext_iff.mp h₂).2

/-- Evaluation of `GroupDistLaw.prod lam₁ lam₂`. -/
@[simp, grind =]
lemma prod_apply (lam₁ : GroupDistLaw N₁ P₁) (lam₂ : GroupDistLaw N₂ P₂)
    (α₁ : N₁) (α₂ : N₂) (β₁ : P₁) (β₂ : P₂) :
    (lam₁.prod lam₂) ((α₁, α₂), (β₁, β₂)) =
      (((lam₁ (α₁, β₁)).1, (lam₂ (α₂, β₂)).1),
       ((lam₁ (α₁, β₁)).2, (lam₂ (α₂, β₂)).2)) :=
  rfl

/-- Dualizing a product of distributive laws equals the product of the duals. -/
@[simp]
lemma dual_prod (lam₁ : GroupDistLaw N₁ P₁) (lam₂ : GroupDistLaw N₂ P₂) :
    (lam₁.prod lam₂).dual = lam₁.dual.prod lam₂.dual := by
  refine GroupDistLaw.ext_apply fun ⟨⟨β₁, β₂⟩, ⟨α₁, α₂⟩⟩ ↦ ?_
  rfl

end

/-- Product of two trivial distributive laws is the trivial law on the product groups. -/
@[simp]
lemma prod_trivial (N₁ P₁ N₂ P₂ : Type u) [Group N₁] [Group P₁] [Group N₂] [Group P₂] :
    (trivial N₁ P₁).prod (trivial N₂ P₂) = trivial (N₁ × N₂) (P₁ × P₂) := by
  ext ⟨⟨α₁, α₂⟩, ⟨β₁, β₂⟩⟩ <;> simp

end Product

section PermutingSubgroups

/-- Given disjoint subgroups `N, P ≤ G` satisfying the permuting condition
`∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α'`, construct the canonical group
distributive law `GroupDistLaw N P` sending `(α, β)` to the unique pair `(β', α')` with
`(β' : G) * α' = (α : G) * β`. -/
noncomputable def ofPermutingSubgroups {G : Type u} [Group G] {N P : Subgroup G}
    (hdisj : Disjoint N P)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') :
    GroupDistLaw N P where
  toFun p :=
    let h := hperm p.1.1 p.1.2 p.2.1 p.2.2
    (⟨Classical.choose h, (Classical.choose_spec h).1⟩,
     ⟨Classical.choose (Classical.choose_spec h).2,
      (Classical.choose_spec (Classical.choose_spec h).2).1⟩)
  unit_left β := Subgroup.mul_injective_of_disjoint hdisj.symm (by
    let h := hperm 1 N.one_mem β.1 β.2
    have hmul : (Classical.choose h : G) * Classical.choose (Classical.choose_spec h).2 =
        (1 : G) * β :=
      (Classical.choose_spec (Classical.choose_spec h).2).2.symm
    change Classical.choose h * Classical.choose (Classical.choose_spec h).2 = (β : G) * 1
    rw [hmul, one_mul, mul_one])
  unit_right α := Subgroup.mul_injective_of_disjoint hdisj.symm (by
    let h := hperm α.1 α.2 1 P.one_mem
    have hmul : (Classical.choose h : G) * Classical.choose (Classical.choose_spec h).2 =
        (α : G) * 1 :=
      (Classical.choose_spec (Classical.choose_spec h).2).2.symm
    change Classical.choose h * Classical.choose (Classical.choose_spec h).2 = (1 : G) * α
    rw [hmul, one_mul, mul_one])
  mul_left α₁ α₂ β := Subgroup.mul_injective_of_disjoint hdisj.symm (by
    let p₁ := hperm α₂.1 α₂.2 β.1 β.2
    let r₁ : P × N :=
      (⟨Classical.choose p₁, (Classical.choose_spec p₁).1⟩,
       ⟨Classical.choose (Classical.choose_spec p₁).2,
        (Classical.choose_spec (Classical.choose_spec p₁).2).1⟩)
    let p₂ := hperm α₁.1 α₁.2 r₁.1.1 r₁.1.2
    let r₂ : P × N :=
      (⟨Classical.choose p₂, (Classical.choose_spec p₂).1⟩,
       ⟨Classical.choose (Classical.choose_spec p₂).2,
        (Classical.choose_spec (Classical.choose_spec p₂).2).1⟩)
    let p₁₂ := hperm (α₁ * α₂).1 (α₁ * α₂).2 β.1 β.2
    have h1 : (r₁.1 : G) * r₁.2 = (α₂ : G) * β :=
      (Classical.choose_spec (Classical.choose_spec p₁).2).2.symm
    have h2 : (r₂.1 : G) * r₂.2 = (α₁ : G) * r₁.1 :=
      (Classical.choose_spec (Classical.choose_spec p₂).2).2.symm
    have h12 : Classical.choose p₁₂ * Classical.choose (Classical.choose_spec p₁₂).2 =
        ((α₁ * α₂ : N) : G) * β :=
      (Classical.choose_spec (Classical.choose_spec p₁₂).2).2.symm
    change Classical.choose p₁₂ * Classical.choose (Classical.choose_spec p₁₂).2 =
      (r₂.1 : G) * ((r₂.2 * r₁.2 : N) : G)
    calc
      Classical.choose p₁₂ * Classical.choose (Classical.choose_spec p₁₂).2
          = ((α₁ * α₂ : N) : G) * β := h12
      _ = (α₁ : G) * ((α₂ : G) * β) := by rw [Subgroup.coe_mul, mul_assoc]
      _ = ((α₁ : G) * r₁.1) * r₁.2 := by rw [← h1, mul_assoc]
      _ = ((r₂.1 : G) * r₂.2) * r₁.2 := by rw [h2]
      _ = (r₂.1 : G) * ((r₂.2 * r₁.2 : N) : G) := by rw [Subgroup.coe_mul, mul_assoc])
  mul_right α β₁ β₂ := Subgroup.mul_injective_of_disjoint hdisj.symm (by
    let p₁ := hperm α.1 α.2 β₁.1 β₁.2
    let r₁ : P × N :=
      (⟨Classical.choose p₁, (Classical.choose_spec p₁).1⟩,
       ⟨Classical.choose (Classical.choose_spec p₁).2,
        (Classical.choose_spec (Classical.choose_spec p₁).2).1⟩)
    let p₂ := hperm r₁.2.1 r₁.2.2 β₂.1 β₂.2
    let r₂ : P × N :=
      (⟨Classical.choose p₂, (Classical.choose_spec p₂).1⟩,
       ⟨Classical.choose (Classical.choose_spec p₂).2,
        (Classical.choose_spec (Classical.choose_spec p₂).2).1⟩)
    let p₁₂ := hperm α.1 α.2 (β₁ * β₂).1 (β₁ * β₂).2
    have h1 : (r₁.1 : G) * r₁.2 = (α : G) * β₁ :=
      (Classical.choose_spec (Classical.choose_spec p₁).2).2.symm
    have h2 : (r₂.1 : G) * r₂.2 = (r₁.2 : G) * β₂ :=
      (Classical.choose_spec (Classical.choose_spec p₂).2).2.symm
    have h12 : Classical.choose p₁₂ * Classical.choose (Classical.choose_spec p₁₂).2 =
        (α : G) * ((β₁ * β₂ : P) : G) :=
      (Classical.choose_spec (Classical.choose_spec p₁₂).2).2.symm
    change Classical.choose p₁₂ * Classical.choose (Classical.choose_spec p₁₂).2 =
      ((r₁.1 * r₂.1 : P) : G) * r₂.2
    calc
      Classical.choose p₁₂ * Classical.choose (Classical.choose_spec p₁₂).2
          = (α : G) * ((β₁ * β₂ : P) : G) := h12
      _ = ((α : G) * β₁) * β₂ := by rw [Subgroup.coe_mul, mul_assoc]
      _ = (r₁.1 : G) * ((r₁.2 : G) * β₂) := by rw [← h1, mul_assoc]
      _ = (r₁.1 : G) * ((r₂.1 : G) * r₂.2) := by rw [h2]
      _ = ((r₁.1 * r₂.1 : P) : G) * r₂.2 := by rw [Subgroup.coe_mul, mul_assoc])

/-- Ambient-group product identity for `ofPermutingSubgroups`:
`(β' : G) * α' = (α : G) * β` where `(β', α') = ofPermutingSubgroups hdisj hperm (α, β)`. -/
@[simp]
theorem coe_ofPermutingSubgroups_fst_mul_snd {G : Type u} [Group G] {N P : Subgroup G}
    (hdisj : Disjoint N P)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α')
    (α : N) (β : P) :
    ((ofPermutingSubgroups hdisj hperm (α, β)).1 : G) *
        (ofPermutingSubgroups hdisj hperm (α, β)).2 =
      (α : G) * β := by
  let h := hperm α.1 α.2 β.1 β.2
  exact (Classical.choose_spec (Classical.choose_spec h).2).2.symm

/-- Characterization of the output of `ofPermutingSubgroups` by ambient-group multiplication. -/
theorem ofPermutingSubgroups_apply_eq_iff {G : Type u} [Group G] {N P : Subgroup G}
    (hdisj : Disjoint N P)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α')
    (α : N) (β : P) (β' : P) (α' : N) :
    ofPermutingSubgroups hdisj hperm (α, β) = (β', α') ↔ (β' : G) * α' = (α : G) * β := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact coe_ofPermutingSubgroups_fst_mul_snd hdisj hperm α β
  · intro h
    apply Subgroup.mul_injective_of_disjoint hdisj.symm
    exact (coe_ofPermutingSubgroups_fst_mul_snd hdisj hperm α β).trans h.symm

/-- Uniqueness of `ofPermutingSubgroups`: any `lam : GroupDistLaw N P` satisfying
`(lam (α, β)).1 * (lam (α, β)).2 = α * β` in `G` equals `ofPermutingSubgroups hdisj hperm`. -/
theorem eq_ofPermutingSubgroups {G : Type u} [Group G] {N P : Subgroup G}
    (hdisj : Disjoint N P)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α')
    (lam : GroupDistLaw N P)
    (hcompat : ∀ (α : N) (β : P), ((lam (α, β)).1 : G) * (lam (α, β)).2 = (α : G) * β) :
    lam = ofPermutingSubgroups hdisj hperm := by
  refine GroupDistLaw.ext_apply fun ⟨α, β⟩ ↦ ?_
  exact ((ofPermutingSubgroups_apply_eq_iff hdisj hperm α β _ _).mpr (hcompat α β)).symm

/-- When `P.IsComplement' N` holds in `G`, `ofPermutingSubgroups` recovers `ofMatchedPair
hPN.matchedPair`. -/
theorem ofPermutingSubgroups_eq_ofMatchedPair {G : Type u} [Group G] {N P : Subgroup G}
    (hPN : P.IsComplement' N)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') :
    ofPermutingSubgroups hPN.disjoint.symm hperm = ofMatchedPair hPN.matchedPair := by
  refine (eq_ofPermutingSubgroups hPN.disjoint.symm hperm (ofMatchedPair hPN.matchedPair)
    fun α β ↦ ?_).symm
  exact hPN.coe_matchedPair_actLeft_mul_actRight α β

end PermutingSubgroups

end Constructions

end GroupDistLaw

end GroupDistributiveLaws

section KleisliAndBiInvariance

/-- A bi-invariance algebra for `lam : GroupDistLaw N P`: a set `carrier : Type u` equipped with
an action map `act : N × carrier → P × carrier` satisfying the unit and distributive-associativity
axioms over the Kleisli category `Kleisli (writerTypeMonad P)`. -/
structure BiInvariantAlgebra {N P : Type u} [Group N] [Group P]
    (lam : GroupDistLaw N P) : Type (u + 1) where
  /-- The underlying carrier set. -/
  carrier : Type u
  /-- The bi-invariant action `N × carrier → P × carrier`. -/
  act : N × carrier → P × carrier
  /-- Unit law: acting by `1 : N` yields identity response `1 : P` and fixes every element. -/
  unit : ∀ x : carrier, act (1, x) = (1, x)
  /-- Associativity law twisted by `lam`. -/
  assoc : ∀ (α' α : N) (x : carrier),
    let r₁ := act (α, x)
    let r₂ := lam (α', r₁.1)
    let r₃ := act (r₂.2, r₁.2)
    act (α' * α, x) = (r₂.1 * r₃.1, r₃.2)

namespace BiInvariantAlgebra

section CategoryStructure

variable {N P : Type u} [Group N] [Group P] {lam : GroupDistLaw N P}

/-- A morphism of bi-invariance algebras is a Kleisli map `A.carrier → P × B.carrier`
compatible with the `N`-actions modulo `lam`. -/
@[ext]
structure Hom (A B : BiInvariantAlgebra lam) : Type u where
  /-- The underlying Kleisli map `A.carrier → P × B.carrier`. -/
  toFun : A.carrier → P × B.carrier
  /-- Equivariance of Kleisli algebra morphisms modulo `lam`. -/
  comm : ∀ (α : N) (x : A.carrier),
    let r₁ := toFun x
    let r₂ := lam (α, r₁.1)
    let r₃ := B.act (r₂.2, r₁.2)
    let s₁ := A.act (α, x)
    let s₂ := toFun s₁.2
    (r₂.1 * r₃.1, r₃.2) = (s₁.1 * s₂.1, s₂.2)

/-- Category instance on `BiInvariantAlgebra lam` with Kleisli composition. -/
@[simps]
instance instCategory : Category (BiInvariantAlgebra lam) where
  Hom := Hom
  id A :=
    { toFun := fun x ↦ (1, x)
      comm := fun α x ↦ by
        dsimp only
        rw [lam.apply_one_right]
        simp }
  comp {A B C} f g :=
    { toFun := fun x ↦
        let r₁ := f.toFun x
        let r₂ := g.toFun r₁.2
        (r₁.1 * r₂.1, r₂.2)
      comm := fun α x ↦ by
        dsimp only
        have hmul := lam.apply_mul_right α (f.toFun x).1 (g.toFun (f.toFun x).2).1
        dsimp only at hmul
        rw [hmul]
        have hf := f.comm α x
        have hg := g.comm (lam (α, (f.toFun x).1)).2 (f.toFun x).2
        dsimp only at hf hg
        have hf1 := (Prod.ext_iff.mp hf).1
        have hf2 := (Prod.ext_iff.mp hf).2
        have hg1 := (Prod.ext_iff.mp hg).1
        have hg2 := (Prod.ext_iff.mp hg).2
        dsimp only at hf1 hf2 hg1 hg2
        refine Prod.ext ?_ (hg2.trans (congrArg (fun u ↦ (g.toFun u).2) hf2))
        calc
          ((lam (α, (f.toFun x).1)).1 *
              (lam ((lam (α, (f.toFun x).1)).2, (g.toFun (f.toFun x).2).1)).1) *
              (C.act ((lam ((lam (α, (f.toFun x).1)).2,
                (g.toFun (f.toFun x).2).1)).2, (g.toFun (f.toFun x).2).2)).1
              = (lam (α, (f.toFun x).1)).1 *
                  ((lam ((lam (α, (f.toFun x).1)).2, (g.toFun (f.toFun x).2).1)).1 *
                    (C.act ((lam ((lam (α, (f.toFun x).1)).2,
                      (g.toFun (f.toFun x).2).1)).2, (g.toFun (f.toFun x).2).2)).1) := by
                rw [mul_assoc]
          _ = (lam (α, (f.toFun x).1)).1 *
                ((B.act ((lam (α, (f.toFun x).1)).2, (f.toFun x).2)).1 *
                  (g.toFun (B.act ((lam (α, (f.toFun x).1)).2, (f.toFun x).2)).2).1) := by
                rw [hg1]
          _ = ((lam (α, (f.toFun x).1)).1 *
                (B.act ((lam (α, (f.toFun x).1)).2, (f.toFun x).2)).1) *
                (g.toFun (B.act ((lam (α, (f.toFun x).1)).2, (f.toFun x).2)).2).1 := by
                rw [mul_assoc]
          _ = ((A.act (α, x)).1 * (f.toFun (A.act (α, x)).2).1) *
                (g.toFun (f.toFun (A.act (α, x)).2).2).1 := by
                rw [hf1, hf2]
          _ = (A.act (α, x)).1 *
                ((f.toFun (A.act (α, x)).2).1 * (g.toFun (f.toFun (A.act (α, x)).2).2).1) := by
                rw [mul_assoc] }
  id_comp f := by ext x <;> simp
  comp_id f := by ext x <;> simp
  assoc f g h := by ext x <;> simp [mul_assoc]

attribute [local grind =] id_toFun comp_toFun

/-- Extensionality for morphisms in `BiInvariantAlgebra lam` via their Kleisli maps. -/
@[ext]
lemma hom_ext {A B : BiInvariantAlgebra lam} {f g : A ⟶ B}
    (h : ∀ x : A.carrier, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

/-- Construct an isomorphism in `BiInvariantAlgebra lam` from a strict equivariant bijection of
carriers. -/
@[simps]
def isoMk {A B : BiInvariantAlgebra lam} (e : A.carrier ≃ B.carrier)
    (he : ∀ (α : N) (x : A.carrier), B.act (α, e x) = ((A.act (α, x)).1, e (A.act (α, x)).2)) :
    A ≅ B where
  hom :=
    { toFun := fun x ↦ (1, e x)
      comm := fun α x ↦ by
        dsimp only
        rw [lam.apply_one_right α, he α x]
        simp }
  inv :=
    { toFun := fun y ↦ (1, e.symm y)
      comm := fun α y ↦ by
        dsimp only
        have h := he α (e.symm y)
        rw [e.apply_symm_apply] at h
        rw [lam.apply_one_right α, h]
        simp }
  hom_inv_id := by ext x <;> simp
  inv_hom_id := by ext y <;> simp

attribute [local grind =] isoMk_hom_toFun isoMk_inv_toFun

/-- The forgetful functor from `BiInvariantAlgebra lam` to `Kleisli (writerTypeMonad P)`. -/
def forget (lam : GroupDistLaw N P) :
    BiInvariantAlgebra lam ⥤ Kleisli (writerTypeMonad P) where
  obj A := .mk (writerTypeMonad P) A.carrier
  map f := .mk (↾f.toFun)
  map_id A := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- Carrier object of `(BiInvariantAlgebra.forget lam).obj A`. -/
@[simp, grind =]
lemma forget_obj (lam : GroupDistLaw N P) (A : BiInvariantAlgebra lam) :
    (forget lam).obj A = .mk (writerTypeMonad P) A.carrier :=
  rfl

/-- Underlying Kleisli map of `(BiInvariantAlgebra.forget lam).map f`. -/
@[simp, grind =]
lemma forget_map (lam : GroupDistLaw N P) {A B : BiInvariantAlgebra lam} (f : A ⟶ B) :
    (forget lam).map f = .mk (↾f.toFun) :=
  rfl

/-- Embed every left `N`-set in `TypeAction N` as a bi-invariance algebra with trivial `P`-action
`(α, x) ↦ (1, α • x)`. -/
@[simps]
def ofTypeAction (lam : GroupDistLaw N P) : TypeAction N ⥤ BiInvariantAlgebra lam where
  obj A :=
    { carrier := A.carrier
      act := fun p ↦ (1, p.1 • p.2)
      unit := fun x ↦ by simp
      assoc := fun α' α x ↦ by
        dsimp only
        rw [lam.apply_one_right α']
        simp [mul_smul] }
  map f :=
    { toFun := fun x ↦ (1, f.toFun x)
      comm := fun α x ↦ by
        dsimp only
        rw [lam.apply_one_right α]
        simp [f.map_smul'] }
  map_id A := by ext x <;> rfl
  map_comp f g := by ext x <;> [simp; rfl]

end CategoryStructure

end BiInvariantAlgebra

/-- Equivalence of categories between Eilenberg--Moore algebras for the lifted monad
`lam.toDistributiveLaw.kleisliMonad` on `Kleisli (writerTypeMonad P)` and
`BiInvariantAlgebra lam`. -/
@[simps! functor_obj_carrier functor_obj_act functor_map_toFun inverse_obj_A inverse_obj_a
  inverse_map_f]
def kleisliMonadAlgebraEquivBiInvariantAlgebra {N P : Type u} [Group N] [Group P]
    (lam : GroupDistLaw N P) :
    lam.toDistributiveLaw.kleisliMonad.Algebra ≌ BiInvariantAlgebra lam :=
  Equivalence.mk'
    { obj A :=
        { carrier := A.A.of
          act := fun p ↦ A.a.of p
          unit := fun x ↦ by
            let x' : ((𝟭 (Kleisli (writerTypeMonad P))).obj A.A).of := x
            have hx := congrArg (fun ψ ↦ ψ x') (congrArg Kleisli.Hom.of A.unit)
            change (1 * (A.a.of (1, x)).1, (A.a.of (1, x)).2) = (1, x) at hx
            simpa using hx
          assoc := fun α' α x ↦ by
            let p : (lam.toDistributiveLaw.kleisliMonad.obj
                (lam.toDistributiveLaw.kleisliMonad.obj A.A)).of :=
              (α', (α, x))
            have hp := congrArg (fun ψ ↦ ψ p) (congrArg Kleisli.Hom.of A.assoc)
            change (1 * (A.a.of (α' * α, x)).1, (A.a.of (α' * α, x)).2) =
              (let r₁ := A.a.of (α, x)
               let r₂ := lam (α', r₁.1)
               let r₃ := A.a.of (r₂.2, r₁.2)
               (r₂.1 * r₃.1, r₃.2)) at hp
            simpa using hp }
      map f :=
        { toFun := f.f.of
          comm := fun α x ↦ by
            let p : (lam.toDistributiveLaw.kleisliMonad.obj _).of := (α, x)
            have hp := congrArg (fun ψ ↦ ψ p) (congrArg Kleisli.Hom.of f.h)
            exact hp } }
    { obj B :=
        { A := .mk (writerTypeMonad P) B.carrier
          a := Kleisli.Hom.mk (↾(fun p : (lam.toDistributiveLaw.kleisliMonad.obj
            (.mk (writerTypeMonad P) B.carrier)).of ↦ B.act p))
          unit := by
            refine Kleisli.hom_ext (TypeCat.Hom.ext (TypeCat.Fun.ext (funext ?_)))
            change ∀ x : B.carrier, (1 * (B.act (1, x)).1, (B.act (1, x)).2) = (1, x)
            intro x
            rw [one_mul, B.unit x]
          assoc := by
            refine Kleisli.hom_ext (TypeCat.Hom.ext (TypeCat.Fun.ext (funext ?_)))
            change ∀ p : N × (N × B.carrier),
              (1 * (B.act (p.1 * p.2.1, p.2.2)).1, (B.act (p.1 * p.2.1, p.2.2)).2) =
                (let r₁ := B.act (p.2.1, p.2.2)
                 let r₂ := lam (p.1, r₁.1)
                 let r₃ := B.act (r₂.2, r₁.2)
                 (r₂.1 * r₃.1, r₃.2))
            rintro ⟨α', α, x⟩
            simpa using B.assoc α' α x }
      map {X Y} f :=
        { f := Kleisli.Hom.mk (↾f.toFun)
          h := by
            refine Kleisli.hom_ext (TypeCat.Hom.ext (TypeCat.Fun.ext (funext ?_)))
            change ∀ p : N × X.carrier,
              (let r₁ := f.toFun p.2
               let r₂ := lam (p.1, r₁.1)
               let r₃ := Y.act (r₂.2, r₁.2)
               (r₂.1 * r₃.1, r₃.2)) =
                (let s₁ := X.act (p.1, p.2)
                 let s₂ := f.toFun s₁.2
                 (s₁.1 * s₂.1, s₂.2))
            rintro ⟨α, x⟩
            exact f.comm α x } }
    (NatIso.ofComponents
      (fun A ↦ CategoryTheory.Monad.Algebra.isoMk (Iso.refl A.A) (by
        refine Kleisli.hom_ext (TypeCat.Hom.ext (TypeCat.Fun.ext (funext ?_)))
        change ∀ p : N × A.A.of, _
        rintro ⟨α, x⟩
        change (let r₁ : P × A.A.of := (1, x)
                let r₂ := lam (α, r₁.1)
                let r₃ := A.a.of (r₂.2, r₁.2)
                (r₂.1 * r₃.1, r₃.2)) =
          (let s₁ := A.a.of (α, x)
           (s₁.1 * 1, s₁.2))
        dsimp only
        rw [lam.apply_one_right α]
        simp))
      (fun f ↦ by
        refine CategoryTheory.Monad.Algebra.Hom.ext (Kleisli.hom_ext
          (TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ ?_))))
        change ((f.f.of x).1 * 1, (f.f.of x).2) = (1 * (f.f.of x).1, (f.f.of x).2)
        simp))
    (NatIso.ofComponents
      (fun B ↦ BiInvariantAlgebra.isoMk (Equiv.refl B.carrier) (fun _ _ ↦ rfl))
      (fun {X Y} f ↦ by
        ext x
        · change (f.toFun x).1 * 1 = 1 * (f.toFun x).1
          simp
        · rfl))
    (fun A ↦ by
      ext x
      · change 1 * 1 = (1 : P)
        simp
      · rfl)

attribute [local grind =] kleisliMonadAlgebraEquivBiInvariantAlgebra_functor_obj_carrier
  kleisliMonadAlgebraEquivBiInvariantAlgebra_functor_obj_act
  kleisliMonadAlgebraEquivBiInvariantAlgebra_functor_map_toFun
  kleisliMonadAlgebraEquivBiInvariantAlgebra_inverse_obj_A
  kleisliMonadAlgebraEquivBiInvariantAlgebra_inverse_obj_a
  kleisliMonadAlgebraEquivBiInvariantAlgebra_inverse_map_f

/-- The forward functor of `kleisliMonadAlgebraEquivBiInvariantAlgebra lam` commutes strictly with
the forgetful functors to `Kleisli (writerTypeMonad P)`. -/
@[simp, grind =]
lemma kleisliMonadAlgebraEquivBiInvariantAlgebra_functor_comp_forget
    {N P : Type u} [Group N] [Group P] (lam : GroupDistLaw N P) :
    (kleisliMonadAlgebraEquivBiInvariantAlgebra lam).functor ⋙ BiInvariantAlgebra.forget lam =
      lam.toDistributiveLaw.kleisliMonad.forget :=
  rfl

/-- The inverse functor of `kleisliMonadAlgebraEquivBiInvariantAlgebra lam` commutes strictly with
the forgetful functors to `Kleisli (writerTypeMonad P)`. -/
@[simp, grind =]
lemma kleisliMonadAlgebraEquivBiInvariantAlgebra_inverse_comp_forget
    {N P : Type u} [Group N] [Group P] (lam : GroupDistLaw N P) :
    (kleisliMonadAlgebraEquivBiInvariantAlgebra lam).inverse ⋙
        lam.toDistributiveLaw.kleisliMonad.forget =
      BiInvariantAlgebra.forget lam :=
  rfl

end KleisliAndBiInvariance

section Benchmarks

/-- Concrete non-semidirect group distributive law on the `4`-cycle subgroup
`ZappaSzepProduct.cycleFourSubgroup` and the point stabilizer `ZappaSzepProduct.stabThree` in
`Equiv.Perm (Fin 4)`. -/
noncomputable def permFinFourGroupDistLaw :
    GroupDistLaw ZappaSzepProduct.cycleFourSubgroup ZappaSzepProduct.stabThree :=
  GroupDistLaw.ofMatchedPair ZappaSzepProduct.isComplement'_stabThree_cycleFourSubgroup.matchedPair

/-- `permFinFourGroupDistLaw` agrees with `GroupDistLaw.ofPermutingSubgroups` for the exact
complementary subgroups `cycleFourSubgroup` and `stabThree` of `Equiv.Perm (Fin 4)`. -/
theorem permFinFourGroupDistLaw_eq_ofPermutingSubgroups :
    ∃ (hdisj : Disjoint ZappaSzepProduct.cycleFourSubgroup ZappaSzepProduct.stabThree)
      (hperm : ∀ α ∈ ZappaSzepProduct.cycleFourSubgroup, ∀ β ∈ ZappaSzepProduct.stabThree,
        ∃ β' ∈ ZappaSzepProduct.stabThree, ∃ α' ∈ ZappaSzepProduct.cycleFourSubgroup,
          α * β = β' * α'),
      permFinFourGroupDistLaw = GroupDistLaw.ofPermutingSubgroups hdisj hperm := by
  have hcomp := ZappaSzepProduct.isComplement'_stabThree_cycleFourSubgroup
  refine ⟨hcomp.disjoint.symm, fun α hα β hβ ↦ ?_,
    (GroupDistLaw.ofPermutingSubgroups_eq_ofMatchedPair hcomp _).symm⟩
  exact ⟨_, (hcomp.matchedPair.actLeft ⟨α, hα⟩ ⟨β, hβ⟩).2,
    _, (hcomp.matchedPair.actRight ⟨α, hα⟩ ⟨β, hβ⟩).2,
    (hcomp.coe_matchedPair_actLeft_mul_actRight ⟨α, hα⟩ ⟨β, hβ⟩).symm⟩

/-- `permFinFourGroupDistLaw` is strictly nontrivial (distinct from `GroupDistLaw.trivial`). -/
theorem permFinFourGroupDistLaw_ne_trivial :
    permFinFourGroupDistLaw ≠
      GroupDistLaw.trivial ZappaSzepProduct.cycleFourSubgroup ZappaSzepProduct.stabThree := by
  intro h
  have hnorm : (ZappaSzepProduct.inl
      ZappaSzepProduct.isComplement'_stabThree_cycleFourSubgroup.matchedPair).range.Normal := by
    rw [ZappaSzepProduct.normal_range_inl_iff]
    intro k h'
    exact congrArg Prod.snd (DFunLike.congr_fun h (k, h'))
  rw [ZappaSzepProduct.isComplement'_stabThree_cycleFourSubgroup.normal_range_inl_matchedPair_iff]
    at hnorm
  exact ZappaSzepProduct.not_normal_stabThree hnorm

/-- Concrete bi-invariance algebra for `GroupDistLaw.trivial (Multiplicative ℤ) (Multiplicative ℤ)`
with nontrivial response in the positive group `Multiplicative ℤ`. -/
def intMultiplicativeBiInvariantWitness :
    BiInvariantAlgebra (GroupDistLaw.trivial (Multiplicative ℤ) (Multiplicative ℤ)) where
  carrier := Multiplicative ℤ
  act p := (p.1, p.1 * p.2)
  unit _ := by simp
  assoc α' α x := by
    dsimp only
    rw [GroupDistLaw.trivial_apply]
    simp only [mul_assoc]
    exact Prod.ext (mul_comm α' α) rfl

/-- The witness `intMultiplicativeBiInvariantWitness` has nontrivial response in `P`. -/
theorem intMultiplicativeBiInvariantWitness_nontrivial_response :
    (intMultiplicativeBiInvariantWitness.act
      (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ))).1 ≠ 1 := by
  simp [intMultiplicativeBiInvariantWitness]

end Benchmarks

end Papers.arxiv_2212_07976
