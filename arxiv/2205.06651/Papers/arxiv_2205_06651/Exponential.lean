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
public import Mathlib.CategoryTheory.Elements
public import Papers.arxiv_2205_06651.Univalent

/-!
# Exponential Typoids

This module formalizes Section 5 ("Exponential typoid") of Iosif Petrakis, *Univalent typoids*
(`arXiv:2205.06651v1`), inside the Hofmann--Streicher groupoid model (`CategoryTheory.Groupoid`),
under standard Lean axioms.

Given typoids `𝒜` on `A` and `ℬ` on `B`, the dependent type family `Typfun(f) := TypoidFun 𝒜 ℬ f`
over `f : A ⥤ B` forms a functor `typfunFunctor 𝒜 ℬ : (A ⥤ B) ⥤ Type _`. Its Grothendieck
category of elements `ExpCarrier 𝒜 ℬ := (typfunFunctor 𝒜 ℬ).Elements` is automatically a groupoid
modeling the dependent sum `B^A := Σ_{f : A → B} Typfun(f)`, whose paths realize Theorem 2.7.2 of
the HoTT Book (`Σ_{α : f ⟶ g} α_* φ = θ`).

We construct the exponential equivalence relation `ExpRel` (recording the natural family
`Θ_{f,g}` and the proof `Θ_{f,g}²` that each naturality square commutes up to `≅_ℬ`, together
with the explicit 2-cell builder `ExpRel.mkOfCong`), equip `ExpCarrier 𝒜 ℬ` unconditionally
with the exponential typoid `Typoid.exp 𝒜 ℬ` (`ℬ^𝒜`), prove the sharp repaired version of
Proposition 5.1 under 2-extensionality and 2-propositionality of `ℬ`, and construct two
independent genuine non-UIP counterexamples on `Core (Type 0)` showing that omitting either
condition makes `IsUnivalent (Typoid.exp 𝒜 ℬ)` uninhabited.

## Main declarations

- `Typoid.IsTwoExtensional`, `Typoid.IsTwoProp`, `Typoid.eq_isTwoExtensional`,
  `Typoid.eq_isTwoProp`: 2-extensionality (`e ≅_ℬ d → e = d`) and 2-propositionality
  (`Subsingleton (e ≅_ℬ d)`), satisfied by every equality typoid `Typoid.eq B`.
- `typfunMap`, `typfunFunctor`, `ExpCarrier`: functorial transport of `TypoidFun 𝒜 ℬ f` along
  natural isomorphisms in `A ⥤ B` and the groupoid `B^A = Σ_{f : A → B} Typfun(f)`.
- `ExpRel`, `ExpRel.mkOfCong`, `ExpCong`, `Typoid.exp`: the equivalence relation `φ ≃_{ℬ^𝒜} θ`,
  pointwise 2-cell congruence `≅_{ℬ^𝒜}`, and the exponential typoid `ℬ^𝒜`.
- `IsUnivalent.exp`, `IsUnivalent.exp_isStrict`, `Typoid.expEqIsUnivalent`: sharp repaired
  Proposition 5.1 proving that `ℬ^𝒜` is (strictly) univalent when `ℬ` is (strictly)
  univalent, 2-extensional, and 2-propositional, instantiated on `Typoid.eq B`.
- `exp_counterexample_not_twoExtensional`: genuine non-UIP counterexample on `Core (Type 0)` where
  `ℬ` is strictly univalent and 2-propositional, yet `Typoid.exp 𝒜 ℬ` has equivalent elements with
  no path between them and hence `IsEmpty (IsUnivalent (Typoid.exp 𝒜 ℬ))`.
- `exp_counterexample_not_twoProp`: genuine non-UIP counterexample on `Core (Type 0)` where `ℬ` is
  strictly univalent and 2-extensional, yet `Typoid.exp 𝒜 ℬ` has equivalent elements with no path
  between them and hence `IsEmpty (IsUnivalent (Typoid.exp 𝒜 ℬ))`.

## Source correspondence

- `main.tex` (`arXiv:2205.06651v1`), Section 5:
  `Typfun(f)`, `B^A`, `ℬ^𝒜`, and Proposition 5.1.

## Formalization notes

1. Section 5 (`main.tex` line 1902) includes `≅_{ℬ^𝒜}` in the tuple defining `ℬ^𝒜` without writing
   its formula; we supply the canonical pointwise 2-congruence `ExpCong` (comparing two witnesses
   of `φ ≃_{ℬ^𝒜} θ` pointwise via `ℬ.Cong` on their 1-components `Θ_{f,g}`).
2. Proposition 5.1 (`main.tex` lines 2076--2086) states without extra hypotheses on `ℬ`
   that if `ℬ` is univalent then `ℬ^𝒜` is univalent. In the proof sketch, applying HoTT Theorem
   2.7.2 requires transporting `(Φ_f, U, Φ_f²)` along `Ua_ℬ ∘ Θ_{f,g}` to equal `(Φ_g, W, Φ_g²)`,
   whereas `Θ_{f,g}²` only gives `≅_ℬ`-congruence on `Φ` and gives no equality on the `Cong`-valued
   components `(U, Φ²)`. As proved by `exp_counterexample_not_twoExtensional` and
   `exp_counterexample_not_twoProp` (independently of `≅_{ℬ^𝒜}`), `Typoid.IsTwoExtensional ℬ` and
   `Typoid.IsTwoProp ℬ` are jointly necessary and sufficient (`IsUnivalent.exp`).
-/

@[expose] public section

namespace Papers.arxiv_2205_06651

open CategoryTheory

universe u v w w' u₁ v₁ w₁ w₁' u₂ v₂ w₂ w₂'

/-! ### 2-extensionality and 2-propositionality of typoids -/

namespace Typoid

section TwoLevel

variable {B : Type u} [Groupoid.{v} B]

/-- A typoid `ℬ` is *2-extensional* if `2`-congruent equivalences `e ≅_ℬ d` are equal. -/
def IsTwoExtensional (ℬ : Typoid.{u, v, w, w'} B) : Prop :=
  ∀ {x y : B} {e d : ℬ.Rel x y}, ℬ.Cong e d → e = d

theorem isTwoExtensional_def (ℬ : Typoid.{u, v, w, w'} B) :
    ℬ.IsTwoExtensional ↔ ∀ {x y : B} {e d : ℬ.Rel x y}, ℬ.Cong e d → e = d :=
  Iff.rfl

/-- A typoid `ℬ` is *2-propositional* if each `2`-congruence type `e ≅_ℬ d` is a subsingleton. -/
def IsTwoProp (ℬ : Typoid.{u, v, w, w'} B) : Prop :=
  ∀ {x y : B} {e d : ℬ.Rel x y}, Subsingleton (ℬ.Cong e d)

theorem isTwoProp_def (ℬ : Typoid.{u, v, w, w'} B) :
    ℬ.IsTwoProp ↔ ∀ {x y : B} {e d : ℬ.Rel x y}, Subsingleton (ℬ.Cong e d) :=
  Iff.rfl

/-- The equality typoid `Typoid.eq B` on any groupoid `B` is 2-extensional. -/
theorem eq_isTwoExtensional (B : Type u) [Groupoid.{v} B] :
    (Typoid.eq B).IsTwoExtensional :=
  fun i ↦ i.down

/-- The equality typoid `Typoid.eq B` on any groupoid `B` is 2-propositional. -/
theorem eq_isTwoProp (B : Type u) [Groupoid.{v} B] :
    (Typoid.eq B).IsTwoProp :=
  fun {_ _ _ _} ↦ inferInstanceAs (Subsingleton (PLift (_ = _)))

end TwoLevel

end Typoid

/-! ### Functoriality of `Typfun` and the carrier groupoid `B^A` -/

section Carrier

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]

/-- Heterogeneous congruence helper for `Typoid.congMap` along equal endpoints. -/
private theorem congMap_heq {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}
    {x x' y y' : B} {e₁ e₂ d₁ d₂ : ℬ.Rel x y}
    (he : e₁ = e₂) (hd : d₁ = d₂) (p : x ⟶ x') (q : y ⟶ y')
    {i₁ : ℬ.Cong e₁ d₁} {i₂ : ℬ.Cong e₂ d₂} (hi : HEq i₁ i₂) :
    HEq (ℬ.congMap p q i₁) (ℬ.congMap p q i₂) := by
  subst he hd
  cases hi
  exact HEq.rfl

/-- Extensionality for `TypoidFun 𝒜 ℬ f`. -/
theorem TypoidFun.ext {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}
    {f : A ⥤ B} {F G : TypoidFun 𝒜 ℬ f}
    (hphi : F.phi = G.phi)
    (hphi₂ : ∀ {x y : A} {e d : 𝒜.Rel x y} (i : 𝒜.Cong e d),
      HEq (F.phi₂ i) (G.phi₂ i))
    (hmapEqv : ∀ x : A, HEq (F.mapEqv x) (G.mapEqv x))
    (hmapComp : ∀ {x y z : A} (e₁ : 𝒜.Rel x y) (e₂ : 𝒜.Rel y z),
      HEq (F.mapComp e₁ e₂) (G.mapComp e₁ e₂)) : F = G := by
  cases F with
  | mk sF phi₂F mapEqvF mapCompF =>
    cases G with
    | mk sG phi₂G mapEqvG mapCompG =>
      cases sF with
      | mk phiF natF =>
        cases sG with
        | mk phiG natG =>
          dsimp only at hphi hphi₂ hmapEqv hmapComp
          subst hphi
          have hnat : @natF = @natG := by
            funext x x' y y' p q e
            exact Subsingleton.elim _ _
          subst hnat
          have hp₂ : @phi₂F = @phi₂G := by
            funext x y e d i
            exact eq_of_heq (hphi₂ i)
          have hme : mapEqvF = mapEqvG := by
            funext x
            exact eq_of_heq (hmapEqv x)
          have hmc : @mapCompF = @mapCompG := by
            funext x y z e₁ e₂
            exact eq_of_heq (hmapComp e₁ e₂)
          subst hp₂ hme hmc
          rfl

/-- Extensionality for `TypoidFun 𝒜 ℬ f` when `ℬ` is 2-propositional: equality of 1-associates
suffices. -/
theorem TypoidFun.ext_of_isTwoProp {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A}
    {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B} (hProp : ℬ.IsTwoProp)
    {f : A ⥤ B} {F G : TypoidFun 𝒜 ℬ f}
    (hphi : ∀ (x y : A) (e : 𝒜.Rel x y), F.phi x y e = G.phi x y e) : F = G := by
  have hphi' : F.phi = G.phi := by
    funext x y e
    exact hphi x y e
  refine TypoidFun.ext hphi' (fun {x y e d} i ↦ ?_) (fun x ↦ ?_) (fun {x y z} e₁ e₂ ↦ ?_)
  · have h1 : F.phi x y e = G.phi x y e := congrFun (congrFun (congrFun hphi' x) y) e
    have h2 : F.phi x y d = G.phi x y d := congrFun (congrFun (congrFun hphi' x) y) d
    have : Subsingleton (ℬ.Cong (G.phi x y e) (G.phi x y d)) := hProp
    refine (cast_heq (by rw [h1, h2]) (F.phi₂ i)).symm.trans ?_
    exact heq_of_eq (Subsingleton.elim _ _)
  · have h1 : F.phi x x (𝒜.eqv x) = G.phi x x (𝒜.eqv x) :=
      congrFun (congrFun (congrFun hphi' x) x) (𝒜.eqv x)
    have : Subsingleton (ℬ.Cong (G.phi x x (𝒜.eqv x)) (ℬ.eqv (f.obj x))) := hProp
    refine (cast_heq (by rw [h1]) (F.mapEqv x)).symm.trans ?_
    exact heq_of_eq (Subsingleton.elim _ _)
  · have h1 : F.phi x z (𝒜.comp e₁ e₂) = G.phi x z (𝒜.comp e₁ e₂) :=
      congrFun (congrFun (congrFun hphi' x) z) (𝒜.comp e₁ e₂)
    have h2 : F.phi x y e₁ = G.phi x y e₁ := congrFun (congrFun (congrFun hphi' x) y) e₁
    have h3 : F.phi y z e₂ = G.phi y z e₂ := congrFun (congrFun (congrFun hphi' y) z) e₂
    have : Subsingleton
        (ℬ.Cong (G.phi x z (𝒜.comp e₁ e₂)) (ℬ.comp (G.phi x y e₁) (G.phi y z e₂))) := hProp
    refine (cast_heq (by rw [h1, h2, h3]) (F.mapComp e₁ e₂)).symm.trans ?_
    exact heq_of_eq (Subsingleton.elim _ _)

/-- Transport of a typoid-function structure `F : TypoidFun 𝒜 ℬ f` along a natural isomorphism
`α : f ⟶ g` in the functor groupoid `A ⥤ B`. -/
def typfunMap (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    {f g : A ⥤ B} (α : f ⟶ g) (F : TypoidFun 𝒜 ℬ f) : TypoidFun 𝒜 ℬ g where
  phi x y e := ℬ.transport (α.app x) (α.app y) (F.phi x y e)
  phi_nat {x x' y y'} p q e := by
    rw [F.phi_nat p q e, ← Setoid₁.transport_comp, ← Setoid₁.transport_comp,
      α.naturality p, α.naturality q]
  phi₂ {x y e d} i := ℬ.congMap (α.app x) (α.app y) (F.phi₂ i)
  mapEqv x :=
    cast (congrArg (ℬ.Cong _) (Setoid₁.transport_eqv ℬ.toSetoid₁ (α.app x)))
      (ℬ.congMap (α.app x) (α.app x) (F.mapEqv x))
  mapComp {x y z} e₁ e₂ :=
    cast (congrArg (ℬ.Cong _)
        (ℬ.toSetoid₁.transport_comp_rel (α.app x) (α.app y) (α.app z)
          (F.phi x y e₁) (F.phi y z e₂)))
      (ℬ.congMap (α.app x) (α.app z) (F.mapComp e₁ e₂))

@[simp]
theorem typfunMap_phi (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    {f g : A ⥤ B} (α : f ⟶ g) (F : TypoidFun 𝒜 ℬ f) (x y : A) (e : 𝒜.Rel x y) :
    (typfunMap 𝒜 ℬ α F).phi x y e = ℬ.transport (α.app x) (α.app y) (F.phi x y e) :=
  rfl

@[simp]
theorem typfunMap_id (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (f : A ⥤ B) (F : TypoidFun 𝒜 ℬ f) :
    typfunMap 𝒜 ℬ (𝟙 f) F = F := by
  have hphi : (typfunMap 𝒜 ℬ (𝟙 f) F).phi = F.phi := by
    funext x y e
    exact Setoid₁.transport_id ℬ.toSetoid₁ (F.phi x y e)
  exact TypoidFun.ext hphi
    (fun i ↦ ℬ.congMap_id (F.phi₂ i))
    (fun x ↦ (cast_heq _ _).trans (ℬ.congMap_id (F.mapEqv x)))
    (fun e₁ e₂ ↦ (cast_heq _ _).trans (ℬ.congMap_id (F.mapComp e₁ e₂)))

@[simp]
theorem typfunMap_comp (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    {f g h : A ⥤ B} (α : f ⟶ g) (β : g ⟶ h) (F : TypoidFun 𝒜 ℬ f) :
    typfunMap 𝒜 ℬ (α ≫ β) F = typfunMap 𝒜 ℬ β (typfunMap 𝒜 ℬ α F) := by
  have hphi : (typfunMap 𝒜 ℬ (α ≫ β) F).phi =
      (typfunMap 𝒜 ℬ β (typfunMap 𝒜 ℬ α F)).phi := by
    funext x y e
    exact Setoid₁.transport_comp ℬ.toSetoid₁
      (α.app x) (β.app x) (α.app y) (β.app y) (F.phi x y e)
  refine TypoidFun.ext hphi
    (fun {x y _ _} i ↦ ℬ.congMap_comp (α.app x) (β.app x) (α.app y) (β.app y) (F.phi₂ i))
    (fun x ↦ ?_)
    (fun {x y z} e₁ e₂ ↦ ?_)
  · dsimp only [typfunMap]
    have hEq : ℬ.transport (α.app x) (α.app x) (ℬ.eqv (f.obj x)) = ℬ.eqv (g.obj x) :=
      Setoid₁.transport_eqv ℬ.toSetoid₁ (α.app x)
    have hCast : ℬ.Cong (ℬ.transport (α.app x) (α.app x) (F.phi x x (𝒜.eqv x)))
          (ℬ.transport (α.app x) (α.app x) (ℬ.eqv (f.obj x))) =
        ℬ.Cong (ℬ.transport (α.app x) (α.app x) (F.phi x x (𝒜.eqv x))) (ℬ.eqv (g.obj x)) :=
      congrArg (ℬ.Cong _) hEq
    refine (cast_heq _ _).trans ?_
    refine (ℬ.congMap_comp (α.app x) (β.app x) (α.app x) (β.app x) (F.mapEqv x)).trans ?_
    refine (congMap_heq rfl hEq (β.app x) (β.app x)
      (cast_heq hCast (ℬ.congMap (α.app x) (α.app x) (F.mapEqv x))).symm).trans ?_
    exact (cast_heq _ _).symm
  · dsimp only [typfunMap]
    have hEq : ℬ.transport (α.app x) (α.app z)
          (ℬ.comp (F.phi x y e₁) (F.phi y z e₂)) =
        ℬ.comp (ℬ.transport (α.app x) (α.app y) (F.phi x y e₁))
          (ℬ.transport (α.app y) (α.app z) (F.phi y z e₂)) :=
      ℬ.toSetoid₁.transport_comp_rel (α.app x) (α.app y) (α.app z)
        (F.phi x y e₁) (F.phi y z e₂)
    have hCast : ℬ.Cong (ℬ.transport (α.app x) (α.app z) (F.phi x z (𝒜.comp e₁ e₂)))
          (ℬ.transport (α.app x) (α.app z) (ℬ.comp (F.phi x y e₁) (F.phi y z e₂))) =
        ℬ.Cong (ℬ.transport (α.app x) (α.app z) (F.phi x z (𝒜.comp e₁ e₂)))
          (ℬ.comp (ℬ.transport (α.app x) (α.app y) (F.phi x y e₁))
            (ℬ.transport (α.app y) (α.app z) (F.phi y z e₂))) :=
      congrArg (ℬ.Cong _) hEq
    refine (cast_heq _ _).trans ?_
    refine (ℬ.congMap_comp (α.app x) (β.app x) (α.app z) (β.app z)
      (F.mapComp e₁ e₂)).trans ?_
    refine (congMap_heq rfl hEq (β.app x) (β.app z)
      (cast_heq hCast (ℬ.congMap (α.app x) (α.app z) (F.mapComp e₁ e₂))).symm).trans ?_
    exact (cast_heq _ _).symm

/-- The dependent type family `Typfun : (A ⥤ B) ⥤ Type _` sending `f : A ⥤ B` to
`TypoidFun 𝒜 ℬ f` (Section 5 of `arXiv:2205.06651`). -/
@[implicit_reducible]
def typfunFunctor (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) :
    (A ⥤ B) ⥤ Type (max u₁ v₁ w₁ w₁' w₂ w₂') where
  obj f := TypoidFun 𝒜 ℬ f
  map α := TypeCat.ofHom (typfunMap 𝒜 ℬ α)
  map_id f := by
    ext F
    exact typfunMap_id 𝒜 ℬ f F
  map_comp α β := by
    ext F
    exact typfunMap_comp 𝒜 ℬ α β F

/-- Evaluation of `typfunFunctor` on objects. -/
@[simp]
theorem typfunFunctor_obj (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (f : A ⥤ B) :
    (typfunFunctor 𝒜 ℬ).obj f = TypoidFun 𝒜 ℬ f :=
  rfl

/-- Evaluation of `typfunFunctor` on morphisms. -/
theorem typfunFunctor_map_apply (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) {f g : A ⥤ B} (α : f ⟶ g) (F : TypoidFun 𝒜 ℬ f) :
    (typfunFunctor 𝒜 ℬ).map α F = typfunMap 𝒜 ℬ α F :=
  rfl

/-- The carrier groupoid `B^A := Σ_{f : A → B} Typfun(f)` of the exponential typoid `ℬ^𝒜`,
realized as the Grothendieck category of elements `(typfunFunctor 𝒜 ℬ).Elements`. -/
abbrev ExpCarrier (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) :
    Type (max u₁ v₁ u₂ v₂ w₁ w₁' w₂ w₂') :=
  (typfunFunctor 𝒜 ℬ).Elements

/-- Constructor for canonical elements `(f, F)` of `ExpCarrier 𝒜 ℬ`. -/
abbrev ExpCarrier.mk' {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}
    (f : A ⥤ B) (F : TypoidFun 𝒜 ℬ f) : ExpCarrier 𝒜 ℬ :=
  (typfunFunctor 𝒜 ℬ).elementsMk f F

@[simp]
theorem expCarrier_inv_hom {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}
    {φ θ : ExpCarrier 𝒜 ℬ} (γ : φ ⟶ θ) :
    (Groupoid.inv γ).hom = Groupoid.inv γ.hom :=
  rfl

end Carrier

/-! ### Equivalence relation, 2-congruence, and typoid structure on `ℬ^𝒜` -/

section ExponentialTypoid

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}

/-- Underlying typoid-function structure of an element `φ : ExpCarrier 𝒜 ℬ`. -/
abbrev ExpCarrier.funVal (φ : ExpCarrier 𝒜 ℬ) : TypoidFun 𝒜 ℬ φ.obj :=
  φ.val

/-- The equivalence type `φ ≃_{ℬ^𝒜} θ` between elements `φ, θ : B^A` in Section 5 of
`arXiv:2205.06651`, consisting of a natural family `Θ_{f,g}(x) : f(x) ≃_ℬ g(x)` and a proof
`Θ_{f,g}²` that every square `Φ_f(x, y, e) *_ℬ Θ_{f,g}(y) ≅_ℬ Θ_{f,g}(x) *_ℬ Φ_g(x, y, e)`
commutes (`main.tex` lines 1906--1926). Using `Nonempty` on `theta₂` makes `ExpRel` functorial
on `ExpCarrier 𝒜 ℬ × ExpCarrier 𝒜 ℬ` for arbitrary typoids `𝒜, ℬ` without requiring 3-level
naturality laws on `ℬ.Cong`, while remaining canonically equivalent to the data-valued
`Σ`-type whenever `ℬ.IsTwoProp` holds (the exact setting of `IsUnivalent.exp`); `ExpRel.mkOfCong`
builds elements directly from an explicit family of 2-cells. -/
@[ext]
structure ExpRel (φ θ : ExpCarrier 𝒜 ℬ) : Type (max u₁ w₂) where
  /-- Pointwise equivalence `Θ_{f,g}(x) : f(x) ≃_ℬ g(x)`. -/
  theta : ∀ x : A, ℬ.Rel (φ.obj.obj x) (θ.obj.obj x)
  /-- Naturality of `Θ_{f,g}` as a dependent function in the groupoid model. -/
  theta_nat : ∀ {x x' : A} (p : x ⟶ x'),
      theta x' = ℬ.transport (φ.obj.map p) (θ.obj.map p) (theta x)
  /-- Commutativity witness `Θ_{f,g}²(x, y, e)` up to `≅_ℬ` (`main.tex` line 1911:
  "`Θ_{f,g}²(x, y, e)` is a proof that the following diagram commutes"). -/
  theta₂ : ∀ {x y : A} (e : 𝒜.Rel x y),
      Nonempty (ℬ.Cong (ℬ.comp (φ.funVal.phi x y e) (theta y))
        (ℬ.comp (theta x) (θ.funVal.phi x y e)))

/-- Constructive builder for `ExpRel φ θ` from an explicit family of 2-cells `Θ_{f,g}²`. -/
def ExpRel.mkOfCong {φ θ : ExpCarrier 𝒜 ℬ}
    (theta : ∀ x : A, ℬ.Rel (φ.obj.obj x) (θ.obj.obj x))
    (theta_nat : ∀ {x x' : A} (p : x ⟶ x'),
      theta x' = ℬ.transport (φ.obj.map p) (θ.obj.map p) (theta x))
    (theta₂ : ∀ {x y : A} (e : 𝒜.Rel x y),
      ℬ.Cong (ℬ.comp (φ.funVal.phi x y e) (theta y))
        (ℬ.comp (theta x) (θ.funVal.phi x y e))) :
    ExpRel φ θ where
  theta := theta
  theta_nat := theta_nat
  theta₂ e := ⟨theta₂ e⟩

@[simp]
theorem ExpRel.mkOfCong_theta {φ θ : ExpCarrier 𝒜 ℬ}
    (theta : ∀ x : A, ℬ.Rel (φ.obj.obj x) (θ.obj.obj x))
    (theta_nat : ∀ {x x' : A} (p : x ⟶ x'),
      theta x' = ℬ.transport (φ.obj.map p) (θ.obj.map p) (theta x))
    (theta₂ : ∀ {x y : A} (e : 𝒜.Rel x y),
      ℬ.Cong (ℬ.comp (φ.funVal.phi x y e) (theta y))
        (ℬ.comp (theta x) (θ.funVal.phi x y e)))
    (x : A) :
    (ExpRel.mkOfCong theta theta_nat theta₂).theta x = theta x :=
  rfl

/-- Transport of an exponential equivalence `e : ExpRel φ θ` along paths `γ : φ ⟶ φ'` and
`δ : θ ⟶ θ'` in `ExpCarrier 𝒜 ℬ`. -/
def expRelTransport {φ φ' θ θ' : ExpCarrier 𝒜 ℬ} (γ : φ ⟶ φ') (δ : θ ⟶ θ')
    (e : ExpRel φ θ) : ExpRel φ' θ' where
  theta x := ℬ.transport (γ.hom.app x) (δ.hom.app x) (e.theta x)
  theta_nat {x x'} p := by
    rw [e.theta_nat p, ← Setoid₁.transport_comp, ← Setoid₁.transport_comp,
      γ.hom.naturality p, δ.hom.naturality p]
  theta₂ {x y} r := by
    obtain ⟨sq⟩ := e.theta₂ r
    have hγ : φ'.funVal.phi x y r =
        ℬ.transport (γ.hom.app x) (γ.hom.app y) (φ.funVal.phi x y r) :=
      congrArg (fun F : TypoidFun 𝒜 ℬ φ'.obj ↦ F.phi x y r) γ.map_val.symm
    have hδ : θ'.funVal.phi x y r =
        ℬ.transport (δ.hom.app x) (δ.hom.app y) (θ.funVal.phi x y r) :=
      congrArg (fun F : TypoidFun 𝒜 ℬ θ'.obj ↦ F.phi x y r) δ.map_val.symm
    have hL : ℬ.eqvRel.map (γ.hom.app x, δ.hom.app y)
        (ℬ.comp (φ.funVal.phi x y r) (e.theta y)) =
        ℬ.comp (φ'.funVal.phi x y r) (ℬ.transport (γ.hom.app y) (δ.hom.app y) (e.theta y)) := by
      rw [hγ]
      exact ℬ.toSetoid₁.transport_comp_rel (γ.hom.app x) (γ.hom.app y) (δ.hom.app y)
        (φ.funVal.phi x y r) (e.theta y)
    have hR : ℬ.eqvRel.map (γ.hom.app x, δ.hom.app y)
        (ℬ.comp (e.theta x) (θ.funVal.phi x y r)) =
        ℬ.comp (ℬ.transport (γ.hom.app x) (δ.hom.app x) (e.theta x)) (θ'.funVal.phi x y r) := by
      rw [hδ]
      exact ℬ.toSetoid₁.transport_comp_rel (γ.hom.app x) (δ.hom.app x) (δ.hom.app y)
        (e.theta x) (θ.funVal.phi x y r)
    exact ⟨cast (by rw [hL, hR]) (ℬ.congMap (γ.hom.app x) (δ.hom.app y) sq)⟩

@[simp]
theorem expRelTransport_theta {φ φ' θ θ' : ExpCarrier 𝒜 ℬ} (γ : φ ⟶ φ') (δ : θ ⟶ θ')
    (e : ExpRel φ θ) (x : A) :
    (expRelTransport γ δ e).theta x =
      ℬ.transport (γ.hom.app x) (δ.hom.app x) (e.theta x) :=
  rfl

@[simp]
theorem expRelTransport_id {φ θ : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ) :
    expRelTransport (𝟙 φ) (𝟙 θ) e = e := by
  ext x
  exact Setoid₁.transport_id ℬ.toSetoid₁ (e.theta x)

@[simp]
theorem expRelTransport_comp {φ φ' φ'' θ θ' θ'' : ExpCarrier 𝒜 ℬ}
    (γ₁ : φ ⟶ φ') (γ₂ : φ' ⟶ φ'') (δ₁ : θ ⟶ θ') (δ₂ : θ' ⟶ θ'') (e : ExpRel φ θ) :
    expRelTransport (γ₁ ≫ γ₂) (δ₁ ≫ δ₂) e =
      expRelTransport γ₂ δ₂ (expRelTransport γ₁ δ₁ e) := by
  ext x
  exact Setoid₁.transport_comp ℬ.toSetoid₁
    (γ₁.hom.app x) (γ₂.hom.app x) (δ₁.hom.app x) (δ₂.hom.app x) (e.theta x)

/-- Reflexivity `eqv_φ : φ ≃_{ℬ^𝒜} φ` in the exponential typoid (`main.tex` lines 1952--1972). -/
def expEqv (φ : ExpCarrier 𝒜 ℬ) : ExpRel φ φ :=
  ExpRel.mkOfCong
    (fun x ↦ ℬ.eqv (φ.obj.obj x))
    (fun p ↦ (Setoid₁.transport_eqv ℬ.toSetoid₁ (φ.obj.map p)).symm)
    (fun e ↦ ℬ.congTrans (ℬ.rightUnit (φ.funVal.phi _ _ e))
      (ℬ.congSymm (ℬ.leftUnit (φ.funVal.phi _ _ e))))

/-- Composition `e *_{ℬ^𝒜} d : φ ≃_{ℬ^𝒜} η` in the exponential typoid via vertical pasting of
commutative squares (`main.tex` lines 1985--2033). -/
def expComp {φ θ η : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ) (d : ExpRel θ η) : ExpRel φ η where
  theta x := ℬ.comp (e.theta x) (d.theta x)
  theta_nat p := by
    rw [e.theta_nat p, d.theta_nat p,
      ← ℬ.toSetoid₁.transport_comp_rel (φ.obj.map p) (θ.obj.map p) (η.obj.map p)]
  theta₂ {x y} r := by
    obtain ⟨sq₁⟩ := e.theta₂ r
    obtain ⟨sq₂⟩ := d.theta₂ r
    exact ⟨ℬ.congTrans
      (ℬ.congSymm (ℬ.assoc (φ.funVal.phi x y r) (e.theta y) (d.theta y)))
      (ℬ.congTrans
        (ℬ.compCong sq₁ (ℬ.congRefl (d.theta y)))
        (ℬ.congTrans
          (ℬ.assoc (e.theta x) (θ.funVal.phi x y r) (d.theta y))
          (ℬ.congTrans
            (ℬ.compCong (ℬ.congRefl (e.theta x)) sq₂)
            (ℬ.congSymm (ℬ.assoc (e.theta x) (d.theta x) (η.funVal.phi x y r))))))⟩

/-- Inversion `e⁻¹ : θ ≃_{ℬ^𝒜} φ` in the exponential typoid, derived from `Θ_{f,g}²(x, y, r⁻¹)`
and preservation of inverses (`main.tex` lines 2034--2070). -/
def expInv {φ θ : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ) : ExpRel θ φ where
  theta x := ℬ.inv (e.theta x)
  theta_nat p := by
    rw [e.theta_nat p, Setoid₁.transport_inv]
  theta₂ {y x} r := by
    obtain ⟨hsq⟩ := e.theta₂ (𝒜.inv r)
    have hinv : ℬ.Cong
        (ℬ.inv (ℬ.comp (φ.funVal.phi x y (𝒜.inv r)) (e.theta y)))
        (ℬ.inv (ℬ.comp (e.theta x) (θ.funVal.phi x y (𝒜.inv r)))) :=
      ℬ.inv_cong hsq
    have hinvMul : ∀ {a b c : B} (u : ℬ.Rel a b) (v : ℬ.Rel b c),
        ℬ.Cong (ℬ.inv (ℬ.comp u v)) (ℬ.comp (ℬ.inv v) (ℬ.inv u)) := by
      intro a b c u v
      have hc : ℬ.Cong (ℬ.comp (ℬ.comp u v) (ℬ.comp (ℬ.inv v) (ℬ.inv u))) (ℬ.eqv a) :=
        ℬ.congTrans (ℬ.assoc u v (ℬ.comp (ℬ.inv v) (ℬ.inv u)))
          (ℬ.congTrans
            (ℬ.compCong (ℬ.congRefl u)
              (ℬ.congTrans (ℬ.congSymm (ℬ.assoc v (ℬ.inv v) (ℬ.inv u)))
                (ℬ.congTrans (ℬ.compCong (ℬ.rightInv v) (ℬ.congRefl (ℬ.inv u)))
                  (ℬ.leftUnit (ℬ.inv u)))))
            (ℬ.rightInv u))
      have h1 : ℬ.Cong
          (ℬ.comp (ℬ.inv (ℬ.comp u v)) (ℬ.comp (ℬ.comp u v) (ℬ.comp (ℬ.inv v) (ℬ.inv u))))
          (ℬ.comp (ℬ.inv (ℬ.comp u v)) (ℬ.eqv a)) :=
        ℬ.compCong (ℬ.congRefl _) hc
      have h2 : ℬ.Cong
          (ℬ.comp (ℬ.comp (ℬ.inv (ℬ.comp u v)) (ℬ.comp u v)) (ℬ.comp (ℬ.inv v) (ℬ.inv u)))
          (ℬ.comp (ℬ.eqv c) (ℬ.comp (ℬ.inv v) (ℬ.inv u))) :=
        ℬ.compCong (ℬ.leftInv (ℬ.comp u v)) (ℬ.congRefl _)
      exact ℬ.congTrans (ℬ.congSymm (ℬ.rightUnit _))
        (ℬ.congTrans (ℬ.congSymm h1)
          (ℬ.congTrans (ℬ.congSymm (ℬ.assoc _ _ _))
            (ℬ.congTrans h2 (ℬ.leftUnit _))))
    have hL : ℬ.Cong
        (ℬ.inv (ℬ.comp (φ.funVal.phi x y (𝒜.inv r)) (e.theta y)))
        (ℬ.comp (ℬ.inv (e.theta y)) (φ.funVal.phi y x r)) :=
      ℬ.congTrans (hinvMul _ _)
        (ℬ.compCong (ℬ.congRefl _)
          (ℬ.congTrans (ℬ.inv_cong (φ.funVal.map_inv_cong r))
            (ℬ.inv_inv_cong (φ.funVal.phi y x r))))
    have hR : ℬ.Cong
        (ℬ.inv (ℬ.comp (e.theta x) (θ.funVal.phi x y (𝒜.inv r))))
        (ℬ.comp (θ.funVal.phi y x r) (ℬ.inv (e.theta x))) :=
      ℬ.congTrans (hinvMul _ _)
        (ℬ.compCong
          (ℬ.congTrans (ℬ.inv_cong (θ.funVal.map_inv_cong r))
            (ℬ.inv_inv_cong (θ.funVal.phi y x r)))
          (ℬ.congRefl _))
    exact ⟨ℬ.congTrans (ℬ.congSymm hR) (ℬ.congTrans (ℬ.congSymm hinv) hL)⟩

/-- Pointwise 2-cell congruence `e ≅_{ℬ^𝒜} d` on `ExpRel φ θ`, supplying the canonical 2-level
equivalence relation omitted in Section 5 (`main.tex` line 1902). -/
def ExpCong {φ θ : ExpCarrier 𝒜 ℬ} (e d : ExpRel φ θ) : Type (max u₁ w₂') :=
  ∀ x : A, ℬ.Cong (e.theta x) (d.theta x)

theorem expCong_def {φ θ : ExpCarrier 𝒜 ℬ} (e d : ExpRel φ θ) :
    ExpCong e d = ∀ x : A, ℬ.Cong (e.theta x) (d.theta x) :=
  rfl

/-- The exponential typoid `ℬ^𝒜` on `ExpCarrier 𝒜 ℬ` (Section 5 of `arXiv:2205.06651`), defined
unconditionally for any typoids `𝒜` and `ℬ`. -/
@[implicit_reducible]
def Typoid.exp (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) :
    Typoid.{max u₁ v₁ u₂ v₂ w₁ w₁' w₂ w₂', max u₁ v₂,
      max u₁ w₂, max u₁ w₂'} (ExpCarrier 𝒜 ℬ) where
  eqvRel :=
    { obj := fun φθ ↦ ExpRel φθ.1 φθ.2
      map := fun γδ ↦ TypeCat.ofHom (expRelTransport γδ.1 γδ.2)
      map_id := fun _ ↦ by
        ext e x
        exact Setoid₁.transport_id ℬ.toSetoid₁ (e.theta x)
      map_comp := fun _ _ ↦ by
        ext e x
        exact Setoid₁.transport_comp ℬ.toSetoid₁ _ _ _ _ (e.theta x) }
  eqv := expEqv
  eqv_nat γ := by
    ext x
    exact Setoid₁.transport_eqv ℬ.toSetoid₁ (γ.hom.app x)
  comp := expComp
  comp_nat γ δ η e₁ e₂ := by
    ext x
    exact ℬ.toSetoid₁.transport_comp_rel (γ.hom.app x) (δ.hom.app x) (η.hom.app x)
      (e₁.theta x) (e₂.theta x)
  inv := expInv
  inv_nat γ δ e := by
    ext x
    exact Setoid₁.transport_inv ℬ.toSetoid₁ (γ.hom.app x) (δ.hom.app x) (e.theta x)
  Cong := ExpCong
  congMap γ δ i x := ℬ.congMap (γ.hom.app x) (δ.hom.app x) (i x)
  congMap_id i := by
    refine Function.hfunext rfl fun x _ hx ↦ ?_
    cases hx
    exact ℬ.congMap_id (i x)
  congMap_comp γ₁ γ₂ δ₁ δ₂ i := by
    refine Function.hfunext rfl fun x _ hx ↦ ?_
    cases hx
    exact ℬ.congMap_comp (γ₁.hom.app x) (γ₂.hom.app x) (δ₁.hom.app x) (δ₂.hom.app x) (i x)
  congRefl e x := ℬ.congRefl (e.theta x)
  congSymm i x := ℬ.congSymm (i x)
  congTrans i j x := ℬ.congTrans (i x) (j x)
  leftUnit e x := ℬ.leftUnit (e.theta x)
  rightUnit e x := ℬ.rightUnit (e.theta x)
  rightInv e x := ℬ.rightInv (e.theta x)
  leftInv e x := ℬ.leftInv (e.theta x)
  assoc e₁ e₂ e₃ x := ℬ.assoc (e₁.theta x) (e₂.theta x) (e₃.theta x)
  compCong i j x := ℬ.compCong (i x) (j x)

@[simp]
theorem Typoid.exp_rel (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (φ θ : ExpCarrier 𝒜 ℬ) :
    (Typoid.exp 𝒜 ℬ).Rel φ θ = ExpRel φ θ :=
  rfl

@[simp]
theorem Typoid.exp_eqv_theta (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    (φ : ExpCarrier 𝒜 ℬ) (x : A) :
    ((Typoid.exp 𝒜 ℬ).eqv φ).theta x = ℬ.eqv (φ.obj.obj x) :=
  rfl

@[simp]
theorem Typoid.exp_comp_theta (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    {φ θ η : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ) (d : ExpRel θ η) (x : A) :
    ((Typoid.exp 𝒜 ℬ).comp e d).theta x = ℬ.comp (e.theta x) (d.theta x) :=
  rfl

@[simp]
theorem Typoid.exp_inv_theta (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B)
    {φ θ : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ) (x : A) :
    ((Typoid.exp 𝒜 ℬ).inv e).theta x = ℬ.inv (e.theta x) :=
  rfl

/-- Pointwise evaluation of transport in `Typoid.exp 𝒜 ℬ`. -/
@[simp]
theorem Typoid.exp_transport_theta (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) {φ φ' θ θ' : ExpCarrier 𝒜 ℬ}
    (γ : φ ⟶ φ') (δ : θ ⟶ θ') (e : ExpRel φ θ) (x : A) :
    ((Typoid.exp 𝒜 ℬ).transport γ δ e).theta x =
      ℬ.transport (γ.hom.app x) (δ.hom.app x) (e.theta x) :=
  rfl

/-- Pointwise evaluation of `idtoEqv` on the exponential typoid `Typoid.exp 𝒜 ℬ`. -/
theorem Typoid.exp_idtoEqv_theta (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A)
    (ℬ : Typoid.{u₂, v₂, w₂, w₂'} B) (φ θ : ExpCarrier 𝒜 ℬ) (γ : φ ⟶ θ) (x : A) :
    ((Typoid.exp 𝒜 ℬ).idtoEqv.phi φ θ γ).theta x =
      ℬ.idtoEqv.phi (φ.obj.obj x) (θ.obj.obj x) (γ.hom.app x) :=
  rfl

end ExponentialTypoid

/-! ### Sharp repaired Proposition 5.1: univalence of `ℬ^𝒜` -/

namespace IsUnivalent

section ExponentialUnivalence

variable {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
variable {𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A} {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B}

/-- Underlying natural isomorphism `f ⟶ g` induced by an exponential equivalence `e : φ ≃_{ℬ^𝒜} θ`
when `ℬ` is univalent (`main.tex` lines 2084--2085). -/
def expUaNatTrans (hB : IsUnivalent ℬ) {φ θ : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ) :
    φ.obj ⟶ θ.obj where
  app x := hB.ua (φ.obj.obj x) (θ.obj.obj x) (e.theta x)
  naturality {x y} p := by
    have hnat : hB.ua (φ.obj.obj y) (θ.obj.obj y) (e.theta y) =
        Groupoid.inv (φ.obj.map p) ≫ hB.ua (φ.obj.obj x) (θ.obj.obj x) (e.theta x) ≫
          θ.obj.map p := by
      rw [e.theta_nat p, hB.ua_nat]
    rw [hnat]
    simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id_assoc]

@[simp]
theorem expUaNatTrans_app (hB : IsUnivalent ℬ) {φ θ : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ)
    (x : A) :
    (hB.expUaNatTrans e).app x = hB.ua (φ.obj.obj x) (θ.obj.obj x) (e.theta x) :=
  rfl

/-- Pointwise `≅_ℬ`-congruence between the transported 1-associate `Φ_f` along `expUaNatTrans` and
`Φ_g`, proved from `Θ_{f,g}²` and `Typoid.transport_cong`. -/
theorem expUaNatTrans_phi_cong (hB : IsUnivalent ℬ) {φ θ : ExpCarrier 𝒜 ℬ} (e : ExpRel φ θ)
    {x y : A} (r : 𝒜.Rel x y) :
    Nonempty (ℬ.Cong
      ((typfunMap 𝒜 ℬ (hB.expUaNatTrans e) φ.funVal).phi x y r)
      (θ.funVal.phi x y r)) := by
  obtain ⟨sq⟩ := e.theta₂ r
  have ht := ℬ.transport_cong ((hB.expUaNatTrans e).app x) ((hB.expUaNatTrans e).app y)
    (φ.funVal.phi x y r)
  have hx : ℬ.Cong
      (ℬ.idtoEqv.phi (φ.obj.obj x) (θ.obj.obj x) ((hB.expUaNatTrans e).app x))
      (e.theta x) := by
    rw [← hB.idtoEqv_phi_eq]
    exact hB.idtoEqv_ua (φ.obj.obj x) (θ.obj.obj x) (e.theta x)
  have hy : ℬ.Cong
      (ℬ.idtoEqv.phi (φ.obj.obj y) (θ.obj.obj y) ((hB.expUaNatTrans e).app y))
      (e.theta y) := by
    rw [← hB.idtoEqv_phi_eq]
    exact hB.idtoEqv_ua (φ.obj.obj y) (θ.obj.obj y) (e.theta y)
  have h1 : ℬ.Cong
      (ℬ.comp (ℬ.inv (ℬ.idtoEqv.phi _ _ ((hB.expUaNatTrans e).app x)))
        (ℬ.comp (φ.funVal.phi x y r) (ℬ.idtoEqv.phi _ _ ((hB.expUaNatTrans e).app y))))
      (ℬ.comp (ℬ.inv (e.theta x)) (ℬ.comp (φ.funVal.phi x y r) (e.theta y))) :=
    ℬ.compCong (ℬ.inv_cong hx) (ℬ.compCong (ℬ.congRefl _) hy)
  have h2 : ℬ.Cong
      (ℬ.comp (ℬ.inv (e.theta x)) (ℬ.comp (φ.funVal.phi x y r) (e.theta y)))
      (ℬ.comp (ℬ.inv (e.theta x)) (ℬ.comp (e.theta x) (θ.funVal.phi x y r))) :=
    ℬ.compCong (ℬ.congRefl _) sq
  have h3 : ℬ.Cong
      (ℬ.comp (ℬ.inv (e.theta x)) (ℬ.comp (e.theta x) (θ.funVal.phi x y r)))
      (θ.funVal.phi x y r) :=
    ℬ.congTrans (ℬ.congSymm (ℬ.assoc (ℬ.inv (e.theta x)) (e.theta x) (θ.funVal.phi x y r)))
      (ℬ.congTrans (ℬ.compCong (ℬ.leftInv (e.theta x)) (ℬ.congRefl _))
        (ℬ.leftUnit (θ.funVal.phi x y r)))
  exact ⟨ℬ.congTrans ht (ℬ.congTrans h1 (ℬ.congTrans h2 h3))⟩

/-- Sharp repaired Proposition 5.1 (`main.tex` lines 2076--2086): if `ℬ` is univalent,
2-extensional, and 2-propositional, then the exponential typoid `Typoid.exp 𝒜 ℬ` (`ℬ^𝒜`) is
univalent for every typoid `𝒜`. -/
def exp (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (hB : IsUnivalent ℬ)
    (hExt : ℬ.IsTwoExtensional) (hProp : ℬ.IsTwoProp) :
    IsUnivalent (Typoid.exp 𝒜 ℬ) where
  idtoEqv := (Typoid.exp 𝒜 ℬ).idtoEqv
  idtoEqv_strict := (Typoid.exp 𝒜 ℬ).idtoEqv_isStrict
  ua φ θ e :=
    Functor.Elements.homMk (hB.expUaNatTrans e) <|
      TypoidFun.ext_of_isTwoProp hProp fun x y r ↦ by
        obtain ⟨hc⟩ := hB.expUaNatTrans_phi_cong e r
        exact hExt hc
  ua₂ {φ θ e d} i := by
    ext x
    exact hB.ua₂ (i x)
  ua_idtoEqv φ θ γ := by
    ext x
    change hB.ua (φ.obj.obj x) (θ.obj.obj x)
      (ℬ.idtoEqv.phi (φ.obj.obj x) (θ.obj.obj x) (γ.hom.app x)) = γ.hom.app x
    rw [← hB.idtoEqv_phi_eq]
    exact hB.ua_idtoEqv (φ.obj.obj x) (θ.obj.obj x) (γ.hom.app x)
  idtoEqv_ua φ θ e x := by
    change ℬ.Cong
      (ℬ.idtoEqv.phi (φ.obj.obj x) (θ.obj.obj x)
        (hB.ua (φ.obj.obj x) (θ.obj.obj x) (e.theta x)))
      (e.theta x)
    rw [← hB.idtoEqv_phi_eq]
    exact hB.idtoEqv_ua (φ.obj.obj x) (θ.obj.obj x) (e.theta x)

@[simp]
theorem exp_ua_hom_app (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (hB : IsUnivalent ℬ)
    (hExt : ℬ.IsTwoExtensional) (hProp : ℬ.IsTwoProp)
    (φ θ : ExpCarrier 𝒜 ℬ) (e : ExpRel φ θ) (x : A) :
    ((hB.exp 𝒜 hExt hProp).ua φ θ e).hom.app x =
      hB.ua (φ.obj.obj x) (θ.obj.obj x) (e.theta x) :=
  rfl

/-- Strictness of `IsUnivalent.exp`: in fact `IsUnivalent.exp` is always strictly univalent
(since `Ua_ℬ(eqv_{f(x)}) = 𝟙 (f(x))` holds automatically by Proposition 4.2). -/
theorem exp_isStrict (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (hB : IsUnivalent ℬ)
    (hExt : ℬ.IsTwoExtensional) (hProp : ℬ.IsTwoProp) :
    (hB.exp 𝒜 hExt hProp).IsStrict := by
  intro φ
  ext x
  exact hB.ua_eqv (φ.obj.obj x)

end ExponentialUnivalence

end IsUnivalent

namespace Typoid

/-- Canonical instantiation of repaired Proposition 5.1: for any typoid `𝒜` on `A` and any
groupoid `B`, the exponential typoid `(Typoid.eq B)^𝒜` into the equality typoid `ℬ₀` is strictly
univalent. -/
def expEqIsUnivalent {A : Type u₁} [Groupoid.{v₁} A] (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A)
    (B : Type u₂) [Groupoid.{v₂} B] :
    IsUnivalent (Typoid.exp 𝒜 (Typoid.eq B)) :=
  (Typoid.eqIsUnivalent B).exp 𝒜 (Typoid.eq_isTwoExtensional B) (Typoid.eq_isTwoProp B)

theorem expEqIsUnivalent_isStrict {A : Type u₁} [Groupoid.{v₁} A]
    (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) (B : Type u₂) [Groupoid.{v₂} B] :
    (Typoid.expEqIsUnivalent 𝒜 B).IsStrict :=
  IsUnivalent.exp_isStrict 𝒜 (Typoid.eqIsUnivalent B)
    (Typoid.eq_isTwoExtensional B) (Typoid.eq_isTwoProp B)

/-- Closure of 2-extensionality under exponentials: if `ℬ` is 2-extensional, then so is `ℬ^𝒜`. -/
theorem exp_isTwoExtensional {A : Type u₁} [Groupoid.{v₁} A]
    (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) {B : Type u₂} [Groupoid.{v₂} B]
    {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B} (hExt : ℬ.IsTwoExtensional) :
    (Typoid.exp 𝒜 ℬ).IsTwoExtensional :=
  fun i ↦ ExpRel.ext (funext fun x ↦ hExt (i x))

/-- Closure of 2-propositionality under exponentials: if `ℬ` is 2-propositional, then so is
`ℬ^𝒜`. -/
theorem exp_isTwoProp {A : Type u₁} [Groupoid.{v₁} A]
    (𝒜 : Typoid.{u₁, v₁, w₁, w₁'} A) {B : Type u₂} [Groupoid.{v₂} B]
    {ℬ : Typoid.{u₂, v₂, w₂, w₂'} B} (hProp : ℬ.IsTwoProp) :
    (Typoid.exp 𝒜 ℬ).IsTwoProp :=
  fun {_ _ _ _} ↦ @Pi.instSubsingleton _ _ (fun _ ↦ hProp)

end Typoid

/-! ### Genuine non-UIP counterexamples to unamended Proposition 5.1 -/

section Counterexamples

/-- Proof that `Core (Type 0)` is genuinely non-UIP: the identity and swap automorphisms of
`Core.mk Bool` are distinct parallel paths. -/
theorem coreType_not_subsingleton_hom :
    ∃ (X : Core (Type 0)) (p q : X ⟶ X), p ≠ q := by
  let X : Core (Type 0) := Core.mk Bool
  let sw : Bool ≅ Bool :=
    { hom := TypeCat.ofHom not
      inv := TypeCat.ofHom not
      hom_inv_id := by
        ext b
        cases b <;> rfl
      inv_hom_id := by
        ext b
        cases b <;> rfl }
  refine ⟨X, 𝟙 X, CoreHom.mk sw, ?_⟩
  intro h
  have hfun : (Core.inclusion (Type 0)).map (𝟙 X) true =
      (Core.inclusion (Type 0)).map (CoreHom.mk sw) true :=
    congrArg (fun m : X ⟶ X ↦ (Core.inclusion (Type 0)).map m true) h
  exact Bool.noConfusion hfun

/-- Counterexample 1 typoid on any groupoid `B`: equivalences carry a redundant `Bool` tag
ignored by `Cong`, so `ℬ` is strictly univalent and 2-propositional, yet not 2-extensional
whenever `B` is nonempty. -/
private def redundantTagTypoid (B : Type u) [Groupoid.{v} B] : Typoid.{u, v, v, 0} B where
  eqvRel :=
    { obj := fun xy ↦ (xy.1 ⟶ xy.2) × Bool
      map := fun pq ↦ TypeCat.ofHom fun rb ↦ (Groupoid.inv pq.1 ≫ rb.1 ≫ pq.2, rb.2)
      map_id := fun xy ↦ by
        ext rb
        · change Groupoid.inv (𝟙 xy.1) ≫ rb.1 ≫ 𝟙 xy.2 = rb.1
          simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]
        · rfl
      map_comp := fun pq₁ pq₂ ↦ by
        ext rb
        · change Groupoid.inv (pq₁.1 ≫ pq₂.1) ≫ rb.1 ≫ (pq₁.2 ≫ pq₂.2) =
            Groupoid.inv pq₂.1 ≫ (Groupoid.inv pq₁.1 ≫ rb.1 ≫ pq₁.2) ≫ pq₂.2
          simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]
        · rfl }
  eqv x := (𝟙 x, false)
  eqv_nat p := by
    refine Prod.ext ?_ rfl
    change Groupoid.inv p ≫ 𝟙 _ ≫ p = 𝟙 _
    simp only [Groupoid.inv_eq_inv, Category.id_comp, IsIso.inv_hom_id]
  comp e₁ e₂ := (e₁.1 ≫ e₂.1, false)
  comp_nat p q r e₁ e₂ := by
    refine Prod.ext ?_ rfl
    change Groupoid.inv p ≫ (e₁.1 ≫ e₂.1) ≫ r =
      (Groupoid.inv p ≫ e₁.1 ≫ q) ≫ (Groupoid.inv q ≫ e₂.1 ≫ r)
    simp only [Groupoid.inv_eq_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  inv e := (Groupoid.inv e.1, false)
  inv_nat p q e := by
    refine Prod.ext ?_ rfl
    change Groupoid.inv q ≫ Groupoid.inv e.1 ≫ p =
      Groupoid.inv (Groupoid.inv p ≫ e.1 ≫ q)
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc]
  Cong e d := PLift (e.1 = d.1)
  congMap p q i := ⟨by
    change Groupoid.inv p ≫ _ ≫ q = Groupoid.inv p ≫ _ ≫ q
    rw [i.down]⟩
  congMap_id {x y e d} i := by
    have he : ((Groupoid.inv (𝟙 x) ≫ e.1 ≫ 𝟙 y, e.2) : (x ⟶ y) × Bool) = e := by
      refine Prod.ext ?_ rfl
      simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]
    have hd : ((Groupoid.inv (𝟙 x) ≫ d.1 ≫ 𝟙 y, d.2) : (x ⟶ y) × Bool) = d := by
      refine Prod.ext ?_ rfl
      simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]
    have aux : ∀ {a b c f : (x ⟶ y) × Bool} (ha : a = c) (hb : b = f)
        (u : PLift (a.1 = b.1)) (v : PLift (c.1 = f.1)), HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    exact aux he hd _ i
  congMap_comp {x x' x'' y y' y'' e d} p₁ p₂ q₁ q₂ i := by
    have he : ((Groupoid.inv (p₁ ≫ p₂) ≫ e.1 ≫ (q₁ ≫ q₂), e.2) : (x'' ⟶ y'') × Bool) =
        (Groupoid.inv p₂ ≫ (Groupoid.inv p₁ ≫ e.1 ≫ q₁) ≫ q₂, e.2) := by
      refine Prod.ext ?_ rfl
      simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]
    have hd : ((Groupoid.inv (p₁ ≫ p₂) ≫ d.1 ≫ (q₁ ≫ q₂), d.2) : (x'' ⟶ y'') × Bool) =
        (Groupoid.inv p₂ ≫ (Groupoid.inv p₁ ≫ d.1 ≫ q₁) ≫ q₂, d.2) := by
      refine Prod.ext ?_ rfl
      simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]
    have aux : ∀ {a b c f : (x'' ⟶ y'') × Bool} (ha : a = c) (hb : b = f)
        (u : PLift (a.1 = b.1)) (v : PLift (c.1 = f.1)), HEq u v := fun ha hb u v ↦ by
      subst ha hb
      exact heq_of_eq (Subsingleton.elim u v)
    exact aux he hd _ _
  congRefl _ := ⟨rfl⟩
  congSymm i := ⟨i.down.symm⟩
  congTrans i j := ⟨i.down.trans j.down⟩
  leftUnit e := ⟨Category.id_comp e.1⟩
  rightUnit e := ⟨Category.comp_id e.1⟩
  rightInv e := ⟨by simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id]⟩
  leftInv e := ⟨by simp only [Groupoid.inv_eq_inv, IsIso.inv_hom_id]⟩
  assoc e₁ e₂ e₃ := ⟨Category.assoc e₁.1 e₂.1 e₃.1⟩
  compCong i j := ⟨by rw [i.down, j.down]⟩

private def redundantTagIsUnivalent (B : Type u) [Groupoid.{v} B] :
    IsUnivalent (redundantTagTypoid B) where
  idtoEqv :=
    { phi := fun _ _ p ↦ (p, false)
      phi_nat := fun _ _ _ ↦ rfl
      phi₂ := fun i ↦ ⟨i.down⟩
      mapEqv := fun _ ↦ ⟨rfl⟩
      mapComp := fun _ _ ↦ ⟨rfl⟩ }
  idtoEqv_strict _ := rfl
  ua _ _ e := e.1
  ua₂ i := i.down
  ua_idtoEqv _ _ _ := rfl
  idtoEqv_ua _ _ _ := ⟨rfl⟩

/-- Counterexample 1 to unamended Proposition 5.1: on the non-UIP groupoid `Core (Type 0)`,
there exists a typoid `ℬ` that is strictly univalent and 2-propositional (yet not 2-extensional)
such that for `𝒜 := Typoid.eq (Core (Type 0))`, the exponential typoid `Typoid.exp 𝒜 ℬ` has two
`ExpRel`-equivalent elements `φ, θ` with no path `φ ⟶ θ` in `ExpCarrier 𝒜 ℬ`, and hence
`IsEmpty (IsUnivalent (Typoid.exp 𝒜 ℬ))` (independently of the choice of `≅_{ℬ^𝒜}`). -/
theorem exp_counterexample_not_twoExtensional :
    ∃ (ℬ : Typoid.{1, 0, 0, 0} (Core (Type 0))) (hB : IsUnivalent ℬ),
      hB.IsStrict ∧
      ℬ.IsTwoProp ∧
      ¬ ℬ.IsTwoExtensional ∧
      (∃ φ θ : ExpCarrier (Typoid.eq (Core (Type 0))) ℬ,
        Nonempty ((Typoid.exp (Typoid.eq (Core (Type 0))) ℬ).Rel φ θ) ∧
        IsEmpty (φ ⟶ θ)) ∧
      IsEmpty (IsUnivalent (Typoid.exp (Typoid.eq (Core (Type 0))) ℬ)) := by
  let A := Core (Type 0)
  let x₀ : A := Core.mk PUnit
  let 𝒜 := Typoid.eq A
  let ℬ := redundantTagTypoid A
  refine ⟨ℬ, redundantTagIsUnivalent A, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x y e d
    exact inferInstanceAs (Subsingleton (PLift (e.1 = d.1)))
  · intro hExt
    have hEq : ((𝟙 x₀, false) : ℬ.Rel x₀ x₀) = (𝟙 x₀, true) := hExt ⟨rfl⟩
    exact Bool.noConfusion (congrArg Prod.snd hEq)
  · let mkFun (b : Bool) : TypoidFun 𝒜 ℬ (𝟭 A) :=
      { phi := fun _ _ p ↦ (p, b)
        phi_nat := fun _ _ _ ↦ rfl
        phi₂ := fun i ↦ ⟨i.down⟩
        mapEqv := fun _ ↦ ⟨rfl⟩
        mapComp := fun _ _ ↦ ⟨rfl⟩ }
    let φ : ExpCarrier 𝒜 ℬ := ExpCarrier.mk' (𝟭 A) (mkFun false)
    let θ : ExpCarrier 𝒜 ℬ := ExpCarrier.mk' (𝟭 A) (mkFun true)
    have hRel : Nonempty ((Typoid.exp 𝒜 ℬ).Rel φ θ) := by
      refine ⟨ExpRel.mkOfCong (fun x ↦ (𝟙 x, false)) ?_ ?_⟩
      · intro x x' p
        refine Prod.ext ?_ rfl
        change 𝟙 x' = Groupoid.inv p ≫ 𝟙 x ≫ p
        simp only [Groupoid.inv_eq_inv, Category.id_comp, IsIso.inv_hom_id]
      · intro x y r
        exact ⟨by
          change r ≫ 𝟙 y = 𝟙 x ≫ r
          rw [Category.comp_id, Category.id_comp]⟩
    have hEmptyHom : IsEmpty (φ ⟶ θ) := by
      refine ⟨fun γ ↦ ?_⟩
      have hval := congrArg
        (fun F : TypoidFun 𝒜 ℬ (𝟭 A) ↦ (F.phi x₀ x₀ (𝟙 x₀)).2) γ.map_val
      exact Bool.noConfusion hval
    refine ⟨⟨φ, θ, hRel, hEmptyHom⟩, ⟨fun hU ↦ ?_⟩⟩
    obtain ⟨e⟩ := hRel
    exact hEmptyHom.false (hU.ua φ θ e)

/-- Counterexample 2 typoid on any groupoid `B`: equivalences are paths, while
`Cong p q := PLift (p = q) × Bool` carries a non-propositional `Bool` tag preserved by `congMap`,
so `ℬ` is strictly univalent and 2-extensional, yet not 2-propositional on nonempty `B`. -/
private def nonPropCongTypoid (B : Type u) [Groupoid.{v} B] : Typoid.{u, v, v, 0} B where
  eqvRel := (Typoid.eq B).eqvRel
  eqv := (Typoid.eq B).eqv
  eqv_nat := (Typoid.eq B).eqv_nat
  comp := (Typoid.eq B).comp
  comp_nat := (Typoid.eq B).comp_nat
  inv := (Typoid.eq B).inv
  inv_nat := (Typoid.eq B).inv_nat
  Cong p q := PLift (p = q) × Bool
  congMap p q ib := (⟨by
    change Groupoid.inv p ≫ _ ≫ q = Groupoid.inv p ≫ _ ≫ q
    rw [ib.1.down]⟩, ib.2)
  congMap_id {x y e d} ib := by
    have he : Groupoid.inv (𝟙 x) ≫ e ≫ 𝟙 y = e := by
      simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]
    have hd : Groupoid.inv (𝟙 x) ≫ d ≫ 𝟙 y = d := by
      simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp, Category.comp_id]
    have aux : ∀ {a b c f : x ⟶ y} (ha : a = c) (hb : b = f)
        (u : PLift (a = b) × Bool) (v : PLift (c = f) × Bool), u.2 = v.2 → HEq u v := by
      intro a b c f ha hb u v hsnd
      subst ha hb
      exact heq_of_eq (Prod.ext (Subsingleton.elim u.1 v.1) hsnd)
    exact aux he hd _ ib rfl
  congMap_comp {x x' x'' y y' y'' e d} p₁ p₂ q₁ q₂ ib := by
    have he : Groupoid.inv (p₁ ≫ p₂) ≫ e ≫ (q₁ ≫ q₂) =
        Groupoid.inv p₂ ≫ (Groupoid.inv p₁ ≫ e ≫ q₁) ≫ q₂ := by
      simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]
    have hd : Groupoid.inv (p₁ ≫ p₂) ≫ d ≫ (q₁ ≫ q₂) =
        Groupoid.inv p₂ ≫ (Groupoid.inv p₁ ≫ d ≫ q₁) ≫ q₂ := by
      simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]
    have aux : ∀ {a b c f : x'' ⟶ y''} (ha : a = c) (hb : b = f)
        (u : PLift (a = b) × Bool) (v : PLift (c = f) × Bool), u.2 = v.2 → HEq u v := by
      intro a b c f ha hb u v hsnd
      subst ha hb
      exact heq_of_eq (Prod.ext (Subsingleton.elim u.1 v.1) hsnd)
    exact aux he hd _ _ rfl
  congRefl _ := (⟨rfl⟩, false)
  congSymm ib := (⟨ib.1.down.symm⟩, ib.2)
  congTrans i j := (⟨i.1.down.trans j.1.down⟩, false)
  leftUnit p := (⟨Category.id_comp p⟩, false)
  rightUnit p := (⟨Category.comp_id p⟩, false)
  rightInv p := (⟨by
    change p ≫ Groupoid.inv p = 𝟙 _
    simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id]⟩, false)
  leftInv p := (⟨by
    change Groupoid.inv p ≫ p = 𝟙 _
    simp only [Groupoid.inv_eq_inv, IsIso.inv_hom_id]⟩, false)
  assoc p q r := (⟨Category.assoc p q r⟩, false)
  compCong i j := (⟨by rw [i.1.down, j.1.down]⟩, false)

private def nonPropCongIsUnivalent (B : Type u) [Groupoid.{v} B] :
    IsUnivalent (nonPropCongTypoid B) where
  idtoEqv :=
    { phi := fun _ _ p ↦ p
      phi_nat := fun _ _ _ ↦ rfl
      phi₂ := fun i ↦ (⟨i.down⟩, false)
      mapEqv := fun _ ↦ (⟨rfl⟩, false)
      mapComp := fun _ _ ↦ (⟨rfl⟩, false) }
  idtoEqv_strict _ := rfl
  ua _ _ p := p
  ua₂ ib := ib.1.down
  ua_idtoEqv _ _ _ := rfl
  idtoEqv_ua _ _ _ := (⟨rfl⟩, false)

/-- Counterexample 2 to unamended Proposition 5.1: on the non-UIP groupoid `Core (Type 0)`,
there exists a typoid `ℬ` that is strictly univalent and 2-extensional (yet not 2-propositional)
such that for `𝒜 := Typoid.eq (Core (Type 0))`, the exponential typoid `Typoid.exp 𝒜 ℬ` has two
elements `φ, θ` admitting an explicit data-valued equivalence `(Θ, Θ²)` (and hence an element of
`ExpRel φ θ`) yet no path `φ ⟶ θ` in `ExpCarrier 𝒜 ℬ`, so
`IsEmpty (IsUnivalent (Typoid.exp 𝒜 ℬ))` (independently of `Nonempty` in `ExpRel.theta₂` and of
the choice of `≅_{ℬ^𝒜}`). -/
theorem exp_counterexample_not_twoProp :
    ∃ (ℬ : Typoid.{1, 0, 0, 0} (Core (Type 0))) (hB : IsUnivalent ℬ),
      hB.IsStrict ∧
      ℬ.IsTwoExtensional ∧
      ¬ ℬ.IsTwoProp ∧
      (∃ φ θ : ExpCarrier (Typoid.eq (Core (Type 0))) ℬ,
        (∃ Θ : ∀ x : Core (Type 0), ℬ.Rel (φ.obj.obj x) (θ.obj.obj x),
          (∀ {x x' : Core (Type 0)} (p : x ⟶ x'),
            Θ x' = ℬ.transport (φ.obj.map p) (θ.obj.map p) (Θ x)) ∧
          Nonempty (∀ {x y : Core (Type 0)} (r : (Typoid.eq (Core (Type 0))).Rel x y),
            ℬ.Cong (ℬ.comp (φ.funVal.phi x y r) (Θ y))
              (ℬ.comp (Θ x) (θ.funVal.phi x y r)))) ∧
        Nonempty ((Typoid.exp (Typoid.eq (Core (Type 0))) ℬ).Rel φ θ) ∧
        IsEmpty (φ ⟶ θ)) ∧
      IsEmpty (IsUnivalent (Typoid.exp (Typoid.eq (Core (Type 0))) ℬ)) := by
  let A := Core (Type 0)
  let x₀ : A := Core.mk PUnit
  let 𝒜 := Typoid.eq A
  let ℬ := nonPropCongTypoid A
  refine ⟨ℬ, nonPropCongIsUnivalent A, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x y e d ib
    exact ib.1.down
  · intro hProp
    have hSub : Subsingleton (ℬ.Cong (𝟙 x₀) (𝟙 x₀)) := hProp
    have hEq : ((⟨rfl⟩, false) : ℬ.Cong (𝟙 x₀) (𝟙 x₀)) = (⟨rfl⟩, true) :=
      @Subsingleton.elim _ hSub _ _
    exact Bool.noConfusion (congrArg Prod.snd hEq)
  · let mkFun (b : Bool) : TypoidFun 𝒜 ℬ (𝟭 A) :=
      { phi := fun _ _ p ↦ p
        phi_nat := fun _ _ _ ↦ rfl
        phi₂ := fun i ↦ (⟨i.down⟩, b)
        mapEqv := fun _ ↦ (⟨rfl⟩, b)
        mapComp := fun _ _ ↦ (⟨rfl⟩, b) }
    let φ : ExpCarrier 𝒜 ℬ := ExpCarrier.mk' (𝟭 A) (mkFun false)
    let θ : ExpCarrier 𝒜 ℬ := ExpCarrier.mk' (𝟭 A) (mkFun true)
    let Θ : ∀ x : A, ℬ.Rel (φ.obj.obj x) (θ.obj.obj x) := fun x ↦ 𝟙 x
    have hΘ_nat : ∀ {x x' : A} (p : x ⟶ x'),
        Θ x' = ℬ.transport (φ.obj.map p) (θ.obj.map p) (Θ x) := by
      intro x x' p
      change 𝟙 x' = Groupoid.inv p ≫ 𝟙 x ≫ p
      simp only [Groupoid.inv_eq_inv, Category.id_comp, IsIso.inv_hom_id]
    let Θ₂ : ∀ {x y : A} (r : 𝒜.Rel x y),
        ℬ.Cong (ℬ.comp (φ.funVal.phi x y r) (Θ y)) (ℬ.comp (Θ x) (θ.funVal.phi x y r)) :=
      fun {x y} r ↦ (⟨by
        change r ≫ 𝟙 y = 𝟙 x ≫ r
        rw [Category.comp_id, Category.id_comp]⟩, false)
    have hRel : Nonempty ((Typoid.exp 𝒜 ℬ).Rel φ θ) :=
      ⟨ExpRel.mkOfCong Θ hΘ_nat Θ₂⟩
    have hEmptyHom : IsEmpty (φ ⟶ θ) := by
      refine ⟨fun γ ↦ ?_⟩
      have hphi2 : HEq ((typfunMap 𝒜 ℬ γ.hom (mkFun false)).phi₂
          (𝒜.congRefl (𝟙 x₀))) ((mkFun true).phi₂ (𝒜.congRefl (𝟙 x₀))) := by
        rw [show typfunMap 𝒜 ℬ γ.hom (mkFun false) = mkFun true from γ.map_val]
      have hsnd : ∀ {p₁ q₁ p₂ q₂ : x₀ ⟶ x₀}
          {u : PLift (p₁ = q₁) × Bool} {v : PLift (p₂ = q₂) × Bool},
          p₁ = p₂ → q₁ = q₂ → HEq u v → u.2 = v.2 := by
        intro p₁ q₁ p₂ q₂ u v hp hq huv
        subst hp hq
        exact congrArg Prod.snd (eq_of_heq huv)
      have hp : (typfunMap 𝒜 ℬ γ.hom (mkFun false)).phi x₀ x₀ (𝟙 x₀) = 𝟙 x₀ :=
        congrArg (fun F : TypoidFun 𝒜 ℬ (𝟭 A) ↦ F.phi x₀ x₀ (𝟙 x₀)) γ.map_val
      have hfalse_eq_true : false = true := hsnd hp hp hphi2
      exact Bool.noConfusion hfalse_eq_true
    refine ⟨⟨φ, θ, ⟨Θ, hΘ_nat, ⟨Θ₂⟩⟩, hRel, hEmptyHom⟩, ⟨fun hU ↦ ?_⟩⟩
    obtain ⟨e⟩ := hRel
    exact hEmptyHom.false (hU.ua φ θ e)

end Counterexamples

end Papers.arxiv_2205_06651
