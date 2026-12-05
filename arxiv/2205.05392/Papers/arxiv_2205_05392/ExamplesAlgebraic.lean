module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, "Algebraic Presentation of Semifree
Monads", arXiv:2205.05392 (v1), https://arxiv.org/abs/2205.05392. Original paper copyright (c)
2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean
4; no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.Data.List.Monad
public import Papers.arxiv_2205_05392.MainTheorem

/-!
# Algebraic Examples: Simplification, Exception Monad, and List Monad

Formalization under standard Lean axioms of the first half of Section 4 of Aloïs Rosset, Helle
Hvid Hansen, and Jörg Endrullis, *Algebraic Presentation of Semifree Monads*
(`arXiv:2205.05392v1`): the general equation simplification observation for semifree theories and
the exception and list monad examples, together with their simplified semifree presentations and
retract characterizations.

## Main declarations

- **General transport and equation simplification**: `concreteIsoOfSameCarrier`,
  `isAlgebraicPresentation_of_concreteBijection`, `isAlgebraicPresentation_of_concreteCategoryIso`,
  `semifree_models_eq_of_depth_pos`, `semifree_models_eq_of_var_left`,
  `semifree_models_eq_of_var_right`.
- **Exception monad**: `exceptionMonad`, `exceptionMonadIsoExceptTypeMonad`, `pointedSetSig`,
  `pointedSetTheory`, `pointedSetTheory_isAlgebraicPresentation`,
  `pointedSetTheory_isAlgebraicPresentation_exceptTypeMonad`, `ExceptionSemifreeEq`,
  `exceptionSemifreeTheory`, `sigAlgebra_models_exceptionSemifreeTheory_iff`,
  `exceptionSemifreeTheoryConcreteIso`, `exceptionSemifree_isAlgebraicPresentation`,
  `exceptionSemifree_isAlgebraicPresentation_exceptTypeMonad`, `exceptionSemifreeRetraction`,
  `exceptionSemifreeRetraction_idem`, `exceptionSemifree_const_mem_range`.
- **List monad**: `listMonad`, `pairFin`, `MonoidOp`, `monoidSig`, `monoidE`, `monoidMul`,
  `MonoidEq`, `monoidTheory`, `sigAlgebra_models_monoidTheory_iff`,
  `monoidTheory_isAlgebraicPresentation`, `ListSemifreeEq`, `listSemifreeTheory`,
  `sigAlgebra_models_listSemifreeTheory_iff`, `addNewAFromEInterp`,
  `listSemifreeTheoryConcreteIso`, `listSemifreeTheory_isAlgebraicPresentation`,
  `listSemifreeRetract`, `listSemifreeRetraction`, `listSemifreeRetraction_eq_right`,
  `listSemifreeRetraction_idem`, `listSemifreeRetract_eq_range`,
  `listSemifreeRetraction_eq_self_of_mem`, `listSemifreeSemigroup`, `listSemifreeRetractMonoid`.

## Source correspondence

- `main.tex` (`arXiv:2205.05392v1`):
  - Equation simplification observation (L1263–1265): `semifree_models_eq_of_depth_pos`,
    `semifree_models_eq_of_var_left`, `semifree_models_eq_of_var_right`.
  - Exception monad example (`\label{ex:exception}`, L1309–1318): `exceptionMonad`,
    `pointedSetTheory`, `pointedSetTheory_isAlgebraicPresentation`, `exceptionSemifreeTheory`,
    `exceptionSemifree_isAlgebraicPresentation`, `exceptionSemifreeRetraction`,
    `exceptionSemifreeRetraction_idem`, `exceptionSemifree_const_mem_range`.
  - List monad example (`\label{ex:list}`, L1356–1386): `listMonad`, `monoidTheory`,
    `monoidTheory_isAlgebraicPresentation`, `listSemifreeTheory`, `listSemifreeTheoryConcreteIso`,
    `listSemifreeTheory_isAlgebraicPresentation`, `listSemifreeRetract`, `listSemifreeRetraction`,
    `listSemifreeRetractMonoid`.
-/

@[expose] public section

namespace Papers.arxiv_2205_05392

open CategoryTheory

universe u

/-! ### General Helpers and Equation Simplification Observation -/

private theorem theoryAlgebra_eqToHom_toFun {T : AlgTheory.{u}}
    {U V : TheoryAlgebra T} (h : U = V)
    (hC : U.toSigAlgebra.carrier = V.toSigAlgebra.carrier) :
    (eqToHom h).toFun = cast hC := by
  subst h; rfl

private theorem monadAlgebra_eqToHom_f {M : Monad (Type u)}
    {U V : M.Algebra} (h : U = V) (hA : U.A = V.A) :
    (eqToHom h).f = eqToHom hA := by
  subst h; rfl

/-- Construct a concrete isomorphism between `TheoryAlgebra T₁` and `TheoryAlgebra T₂` from
carrier-preserving interpretations of operations in both directions. -/
def concreteIsoOfSameCarrier {T₁ T₂ : AlgTheory.{u}}
    (toInterp : (A : TheoryAlgebra T₁) → (f : T₂.sig.Op) →
      (Fin (T₂.sig.arity f) → A.toSigAlgebra.carrier) → A.toSigAlgebra.carrier)
    (toModels : ∀ A, SigAlgebra.Models ⟨A.toSigAlgebra.carrier, toInterp A⟩ T₂.eqs)
    (invInterp : (B : TheoryAlgebra T₂) → (f : T₁.sig.Op) →
      (Fin (T₁.sig.arity f) → B.toSigAlgebra.carrier) → B.toSigAlgebra.carrier)
    (invModels : ∀ B, SigAlgebra.Models ⟨B.toSigAlgebra.carrier, invInterp B⟩ T₁.eqs)
    (toMap : ∀ {A B : TheoryAlgebra T₁} (g : A ⟶ B) (f : T₂.sig.Op)
      (xs : Fin (T₂.sig.arity f) → A.toSigAlgebra.carrier),
      g.toFun (toInterp A f xs) = toInterp B f (g.toFun ∘ xs))
    (invMap : ∀ {A B : TheoryAlgebra T₂} (g : A ⟶ B) (f : T₁.sig.Op)
      (xs : Fin (T₁.sig.arity f) → A.toSigAlgebra.carrier),
      g.toFun (invInterp A f xs) = invInterp B f (g.toFun ∘ xs))
    (hLeft : ∀ (A : TheoryAlgebra T₁) (f : T₁.sig.Op)
      (xs : Fin (T₁.sig.arity f) → A.toSigAlgebra.carrier),
      invInterp ⟨⟨A.toSigAlgebra.carrier, toInterp A⟩, toModels A⟩ f xs =
        A.toSigAlgebra.interp f xs)
    (hRight : ∀ (B : TheoryAlgebra T₂) (f : T₂.sig.Op)
      (xs : Fin (T₂.sig.arity f) → B.toSigAlgebra.carrier),
      toInterp ⟨⟨B.toSigAlgebra.carrier, invInterp B⟩, invModels B⟩ f xs =
        B.toSigAlgebra.interp f xs) :
    ConcreteCategoryIso (TheoryAlgebra.forget T₁) (TheoryAlgebra.forget T₂) where
  hom :=
    { obj := fun A ↦ ⟨⟨A.toSigAlgebra.carrier, toInterp A⟩, toModels A⟩
      map := fun g ↦ ⟨g.toFun, toMap g⟩
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
  inv :=
    { obj := fun B ↦ ⟨⟨B.toSigAlgebra.carrier, invInterp B⟩, invModels B⟩
      map := fun g ↦ ⟨g.toFun, invMap g⟩
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
  hom_inv_id := by
    have hObj : ∀ A : TheoryAlgebra T₁,
        (⟨⟨A.toSigAlgebra.carrier,
            invInterp ⟨⟨A.toSigAlgebra.carrier, toInterp A⟩, toModels A⟩⟩,
          invModels ⟨⟨A.toSigAlgebra.carrier, toInterp A⟩, toModels A⟩⟩ : TheoryAlgebra T₁) = A :=
      fun A ↦ TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq (funext₂ (hLeft A))))
    apply CategoryTheory.Functor.ext
    case h_obj => exact hObj
    case h_map =>
      intro A B g
      apply TheoryAlgebra.Hom.ext; funext x
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        TheoryAlgebra.Hom.comp_toFun, Function.comp_apply]
      rw [theoryAlgebra_eqToHom_toFun (hObj A) rfl,
        theoryAlgebra_eqToHom_toFun (hObj B).symm rfl]
      rfl
  inv_hom_id := by
    have hObj : ∀ B : TheoryAlgebra T₂,
        (⟨⟨B.toSigAlgebra.carrier,
            toInterp ⟨⟨B.toSigAlgebra.carrier, invInterp B⟩, invModels B⟩⟩,
          toModels ⟨⟨B.toSigAlgebra.carrier, invInterp B⟩, invModels B⟩⟩ : TheoryAlgebra T₂) = B :=
      fun B ↦ TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq (funext₂ (hRight B))))
    apply CategoryTheory.Functor.ext
    case h_obj => exact hObj
    case h_map =>
      intro A B g
      apply TheoryAlgebra.Hom.ext; funext x
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        TheoryAlgebra.Hom.comp_toFun, Function.comp_apply]
      rw [theoryAlgebra_eqToHom_toFun (hObj A) rfl,
        theoryAlgebra_eqToHom_toFun (hObj B).symm rfl]
      rfl
  forget_hom := rfl

/-- Construct `IsAlgebraicPresentation T M` from a carrier-preserving bijection between
`TheoryAlgebra T` and `M.Algebra` respecting morphisms. -/
theorem isAlgebraicPresentation_of_concreteBijection {T : AlgTheory.{u}}
    {M : Monad (Type u)}
    (toAct : (A : TheoryAlgebra T) → M.obj A.toSigAlgebra.carrier → A.toSigAlgebra.carrier)
    (toUnit : ∀ (A : TheoryAlgebra T) (x : A.toSigAlgebra.carrier),
      toAct A (M.η.app A.toSigAlgebra.carrier x) = x)
    (toAssoc : ∀ (A : TheoryAlgebra T) (t : M.obj (M.obj A.toSigAlgebra.carrier)),
      toAct A (M.μ.app A.toSigAlgebra.carrier t) =
        toAct A (M.map (TypeCat.ofHom (toAct A)) t))
    (toMap : ∀ {A B : TheoryAlgebra T} (g : A ⟶ B) (t : M.obj A.toSigAlgebra.carrier),
      toAct B (M.map (TypeCat.ofHom g.toFun) t) = g.toFun (toAct A t))
    (invInterp : (X : M.Algebra) → (f : T.sig.Op) → (Fin (T.sig.arity f) → X.A) → X.A)
    (invModels : ∀ X, SigAlgebra.Models ⟨X.A, invInterp X⟩ T.eqs)
    (invMap : ∀ {X Y : M.Algebra} (g : X ⟶ Y) (f : T.sig.Op) (xs : Fin (T.sig.arity f) → X.A),
      g.f (invInterp X f xs) = invInterp Y f (g.f ∘ xs))
    (hLeft : ∀ (A : TheoryAlgebra T) (f : T.sig.Op)
      (xs : Fin (T.sig.arity f) → A.toSigAlgebra.carrier),
      invInterp
        ⟨A.toSigAlgebra.carrier, TypeCat.ofHom (toAct A),
          by ext x; exact toUnit A x,
          by ext t; exact toAssoc A t⟩ f xs =
        A.toSigAlgebra.interp f xs)
    (hRight : ∀ (X : M.Algebra) (t : M.obj X.A),
      toAct ⟨⟨X.A, invInterp X⟩, invModels X⟩ t = X.a t) :
    IsAlgebraicPresentation T M := by
  refine (isAlgebraicPresentation_iff_concreteCategoryIso T M).mpr ⟨?_⟩
  let toObj : TheoryAlgebra T → M.Algebra := fun A ↦
    ⟨A.toSigAlgebra.carrier, TypeCat.ofHom (toAct A),
      by ext x; exact toUnit A x,
      by ext t; exact toAssoc A t⟩
  let invObj : M.Algebra → TheoryAlgebra T := fun X ↦ ⟨⟨X.A, invInterp X⟩, invModels X⟩
  have hObjL : ∀ A : TheoryAlgebra T, invObj (toObj A) = A :=
    fun A ↦ TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq (funext₂ (hLeft A))))
  have hObjR : ∀ X : M.Algebra, toObj (invObj X) = X := by
    intro X
    cases X with
    | mk A a unit assoc =>
      dsimp only [toObj, invObj]
      congr 1
      ext t
      exact hRight ⟨A, a, unit, assoc⟩ t
  refine
    { hom :=
        { obj := toObj
          map := fun g ↦ ⟨TypeCat.ofHom g.toFun, by ext t; exact toMap g t⟩
          map_id := fun _ ↦ by ext; rfl
          map_comp := fun _ _ ↦ by ext; rfl }
      inv :=
        { obj := invObj
          map := fun g ↦ ⟨g.f, invMap g⟩
          map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
          map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
      hom_inv_id := ?_
      inv_hom_id := ?_
      forget_hom := rfl }
  · apply CategoryTheory.Functor.ext
    case h_obj => exact hObjL
    case h_map =>
      intro A B g
      apply TheoryAlgebra.Hom.ext; funext x
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        TheoryAlgebra.Hom.comp_toFun, Function.comp_apply]
      rw [theoryAlgebra_eqToHom_toFun (hObjL A) rfl,
        theoryAlgebra_eqToHom_toFun (hObjL B).symm rfl]
      rfl
  · apply CategoryTheory.Functor.ext
    case h_obj => exact hObjR
    case h_map =>
      intro X Y g
      apply Monad.Algebra.Hom.ext
      rw [Monad.Algebra.comp_f, Monad.Algebra.comp_f,
        monadAlgebra_eqToHom_f (hObjR X) rfl, monadAlgebra_eqToHom_f (hObjR Y).symm rfl]
      change g.f = 𝟙 X.A ≫ g.f ≫ 𝟙 Y.A
      simp

/-- Transport `IsAlgebraicPresentation` across a concrete isomorphism of algebra categories. -/
theorem isAlgebraicPresentation_of_concreteCategoryIso {T₁ T₂ : AlgTheory.{u}}
    {M : Monad (Type u)}
    (e : ConcreteCategoryIso (TheoryAlgebra.forget T₁) (TheoryAlgebra.forget T₂))
    (h : IsAlgebraicPresentation T₂ M) :
    IsAlgebraicPresentation T₁ M := by
  obtain ⟨e₂⟩ := (isAlgebraicPresentation_iff_concreteCategoryIso T₂ M).mp h
  exact (isAlgebraicPresentation_iff_concreteCategoryIso T₁ M).mpr ⟨e.trans e₂⟩

private theorem semifree_eval_substNewA_of_depth_pos {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) {t : Term T.sig Variables} (ht : 1 ≤ t.depth)
    (σ : Variables → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.eval (fun v ↦ A.toSigAlgebra.interp .newA fun _ ↦ σ v) (liftTerm t) =
      A.toSigAlgebra.eval σ (liftTerm t) := by
  have hgen := (eval_semifree_generalisation T A.toSigAlgebra A.semifree_models_baseEq ht σ).2
  simpa only [SigAlgebra.eval_subst, eval_substNewA] using hgen

/-- Equation simplification observation (both sides of depth at least `1`): in any
`(semifreeTheory T)`-algebra `A`, an equation `(t, s) ∈ T.eqs` with `1 ≤ t.depth` and `1 ≤ s.depth`
reduces directly to `t = s` without `a`. -/
theorem semifree_models_eq_of_depth_pos {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) {t s : Term T.sig Variables}
    (hmem : (t, s) ∈ T.eqs) (ht : 1 ≤ t.depth) (hs : 1 ≤ s.depth)
    (σ : Variables → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.eval σ (liftTerm t) = A.toSigAlgebra.eval σ (liftTerm s) := by
  rw [← semifree_eval_substNewA_of_depth_pos A ht σ,
    ← semifree_eval_substNewA_of_depth_pos A hs σ]
  exact A.semifree_eq_subst_newA hmem σ

/-- Equation simplification observation (left side a variable, right side of depth at least `1`): in
any `(semifreeTheory T)`-algebra `A`, an equation `(.var v, s) ∈ T.eqs` with `1 ≤ s.depth` reduces
to `a(v) = s`. -/
theorem semifree_models_eq_of_var_left {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) {v : Variables} {s : Term T.sig Variables}
    (hmem : (.var v, s) ∈ T.eqs) (hs : 1 ≤ s.depth)
    (σ : Variables → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.interp .newA (fun _ ↦ σ v) = A.toSigAlgebra.eval σ (liftTerm s) := by
  rw [← semifree_eval_substNewA_of_depth_pos A hs σ]
  exact A.semifree_eq_subst_newA hmem σ

/-- Equation simplification observation (left side of depth at least `1`, right side a variable): in
any `(semifreeTheory T)`-algebra `A`, an equation `(t, .var v) ∈ T.eqs` with `1 ≤ t.depth` reduces
to `t = a(v)`. -/
theorem semifree_models_eq_of_var_right {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) {t : Term T.sig Variables} {v : Variables}
    (hmem : (t, .var v) ∈ T.eqs) (ht : 1 ≤ t.depth)
    (σ : Variables → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.eval σ (liftTerm t) = A.toSigAlgebra.interp .newA (fun _ ↦ σ v) := by
  rw [← semifree_eval_substNewA_of_depth_pos A ht σ]
  exact A.semifree_eq_subst_newA hmem σ

/-- Any function out of `Fin 0` equals `Fin.elim0`. -/
theorem fin0_eq_elim0 {α : Type u} (xs : Fin 0 → α) : xs = Fin.elim0 :=
  funext fun i ↦ Fin.elim0 i

/-- Two-variable valuation sending `varNat 0 ↦ x` and all other variables to `y`. -/
def var2 {α : Type u} (x y : α) : Variables.{u} → α :=
  fun v ↦ if v.down = 0 then x else y

@[simp]
theorem var2_zero {α : Type u} (x y : α) : var2 x y (varNat 0) = x :=
  rfl

@[simp]
theorem var2_one {α : Type u} (x y : α) : var2 x y (varNat 1) = y :=
  rfl

/-- Three-variable valuation sending `varNat 0 ↦ x`, `varNat 1 ↦ y`, and others to `z`. -/
def var3 {α : Type u} (x y z : α) : Variables.{u} → α :=
  fun v ↦ match v.down with | 0 => x | 1 => y | _ => z

@[simp]
theorem var3_zero {α : Type u} (x y z : α) : var3 x y z (varNat 0) = x :=
  rfl

@[simp]
theorem var3_one {α : Type u} (x y z : α) : var3 x y z (varNat 1) = y :=
  rfl

@[simp]
theorem var3_two {α : Type u} (x y z : α) : var3 x y z (varNat 2) = z :=
  rfl

/-! ### Example 1: The Exception Monad -/

/-- The exception monad `X ↦ X ⊕ K` on `Type u` for a fixed type `K` of exception states. -/
def exceptionMonad (K : Type u) : Monad (Type u) where
  toFunctor :=
    { obj X := X ⊕ K
      map f := TypeCat.ofHom (Sum.map f _root_.id)
      map_id _ := by ext x; cases x <;> rfl
      map_comp _ _ := by ext x; cases x <;> rfl }
  η :=
    { app _ := TypeCat.ofHom Sum.inl
      naturality _ _ _ := rfl }
  μ :=
    { app _ := TypeCat.ofHom (Sum.elim _root_.id Sum.inr)
      naturality _ _ _ := by ext x; rcases x with (x | k) | k <;> rfl }
  assoc _ := by ext x; rcases x with ((x | k) | k) | k <;> rfl
  left_unit _ := by ext x; cases x <;> rfl
  right_unit _ := by ext x; cases x <;> rfl

@[simp]
theorem exceptionMonad_obj (K X : Type u) : (exceptionMonad K).obj X = (X ⊕ K) := rfl

@[simp]
theorem exceptionMonad_map_apply (K : Type u) {X Y : Type u} (f : X ⟶ Y) (s : X ⊕ K) :
    (dsimp% (exceptionMonad K).map f s) = Sum.map f _root_.id s := rfl

@[simp]
theorem exceptionMonad_η_app_apply (K X : Type u) (x : X) :
    (dsimp% (exceptionMonad K).η.app X x) = (Sum.inl x : X ⊕ K) := rfl

@[simp]
theorem exceptionMonad_μ_app_apply (K X : Type u) (s : (X ⊕ K) ⊕ K) :
    (dsimp% (exceptionMonad K).μ.app X s) = Sum.elim _root_.id Sum.inr s := rfl

/-- Canonical monad isomorphism between `exceptionMonad K` (`X ↦ X ⊕ K`) and
`CategoryTheory.Monad.exceptTypeMonad K` (`X ↦ K ⊕ X`). -/
def exceptionMonadIsoExceptTypeMonad (K : Type u) :
    exceptionMonad K ≅ CategoryTheory.Monad.exceptTypeMonad K :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := TypeCat.ofHom (Sum.swap : X ⊕ K → K ⊕ X)
          inv := TypeCat.ofHom (Sum.swap : K ⊕ X → X ⊕ K)
          hom_inv_id := by ext s; cases s <;> rfl
          inv_hom_id := by ext s; cases s <;> rfl })
      (fun f ↦ by ext s; cases s <;> rfl))
    (fun _ ↦ rfl)
    (fun _ ↦ by ext s; rcases s with (x | k) | k <;> rfl)

/-- The signature of `K`-pointed sets `{c_k : 0 | k ∈ K}`. -/
@[reducible]
def pointedSetSig (K : Type u) : Signature.{u} where
  Op := K
  arity _ := 0

/-- The algebraic theory of `K`-pointed sets with signature `pointedSetSig K` and no equations. -/
@[reducible]
def pointedSetTheory (K : Type u) : AlgTheory.{u} where
  sig := pointedSetSig K
  eqs := ∅

/-- The theory of `K`-pointed sets is an algebraic presentation of `exceptionMonad K`. -/
theorem pointedSetTheory_isAlgebraicPresentation (K : Type u) :
    IsAlgebraicPresentation (pointedSetTheory K) (exceptionMonad K) := by
  refine isAlgebraicPresentation_of_concreteBijection
    (fun A (s : A.toSigAlgebra.carrier ⊕ K) ↦
      Sum.elim _root_.id (fun k ↦ A.toSigAlgebra.interp k Fin.elim0) s)
    (fun _ _ ↦ rfl)
    (fun _ s ↦ by rcases s with (x | k) | k <;> rfl)
    (fun {A B} g (s : A.toSigAlgebra.carrier ⊕ K) ↦ by
      cases s with
      | inl x => rfl
      | inr k =>
        have hg := g.map_op' k Fin.elim0
        rw [fin0_eq_elim0 (g.toFun ∘ Fin.elim0)] at hg
        exact hg.symm)
    (fun X k _ ↦ X.a (Sum.inr k : X.A ⊕ K))
    (fun _ _ h ↦ h.elim)
    (fun g k _ ↦ (CategoryTheory.types_congr_hom g.h (Sum.inr k : _ ⊕ K)).symm)
    (fun A k xs ↦ by rw [fin0_eq_elim0 xs]; rfl)
    (fun X (s : X.A ⊕ K) ↦ by
      cases s with
      | inl x => exact (CategoryTheory.types_congr_hom X.unit x).symm
      | inr k => rfl)

/-- The theory of `K`-pointed sets is an algebraic presentation of the canonical
`CategoryTheory.Monad.exceptTypeMonad K`. -/
theorem pointedSetTheory_isAlgebraicPresentation_exceptTypeMonad (K : Type u) :
    IsAlgebraicPresentation (pointedSetTheory K) (CategoryTheory.Monad.exceptTypeMonad K) := by
  obtain ⟨iso⟩ := pointedSetTheory_isAlgebraicPresentation K
  exact ⟨iso.trans (exceptionMonadIsoExceptTypeMonad K)⟩

/-- Equations of the simplified semifree exception theory: `a(a(v)) = a(v)` and `a(c_k) = c_k`. -/
inductive ExceptionSemifreeEq (K : Type u) :
    Equation (semifreeSig (pointedSetSig K)) → Prop
  /-- Idempotence `a(a(v₀)) = a(v₀)`. -/
  | idem : ExceptionSemifreeEq K
      (applyNewA (applyNewA (.var (varNat 0))), applyNewA (.var (varNat 0)))
  /-- Constant absorption `a(c_k) = c_k` for `k ∈ K`. -/
  | aConst (k : K) : ExceptionSemifreeEq K
      (applyNewA (.op (.old k) Fin.elim0), .op (.old k) Fin.elim0)

/-- The simplified algebraic theory presenting `semifreeMonad (exceptionMonad K)`. -/
@[reducible]
def exceptionSemifreeTheory (K : Type u) : AlgTheory.{u} where
  sig := semifreeSig (pointedSetSig K)
  eqs := {e | ExceptionSemifreeEq K e}

/-- Operation-level characterization of models of `exceptionSemifreeTheory K`. -/
theorem sigAlgebra_models_exceptionSemifreeTheory_iff (K : Type u)
    (A : SigAlgebra (semifreeSig (pointedSetSig K))) :
    A.Models (exceptionSemifreeTheory K).eqs ↔
      (∀ x : A.carrier,
        A.interp .newA (fun _ ↦ A.interp .newA fun _ ↦ x) = A.interp .newA fun _ ↦ x) ∧
      (∀ k : K,
        A.interp .newA (fun _ ↦ A.interp (.old k) Fin.elim0) = A.interp (.old k) Fin.elim0) := by
  constructor
  · intro hA
    refine ⟨fun x ↦ hA _ ExceptionSemifreeEq.idem (fun _ ↦ x), fun k ↦ ?_⟩
    have h := hA _ (ExceptionSemifreeEq.aConst k) (fun _ ↦ A.interp (.old k) Fin.elim0)
    simpa only [SigAlgebra.eval_op, eval_applyNewA, fin0_eq_elim0] using h
  · rintro ⟨hidem, hconst⟩ e he σ
    cases he with
    | idem => exact hidem (σ (varNat 0))
    | aConst k => simpa only [SigAlgebra.eval_op, eval_applyNewA, fin0_eq_elim0] using hconst k

/-- Concrete isomorphism between `TheoryAlgebra (exceptionSemifreeTheory K)` and
`TheoryAlgebra (semifreeTheory (pointedSetTheory K))`. -/
def exceptionSemifreeTheoryConcreteIso (K : Type u) :
    ConcreteCategoryIso (TheoryAlgebra.forget (exceptionSemifreeTheory K))
      (TheoryAlgebra.forget (semifreeTheory (pointedSetTheory K))) :=
  concreteIsoOfSameCarrier
    (fun A ↦ A.toSigAlgebra.interp)
    (fun A ↦ by
      obtain ⟨hidem, hconst⟩ :=
        (sigAlgebra_models_exceptionSemifreeTheory_iff K A.toSigAlgebra).mp A.models
      refine (sigAlgebra_models_semifreeTheory_iff (pointedSetTheory K) A.toSigAlgebra).mpr
        ⟨hidem, ?_, ?_, fun _ _ h ↦ h.elim⟩
      · intro k xs; rw [fin0_eq_elim0 xs]; exact hconst k
      · intro k xs
        rw [fin0_eq_elim0 (fun i ↦ A.toSigAlgebra.interp .newA fun _ ↦ xs i), fin0_eq_elim0 xs])
    (fun B ↦ B.toSigAlgebra.interp)
    (fun B ↦
      (sigAlgebra_models_exceptionSemifreeTheory_iff K B.toSigAlgebra).mpr
        ⟨B.semifree_newA_idem, fun k ↦ B.semifree_newA_old k Fin.elim0⟩)
    (fun g f xs ↦ g.map_op' f xs)
    (fun g f xs ↦ g.map_op' f xs)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- `exceptionSemifreeTheory K` presents `semifreeMonad (exceptionMonad K)`. -/
theorem exceptionSemifree_isAlgebraicPresentation (K : Type u) :
    IsAlgebraicPresentation (exceptionSemifreeTheory K) (semifreeMonad (exceptionMonad K)) :=
  isAlgebraicPresentation_of_concreteCategoryIso (exceptionSemifreeTheoryConcreteIso K)
    (semifreeTheory_isAlgebraicPresentation (pointedSetTheory_isAlgebraicPresentation K))

/-- `exceptionSemifreeTheory K` presents `semifreeMonad (CategoryTheory.Monad.exceptTypeMonad K)`.
-/
theorem exceptionSemifree_isAlgebraicPresentation_exceptTypeMonad (K : Type u) :
    IsAlgebraicPresentation (exceptionSemifreeTheory K)
      (semifreeMonad (CategoryTheory.Monad.exceptTypeMonad K)) :=
  isAlgebraicPresentation_of_concreteCategoryIso (exceptionSemifreeTheoryConcreteIso K)
    (semifreeTheory_isAlgebraicPresentation
      (pointedSetTheory_isAlgebraicPresentation_exceptTypeMonad K))

/-- The retraction map `r(x) = a(x)` on a model of `exceptionSemifreeTheory K`. -/
def exceptionSemifreeRetraction {K : Type u}
    (A : TheoryAlgebra (exceptionSemifreeTheory K)) :
    A.toSigAlgebra.carrier → A.toSigAlgebra.carrier :=
  fun x ↦ A.toSigAlgebra.interp .newA fun _ ↦ x

/-- The retraction map of an `exceptionSemifreeTheory K`-algebra is idempotent (`r ∘ r = r`), so
`Set.range r` is a retract of the carrier. -/
theorem exceptionSemifreeRetraction_idem {K : Type u}
    (A : TheoryAlgebra (exceptionSemifreeTheory K)) :
    exceptionSemifreeRetraction A ∘ exceptionSemifreeRetraction A =
      exceptionSemifreeRetraction A :=
  funext ((sigAlgebra_models_exceptionSemifreeTheory_iff K A.toSigAlgebra).mp A.models).1

/-- Every distinguished element `c_k` of an `exceptionSemifreeTheory K`-algebra lies in the retract
`Set.range (exceptionSemifreeRetraction A)`. -/
theorem exceptionSemifree_const_mem_range {K : Type u}
    (A : TheoryAlgebra (exceptionSemifreeTheory K)) (k : K) :
    A.toSigAlgebra.interp (.old k) Fin.elim0 ∈ Set.range (exceptionSemifreeRetraction A) :=
  ⟨A.toSigAlgebra.interp (.old k) Fin.elim0,
    ((sigAlgebra_models_exceptionSemifreeTheory_iff K A.toSigAlgebra).mp A.models).2 k⟩

/-! ### Example 2: The List Monad and Monoid Signature -/

/-- The list monad `X ↦ List X` on `Type u`, constructed via `CategoryTheory.ofTypeMonad List`. -/
def listMonad : Monad (Type u) :=
  CategoryTheory.ofTypeMonad List

@[simp]
theorem listMonad_obj (X : Type u) : listMonad.obj X = List X := rfl

@[simp]
theorem listMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (xs : List X) :
    (dsimp% listMonad.map f xs) = xs.map f := rfl

@[simp]
theorem listMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% listMonad.η.app X x) = [x] := rfl

@[simp]
theorem listMonad_μ_app_apply (X : Type u) (xss : List (List X)) :
    (dsimp% listMonad.μ.app X xss) = xss.flatten :=
  List.flatMap_id

/-- Pair constructor `Fin 2 → α` sending `0 ↦ x` and `1 ↦ y`. -/
def pairFin {α : Type u} (x y : α) : Fin 2 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

@[simp] theorem pairFin_zero {α : Type u} (x y : α) : pairFin x y 0 = x := rfl
@[simp] theorem pairFin_one {α : Type u} (x y : α) : pairFin x y 1 = y := rfl

/-- Any function `Fin 2 → α` equals `pairFin (xs 0) (xs 1)`. -/
theorem fin2_eq_pairFin {α : Type u} (xs : Fin 2 → α) :
    xs = pairFin (xs 0) (xs 1) := by
  funext i; rcases i with ⟨_ | _ | _, h⟩ <;> [rfl; rfl; omega]

/-- Postcomposition with `pairFin` distributes to its entries. -/
theorem comp_pairFin {α β : Type u} (f : α → β) (x y : α) :
    f ∘ pairFin x y = pairFin (f x) (f y) := by
  funext i; rcases i with ⟨_ | _ | _, h⟩ <;> [rfl; rfl; omega]

/-- Operation symbols for the signature of monoids: nullary `e` and binary `mul`. -/
inductive MonoidOp : Type u
  /-- The identity constant `e : 0`. -/
  | e : MonoidOp
  /-- The binary multiplication `· : 2`. -/
  | mul : MonoidOp

/-- The monoid signature `Σ_* = {e : 0, · : 2}`. -/
@[reducible]
def monoidSig : Signature.{u} where
  Op := MonoidOp.{u}
  arity
    | .e => 0
    | .mul => 2

/-- Constant term `e` in `Term monoidSig X`. -/
def monoidE {X : Type u} : Term monoidSig.{u} X := .op .e Fin.elim0

/-- Binary product term `s · t` in `Term monoidSig X`. -/
def monoidMul {X : Type u} (s t : Term monoidSig.{u} X) : Term monoidSig.{u} X :=
  .op .mul (pairFin s t)

@[simp]
theorem eval_monoidE (A : SigAlgebra monoidSig.{u}) {X : Type u} (σ : X → A.carrier) :
    A.eval σ monoidE = A.interp .e Fin.elim0 := by
  simp only [monoidE, SigAlgebra.eval_op]; congr 1; exact fin0_eq_elim0 _

@[simp]
theorem eval_monoidMul (A : SigAlgebra monoidSig.{u}) {X : Type u} (σ : X → A.carrier)
    (s t : Term monoidSig.{u} X) :
    A.eval σ (monoidMul s t) = A.interp .mul (pairFin (A.eval σ s) (A.eval σ t)) := by
  simp only [monoidMul, SigAlgebra.eval_op]; congr 1; exact comp_pairFin (A.eval σ) s t

/-- The three monoid axioms: associativity, left identity, and right identity. -/
inductive MonoidEq : Equation monoidSig.{u} → Prop
  /-- Associativity `(v₀ · v₁) · v₂ = v₀ · (v₁ · v₂)`. -/
  | assoc : MonoidEq
      (monoidMul (monoidMul (.var (varNat 0)) (.var (varNat 1))) (.var (varNat 2)),
       monoidMul (.var (varNat 0)) (monoidMul (.var (varNat 1)) (.var (varNat 2))))
  /-- Left identity `e · v₀ = v₀`. -/
  | leftId : MonoidEq (monoidMul monoidE (.var (varNat 0)), .var (varNat 0))
  /-- Right identity `v₀ · e = v₀`. -/
  | rightId : MonoidEq (monoidMul (.var (varNat 0)) monoidE, .var (varNat 0))

/-- The algebraic theory of monoids `(Σ_*, E_*)`. -/
@[reducible]
def monoidTheory : AlgTheory.{u} where
  sig := monoidSig
  eqs := {e | MonoidEq e}

/-- Operation-level characterization of models of `monoidTheory`. -/
theorem sigAlgebra_models_monoidTheory_iff (A : SigAlgebra monoidSig.{u}) :
    A.Models monoidTheory.eqs ↔
      (∀ x y z : A.carrier,
        A.interp .mul (pairFin (A.interp .mul (pairFin x y)) z) =
          A.interp .mul (pairFin x (A.interp .mul (pairFin y z)))) ∧
      (∀ x : A.carrier, A.interp .mul (pairFin (A.interp .e Fin.elim0) x) = x) ∧
      (∀ x : A.carrier, A.interp .mul (pairFin x (A.interp .e Fin.elim0)) = x) := by
  constructor
  · intro hA
    exact ⟨fun x y z ↦ by simpa using hA _ MonoidEq.assoc (var3 x y z),
      fun x ↦ by simpa using hA _ MonoidEq.leftId (fun _ ↦ x),
      fun x ↦ by simpa using hA _ MonoidEq.rightId (fun _ ↦ x)⟩
  · rintro ⟨hassoc, hlid, hrid⟩ e he σ
    cases he with
    | assoc => simpa using hassoc (σ (varNat 0)) (σ (varNat 1)) (σ (varNat 2))
    | leftId => simpa using hlid (σ (varNat 0))
    | rightId => simpa using hrid (σ (varNat 0))

private theorem list_foldr_append {α : Type u} (m : α → α → α) (e : α)
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z)) (hlid : ∀ x, m e x = x)
    (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr m e = m (l₁.foldr m e) (l₂.foldr m e) := by
  induction l₁ with
  | nil => simp [hlid]
  | cons x xs ih => simp [ih, hassoc]

private theorem list_foldr_flatten {α : Type u} (m : α → α → α) (e : α)
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z)) (hlid : ∀ x, m e x = x)
    (xss : List (List α)) :
    xss.flatten.foldr m e = (xss.map fun l ↦ l.foldr m e).foldr m e := by
  induction xss with
  | nil => rfl
  | cons l ls ih => simp [list_foldr_append m e hassoc hlid, ih]

private theorem listAlg_assoc_pair (X : listMonad.Algebra) (l₁ l₂ : List X.A) :
    X.a ([X.a l₁, X.a l₂] : List X.A) = X.a (l₁ ++ l₂ : List X.A) := by
  have h := CategoryTheory.types_congr_hom X.assoc ([l₁, l₂] : List (List X.A))
  change X.a (([l₁, l₂] : List (List X.A)).flatMap _root_.id) =
    X.a (([l₁, l₂] : List (List X.A)).map X.a) at h
  have h1 : (([l₁, l₂] : List (List X.A)).flatMap _root_.id) = l₁ ++ l₂ := by
    simp
  have h2 : (([l₁, l₂] : List (List X.A)).map X.a) = [X.a l₁, X.a l₂] := rfl
  rw [h1, h2] at h
  exact h.symm

/-- The theory of monoids is an algebraic presentation of `listMonad`. -/
theorem monoidTheory_isAlgebraicPresentation :
    IsAlgebraicPresentation monoidTheory.{u} listMonad.{u} := by
  let foldAct : (A : TheoryAlgebra monoidTheory.{u}) → List A.toSigAlgebra.carrier →
      A.toSigAlgebra.carrier := fun A l ↦
    l.foldr (fun x y ↦ A.toSigAlgebra.interp .mul (pairFin x y))
      (A.toSigAlgebra.interp .e Fin.elim0)
  refine isAlgebraicPresentation_of_concreteBijection foldAct
    (fun A x ↦ ((sigAlgebra_models_monoidTheory_iff A.toSigAlgebra).mp A.models).2.2 x)
    (fun A (xss : List (List A.toSigAlgebra.carrier)) ↦ by
      obtain ⟨hassoc, hlid, _⟩ := (sigAlgebra_models_monoidTheory_iff A.toSigAlgebra).mp A.models
      change (xss.flatMap _root_.id).foldr _ _ = (xss.map (foldAct A)).foldr _ _
      rw [List.flatMap_id]
      exact list_foldr_flatten _ _ hassoc hlid xss)
    (fun {A B} g (l : List A.toSigAlgebra.carrier) ↦ by
      change foldAct B (l.map g.toFun) = g.toFun (foldAct A l)
      induction l with
      | nil =>
        have hg := g.map_op' .e Fin.elim0
        rw [fin0_eq_elim0 (g.toFun ∘ Fin.elim0)] at hg
        exact hg.symm
      | cons x xs ih =>
        have hg := g.map_op' .mul (pairFin x (foldAct A xs))
        rw [comp_pairFin] at hg
        change B.toSigAlgebra.interp .mul (pairFin (g.toFun x) (foldAct B (xs.map g.toFun))) =
          g.toFun (A.toSigAlgebra.interp .mul (pairFin x (foldAct A xs)))
        rw [ih, hg])
    (fun X op xs ↦ match op with
      | .e => X.a ([] : List X.A)
      | .mul => X.a ([xs 0, xs 1] : List X.A))
    (fun X ↦ by
      have hunit : ∀ x : X.A, X.a ([x] : List X.A) = x := fun x ↦
        CategoryTheory.types_congr_hom X.unit x
      refine (sigAlgebra_models_monoidTheory_iff _).mpr ⟨?_, ?_, ?_⟩
      · intro x y z
        calc
          X.a ([X.a [x, y], z] : List X.A)
            = X.a ([X.a [x, y], X.a [z]] : List X.A) := by rw [hunit z]
          _ = X.a (([x, y] ++ [z]) : List X.A) := listAlg_assoc_pair X [x, y] [z]
          _ = X.a (([x] ++ [y, z]) : List X.A) := rfl
          _ = X.a ([X.a [x], X.a [y, z]] : List X.A) := (listAlg_assoc_pair X [x] [y, z]).symm
          _ = X.a ([x, X.a [y, z]] : List X.A) := by rw [hunit x]
      · intro x
        calc
          X.a ([X.a [], x] : List X.A) = X.a ([X.a [], X.a [x]] : List X.A) := by rw [hunit x]
          _ = X.a (([] ++ [x]) : List X.A) := listAlg_assoc_pair X [] [x]
          _ = x := hunit x
      · intro x
        calc
          X.a ([x, X.a []] : List X.A) = X.a ([X.a [x], X.a []] : List X.A) := by rw [hunit x]
          _ = X.a (([x] ++ []) : List X.A) := listAlg_assoc_pair X [x] []
          _ = x := hunit x)
    (fun g op xs ↦ by
      cases op with
      | e => exact (CategoryTheory.types_congr_hom g.h ([] : List _)).symm
      | mul => exact (CategoryTheory.types_congr_hom g.h ([xs 0, xs 1] : List _)).symm)
    (fun A op xs ↦ by
      cases op with
      | e => rw [fin0_eq_elim0 xs]; rfl
      | mul =>
        have hrid := ((sigAlgebra_models_monoidTheory_iff A.toSigAlgebra).mp A.models).2.2 (xs 1)
        change A.toSigAlgebra.interp .mul
            (pairFin (xs 0) (A.toSigAlgebra.interp .mul
              (pairFin (xs 1) (A.toSigAlgebra.interp .e Fin.elim0)))) = _
        rw [hrid, ← fin2_eq_pairFin xs])
    (fun X (l : List X.A) ↦ by
      have hunit : ∀ x : X.A, X.a ([x] : List X.A) = x := fun x ↦
        CategoryTheory.types_congr_hom X.unit x
      induction l with
      | nil => rfl
      | cons x xs ih =>
        change X.a ([x, xs.foldr (fun u v ↦ X.a ([u, v] : List X.A)) (X.a ([] : List X.A))] :
            List X.A) = X.a (x :: xs)
        change xs.foldr (fun u v ↦ X.a ([u, v] : List X.A)) (X.a ([] : List X.A)) = X.a xs at ih
        rw [ih]
        calc
          X.a ([x, X.a xs] : List X.A)
            = X.a ([X.a ([x] : List X.A), X.a xs] : List X.A) := by rw [hunit x]
          _ = X.a (([x] ++ xs) : List X.A) := listAlg_assoc_pair X [x] xs)

/-- The four equations of the simplified semifree list presentation on `monoidSig`:
`e · v = v · e`, `e · e = e`, `e · (u · v) = u · v`, and `(u · v) · w = u · (v · w)`. -/
inductive ListSemifreeEq : Equation monoidSig.{u} → Prop
  /-- Centrality of `e`: `e · v₀ = v₀ · e`. -/
  | commE : ListSemifreeEq
      (monoidMul monoidE (.var (varNat 0)), monoidMul (.var (varNat 0)) monoidE)
  /-- Idempotence of `e`: `e · e = e`. -/
  | idemE : ListSemifreeEq (monoidMul monoidE monoidE, monoidE)
  /-- Left identity on products: `e · (v₀ · v₁) = v₀ · v₁`. -/
  | leftIdMul : ListSemifreeEq
      (monoidMul monoidE (monoidMul (.var (varNat 0)) (.var (varNat 1))),
       monoidMul (.var (varNat 0)) (.var (varNat 1)))
  /-- Associativity `(v₀ · v₁) · v₂ = v₀ · (v₁ · v₂)`. -/
  | assoc : ListSemifreeEq
      (monoidMul (monoidMul (.var (varNat 0)) (.var (varNat 1))) (.var (varNat 2)),
       monoidMul (.var (varNat 0)) (monoidMul (.var (varNat 1)) (.var (varNat 2))))

/-- The simplified algebraic theory presenting `semifreeMonad listMonad`, over `monoidSig` without
an explicit unary symbol `a`. -/
@[reducible]
def listSemifreeTheory : AlgTheory.{u} where
  sig := monoidSig
  eqs := {e | ListSemifreeEq e}

/-- Operation-level characterization of models of `listSemifreeTheory`. -/
theorem sigAlgebra_models_listSemifreeTheory_iff (A : SigAlgebra monoidSig.{u}) :
    A.Models listSemifreeTheory.eqs ↔
      (∀ x : A.carrier,
        A.interp .mul (pairFin (A.interp .e Fin.elim0) x) =
          A.interp .mul (pairFin x (A.interp .e Fin.elim0))) ∧
      (A.interp .mul (pairFin (A.interp .e Fin.elim0) (A.interp .e Fin.elim0)) =
        A.interp .e Fin.elim0) ∧
      (∀ x y : A.carrier,
        A.interp .mul (pairFin (A.interp .e Fin.elim0) (A.interp .mul (pairFin x y))) =
          A.interp .mul (pairFin x y)) ∧
      (∀ x y z : A.carrier,
        A.interp .mul (pairFin (A.interp .mul (pairFin x y)) z) =
          A.interp .mul (pairFin x (A.interp .mul (pairFin y z)))) := by
  constructor
  · intro hA
    exact ⟨fun x ↦ by simpa using hA _ ListSemifreeEq.commE (fun _ ↦ x),
      by simpa using hA _ ListSemifreeEq.idemE (fun _ ↦ A.interp .e Fin.elim0),
      fun x y ↦ by simpa using hA _ ListSemifreeEq.leftIdMul (var2 x y),
      fun x y z ↦ by simpa using hA _ ListSemifreeEq.assoc (var3 x y z)⟩
  · rintro ⟨hcommE, hidemE, hleftIdMul, hassoc⟩ e he σ
    cases he with
    | commE => simpa using hcommE (σ (varNat 0))
    | idemE => simpa using hidemE
    | leftIdMul => simpa using hleftIdMul (σ (varNat 0)) (σ (varNat 1))
    | assoc => simpa using hassoc (σ (varNat 0)) (σ (varNat 1)) (σ (varNat 2))

/-- Extend a `monoidSig`-algebra to `semifreeSig monoidSig` by defining `a(x) := e · x`. -/
def addNewAFromEInterp (A : SigAlgebra monoidSig.{u}) :
    (op : SemifreeOp monoidSig.{u}) →
      (Fin ((semifreeSig monoidSig).arity op) → A.carrier) → A.carrier
  | .old f, xs => A.interp f xs
  | .newA, xs => A.interp .mul (pairFin (A.interp .e Fin.elim0) (xs 0))

@[simp]
theorem addNewAFromEInterp_old (A : SigAlgebra monoidSig.{u}) (f : MonoidOp.{u})
    (xs : Fin (monoidSig.arity f) → A.carrier) :
    addNewAFromEInterp A (.old f) xs = A.interp f xs :=
  rfl

@[simp]
theorem addNewAFromEInterp_newA (A : SigAlgebra monoidSig.{u}) (xs : Fin 1 → A.carrier) :
    addNewAFromEInterp A .newA xs = A.interp .mul (pairFin (A.interp .e Fin.elim0) (xs 0)) :=
  rfl

/-- Evaluation of a lifted `monoidE` in a `(semifreeSig monoidSig)`-algebra. -/
theorem eval_liftTerm_monoidE (A : SigAlgebra (semifreeSig monoidSig.{u})) {X : Type u}
    (σ : X → A.carrier) :
    A.eval σ (liftTerm monoidE) = A.interp (.old .e) Fin.elim0 := by
  simp only [monoidE, liftTerm_op, SigAlgebra.eval_op]
  congr 1
  exact fin0_eq_elim0 _

/-- Evaluation of a lifted `monoidMul s t` in a `(semifreeSig monoidSig)`-algebra. -/
theorem eval_liftTerm_monoidMul (A : SigAlgebra (semifreeSig monoidSig.{u})) {X : Type u}
    (σ : X → A.carrier) (s t : Term monoidSig.{u} X) :
    A.eval σ (liftTerm (monoidMul s t)) =
      A.interp (.old .mul) (pairFin (A.eval σ (liftTerm s)) (A.eval σ (liftTerm t))) := by
  simp only [monoidMul, liftTerm_op, SigAlgebra.eval_op]
  congr 1
  exact (comp_pairFin (fun t' ↦ A.eval σ (liftTerm t')) s t)

/-- A homomorphism of `monoidSig`-algebras automatically preserves `addNewAFromEInterp`. -/
theorem hom_map_addNewAFromEInterp {A B : SigAlgebra monoidSig.{u}}
    (g : SigAlgebra.Hom A B) (op : SemifreeOp monoidSig.{u})
    (xs : Fin ((semifreeSig monoidSig).arity op) → A.carrier) :
    g.toFun (addNewAFromEInterp A op xs) = addNewAFromEInterp B op (g.toFun ∘ xs) := by
  cases op with
  | old f => exact g.map_op' f xs
  | newA =>
    have he := g.map_op' .e Fin.elim0
    rw [fin0_eq_elim0 (g.toFun ∘ Fin.elim0)] at he
    have hm := g.map_op' .mul (pairFin (A.interp .e Fin.elim0) (xs 0))
    rw [comp_pairFin, he] at hm
    exact hm

/-- Every `listSemifreeTheory`-model extends via `addNewAFromEInterp` to a model of
`semifreeTheory monoidTheory`. -/
theorem addNewAFromE_models_semifreeMonoid {A : SigAlgebra monoidSig.{u}}
    (hA : A.Models listSemifreeTheory.eqs) :
    SigAlgebra.Models ⟨A.carrier, addNewAFromEInterp A⟩ (semifreeTheory monoidTheory).eqs := by
  obtain ⟨hcommE, hidemE, hleftIdMul, hassoc⟩ :=
    (sigAlgebra_models_listSemifreeTheory_iff A).mp hA
  let e := A.interp .e Fin.elim0
  let m := fun x y ↦ A.interp .mul (pairFin x y)
  refine (sigAlgebra_models_semifreeTheory_iff monoidTheory
      ⟨A.carrier, addNewAFromEInterp A⟩).mpr ⟨fun x ↦ hleftIdMul e x, ?_, ?_, ?_⟩
  · intro op xs
    cases op with
    | e => rw [fin0_eq_elim0 xs]; exact hidemE
    | mul => rw [fin2_eq_pairFin xs]; exact hleftIdMul (xs 0) (xs 1)
  · intro op xs
    cases op with
    | e =>
      rw [fin0_eq_elim0 (fun i ↦ addNewAFromEInterp A .newA fun _ ↦ xs i), fin0_eq_elim0 xs]
    | mul =>
      change A.interp .mul (fun i : Fin 2 ↦ m e (xs i)) = A.interp .mul xs
      rw [fin2_eq_pairFin (fun i : Fin 2 ↦ m e (xs i)), fin2_eq_pairFin xs]
      change m (m e (xs 0)) (m e (xs 1)) = m (xs 0) (xs 1)
      calc
        m (m e (xs 0)) (m e (xs 1))
          = m e (m (xs 0) (m e (xs 1))) := hassoc e (xs 0) (m e (xs 1))
        _ = m (xs 0) (m e (xs 1)) := hleftIdMul (xs 0) (m e (xs 1))
        _ = m (m (xs 0) e) (xs 1) := (hassoc (xs 0) e (xs 1)).symm
        _ = m (m e (xs 0)) (xs 1) := congrArg (fun z ↦ m z (xs 1)) (hcommE (xs 0)).symm
        _ = m e (m (xs 0) (xs 1)) := hassoc e (xs 0) (xs 1)
        _ = m (xs 0) (xs 1) := hleftIdMul (xs 0) (xs 1)
  · intro s t hmem σ
    cases hmem with
    | assoc =>
      simp only [eval_liftTerm_monoidMul, liftTerm_var, SigAlgebra.eval_var]
      exact hassoc (m e (σ (varNat 0))) (m e (σ (varNat 1))) (m e (σ (varNat 2)))
    | leftId =>
      simp only [eval_liftTerm_monoidMul, eval_liftTerm_monoidE, liftTerm_var, SigAlgebra.eval_var]
      exact hleftIdMul e (σ (varNat 0))
    | rightId =>
      simp only [eval_liftTerm_monoidMul, eval_liftTerm_monoidE, liftTerm_var, SigAlgebra.eval_var]
      exact (hcommE (m e (σ (varNat 0)))).symm.trans (hleftIdMul e (σ (varNat 0)))

/-- Restrict a semifree algebra along an inclusion of equation sets over `monoidSig`. -/
def restrictSemifreeAlg {E₁ E₂ : Set (Equation monoidSig.{u})} (hSub : E₁ ⊆ E₂)
    (B : TheoryAlgebra (semifreeTheory ⟨monoidSig, E₂⟩)) :
    TheoryAlgebra (semifreeTheory ⟨monoidSig, E₁⟩) where
  toSigAlgebra := B.toSigAlgebra
  models := by
    obtain ⟨h1, h2, h3, h4⟩ :=
      (sigAlgebra_models_semifreeTheory_iff ⟨monoidSig, E₂⟩ B.toSigAlgebra).mp B.models
    exact (sigAlgebra_models_semifreeTheory_iff ⟨monoidSig, E₁⟩ B.toSigAlgebra).mpr
      ⟨h1, h2, h3, fun s t hm ↦ h4 s t (hSub hm)⟩

/-- Restricting a model of `semifreeTheory monoidTheory` to `monoidSig` yields a model of
`listSemifreeTheory`. -/
theorem restrictOld_models_listSemifree
    (B : TheoryAlgebra (semifreeTheory monoidTheory.{u})) :
    B.toSigAlgebra.restrictOld.Models listSemifreeTheory.eqs := by
  have hLeft : ∀ x : B.toSigAlgebra.carrier,
      B.toSigAlgebra.interp (.old .mul)
          (pairFin (B.toSigAlgebra.interp (.old .e) Fin.elim0) x) =
        B.toSigAlgebra.interp .newA (fun _ ↦ x) := fun x ↦ by
    have h := semifree_models_eq_of_var_right B MonoidEq.leftId
      (Term.depth_op_pos _ _) (fun _ ↦ x)
    simpa only [eval_liftTerm_monoidMul, eval_liftTerm_monoidE, liftTerm_var,
      SigAlgebra.eval_var] using h
  have hRight : ∀ x : B.toSigAlgebra.carrier,
      B.toSigAlgebra.interp (.old .mul)
          (pairFin x (B.toSigAlgebra.interp (.old .e) Fin.elim0)) =
        B.toSigAlgebra.interp .newA (fun _ ↦ x) := fun x ↦ by
    have h := semifree_models_eq_of_var_right B MonoidEq.rightId
      (Term.depth_op_pos _ _) (fun _ ↦ x)
    simpa only [eval_liftTerm_monoidMul, eval_liftTerm_monoidE, liftTerm_var,
      SigAlgebra.eval_var] using h
  refine (sigAlgebra_models_listSemifreeTheory_iff B.toSigAlgebra.restrictOld).mpr
    ⟨fun x ↦ (hLeft x).trans (hRight x).symm,
     (hLeft (B.toSigAlgebra.interp (.old .e) Fin.elim0)).trans (B.semifree_newA_old .e Fin.elim0),
     fun x y ↦ (hLeft (B.toSigAlgebra.interp (.old .mul) (pairFin x y))).trans
       (B.semifree_newA_old .mul (pairFin x y)),
     fun x y z ↦ ?_⟩
  have h := semifree_models_eq_of_depth_pos B MonoidEq.assoc
    (Term.depth_op_pos _ _) (Term.depth_op_pos _ _) (var3 x y z)
  simp only [eval_liftTerm_monoidMul, liftTerm_var, SigAlgebra.eval_var] at h
  exact h

/-- Concrete isomorphism between `TheoryAlgebra listSemifreeTheory` and
`TheoryAlgebra (semifreeTheory monoidTheory)` via `a(x) := e · x`. -/
def listSemifreeTheoryConcreteIso :
    ConcreteCategoryIso (TheoryAlgebra.forget listSemifreeTheory.{u})
      (TheoryAlgebra.forget (semifreeTheory monoidTheory.{u})) :=
  concreteIsoOfSameCarrier
    (fun A ↦ addNewAFromEInterp A.toSigAlgebra)
    (fun A ↦ addNewAFromE_models_semifreeMonoid A.models)
    (fun B f xs ↦ B.toSigAlgebra.interp (.old f) xs)
    (fun B ↦ restrictOld_models_listSemifree B)
    (fun g op xs ↦ hom_map_addNewAFromEInterp g.toSigAlgebraHom op xs)
    (fun g f xs ↦ g.map_op' (.old f) xs)
    (fun _ _ _ ↦ rfl)
    (fun B op xs ↦ by
      cases op with
      | old _ => rfl
      | newA =>
        have h := semifree_models_eq_of_var_right B MonoidEq.leftId
          (Term.depth_op_pos _ _) (fun _ ↦ xs 0)
        have hxs : (fun _ : Fin 1 ↦ xs 0) = xs := funext fun i ↦ by rw [Fin.eq_zero i]
        simpa only [addNewAFromEInterp, eval_liftTerm_monoidMul, eval_liftTerm_monoidE,
          liftTerm_var, SigAlgebra.eval_var, hxs] using h)

/-- `listSemifreeTheory` is an algebraic presentation of `semifreeMonad listMonad`. -/
theorem listSemifreeTheory_isAlgebraicPresentation :
    IsAlgebraicPresentation listSemifreeTheory.{u} (semifreeMonad listMonad.{u}) :=
  isAlgebraicPresentation_of_concreteCategoryIso listSemifreeTheoryConcreteIso
    (semifreeTheory_isAlgebraicPresentation monoidTheory_isAlgebraicPresentation)

/-- The product subset `R = S · S = {x | ∃ u v, u · v = x}` of a `listSemifreeTheory`-algebra. -/
def listSemifreeRetract (A : TheoryAlgebra listSemifreeTheory.{u}) :
    Set A.toSigAlgebra.carrier :=
  {x | ∃ u v : A.toSigAlgebra.carrier, A.toSigAlgebra.interp .mul (pairFin u v) = x}

/-- The retraction map `x ↦ e · x` on a `listSemifreeTheory`-algebra. -/
def listSemifreeRetraction (A : TheoryAlgebra listSemifreeTheory.{u}) :
    A.toSigAlgebra.carrier → A.toSigAlgebra.carrier :=
  fun x ↦ A.toSigAlgebra.interp .mul (pairFin (A.toSigAlgebra.interp .e Fin.elim0) x)

/-- In any `listSemifreeTheory`-algebra, left multiplication `e · (-)` equals right multiplication
`(-) · e`. -/
theorem listSemifreeRetraction_eq_right (A : TheoryAlgebra listSemifreeTheory.{u}) :
    listSemifreeRetraction A =
      fun x ↦ A.toSigAlgebra.interp .mul (pairFin x (A.toSigAlgebra.interp .e Fin.elim0)) :=
  funext ((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).1

/-- The retraction map `e · (-)` of a `listSemifreeTheory`-algebra is idempotent. -/
theorem listSemifreeRetraction_idem (A : TheoryAlgebra listSemifreeTheory.{u}) :
    listSemifreeRetraction A ∘ listSemifreeRetraction A = listSemifreeRetraction A :=
  funext fun x ↦ ((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.1 _ x

/-- The product subset `R = S · S` coincides with the image `Set.range (e · (-))`. -/
theorem listSemifreeRetract_eq_range (A : TheoryAlgebra listSemifreeTheory.{u}) :
    listSemifreeRetract A = Set.range (listSemifreeRetraction A) := by
  have hleft := ((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.1
  ext x
  exact ⟨fun ⟨u, v, h⟩ ↦ ⟨x, h ▸ hleft u v⟩,
    fun ⟨u, h⟩ ↦ ⟨A.toSigAlgebra.interp .e Fin.elim0, u, h⟩⟩

/-- The retraction `e · (-)` fixes every element of `listSemifreeRetract A`. -/
theorem listSemifreeRetraction_eq_self_of_mem (A : TheoryAlgebra listSemifreeTheory.{u})
    {x : A.toSigAlgebra.carrier} (hx : x ∈ listSemifreeRetract A) :
    listSemifreeRetraction A x = x := by
  obtain ⟨u, v, rfl⟩ := hx
  exact ((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.1 u v

/-- The semigroup structure on the carrier of a `listSemifreeTheory`-algebra. -/
@[instance_reducible]
def listSemifreeSemigroup (A : TheoryAlgebra listSemifreeTheory.{u}) :
    Semigroup A.toSigAlgebra.carrier where
  mul x y := A.toSigAlgebra.interp .mul (pairFin x y)
  mul_assoc := ((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.2

/-- The monoid structure on the retract `R = S · S` of a `listSemifreeTheory`-algebra, with
multiplication induced by `·` and identity `e`. -/
@[instance_reducible]
def listSemifreeRetractMonoid (A : TheoryAlgebra listSemifreeTheory.{u}) :
    Monoid (listSemifreeRetract A) where
  one := ⟨A.toSigAlgebra.interp .e Fin.elim0,
    A.toSigAlgebra.interp .e Fin.elim0, A.toSigAlgebra.interp .e Fin.elim0,
    ((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.1⟩
  mul x y := ⟨A.toSigAlgebra.interp .mul (pairFin x.1 y.1), x.1, y.1, rfl⟩
  mul_assoc x y z :=
    Subtype.ext
      (((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.2 x.1 y.1 z.1)
  one_mul x := Subtype.ext (listSemifreeRetraction_eq_self_of_mem A x.2)
  mul_one x := Subtype.ext <|
    (((sigAlgebra_models_listSemifreeTheory_iff A.toSigAlgebra).mp A.models).1 x.1).symm.trans
      (listSemifreeRetraction_eq_self_of_mem A x.2)

end Papers.arxiv_2205_05392

end
