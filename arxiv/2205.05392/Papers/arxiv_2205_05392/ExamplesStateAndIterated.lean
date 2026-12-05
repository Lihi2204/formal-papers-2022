module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, "Algebraic Presentation of Semifree
Monads", arXiv:2205.05392 (v1), https://arxiv.org/abs/2205.05392. Original paper copyright (c)
2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean
4; no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Order.WithBot
public import Papers.arxiv_2205_05392.MainTheorem

import Mathlib.Data.Fintype.EquivFin

/-!
# Examples: State Monad and Iterated Semifree Construction on the Identity Monad

Formalization under standard Lean axioms of the state monad and iterated semifree identity monad
examples from Section 4 of Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, *Algebraic
Presentation of Semifree Monads* (`arXiv:2205.05392v1`).

## Main declarations

- **State monad and its semifree presentation**: `stateMonad`, `stateMonadIsoOfEquiv`, `StateOp`,
  `stateSig`, `StateEq`, `stateTheory`, `sigAlgebra_models_stateTheory_iff`,
  `stateTheoryConcreteIso`, `stateTheory_isAlgebraicPresentation`, `StateSemifreeEq`,
  `stateSemifreeTheory`, `sigAlgebra_models_stateSemifreeTheory_iff`,
  `stateSemifreeTheoryConcreteIso`, `stateSemifreeTheory_isAlgebraicPresentation`.
- **Iterated semifree construction on `Monad.id (Type u)`**: `iteratedSemifreeId`, `emptySig`,
  `emptyTheory`, `emptyTheoryConcreteIso`, `emptyTheory_isAlgebraicPresentation`, `idSemifreeSig`,
  `IdSemifreeEq`, `idSemifreeTheory`, `sigAlgebra_models_idSemifreeTheory_iff`,
  `idSemifreeTheory_one_eqs`, `sigAlgebra_models_idSemifreeTheory_one_iff`,
  `idSemifreeTheory_two_eqs`, `sigAlgebra_models_idSemifreeTheory_two_iff`,
  `idSemifreeTheoryStepConcreteIso`, `idSemifreeTheory_isAlgebraicPresentation`.
- **Min-monoid, writer monad isomorphism, and left actions**: `MinMonoid`, `MinMonoid.ofFin`,
  `MinMonoid.embedSucc`, `iteratedSemifreeIdIsoWriter`, `MinActionCat`, `MinActionCat.Hom`,
  `MinActionCat.forget`, `idSemifreeTheoryConcreteIsoMinActionCat`,
  `writerMinMonoidAlgebraConcreteIsoMinActionCat`,
  `iteratedSemifreeIdAlgebraConcreteIsoMinActionCat`.

## Source correspondence

- `main.tex` (`arXiv:2205.05392v1`):
  - State monad presentation and simplified semifree presentation (`\label{ex:state}`, L1517–1612):
    `stateMonad`, `stateTheory`, `stateTheoryConcreteIso`, `stateTheory_isAlgebraicPresentation`,
    `stateSemifreeTheory`, `stateSemifreeTheoryConcreteIso`,
    `stateSemifreeTheory_isAlgebraicPresentation`.
  - Iterated semifree construction on the identity monad (`\label{ex:id_sn}`, L1615–1676):
    `iteratedSemifreeId`, `emptyTheory_isAlgebraicPresentation`, `idSemifreeTheory`,
    `idSemifreeTheory_one_eqs`, `sigAlgebra_models_idSemifreeTheory_one_iff`,
    `idSemifreeTheory_two_eqs`, `sigAlgebra_models_idSemifreeTheory_two_iff`,
    `idSemifreeTheoryStepConcreteIso`, `idSemifreeTheory_isAlgebraicPresentation`,
    `MinMonoid`, `iteratedSemifreeIdIsoWriter`, `MinActionCat`,
    `idSemifreeTheoryConcreteIsoMinActionCat`, `writerMinMonoidAlgebraConcreteIsoMinActionCat`,
    `iteratedSemifreeIdAlgebraConcreteIsoMinActionCat`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2205_05392

open CategoryTheory CategoryTheory.Limits

universe u v₁ v₂ v₃ u₁ u₂ u₃

private theorem varNat_down' (k : ℕ) : (varNat.{u} k).down = k :=
  rfl

/-- An endofunctor commuting strictly with a faithful functor and fixing every object strictly
equals the identity functor. -/
theorem functor_eq_id_of_faithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (U : D ⥤ C) [U.Faithful] (F : D ⥤ D)
    (hF_obj : ∀ X : D, F.obj X = X) (hFU : F ⋙ U = U) : F = 𝟭 D := by
  apply CategoryTheory.Functor.ext
  case h_obj => exact hF_obj
  case h_map =>
    intro X Y g
    apply U.map_injective
    have h := Functor.congr_hom hFU g
    simpa [eqToHom_map] using h

/-- Construct a `ConcreteCategoryIso` between categories with faithful forgetful functors
directly from strict object-level inverse identities and strict forgetful compatibility. -/
def concreteCategoryIsoOfFaithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    (U : D ⥤ C) (V : E ⥤ C) [U.Faithful] [V.Faithful]
    (hom : D ⥤ E) (inv : E ⥤ D)
    (forget_hom : hom ⋙ V = U) (forget_inv : inv ⋙ U = V)
    (h_hom_inv : ∀ X : D, inv.obj (hom.obj X) = X)
    (h_inv_hom : ∀ Y : E, hom.obj (inv.obj Y) = Y) :
    ConcreteCategoryIso U V where
  hom := hom
  inv := inv
  hom_inv_id := functor_eq_id_of_faithful U (hom ⋙ inv) h_hom_inv
    (by rw [Functor.assoc, forget_inv, forget_hom])
  inv_hom_id := functor_eq_id_of_faithful V (inv ⋙ hom) h_inv_hom
    (by rw [Functor.assoc, forget_hom, forget_inv])
  forget_hom := forget_hom

/-! ### Example 1: The State Monad and Its Semifree Presentation -/

/-- The state monad `X ↦ (S → S × X)` on `Type u` for a fixed type of states `S`. -/
def stateMonad (S : Type u) : Monad (Type u) where
  toFunctor :=
    { obj := fun X ↦ S → S × X
      map := fun f ↦ TypeCat.ofHom fun φ s ↦ ((φ s).1, f (φ s).2)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  η :=
    { app := fun _ ↦ TypeCat.ofHom fun x s ↦ (s, x)
      naturality := fun _ _ _ ↦ rfl }
  μ :=
    { app := fun _ ↦ TypeCat.ofHom fun Φ s ↦ (Φ s).2 (Φ s).1
      naturality := fun _ _ _ ↦ rfl }
  assoc := fun _ ↦ rfl
  left_unit := fun _ ↦ rfl
  right_unit := fun _ ↦ rfl

@[simp]
theorem stateMonad_obj (S X : Type u) :
    (stateMonad S).obj X = (S → S × X) :=
  rfl

@[simp]
theorem stateMonad_map_apply (S : Type u) {X Y : Type u} (f : X ⟶ Y) (φ : S → S × X) (s : S) :
    (dsimp% (stateMonad S).map f φ) s = ((φ s).1, f (φ s).2) :=
  rfl

@[simp]
theorem stateMonad_η_app_apply (S X : Type u) (x : X) (s : S) :
    (dsimp% (stateMonad S).η.app X x) s = (s, x) :=
  rfl

@[simp]
theorem stateMonad_μ_app_apply (S X : Type u) (Φ : S → S × (S → S × X)) (s : S) :
    (dsimp% (stateMonad S).μ.app X Φ) s = (Φ s).2 (Φ s).1 :=
  rfl

/-- An equivalence of state types `S₁ ≃ S₂` induces an isomorphism of state monads
`stateMonad S₁ ≅ stateMonad S₂`. -/
def stateMonadIsoOfEquiv {S₁ S₂ : Type u} (e : S₁ ≃ S₂) :
    stateMonad S₁ ≅ stateMonad S₂ :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := TypeCat.ofHom fun φ s₂ ↦ (e (φ (e.symm s₂)).1, (φ (e.symm s₂)).2)
          inv := TypeCat.ofHom fun ψ s₁ ↦ (e.symm (ψ (e s₁)).1, (ψ (e s₁)).2)
          hom_inv_id := by
            ext φ
            change (fun s₁ ↦ (e.symm (e (φ (e.symm (e s₁))).1), (φ (e.symm (e s₁))).2)) = φ
            funext s₁
            simp
          inv_hom_id := by
            ext ψ
            change (fun s₂ ↦ (e (e.symm (ψ (e (e.symm s₂))).1), (ψ (e (e.symm s₂))).2)) = ψ
            funext s₂
            simp })
      (fun _ ↦ rfl))
    (fun X ↦ by
      ext x
      change (fun s₂ ↦ (e (e.symm s₂), x)) = fun s₂ ↦ (s₂, x)
      funext s₂
      simp)
    (fun X ↦ by
      ext Φ
      change (fun s₂ ↦ (e ((Φ (e.symm s₂)).2 (Φ (e.symm s₂)).1).1,
          ((Φ (e.symm s₂)).2 (Φ (e.symm s₂)).1).2)) =
        fun s₂ ↦ (e ((Φ (e.symm s₂)).2 (e.symm (e (Φ (e.symm s₂)).1))).1,
          ((Φ (e.symm s₂)).2 (e.symm (e (Φ (e.symm s₂)).1))).2)
      funext s₂
      simp)

/-- Operation symbols of the global state signature for `n` states: an `n`-ary lookup operation `f`
and `n` unary update operations `g_i` (`i : Fin n`). -/
inductive StateOp (n : ℕ) : Type u
  /-- The `n`-ary state lookup operation `f`. -/
  | lookup : StateOp n
  /-- The unary state update operation `g_i` for state `i : Fin n`. -/
  | update : Fin n → StateOp n

/-- The algebraic signature `Σ_state = {f : n} ∪ {g_i : 1 | i : Fin n}` for `n` states. -/
@[reducible]
def stateSig (n : ℕ) : Signature.{u} where
  Op := StateOp.{u} n
  arity
    | .lookup => n
    | .update _ => 1

/-- The defining equations `E_state` of the theory of global states on `n` states:
`g_i (g_j v) = g_j v`, `g_i (f(v_0, ..., v_{n-1})) = g_i v_i`, and
`f(g_0 v, ..., g_{n-1} v) = v`. -/
inductive StateEq (n : ℕ) : Equation (stateSig.{u} n) → Prop
  /-- Consecutive updates overwrite the earlier state: `g_i (g_j v₀) = g_j v₀`. -/
  | update_update (i j : Fin n) : StateEq n
      (.op (.update i) (fun _ ↦ .op (.update j) fun _ ↦ .var (varNat 0)),
       .op (.update j) fun _ ↦ .var (varNat 0))
  /-- Updating to `i` before a lookup selects branch `i`:
  `g_i (f(v₀, ..., v_{n-1})) = g_i v_i`. -/
  | update_lookup (i : Fin n) : StateEq n
      (.op (.update i) (fun _ ↦ .op .lookup fun k ↦ .var (varNat k.1)),
       .op (.update i) fun _ ↦ .var (varNat i.1))
  /-- Reading and immediately writing back the current state is a no-op:
  `f(g_0 v₀, ..., g_{n-1} v₀) = v₀`. -/
  | lookup_update : StateEq n
      (.op .lookup (fun i ↦ .op (.update i) fun _ ↦ .var (varNat 0)),
       .var (varNat 0))

/-- The algebraic theory `(Σ_state, E_state)` of global states on `n` states. -/
@[reducible]
def stateTheory (n : ℕ) : AlgTheory.{u} where
  sig := stateSig n
  eqs := {e | StateEq n e}

/-- Operation-level characterization of `(stateSig n)`-algebras modeling `stateTheory n`. -/
theorem sigAlgebra_models_stateTheory_iff (n : ℕ) (A : SigAlgebra (stateSig.{u} n)) :
    A.Models (stateTheory n).eqs ↔
      (∀ (i j : Fin n) (x : A.carrier),
        A.interp (.update i) (fun _ ↦ A.interp (.update j) fun _ ↦ x) =
          A.interp (.update j) fun _ ↦ x) ∧
      (∀ (i : Fin n) (xs : Fin n → A.carrier),
        A.interp (.update i) (fun _ ↦ A.interp .lookup xs) =
          A.interp (.update i) fun _ ↦ xs i) ∧
      (∀ x : A.carrier,
        A.interp .lookup (fun i ↦ A.interp (.update i) fun _ ↦ x) = x) := by
  constructor
  · intro hA
    refine ⟨fun i j x ↦ hA _ (StateEq.update_update i j) (fun _ ↦ x), ?_,
      fun x ↦ hA _ StateEq.lookup_update (fun _ ↦ x)⟩
    intro i xs
    let σ : Variables.{u} → A.carrier := fun v ↦
      if h : v.down < n then xs ⟨v.down, h⟩ else xs i
    simpa [σ, varNat_down'] using hA _ (StateEq.update_lookup i) σ
  · rintro ⟨huu, hul, hlu⟩ e he σ
    cases he with
    | update_update i j => exact huu i j (σ (varNat 0))
    | update_lookup i => exact hul i (fun k ↦ σ (varNat k.1))
    | lookup_update => exact hlu (σ (varNat 0))

/-- Concrete isomorphism over `Type u` between `TheoryAlgebra (stateTheory n)` and the
Eilenberg–Moore category `(stateMonad (ULift (Fin n))).Algebra`. -/
def stateTheoryConcreteIso (n : ℕ) :
    ConcreteCategoryIso (TheoryAlgebra.forget (stateTheory.{u} n))
      (stateMonad (ULift.{u} (Fin n))).forget :=
  concreteCategoryIsoOfFaithful
    (TheoryAlgebra.forget (stateTheory.{u} n))
    (stateMonad (ULift.{u} (Fin n))).forget
    { obj := fun A ↦
        have h := (sigAlgebra_models_stateTheory_iff n A.toSigAlgebra).mp A.models
        { A := A.toSigAlgebra.carrier
          a := TypeCat.ofHom fun φ ↦
            A.toSigAlgebra.interp .lookup fun i ↦
              A.toSigAlgebra.interp (.update (φ ⟨i⟩).1.down) fun _ ↦ (φ ⟨i⟩).2
          unit := by
            ext x
            exact h.2.2 x
          assoc := by
            ext Φ
            change A.toSigAlgebra.interp .lookup (fun i ↦
                A.toSigAlgebra.interp (.update ((Φ ⟨i⟩).2 (Φ ⟨i⟩).1).1.down)
                  fun _ ↦ ((Φ ⟨i⟩).2 (Φ ⟨i⟩).1).2) =
              A.toSigAlgebra.interp .lookup (fun i ↦
                A.toSigAlgebra.interp (.update (Φ ⟨i⟩).1.down) fun _ ↦
                  A.toSigAlgebra.interp .lookup fun j ↦
                    A.toSigAlgebra.interp (.update ((Φ ⟨i⟩).2 ⟨j⟩).1.down)
                      fun _ ↦ ((Φ ⟨i⟩).2 ⟨j⟩).2)
            congr 1
            funext i
            rw [h.2.1 (Φ ⟨i⟩).1.down, h.1] }
      map := fun {A B} g ↦
        { f := TypeCat.ofHom g.toFun
          h := by
            ext φ
            change B.toSigAlgebra.interp .lookup (fun i ↦
                B.toSigAlgebra.interp (.update (φ ⟨i⟩).1.down) fun _ ↦ g.toFun (φ ⟨i⟩).2) =
              g.toFun (A.toSigAlgebra.interp .lookup fun i ↦
                A.toSigAlgebra.interp (.update (φ ⟨i⟩).1.down) fun _ ↦ (φ ⟨i⟩).2)
            rw [g.map_op' .lookup]
            congr 1
            funext i
            exact (g.map_op' (.update (φ ⟨i⟩).1.down) (fun _ ↦ (φ ⟨i⟩).2)).symm }
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
    { obj := fun X ↦
        { toSigAlgebra :=
            { carrier := X.A
              interp
                | .lookup, xs => X.a (fun s ↦ (s, xs s.down))
                | .update j, xs => X.a (fun _ ↦ (⟨j⟩, xs 0)) }
          models := by
            refine (sigAlgebra_models_stateTheory_iff n _).mpr ⟨?_, ?_, ?_⟩
            · intro i j x
              exact (CategoryTheory.types_congr_hom X.assoc
                (fun _ ↦ (⟨i⟩, fun _ ↦ (⟨j⟩, x)))).symm
            · intro i xs
              exact (CategoryTheory.types_congr_hom X.assoc
                (fun _ ↦ (⟨i⟩, fun s ↦ (s, xs s.down)))).symm
            · intro x
              exact (CategoryTheory.types_congr_hom X.assoc
                (fun s ↦ (s, fun _ ↦ (s, x)))).symm.trans
                (CategoryTheory.types_congr_hom X.unit x) }
      map := fun {X Y} g ↦
        { toFun := g.f
          map_op' := fun op xs ↦ by
            cases op with
            | lookup =>
              exact (CategoryTheory.types_congr_hom g.h (fun s ↦ (s, xs s.down))).symm
            | update j =>
              exact (CategoryTheory.types_congr_hom g.h (fun _ ↦ (⟨j⟩, xs 0))).symm }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    rfl
    rfl
    (fun A ↦ by
      have h := (sigAlgebra_models_stateTheory_iff n A.toSigAlgebra).mp A.models
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext op xs
      cases op with
      | lookup =>
        change A.toSigAlgebra.interp .lookup (fun i ↦
            A.toSigAlgebra.interp (.update i) fun _ ↦ xs i) =
          A.toSigAlgebra.interp .lookup xs
        have h1 := h.2.2 (A.toSigAlgebra.interp .lookup xs)
        simpa [h.2.1] using h1
      | update j =>
        change A.toSigAlgebra.interp .lookup (fun _ ↦
            A.toSigAlgebra.interp (.update j) fun _ ↦ xs 0) =
          A.toSigAlgebra.interp (.update j) xs
        have hxs : (fun _ : Fin 1 ↦ xs 0) = xs := funext fun k ↦ by rw [Fin.eq_zero k]
        have h1 := h.2.2 (A.toSigAlgebra.interp (.update j) fun _ ↦ xs 0)
        rw [← hxs]
        simpa [h.1] using h1)
    (fun X ↦ by
      cases X with
      | mk A a unit assoc =>
        dsimp
        congr 1
        ext φ
        exact (CategoryTheory.types_congr_hom assoc (fun s ↦ (s, fun _ ↦ φ s))).symm)

/-- For any finite type `S`, the global state theory `stateTheory (Fintype.card S)` is an algebraic
presentation of `stateMonad S`. -/
theorem stateTheory_isAlgebraicPresentation (S : Type u) [Fintype S] :
    IsAlgebraicPresentation (stateTheory.{u} (Fintype.card S)) (stateMonad S) := by
  have e : ULift.{u} (Fin (Fintype.card S)) ≃ S :=
    Equiv.ulift.trans (Fintype.equivFin S).symm
  exact (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mpr
    ⟨(stateTheoryConcreteIso (Fintype.card S)).trans
      (concreteCategoryIsoOfMonadIso (stateMonadIsoOfEquiv e))⟩

/-- The simplified equations `E^s_state` presenting the semifree state monad on `stateSig n`
(eliminating the auxiliary operation `a(v) = f(g_0 v, ..., g_{n-1} v)`). -/
inductive StateSemifreeEq (n : ℕ) : Equation (stateSig.{u} n) → Prop
  /-- Diagonal update absorption inside lookup:
  `f(g_0 v_0, ..., g_{n-1} v_{n-1}) = f(v_0, ..., v_{n-1})`. -/
  | lookup_update_diag : StateSemifreeEq n
      (.op .lookup (fun i ↦ .op (.update i) fun _ ↦ .var (varNat i.1)),
       .op .lookup fun i ↦ .var (varNat i.1))
  /-- Constant updated lookup absorption: `f(g_i v, ..., g_i v) = g_i v`. -/
  | lookup_const_update (i : Fin n) : StateSemifreeEq n
      (.op .lookup (fun _ ↦ .op (.update i) fun _ ↦ .var (varNat 0)),
       .op (.update i) fun _ ↦ .var (varNat 0))
  /-- Consecutive update overwrite: `g_i (g_j v) = g_j v`. -/
  | update_update (i j : Fin n) : StateSemifreeEq n
      (.op (.update i) (fun _ ↦ .op (.update j) fun _ ↦ .var (varNat 0)),
       .op (.update j) fun _ ↦ .var (varNat 0))
  /-- Update-before-lookup selection: `g_i (f(v_0, ..., v_{n-1})) = g_i v_i`. -/
  | update_lookup (i : Fin n) : StateSemifreeEq n
      (.op (.update i) (fun _ ↦ .op .lookup fun k ↦ .var (varNat k.1)),
       .op (.update i) fun _ ↦ .var (varNat i.1))

/-- The simplified algebraic theory `(Σ_state, E^s_state)` for the semifree state monad. -/
@[reducible]
def stateSemifreeTheory (n : ℕ) : AlgTheory.{u} where
  sig := stateSig n
  eqs := {e | StateSemifreeEq n e}

/-- Operation-level characterization of `(stateSig n)`-algebras modeling `stateSemifreeTheory n`. -/
theorem sigAlgebra_models_stateSemifreeTheory_iff (n : ℕ) (A : SigAlgebra (stateSig.{u} n)) :
    A.Models (stateSemifreeTheory n).eqs ↔
      (∀ xs : Fin n → A.carrier,
        A.interp .lookup (fun i ↦ A.interp (.update i) fun _ ↦ xs i) =
          A.interp .lookup xs) ∧
      (∀ (i : Fin n) (x : A.carrier),
        A.interp .lookup (fun _ ↦ A.interp (.update i) fun _ ↦ x) =
          A.interp (.update i) fun _ ↦ x) ∧
      (∀ (i j : Fin n) (x : A.carrier),
        A.interp (.update i) (fun _ ↦ A.interp (.update j) fun _ ↦ x) =
          A.interp (.update j) fun _ ↦ x) ∧
      (∀ (i : Fin n) (xs : Fin n → A.carrier),
        A.interp (.update i) (fun _ ↦ A.interp .lookup xs) =
          A.interp (.update i) fun _ ↦ xs i) := by
  constructor
  · intro hA
    refine ⟨?_, fun i x ↦ hA _ (StateSemifreeEq.lookup_const_update i) (fun _ ↦ x),
      fun i j x ↦ hA _ (StateSemifreeEq.update_update i j) (fun _ ↦ x), ?_⟩
    · intro xs
      let σ : Variables.{u} → A.carrier := fun v ↦
        if h : v.down < n then xs ⟨v.down, h⟩ else A.interp .lookup xs
      simpa [σ, varNat_down'] using hA _ StateSemifreeEq.lookup_update_diag σ
    · intro i xs
      let σ : Variables.{u} → A.carrier := fun v ↦
        if h : v.down < n then xs ⟨v.down, h⟩ else xs i
      simpa [σ, varNat_down'] using hA _ (StateSemifreeEq.update_lookup i) σ
  · rintro ⟨hdiag, hconst, huu, hul⟩ e he σ
    cases he with
    | lookup_update_diag => exact hdiag (fun i ↦ σ (varNat i.1))
    | lookup_const_update i => exact hconst i (σ (varNat 0))
    | update_update i j => exact huu i j (σ (varNat 0))
    | update_lookup i => exact hul i (fun k ↦ σ (varNat k.1))

private theorem semifreeState_lookup_update_eq_newA {n : ℕ}
    (B : TheoryAlgebra (semifreeTheory (stateTheory.{u} n))) (x : B.toSigAlgebra.carrier) :
    B.toSigAlgebra.interp (.old .lookup)
        (fun i ↦ B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ x) =
      B.toSigAlgebra.interp .newA fun _ ↦ x := by
  have hsub := B.semifree_eq_subst_newA StateEq.lookup_update (fun _ ↦ x)
  have hinside : ∀ i : Fin n,
      B.toSigAlgebra.interp (.old (.update i)) (fun _ ↦ B.toSigAlgebra.interp .newA fun _ ↦ x) =
        B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ x := fun i ↦
    B.semifree_old_newA (.update i) (fun _ ↦ x)
  simpa [hinside] using hsub

/-- Concrete isomorphism over `Type u` between `TheoryAlgebra (stateSemifreeTheory n)` and
`TheoryAlgebra (semifreeTheory (stateTheory n))`, expressing `a(v)` as
`f(g_0 v, ..., g_{n-1} v)`. -/
def stateSemifreeTheoryConcreteIso (n : ℕ) :
    ConcreteCategoryIso (TheoryAlgebra.forget (stateSemifreeTheory.{u} n))
      (TheoryAlgebra.forget (semifreeTheory (stateTheory.{u} n))) :=
  concreteCategoryIsoOfFaithful
    (TheoryAlgebra.forget (stateSemifreeTheory.{u} n))
    (TheoryAlgebra.forget (semifreeTheory (stateTheory.{u} n)))
    { obj := fun A ↦
        have h := (sigAlgebra_models_stateSemifreeTheory_iff n A.toSigAlgebra).mp A.models
        { toSigAlgebra :=
            { carrier := A.toSigAlgebra.carrier
              interp
                | .old op, xs => A.toSigAlgebra.interp op xs
                | .newA, xs => A.toSigAlgebra.interp .lookup fun i ↦
                    A.toSigAlgebra.interp (.update i) fun _ ↦ xs 0 }
          models := by
            refine (sigAlgebra_models_semifreeTheory_iff (stateTheory n) _).mpr
              ⟨?_, ?_, ?_, ?_⟩
            · intro x
              change A.toSigAlgebra.interp .lookup (fun i ↦
                  A.toSigAlgebra.interp (.update i) fun _ ↦
                    A.toSigAlgebra.interp .lookup fun j ↦
                      A.toSigAlgebra.interp (.update j) fun _ ↦ x) = _
              congr 1
              funext i
              rw [h.2.2.2, h.2.2.1]
            · intro op xs
              cases op with
              | lookup =>
                change A.toSigAlgebra.interp .lookup (fun i ↦
                    A.toSigAlgebra.interp (.update i) fun _ ↦ A.toSigAlgebra.interp .lookup xs) =
                  A.toSigAlgebra.interp .lookup xs
                simpa [h.2.2.2] using h.1 xs
              | update j =>
                change A.toSigAlgebra.interp .lookup (fun i ↦
                    A.toSigAlgebra.interp (.update i) fun _ ↦
                      A.toSigAlgebra.interp (.update j) xs) =
                  A.toSigAlgebra.interp (.update j) xs
                have hxs : xs = fun _ ↦ xs 0 := funext fun k ↦ by rw [Fin.eq_zero k]
                rw [hxs]
                simpa [h.2.2.1] using h.2.1 j (xs 0)
            · intro op xs
              cases op with
              | lookup =>
                change A.toSigAlgebra.interp .lookup (fun i ↦
                    A.toSigAlgebra.interp .lookup fun j ↦
                      A.toSigAlgebra.interp (.update j) fun _ ↦ xs i) =
                  A.toSigAlgebra.interp .lookup xs
                rw [← h.1 (fun i ↦ A.toSigAlgebra.interp .lookup fun j ↦
                  A.toSigAlgebra.interp (.update j) fun _ ↦ xs i)]
                simpa [h.2.2.2, h.2.2.1] using h.1 xs
              | update j =>
                have hxs : xs = fun _ ↦ xs 0 := funext fun k ↦ by rw [Fin.eq_zero k]
                rw [hxs]
                change A.toSigAlgebra.interp (.update j) (fun _ ↦
                    A.toSigAlgebra.interp .lookup fun i ↦
                      A.toSigAlgebra.interp (.update i) fun _ ↦ xs 0) =
                  A.toSigAlgebra.interp (.update j) fun _ ↦ xs 0
                rw [h.2.2.2, h.2.2.1]
            · intro s t hmem σ
              cases hmem with
              | update_update i j => exact h.2.2.1 i j _
              | update_lookup i => exact h.2.2.2 i _
              | lookup_update =>
                change A.toSigAlgebra.interp .lookup (fun i ↦
                    A.toSigAlgebra.interp (.update i) fun _ ↦
                      A.toSigAlgebra.interp .lookup fun j ↦
                        A.toSigAlgebra.interp (.update j) fun _ ↦ σ (varNat 0)) = _
                congr 1
                funext i
                rw [h.2.2.2, h.2.2.1] }
      map := fun {A B} g ↦
        { toFun := g.toFun
          map_op' := fun op xs ↦ by
            cases op with
            | old f => exact g.map_op' f xs
            | newA =>
              change g.toFun (A.toSigAlgebra.interp .lookup fun i ↦
                  A.toSigAlgebra.interp (.update i) fun _ ↦ xs 0) = _
              rw [g.map_op' .lookup]
              congr 1
              funext i
              exact g.map_op' (.update i) (fun _ ↦ xs 0) }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    { obj := fun B ↦
        { toSigAlgebra := B.toSigAlgebra.restrictOld
          models := by
            have huu : ∀ (i j : Fin n) (x : B.toSigAlgebra.carrier),
                B.toSigAlgebra.interp (.old (.update i))
                    (fun _ ↦ B.toSigAlgebra.interp (.old (.update j)) fun _ ↦ x) =
                  B.toSigAlgebra.interp (.old (.update j)) fun _ ↦ x := by
              intro i j x
              have hsub := B.semifree_eq_subst_newA (StateEq.update_update i j) (fun _ ↦ x)
              simpa [B.semifree_old_newA (.update j) (fun _ ↦ x)] using hsub
            have hul : ∀ (i : Fin n) (xs : Fin n → B.toSigAlgebra.carrier),
                B.toSigAlgebra.interp (.old (.update i))
                    (fun _ ↦ B.toSigAlgebra.interp (.old .lookup) xs) =
                  B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ xs i := by
              intro i xs
              let σ : Variables.{u} → B.toSigAlgebra.carrier := fun v ↦
                if h : v.down < n then xs ⟨v.down, h⟩ else xs i
              have hsub := B.semifree_eq_subst_newA (StateEq.update_lookup i) σ
              have hlookup := B.semifree_old_newA .lookup xs
              have hupd := B.semifree_old_newA (.update i) (fun _ ↦ xs i)
              simpa [σ, varNat_down', hlookup, hupd] using hsub
            refine (sigAlgebra_models_stateSemifreeTheory_iff n _).mpr ⟨?_, ?_, huu, hul⟩
            · intro xs
              calc
                B.toSigAlgebra.interp (.old .lookup) (fun i ↦
                    B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ xs i)
                  = B.toSigAlgebra.interp (.old .lookup) (fun i ↦
                      B.toSigAlgebra.interp (.old (.update i)) fun _ ↦
                        B.toSigAlgebra.interp (.old .lookup) xs) := by
                    congr 1; funext i; exact (hul i xs).symm
                _ = B.toSigAlgebra.interp .newA fun _ ↦
                      B.toSigAlgebra.interp (.old .lookup) xs :=
                    semifreeState_lookup_update_eq_newA B _
                _ = B.toSigAlgebra.interp (.old .lookup) xs :=
                    B.semifree_newA_old .lookup xs
            · intro i x
              calc
                B.toSigAlgebra.interp (.old .lookup) (fun _ ↦
                    B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ x)
                  = B.toSigAlgebra.interp (.old .lookup) (fun j ↦
                      B.toSigAlgebra.interp (.old (.update j)) fun _ ↦
                        B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ x) := by
                    congr 1; funext j; exact (huu j i x).symm
                _ = B.toSigAlgebra.interp .newA fun _ ↦
                      B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ x :=
                    semifreeState_lookup_update_eq_newA B _
                _ = B.toSigAlgebra.interp (.old (.update i)) fun _ ↦ x :=
                    B.semifree_newA_old (.update i) (fun _ ↦ x) }
      map := fun {B₁ B₂} g ↦
        { toFun := g.toFun
          map_op' := fun op xs ↦ g.map_op' (.old op) xs }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    rfl
    rfl
    (fun _ ↦ TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq rfl)))
    (fun B ↦ by
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext op xs
      cases op with
      | old _ => rfl
      | newA =>
        have hxs : (fun _ : Fin 1 ↦ xs 0) = xs := funext fun k ↦ by rw [Fin.eq_zero k]
        exact (semifreeState_lookup_update_eq_newA B (xs 0)).trans
          (congrArg (B.toSigAlgebra.interp .newA) hxs))

/-- For any finite type `S`, the simplified theory `stateSemifreeTheory (Fintype.card S)` is an
algebraic presentation of `semifreeMonad (stateMonad S)`. -/
theorem stateSemifreeTheory_isAlgebraicPresentation (S : Type u) [Fintype S] :
    IsAlgebraicPresentation (stateSemifreeTheory.{u} (Fintype.card S))
      (semifreeMonad (stateMonad S)) := by
  have hsf := semifreeTheory_isAlgebraicPresentation (stateTheory_isAlgebraicPresentation S)
  obtain ⟨e⟩ := (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mp hsf
  exact (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mpr
    ⟨(stateSemifreeTheoryConcreteIso (Fintype.card S)).trans e⟩

/-! ### Example 2: Iterated Semifree Construction on the Identity Monad -/

/-- The `n`-fold iterated semifree monad `Id^{s n}` on `Type u`: `Id` at `n = 0` and
`semifreeMonad (iteratedSemifreeId n)` at `n + 1`. -/
noncomputable def iteratedSemifreeId : ℕ → Monad (Type u)
  | 0 => Monad.id (Type u)
  | n + 1 => semifreeMonad (iteratedSemifreeId n)

@[simp]
theorem iteratedSemifreeId_zero :
    iteratedSemifreeId.{u} 0 = Monad.id (Type u) :=
  rfl

@[simp]
theorem iteratedSemifreeId_succ (n : ℕ) :
    iteratedSemifreeId.{u} (n + 1) = semifreeMonad (iteratedSemifreeId.{u} n) :=
  rfl

/-- The empty algebraic signature `Σ = ∅`. -/
@[reducible]
def emptySig : Signature.{u} where
  Op := PEmpty
  arity := PEmpty.elim

/-- The empty algebraic theory `(∅, ∅)` presenting the identity monad. -/
@[reducible]
def emptyTheory : AlgTheory.{u} where
  sig := emptySig
  eqs := ∅

/-- Concrete isomorphism over `Type u` between `TheoryAlgebra emptyTheory` and
`(Monad.id (Type u)).Algebra`. -/
def emptyTheoryConcreteIso :
    ConcreteCategoryIso (TheoryAlgebra.forget emptyTheory.{u}) (Monad.id (Type u)).forget :=
  concreteCategoryIsoOfFaithful
    (TheoryAlgebra.forget emptyTheory.{u})
    (Monad.id (Type u)).forget
    { obj := fun A ↦
        { A := A.toSigAlgebra.carrier
          a := 𝟙 A.toSigAlgebra.carrier
          unit := rfl
          assoc := rfl }
      map := fun g ↦ { f := TypeCat.ofHom g.toFun, h := rfl }
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
    { obj := fun X ↦
        { toSigAlgebra := { carrier := X.A, interp := fun op ↦ op.elim }
          models := fun _ h ↦ h.elim }
      map := fun g ↦ { toFun := g.f, map_op' := fun op ↦ op.elim }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    rfl
    rfl
    (fun A ↦ by
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext op
      exact op.elim)
    (fun X ↦ by
      cases X with
      | mk A a unit assoc =>
        dsimp
        congr 1
        exact unit.symm)

/-- The empty theory `(∅, ∅)` is an algebraic presentation of the identity monad `Monad.id`. -/
theorem emptyTheory_isAlgebraicPresentation :
    IsAlgebraicPresentation emptyTheory.{u} (Monad.id (Type u)) :=
  (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mpr ⟨emptyTheoryConcreteIso⟩

/-- The signature `Σ^{s n} = {a_0, ..., a_{n-1} : 1}` of `n` unary operations. -/
@[reducible]
def idSemifreeSig (n : ℕ) : Signature.{u} where
  Op := ULift.{u} (Fin n)
  arity _ := 1

/-- The equations `E^{s n} = {a_i (a_j v) = a_{min i j} v | i, j : Fin n}` of `n` absorbing
idempotents. -/
inductive IdSemifreeEq (n : ℕ) : Equation (idSemifreeSig.{u} n) → Prop
  /-- Composition of two unary operations collapses to their minimum:
  `a_i (a_j v₀) = a_{min i j} v₀`. -/
  | absorb (i j : Fin n) : IdSemifreeEq n
      (.op ⟨i⟩ (fun _ ↦ .op ⟨j⟩ fun _ ↦ .var (varNat 0)),
       .op ⟨min i j⟩ fun _ ↦ .var (varNat 0))

/-- The algebraic theory `(Σ^{s n}, E^{s n})` presenting `iteratedSemifreeId n`. -/
@[reducible]
def idSemifreeTheory (n : ℕ) : AlgTheory.{u} where
  sig := idSemifreeSig n
  eqs := {e | IdSemifreeEq n e}

/-- Operation-level characterization of `(idSemifreeSig n)`-algebras modeling
`idSemifreeTheory n`. -/
theorem sigAlgebra_models_idSemifreeTheory_iff (n : ℕ) (A : SigAlgebra (idSemifreeSig.{u} n)) :
    A.Models (idSemifreeTheory n).eqs ↔
      ∀ (i j : Fin n) (x : A.carrier),
        A.interp ⟨i⟩ (fun _ ↦ A.interp ⟨j⟩ fun _ ↦ x) = A.interp ⟨min i j⟩ fun _ ↦ x := by
  constructor
  · intro hA i j x
    exact hA _ (IdSemifreeEq.absorb i j) (fun _ ↦ x)
  · intro h e he σ
    cases he with
    | absorb i j => exact h i j (σ (varNat 0))

/-- For `n = 1`, `(idSemifreeTheory 1).eqs` consists solely of idempotence `a_0 (a_0 v) = a_0 v`. -/
theorem idSemifreeTheory_one_eqs :
    (idSemifreeTheory.{u} 1).eqs =
      {(.op ⟨0⟩ (fun _ ↦ .op ⟨0⟩ fun _ ↦ .var (varNat 0)),
        .op ⟨0⟩ fun _ ↦ .var (varNat 0))} := by
  ext e
  constructor
  · rintro ⟨i, j⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]
    rfl
  · rintro rfl
    exact IdSemifreeEq.absorb 0 0

/-- Explicit characterization for `n = 1`: modeling `idSemifreeTheory 1` is equivalent to
idempotence of `a_0`. -/
theorem sigAlgebra_models_idSemifreeTheory_one_iff (A : SigAlgebra (idSemifreeSig.{u} 1)) :
    A.Models (idSemifreeTheory 1).eqs ↔
      ∀ x : A.carrier,
        A.interp ⟨0⟩ (fun _ ↦ A.interp ⟨0⟩ fun _ ↦ x) = A.interp ⟨0⟩ fun _ ↦ x := by
  rw [sigAlgebra_models_idSemifreeTheory_iff]
  constructor
  · intro h x
    exact h 0 0 x
  · intro h i j x
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact h x

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

/-- For `n = 2`, `(idSemifreeTheory 2).eqs` consists of the four equations `a_1 (a_1 v) = a_1 v`,
`a_1 (a_0 v) = a_0 v`, `a_0 (a_1 v) = a_0 v`, and `a_0 (a_0 v) = a_0 v`. -/
theorem idSemifreeTheory_two_eqs :
    (idSemifreeTheory.{u} 2).eqs =
      {(.op ⟨1⟩ (fun _ ↦ .op ⟨1⟩ fun _ ↦ .var (varNat 0)), .op ⟨1⟩ fun _ ↦ .var (varNat 0)),
       (.op ⟨1⟩ (fun _ ↦ .op ⟨0⟩ fun _ ↦ .var (varNat 0)), .op ⟨0⟩ fun _ ↦ .var (varNat 0)),
       (.op ⟨0⟩ (fun _ ↦ .op ⟨1⟩ fun _ ↦ .var (varNat 0)), .op ⟨0⟩ fun _ ↦ .var (varNat 0)),
       (.op ⟨0⟩ (fun _ ↦ .op ⟨0⟩ fun _ ↦ .var (varNat 0)), .op ⟨0⟩ fun _ ↦ .var (varNat 0))} := by
  ext e
  constructor
  · rintro ⟨i, j⟩
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact IdSemifreeEq.absorb 1 1
    · exact IdSemifreeEq.absorb 1 0
    · exact IdSemifreeEq.absorb 0 1
    · exact IdSemifreeEq.absorb 0 0

/-- Explicit characterization for `n = 2`: modeling `idSemifreeTheory 2` is equivalent to
idempotence of `a_0` and `a_1` together with two-sided absorption of `a_1` by `a_0`. -/
theorem sigAlgebra_models_idSemifreeTheory_two_iff (A : SigAlgebra (idSemifreeSig.{u} 2)) :
    A.Models (idSemifreeTheory 2).eqs ↔
      (∀ x : A.carrier,
        A.interp ⟨1⟩ (fun _ ↦ A.interp ⟨1⟩ fun _ ↦ x) = A.interp ⟨1⟩ fun _ ↦ x) ∧
      (∀ x : A.carrier,
        A.interp ⟨1⟩ (fun _ ↦ A.interp ⟨0⟩ fun _ ↦ x) = A.interp ⟨0⟩ fun _ ↦ x) ∧
      (∀ x : A.carrier,
        A.interp ⟨0⟩ (fun _ ↦ A.interp ⟨1⟩ fun _ ↦ x) = A.interp ⟨0⟩ fun _ ↦ x) ∧
      (∀ x : A.carrier,
        A.interp ⟨0⟩ (fun _ ↦ A.interp ⟨0⟩ fun _ ↦ x) = A.interp ⟨0⟩ fun _ ↦ x) := by
  rw [sigAlgebra_models_idSemifreeTheory_iff]
  constructor
  · intro h
    exact ⟨h 1 1, h 1 0, h 0 1, h 0 0⟩
  · rintro ⟨h11, h10, h01, h00⟩ i j x
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact h00 x
    · exact h01 x
    · exact h10 x
    · exact h11 x

private theorem min_castSucc_castSucc {n : ℕ} (i j : Fin n) :
    min (Fin.castSucc i) (Fin.castSucc j) = Fin.castSucc (min i j) := by
  by_cases h : i ≤ j
  · rw [min_eq_left h, min_eq_left (Fin.castSucc_le_castSucc_iff.mpr h)]
  · have h' : j ≤ i := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (Fin.castSucc_le_castSucc_iff.mpr h')]

private theorem min_castSucc_last {n : ℕ} (i : Fin n) :
    min (Fin.castSucc i) (Fin.last n) = Fin.castSucc i :=
  min_eq_left (Fin.le_last _)

private theorem min_last_castSucc {n : ℕ} (j : Fin n) :
    min (Fin.last n) (Fin.castSucc j) = Fin.castSucc j :=
  min_eq_right (Fin.le_last _)

/-- Concrete isomorphism over `Type u` between `TheoryAlgebra (idSemifreeTheory (n + 1))` and
`TheoryAlgebra (semifreeTheory (idSemifreeTheory n))`, identifying `Fin.castSucc i` with `.old ⟨i⟩`
and `Fin.last n` with `.newA`. -/
def idSemifreeTheoryStepConcreteIso (n : ℕ) :
    ConcreteCategoryIso (TheoryAlgebra.forget (idSemifreeTheory.{u} (n + 1)))
      (TheoryAlgebra.forget (semifreeTheory (idSemifreeTheory.{u} n))) :=
  concreteCategoryIsoOfFaithful
    (TheoryAlgebra.forget (idSemifreeTheory.{u} (n + 1)))
    (TheoryAlgebra.forget (semifreeTheory (idSemifreeTheory.{u} n)))
    { obj := fun A ↦
        have h := (sigAlgebra_models_idSemifreeTheory_iff (n + 1) A.toSigAlgebra).mp A.models
        { toSigAlgebra :=
            { carrier := A.toSigAlgebra.carrier
              interp
                | .old ⟨i⟩, xs => A.toSigAlgebra.interp ⟨Fin.castSucc i⟩ xs
                | .newA, xs => A.toSigAlgebra.interp ⟨Fin.last n⟩ xs }
          models := by
            refine (sigAlgebra_models_semifreeTheory_iff (idSemifreeTheory n) _).mpr
              ⟨?_, ?_, ?_, ?_⟩
            · intro x
              have hl := h (Fin.last n) (Fin.last n) x
              rw [min_self] at hl
              exact hl
            · rintro ⟨i⟩ xs
              have hxs : xs = fun _ ↦ xs 0 := funext fun k ↦ by rw [Fin.eq_zero k]
              rw [hxs]
              have hl := h (Fin.last n) (Fin.castSucc i) (xs 0)
              rw [min_last_castSucc] at hl
              exact hl
            · rintro ⟨i⟩ xs
              have hxs : xs = fun _ ↦ xs 0 := funext fun k ↦ by rw [Fin.eq_zero k]
              rw [hxs]
              have hl := h (Fin.castSucc i) (Fin.last n) (xs 0)
              rw [min_castSucc_last] at hl
              exact hl
            · intro s t hmem σ
              cases hmem with
              | absorb i j =>
                change A.toSigAlgebra.interp ⟨Fin.castSucc i⟩ (fun _ ↦
                    A.toSigAlgebra.interp ⟨Fin.castSucc j⟩ fun _ ↦
                      A.toSigAlgebra.interp ⟨Fin.last n⟩ fun _ ↦ σ (varNat 0)) =
                  A.toSigAlgebra.interp ⟨Fin.castSucc (min i j)⟩ fun _ ↦
                    A.toSigAlgebra.interp ⟨Fin.last n⟩ fun _ ↦ σ (varNat 0)
                rw [h (Fin.castSucc j) (Fin.last n), min_castSucc_last,
                  h (Fin.castSucc i) (Fin.castSucc j), min_castSucc_castSucc,
                  h (Fin.castSucc (min i j)) (Fin.last n), min_castSucc_last] }
      map := fun {A B} g ↦
        { toFun := g.toFun
          map_op' := fun op xs ↦ by
            cases op with
            | old i => exact g.map_op' ⟨Fin.castSucc i.down⟩ xs
            | newA => exact g.map_op' ⟨Fin.last n⟩ xs }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    { obj := fun B ↦
        { toSigAlgebra :=
            { carrier := B.toSigAlgebra.carrier
              interp := fun k xs ↦
                Fin.lastCases (B.toSigAlgebra.interp .newA xs)
                  (fun i ↦ B.toSigAlgebra.interp (.old ⟨i⟩) xs) k.down }
          models := by
            refine (sigAlgebra_models_idSemifreeTheory_iff (n + 1) _).mpr ?_
            intro k₁ k₂ x
            refine Fin.lastCases ?_ (fun i ↦ ?_) k₁
            · refine Fin.lastCases ?_ (fun j ↦ ?_) k₂
              · simpa only [min_self, Fin.lastCases_last] using B.semifree_newA_idem x
              · simpa only [min_last_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc] using
                  B.semifree_newA_old ⟨j⟩ (fun _ ↦ x)
            · refine Fin.lastCases ?_ (fun j ↦ ?_) k₂
              · simpa only [min_castSucc_last, Fin.lastCases_last, Fin.lastCases_castSucc] using
                  B.semifree_old_newA ⟨i⟩ (fun _ ↦ x)
              · have hsub := B.semifree_eq_subst_newA (IdSemifreeEq.absorb i j) (fun _ ↦ x)
                have hj := B.semifree_old_newA ⟨j⟩ (fun _ ↦ x)
                have hmin := B.semifree_old_newA ⟨min i j⟩ (fun _ ↦ x)
                change B.toSigAlgebra.interp (.old ⟨i⟩) (fun _ ↦
                    B.toSigAlgebra.interp (.old ⟨j⟩) fun _ ↦
                      B.toSigAlgebra.interp .newA fun _ ↦ x) =
                  B.toSigAlgebra.interp (.old ⟨min i j⟩) (fun _ ↦
                    B.toSigAlgebra.interp .newA fun _ ↦ x) at hsub
                rw [hj, hmin] at hsub
                simpa only [min_castSucc_castSucc, Fin.lastCases_castSucc] using hsub }
      map := fun {B₁ B₂} g ↦
        { toFun := g.toFun
          map_op' := fun k xs ↦ by
            rcases k with ⟨k⟩
            refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simpa only [Fin.lastCases_last] using g.map_op' .newA xs
            · simpa only [Fin.lastCases_castSucc] using g.map_op' (.old ⟨i⟩) xs }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    rfl
    rfl
    (fun A ↦ by
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext k xs
      rcases k with ⟨k⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp
      · simp)
    (fun B ↦ by
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext op xs
      cases op with
      | old i => simp
      | newA => simp)

private def idSemifreeTheoryZeroConcreteIso :
    ConcreteCategoryIso (TheoryAlgebra.forget (idSemifreeTheory.{u} 0))
      (TheoryAlgebra.forget emptyTheory.{u}) :=
  concreteCategoryIsoOfFaithful
    (TheoryAlgebra.forget (idSemifreeTheory.{u} 0))
    (TheoryAlgebra.forget emptyTheory.{u})
    { obj := fun A ↦
        { toSigAlgebra := { carrier := A.toSigAlgebra.carrier, interp := fun op ↦ op.elim }
          models := fun _ h ↦ h.elim }
      map := fun g ↦ { toFun := g.toFun, map_op' := fun op ↦ op.elim }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    { obj := fun A ↦
        { toSigAlgebra := { carrier := A.toSigAlgebra.carrier, interp := fun k ↦ k.down.elim0 }
          models := fun _ h ↦ by cases h with | absorb i _ => exact i.elim0 }
      map := fun g ↦ { toFun := g.toFun, map_op' := fun k ↦ k.down.elim0 }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    rfl
    rfl
    (fun A ↦ by
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext k
      exact k.down.elim0)
    (fun A ↦ by
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext op
      exact op.elim)

/-- For every `n : ℕ`, the algebraic theory `idSemifreeTheory n` of `n` absorbing idempotents
is an algebraic presentation of the `n`-fold iterated semifree identity monad
`iteratedSemifreeId n`. -/
theorem idSemifreeTheory_isAlgebraicPresentation (n : ℕ) :
    IsAlgebraicPresentation (idSemifreeTheory.{u} n) (iteratedSemifreeId.{u} n) := by
  induction n with
  | zero =>
    obtain ⟨e⟩ := (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mp
      emptyTheory_isAlgebraicPresentation.{u}
    exact (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mpr
      ⟨idSemifreeTheoryZeroConcreteIso.trans e⟩
  | succ n ih =>
    have hsf := semifreeTheory_isAlgebraicPresentation ih
    obtain ⟨e⟩ := (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mp hsf
    exact (isAlgebraicPresentation_iff_concreteCategoryIso _ _).mpr
      ⟨(idSemifreeTheoryStepConcreteIso n).trans e⟩

/-! ### The Min-Monoid `n_∞`, Writer Monad Isomorphism, and Left Actions -/

/-- The linearly ordered min-monoid `n_∞ = {0, ..., n - 1, ∞}` lifted to `Type u`, with identity
`∞` (`⊤`) and binary operation `min`. -/
@[ext]
structure MinMonoid (n : ℕ) : Type u where
  /-- The underlying element of `WithTop (Fin n)`. -/
  val : WithTop (Fin n)

namespace MinMonoid

/-- Embed a finite index `i : Fin n` into `MinMonoid n`. -/
def ofFin {n : ℕ} (i : Fin n) : MinMonoid.{u} n :=
  ⟨(i : WithTop (Fin n))⟩

instance instCommMonoid (n : ℕ) : CommMonoid (MinMonoid.{u} n) where
  one := ⟨⊤⟩
  mul a b := ⟨min a.val b.val⟩
  mul_assoc a b c := by ext; exact min_assoc a.val b.val c.val
  one_mul a := by ext; exact min_eq_right le_top
  mul_one a := by ext; exact min_eq_left le_top
  mul_comm a b := by ext; exact min_comm a.val b.val

instance instLinearOrder (n : ℕ) : LinearOrder (MinMonoid.{u} n) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h₁ h₂ := MinMonoid.ext (le_antisymm h₁ h₂)
  le_total a b := le_total a.val b.val
  min a b := ⟨min a.val b.val⟩
  max a b := ⟨max a.val b.val⟩
  min_def a b := by
    ext
    dsimp [MinMonoid.val]
    split_ifs with h
    · exact min_eq_left h
    · exact min_eq_right (le_of_not_ge h)
  max_def a b := by
    ext
    dsimp [MinMonoid.val]
    split_ifs with h
    · exact max_eq_right h
    · exact max_eq_left (le_of_not_ge h)
  toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val))
  toDecidableEq a b := decidable_of_iff (a.val = b.val) ⟨MinMonoid.ext, congrArg MinMonoid.val⟩
  toDecidableLT a b := inferInstanceAs (Decidable (a.val < b.val))

instance instOrderTop (n : ℕ) : OrderTop (MinMonoid.{u} n) where
  top := ⟨⊤⟩
  le_top a := le_top (α := WithTop (Fin n)) (a := a.val)

@[simp]
theorem one_val (n : ℕ) : (1 : MinMonoid.{u} n).val = ⊤ :=
  rfl

@[simp]
theorem top_val (n : ℕ) : (⊤ : MinMonoid.{u} n).val = ⊤ :=
  rfl

@[simp]
theorem mul_val {n : ℕ} (a b : MinMonoid.{u} n) : (a * b).val = min a.val b.val :=
  rfl

@[simp]
theorem ofFin_val {n : ℕ} (i : Fin n) : (ofFin.{u} i).val = (i : WithTop (Fin n)) :=
  rfl

theorem one_eq_top (n : ℕ) : (1 : MinMonoid.{u} n) = ⊤ :=
  rfl

theorem mul_eq_inf {n : ℕ} (a b : MinMonoid.{u} n) : a * b = a ⊓ b :=
  rfl

@[simp]
theorem ofFin_mul_ofFin {n : ℕ} (i j : Fin n) :
    ofFin.{u} i * ofFin.{u} j = ofFin.{u} (min i j) := by
  ext
  exact WithTop.coe_min i j

/-- Order-preserving embedding of `MinMonoid n` onto the non-top elements `{0, ..., n}` of
`MinMonoid (n + 1)`, sending `i` to `Fin.castSucc i` and `⊤` to `Fin.last n`. -/
def embedSucc {n : ℕ} (w : MinMonoid.{u} n) : MinMonoid.{u} (n + 1) :=
  match w.val with
  | ⊤ => ofFin (Fin.last n)
  | (i : Fin n) => ofFin (Fin.castSucc i)

@[simp]
theorem embedSucc_one (n : ℕ) :
    embedSucc (1 : MinMonoid.{u} n) = ofFin (Fin.last n) :=
  rfl

@[simp]
theorem embedSucc_ofFin {n : ℕ} (i : Fin n) :
    embedSucc (ofFin.{u} i) = ofFin (Fin.castSucc i) :=
  rfl

theorem embedSucc_mul {n : ℕ} (a b : MinMonoid.{u} n) :
    embedSucc (a * b) = embedSucc a * embedSucc b := by
  rcases a with ⟨a | i⟩ <;> rcases b with ⟨b | j⟩
  · change embedSucc (1 * 1) = embedSucc 1 * embedSucc 1
    simp
  · change embedSucc (1 * ofFin j) = embedSucc 1 * embedSucc (ofFin j)
    simp [min_last_castSucc]
  · change embedSucc (ofFin i * 1) = embedSucc (ofFin i) * embedSucc 1
    simp [min_castSucc_last]
  · change embedSucc (ofFin i * ofFin j) = embedSucc (ofFin i) * embedSucc (ofFin j)
    simp [min_castSucc_castSucc]

end MinMonoid

/-- Isomorphism between `Monad.id (Type u)` and `writerTypeMonad (MinMonoid 0)`. -/
def idIsoWriterMinMonoidZero :
    Monad.id (Type u) ≅ CategoryTheory.Monad.writerTypeMonad (MinMonoid.{u} 0) :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := TypeCat.ofHom fun x ↦ (1, x)
          inv := TypeCat.ofHom fun p ↦ p.2
          hom_inv_id := rfl
          inv_hom_id := by
            ext ⟨⟨w | i⟩, x⟩
            · rfl
            · exact i.elim0 })
      (fun _ ↦ rfl))
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- Forward component `X ⨿ (MinMonoid n × X) ⟶ MinMonoid (n + 1) × X` of the inductive step
isomorphism for `iteratedSemifreeIdIsoWriter`. -/
noncomputable def semifreeWriterToWriter (n : ℕ) (X : Type u) :
    X ⨿ (MinMonoid.{u} n × X) ⟶ MinMonoid.{u} (n + 1) × X :=
  coprod.desc (TypeCat.ofHom fun x ↦ (1, x))
    (TypeCat.ofHom fun p ↦ (MinMonoid.embedSucc p.1, p.2))

/-- Inverse component `MinMonoid (n + 1) × X ⟶ X ⨿ (MinMonoid n × X)` of the inductive step
isomorphism for `iteratedSemifreeIdIsoWriter`. -/
noncomputable def writerToSemifreeWriter (n : ℕ) (X : Type u) :
    MinMonoid.{u} (n + 1) × X ⟶ X ⨿ (MinMonoid.{u} n × X) :=
  let inl : X ⟶ X ⨿ (MinMonoid.{u} n × X) := coprod.inl
  let inr : MinMonoid.{u} n × X ⟶ X ⨿ (MinMonoid.{u} n × X) := coprod.inr
  TypeCat.ofHom fun p ↦
    match p.1.val with
    | ⊤ => inl p.2
    | (k : Fin (n + 1)) =>
        Fin.lastCases (inr ((1 : MinMonoid.{u} n), p.2))
          (fun i ↦ inr (MinMonoid.ofFin i, p.2)) k

/-- Left inverse identity for `semifreeWriterToWriter` and `writerToSemifreeWriter`. -/
theorem semifreeWriterToWriter_comp_inv (n : ℕ) (X : Type u) :
    semifreeWriterToWriter n X ≫ writerToSemifreeWriter n X = 𝟙 _ := by
  let inr : MinMonoid.{u} n × X ⟶ X ⨿ (MinMonoid.{u} n × X) := coprod.inr
  apply coprod.hom_ext
  · rw [semifreeWriterToWriter, coprod.inl_desc_assoc, Category.comp_id]
    ext x
    rfl
  · rw [semifreeWriterToWriter, coprod.inr_desc_assoc, Category.comp_id]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨w | i⟩, x⟩
    · change Fin.lastCases (inr (1, x)) (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.last n) =
        inr (1, x)
      simp
    · change Fin.lastCases (inr (1, x)) (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.castSucc i) =
        inr (MinMonoid.ofFin i, x)
      simp

/-- Right inverse identity for `writerToSemifreeWriter` and `semifreeWriterToWriter`. -/
theorem writerToSemifreeWriter_comp_hom (n : ℕ) (X : Type u) :
    writerToSemifreeWriter n X ≫ semifreeWriterToWriter n X = 𝟙 _ := by
  let inl : X ⟶ X ⨿ (MinMonoid.{u} n × X) := coprod.inl
  let inr : MinMonoid.{u} n × X ⟶ X ⨿ (MinMonoid.{u} n × X) := coprod.inr
  have hinl : ∀ x : X, semifreeWriterToWriter n X (inl x) = (1, x) := fun x ↦
    CategoryTheory.types_congr_hom
      (coprod.inl_desc (TypeCat.ofHom fun y : X ↦ ((1 : MinMonoid.{u} (n + 1)), y))
        (TypeCat.ofHom fun p : MinMonoid.{u} n × X ↦ (MinMonoid.embedSucc p.1, p.2))) x
  have hinr : ∀ p : MinMonoid.{u} n × X,
      semifreeWriterToWriter n X (inr p) = (MinMonoid.embedSucc p.1, p.2) := fun p ↦
    CategoryTheory.types_congr_hom
      (coprod.inr_desc (TypeCat.ofHom fun y : X ↦ ((1 : MinMonoid.{u} (n + 1)), y))
        (TypeCat.ofHom fun q : MinMonoid.{u} n × X ↦ (MinMonoid.embedSucc q.1, q.2))) p
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨w | k⟩, x⟩
  · exact hinl x
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change semifreeWriterToWriter n X
          (Fin.lastCases (inr (1, x)) (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.last n)) = _
      rw [Fin.lastCases_last, hinr]
      rfl
    · change semifreeWriterToWriter n X
          (Fin.lastCases (inr (1, x)) (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.castSucc i)) = _
      rw [Fin.lastCases_castSucc, hinr]
      rfl

/-- Inductive step monad isomorphism
`semifreeMonad (writerTypeMonad (MinMonoid n)) ≅ writerTypeMonad (MinMonoid (n + 1))`. -/
noncomputable def semifreeWriterMinMonoidIso (n : ℕ) :
    semifreeMonad (CategoryTheory.Monad.writerTypeMonad (MinMonoid.{u} n)) ≅
      CategoryTheory.Monad.writerTypeMonad (MinMonoid.{u} (n + 1)) :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := semifreeWriterToWriter n X
          inv := writerToSemifreeWriter n X
          hom_inv_id := semifreeWriterToWriter_comp_inv n X
          inv_hom_id := writerToSemifreeWriter_comp_hom n X })
      (fun {X Y} f ↦ by
        change coprod.map f (TypeCat.ofHom fun p : MinMonoid.{u} n × X ↦ (p.1, f p.2)) ≫
            semifreeWriterToWriter n Y =
          semifreeWriterToWriter n X ≫
            TypeCat.ofHom fun p : MinMonoid.{u} (n + 1) × X ↦ (p.1, f p.2)
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, semifreeWriterToWriter, coprod.inl_desc,
            semifreeWriterToWriter, coprod.inl_desc_assoc]
          rfl
        · rw [coprod.inr_map_assoc, semifreeWriterToWriter, coprod.inr_desc,
            semifreeWriterToWriter, coprod.inr_desc_assoc]
          rfl))
    (fun X ↦ by
      change (coprod.inl : X ⟶ X ⨿ (MinMonoid.{u} n × X)) ≫ semifreeWriterToWriter n X =
        TypeCat.ofHom fun x ↦ ((1 : MinMonoid.{u} (n + 1)), x)
      exact coprod.inl_desc _ _)
    (fun X ↦ by
      let inl : X ⟶ X ⨿ (MinMonoid.{u} n × X) := coprod.inl
      let inr : MinMonoid.{u} n × X ⟶ X ⨿ (MinMonoid.{u} n × X) := coprod.inr
      let ηW : X ⟶ MinMonoid.{u} n × X := TypeCat.ofHom fun x ↦ (1, x)
      let μW : MinMonoid.{u} n × (MinMonoid.{u} n × X) ⟶ MinMonoid.{u} n × X :=
        TypeCat.ofHom fun p ↦ (p.1 * p.2.1, p.2.2)
      let μW' : MinMonoid.{u} (n + 1) × (MinMonoid.{u} (n + 1) × X) ⟶ MinMonoid.{u} (n + 1) × X :=
        TypeCat.ofHom fun p ↦ (p.1 * p.2.1, p.2.2)
      let dX : X ⨿ (MinMonoid.{u} n × X) ⟶ MinMonoid.{u} n × X :=
        coprod.desc ηW (𝟙 (MinMonoid.{u} n × X))
      change coprod.desc (𝟙 (X ⨿ (MinMonoid.{u} n × X)))
            (TypeCat.ofHom (fun p : MinMonoid.{u} n × (X ⨿ (MinMonoid.{u} n × X)) ↦
              (p.1, dX p.2)) ≫ μW ≫ inr) ≫
          semifreeWriterToWriter n X =
        (coprod.map (semifreeWriterToWriter n X)
            (TypeCat.ofHom fun p : MinMonoid.{u} n × (X ⨿ (MinMonoid.{u} n × X)) ↦
              (p.1, semifreeWriterToWriter n X p.2)) ≫
          semifreeWriterToWriter n (MinMonoid.{u} (n + 1) × X)) ≫ μW'
      have hinlW' : (coprod.inl : (MinMonoid.{u} (n + 1) × X) ⟶
            (MinMonoid.{u} (n + 1) × X) ⨿ (MinMonoid.{u} n × (MinMonoid.{u} (n + 1) × X))) ≫
          semifreeWriterToWriter n (MinMonoid.{u} (n + 1) × X) =
          TypeCat.ofHom fun p ↦ ((1 : MinMonoid.{u} (n + 1)), p) :=
        coprod.inl_desc _ _
      have hinrW' : (coprod.inr : (MinMonoid.{u} n × (MinMonoid.{u} (n + 1) × X)) ⟶
            (MinMonoid.{u} (n + 1) × X) ⨿ (MinMonoid.{u} n × (MinMonoid.{u} (n + 1) × X))) ≫
          semifreeWriterToWriter n (MinMonoid.{u} (n + 1) × X) =
          TypeCat.ofHom fun p ↦ (MinMonoid.embedSucc p.1, p.2) :=
        coprod.inr_desc _ _
      have hinrX : inr ≫ semifreeWriterToWriter n X =
          TypeCat.ofHom fun p ↦ (MinMonoid.embedSucc p.1, p.2) :=
        coprod.inr_desc _ _
      have hinlTo : ∀ x : X, semifreeWriterToWriter n X (inl x) = (1, x) := fun x ↦
        CategoryTheory.types_congr_hom
          (coprod.inl_desc (TypeCat.ofHom fun y : X ↦ ((1 : MinMonoid.{u} (n + 1)), y))
            (TypeCat.ofHom fun p : MinMonoid.{u} n × X ↦ (MinMonoid.embedSucc p.1, p.2))) x
      have hinrTo : ∀ p : MinMonoid.{u} n × X,
          semifreeWriterToWriter n X (inr p) = (MinMonoid.embedSucc p.1, p.2) :=
        fun p ↦ CategoryTheory.types_congr_hom hinrX p
      have hinlDesc : ∀ x : X, dX (inl x) = (1, x) := fun x ↦
        CategoryTheory.types_congr_hom (coprod.inl_desc ηW (𝟙 (MinMonoid.{u} n × X))) x
      have hinrDesc : ∀ p : MinMonoid.{u} n × X, dX (inr p) = p := fun p ↦
        CategoryTheory.types_congr_hom (coprod.inr_desc ηW (𝟙 (MinMonoid.{u} n × X))) p
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, Category.id_comp, Category.assoc, coprod.inl_map_assoc,
          ← Category.assoc coprod.inl, hinlW']
        apply ConcreteCategory.hom_ext
        intro z
        change semifreeWriterToWriter n X z =
          (1 * (semifreeWriterToWriter n X z).1, (semifreeWriterToWriter n X z).2)
        simp
      · rw [coprod.inr_desc_assoc, Category.assoc, Category.assoc, hinrX,
          Category.assoc, coprod.inr_map_assoc, ← Category.assoc coprod.inr, hinrW']
        apply ConcreteCategory.hom_ext
        rintro ⟨w, z⟩
        have hz : writerToSemifreeWriter n X (semifreeWriterToWriter n X z) = z :=
          CategoryTheory.types_congr_hom (semifreeWriterToWriter_comp_inv n X) z
        rw [← hz]
        rcases semifreeWriterToWriter n X z with ⟨⟨w' | k⟩, x⟩
        · change (MinMonoid.embedSucc (w * (dX (inl x)).1), (dX (inl x)).2) =
            (MinMonoid.embedSucc w * (semifreeWriterToWriter n X (inl x)).1,
              (semifreeWriterToWriter n X (inl x)).2)
          rw [hinlDesc, hinlTo]
          simp
        · refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · change (MinMonoid.embedSucc (w * (dX (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.last n))).1),
              (dX (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.last n))).2) =
              (MinMonoid.embedSucc w * (semifreeWriterToWriter n X (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.last n))).1,
              (semifreeWriterToWriter n X (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.last n))).2)
            rw [Fin.lastCases_last, hinrDesc, hinrTo, MinMonoid.embedSucc_mul]
          · change (MinMonoid.embedSucc (w * (dX (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.castSucc i))).1),
              (dX (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.castSucc i))).2) =
              (MinMonoid.embedSucc w * (semifreeWriterToWriter n X (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.castSucc i))).1,
              (semifreeWriterToWriter n X (Fin.lastCases (inr (1, x))
                (fun j ↦ inr (MinMonoid.ofFin j, x)) (Fin.castSucc i))).2)
            rw [Fin.lastCases_castSucc, hinrDesc, hinrTo, MinMonoid.embedSucc_mul])

/-- The `n`-fold iterated semifree identity monad `iteratedSemifreeId n` is isomorphic to the
writer monad `CategoryTheory.Monad.writerTypeMonad (MinMonoid n)`. -/
noncomputable def iteratedSemifreeIdIsoWriter :
    ∀ n : ℕ, iteratedSemifreeId.{u} n ≅ CategoryTheory.Monad.writerTypeMonad (MinMonoid.{u} n)
  | 0 => idIsoWriterMinMonoidZero
  | n + 1 => semifreeMonadIso (iteratedSemifreeIdIsoWriter n) ≪≫ semifreeWriterMinMonoidIso n

/-- Bundled category of types equipped with a left `MinMonoid n`-action. -/
@[ext]
structure MinActionCat (n : ℕ) : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The left multiplicative action of `MinMonoid n` on `carrier`. -/
  action : MulAction (MinMonoid.{u} n) carrier

namespace MinActionCat

/-- An equivariant morphism between left `MinMonoid n`-actions. -/
@[ext]
structure Hom {n : ℕ} (X Y : MinActionCat.{u} n) : Type u where
  /-- The underlying map between carrier types. -/
  toFun : X.carrier → Y.carrier
  /-- Equivariance with respect to the left action of `MinMonoid n`. -/
  map_smul' : ∀ (w : MinMonoid.{u} n) (x : X.carrier),
    toFun (X.action.smul w x) = Y.action.smul w (toFun x)

instance instCategory (n : ℕ) : Category (MinActionCat.{u} n) where
  Hom X Y := Hom X Y
  id _ := ⟨id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun w x ↦ by
    simp only [Function.comp_apply, f.map_smul', g.map_smul']⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[simp]
theorem Hom.id_toFun {n : ℕ} (X : MinActionCat.{u} n) :
    (𝟙 X : X ⟶ X).toFun = id :=
  rfl

@[simp]
theorem Hom.comp_toFun {n : ℕ} {X Y Z : MinActionCat.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  rfl

/-- Canonical equivalence between `MinActionCat.Hom X Y` and Mathlib's `MulActionHom`
(`X.carrier →[MinMonoid n] Y.carrier`). -/
def Hom.equivMulActionHom {n : ℕ} (X Y : MinActionCat.{u} n) :
    let _ := X.action
    let _ := Y.action
    (X ⟶ Y) ≃ (X.carrier →[MinMonoid.{u} n] Y.carrier) :=
  let _ := X.action
  let _ := Y.action
  { toFun := fun f ↦ ⟨f.toFun, f.map_smul'⟩
    invFun := fun f ↦ ⟨f.toFun, f.map_smul'⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- The forgetful functor sending a `MinMonoid n`-action to its underlying carrier type. -/
def forget (n : ℕ) : MinActionCat.{u} n ⥤ Type u where
  obj X := X.carrier
  map f := TypeCat.ofHom f.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulForget (n : ℕ) : (forget.{u} n).Faithful where
  map_injective h := by
    apply Hom.ext
    ext x
    exact CategoryTheory.types_congr_hom h x

@[simp]
theorem forget_obj (n : ℕ) (X : MinActionCat.{u} n) :
    (forget n).obj X = X.carrier :=
  rfl

@[simp]
theorem forget_map (n : ℕ) {X Y : MinActionCat.{u} n} (f : X ⟶ Y) :
    (forget n).map f = TypeCat.ofHom f.toFun :=
  rfl

end MinActionCat

/-- Concrete isomorphism over `Type u` between `TheoryAlgebra (idSemifreeTheory n)` and the
category `MinActionCat n` of left `MinMonoid n`-actions. -/
def idSemifreeTheoryConcreteIsoMinActionCat (n : ℕ) :
    ConcreteCategoryIso (TheoryAlgebra.forget (idSemifreeTheory.{u} n))
      (MinActionCat.forget.{u} n) :=
  concreteCategoryIsoOfFaithful
    (TheoryAlgebra.forget (idSemifreeTheory.{u} n))
    (MinActionCat.forget.{u} n)
    { obj := fun A ↦
        have h := (sigAlgebra_models_idSemifreeTheory_iff n A.toSigAlgebra).mp A.models
        { carrier := A.toSigAlgebra.carrier
          action :=
            { smul := fun w x ↦
                match w.val with
                | ⊤ => x
                | (i : Fin n) => A.toSigAlgebra.interp ⟨i⟩ fun _ ↦ x
              one_smul := fun _ ↦ rfl
              mul_smul := fun w₁ w₂ x ↦ by
                rcases w₁ with ⟨w₁ | i⟩ <;> rcases w₂ with ⟨w₂ | j⟩
                · rfl
                · rfl
                · rfl
                · change A.toSigAlgebra.interp ⟨min i j⟩ (fun _ ↦ x) =
                    A.toSigAlgebra.interp ⟨i⟩ (fun _ ↦ A.toSigAlgebra.interp ⟨j⟩ fun _ ↦ x)
                  exact (h i j x).symm } }
      map := fun {A B} g ↦
        { toFun := g.toFun
          map_smul' := fun w x ↦ by
            rcases w with ⟨w | i⟩
            · rfl
            · exact g.map_op' ⟨i⟩ (fun _ ↦ x) }
      map_id := fun _ ↦ MinActionCat.Hom.ext rfl
      map_comp := fun _ _ ↦ MinActionCat.Hom.ext rfl }
    { obj := fun X ↦
        { toSigAlgebra :=
            { carrier := X.carrier
              interp := fun k xs ↦ X.action.smul (MinMonoid.ofFin k.down) (xs 0) }
          models := by
            refine (sigAlgebra_models_idSemifreeTheory_iff n _).mpr ?_
            intro i j x
            exact (X.action.mul_smul (MinMonoid.ofFin i) (MinMonoid.ofFin j) x).symm.trans
              (congrArg (fun w ↦ X.action.smul w x) (MinMonoid.ofFin_mul_ofFin i j)) }
      map := fun {X Y} g ↦
        { toFun := g.toFun
          map_op' := fun k xs ↦ g.map_smul' (MinMonoid.ofFin k.down) (xs 0) }
      map_id := fun _ ↦ TheoryAlgebra.Hom.ext rfl
      map_comp := fun _ _ ↦ TheoryAlgebra.Hom.ext rfl }
    rfl
    rfl
    (fun A ↦ by
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext k xs
      have hxs : (fun _ : Fin 1 ↦ xs 0) = xs := funext fun j ↦ by rw [Fin.eq_zero j]
      exact congrArg (A.toSigAlgebra.interp k) hxs)
    (fun X ↦ by
      refine MinActionCat.ext rfl (heq_of_eq ?_)
      apply MulAction.ext
      funext w x
      rcases w with ⟨w | i⟩
      · exact (X.action.one_smul x).symm
      · rfl)

/-- Concrete isomorphism over `Type u` between the Eilenberg–Moore category
`(writerTypeMonad (MinMonoid n)).Algebra` and `MinActionCat n`. -/
def writerMinMonoidAlgebraConcreteIsoMinActionCat (n : ℕ) :
    ConcreteCategoryIso (CategoryTheory.Monad.writerTypeMonad (MinMonoid.{u} n)).forget
      (MinActionCat.forget.{u} n) :=
  concreteCategoryIsoOfFaithful
    (CategoryTheory.Monad.writerTypeMonad (MinMonoid.{u} n)).forget
    (MinActionCat.forget.{u} n)
    { obj := fun X ↦
        { carrier := X.A
          action :=
            { smul := fun w x ↦ X.a (w, x)
              one_smul := fun x ↦ CategoryTheory.types_congr_hom X.unit x
              mul_smul := fun w₁ w₂ x ↦
                CategoryTheory.types_congr_hom X.assoc (w₁, (w₂, x)) } }
      map := fun {X Y} g ↦
        { toFun := g.f
          map_smul' := fun w x ↦ (CategoryTheory.types_congr_hom g.h (w, x)).symm }
      map_id := fun _ ↦ MinActionCat.Hom.ext rfl
      map_comp := fun _ _ ↦ MinActionCat.Hom.ext rfl }
    { obj := fun X ↦
        { A := X.carrier
          a := TypeCat.ofHom fun p ↦ X.action.smul p.1 p.2
          unit := by
            ext x
            exact X.action.one_smul x
          assoc := by
            ext ⟨w₁, w₂, x⟩
            exact X.action.mul_smul w₁ w₂ x }
      map := fun {X Y} g ↦
        { f := TypeCat.ofHom g.toFun
          h := by
            ext ⟨w, x⟩
            exact (g.map_smul' w x).symm }
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
    rfl
    rfl
    (fun X ↦ by cases X; rfl)
    (fun X ↦ by
      refine MinActionCat.ext rfl (heq_of_eq ?_)
      apply MulAction.ext
      funext w x
      rfl)

/-- Concrete isomorphism over `Type u` between Eilenberg–Moore algebras of `iteratedSemifreeId n`
and left `MinMonoid n`-actions (`MinActionCat n`). -/
noncomputable def iteratedSemifreeIdAlgebraConcreteIsoMinActionCat (n : ℕ) :
    ConcreteCategoryIso (iteratedSemifreeId.{u} n).forget (MinActionCat.forget.{u} n) :=
  (concreteCategoryIsoOfMonadIso (iteratedSemifreeIdIsoWriter n)).trans
    (writerMinMonoidAlgebraConcreteIsoMinActionCat n)

end Papers.arxiv_2205_05392

end
