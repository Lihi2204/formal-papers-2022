module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, "Algebraic Presentation of Semifree
Monads", arXiv:2205.05392 (v1), https://arxiv.org/abs/2205.05392. Original paper copyright (c)
2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean
4; no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Papers.arxiv_2205_05392.SemifreeTheory

/-!
# Algebraic Presentation of Semifree Monads

Formalization under standard Lean axioms of Section 3 of Aloïs Rosset, Helle Hvid Hansen, and
Jörg Endrullis, *Algebraic Presentation of Semifree Monads* (`arXiv:2205.05392v1`): the forward
functor `G` from `(freeMonad T)`-semialgebras to `(semifreeTheory T)`-algebras, the backward
functor `H` in the reverse direction, the strict concrete isomorphism establishing that `G` and
`H` are mutual inverses, the main presentation theorem for `semifreeMonad (freeMonad T)`, and
the resulting corollary resolving the Petrişan–Sarkis conjecture for any algebraically presented
`Type u`-monad.

## Main declarations

- **Forward functor (`Semialgebra (freeMonad T) ⥤ TheoryAlgebra (semifreeTheory T)`)**:
  `forwardSigAlgebra`, `forward_generalisation_part1`, `forward_generalisation_part2`,
  `forward_generalisation`, `forwardSigAlgebra_models`, `forwardAlg`, `forwardHom`,
  `forwardFunctor`.
- **Backward functor (`TheoryAlgebra (semifreeTheory T) ⥤ Semialgebra (freeMonad T)`)**:
  `backwardAction`, `backwardAction_mk`, `backwardAction_eta`, `backwardAction_op`,
  `backwardAction_assoc`, `backwardSemialgebra`, `backwardHom`, `backwardFunctor`.
- **Concrete isomorphism and main theorems**:
  `forwardFunctor_comp_backwardFunctor`, `backwardFunctor_comp_forwardFunctor`,
  `semialgebraConcreteIsoSemifreeTheoryAlgebra`,
  `semifreeTheory_isAlgebraicPresentation_freeMonad`,
  `semifreeTheory_isAlgebraicPresentation`.

## Source correspondence

- `main.tex` (`arXiv:2205.05392v1`):
  - Main theorem (`\label{thm:big_theorem}`, L578–580):
    `semifreeTheory_isAlgebraicPresentation_freeMonad`.
  - Corollary resolving the Petrişan–Sarkis conjecture (`\label{thm:conjecture}`, L586–606):
    `semifreeTheory_isAlgebraicPresentation`.
  - Forward functor `G` (`\label{def:forward_functor}`, L673–684):
    `forwardSigAlgebra`, `forwardAlg`, `forwardFunctor`.
  - Depth `≥ 1` term evaluation generalisation (`\label{lem:generalisation_of_def}`, L693–698;
    `appendix.tex` `\label{lem:generalisation_of_def_part1}`, L809–889):
    `forward_generalisation_part1`, `forward_generalisation_part2`, `forward_generalisation`.
  - Satisfaction of semifree equations (`\label{lem:G_well_defined_equations_satisfied}`,
    L701–826): `forwardSigAlgebra_models`.
  - Functoriality of `G` (`\label{lem:G_well_defined_functoriality}`, L829–901):
    `forwardHom`, `forwardFunctor`.
  - Backward functor `H` and well-definedness (`\label{def:backward_functor}`, L935–956;
    `appendix.tex` L1004–1031):
    `backwardAction`, `backwardAction_mk`.
  - Evaluation formulas for `H` (`\label{lem:formula_a_opmx}`, L977–983;
    `appendix.tex` L1033–1057): `backwardAction_eta`, `backwardAction_op`.
  - Associativity of the backward semialgebra action (`\label{lem:a_is_associative}`, L989–1062):
    `backwardAction_assoc`, `backwardSemialgebra`.
  - Functoriality of `H` (`\label{lem:H_well_defined_functoriality}`, L1065–1122):
    `backwardHom`, `backwardFunctor`.
  - Mutual inverses `G` and `H` (`\label{lem:G_H_inverses}`, L1160–1233):
    `forwardFunctor_comp_backwardFunctor`, `backwardFunctor_comp_forwardFunctor`,
    `semialgebraConcreteIsoSemifreeTheoryAlgebra`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2205_05392

open CategoryTheory

universe u

/-! ### Forward Functor from `T`-Semialgebras to `(Σ^s, E^s)`-Algebras -/

/-- The `(semifreeSig T.sig)`-algebra structure induced by a `(freeMonad T)`-semialgebra `α`:
the carrier is `α.A`, the fresh unary operation `.newA` acts as `α.a ∘ η`, and each base operation
`.old f` acts via the free algebra operation on unit-embedded arguments followed by `α.a`. -/
noncomputable def forwardSigAlgebra (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T)) :
    SigAlgebra (semifreeSig T.sig) where
  carrier := α.A
  interp
    | .newA, xs => α.a ((freeMonad T).η.app α.A (xs 0))
    | .old f, xs =>
        α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
          (freeMonad T).η.app α.A (xs i))

@[simp]
theorem forwardSigAlgebra_carrier (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T)) :
    (forwardSigAlgebra T α).carrier = α.A :=
  rfl

@[simp]
theorem forwardSigAlgebra_interp_newA (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T))
    (xs : Fin 1 → α.A) :
    (forwardSigAlgebra T α).interp .newA xs = α.a ((freeMonad T).η.app α.A (xs 0)) :=
  rfl

@[simp]
theorem forwardSigAlgebra_interp_old (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T))
    (f : T.sig.Op) (xs : Fin (T.sig.arity f) → α.A) :
    (forwardSigAlgebra T α).interp (.old f) xs =
      α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
        (freeMonad T).η.app α.A (xs i)) :=
  rfl

/-- Evaluating a base term in `forwardSigAlgebra T α` and postcomposing with `α.a ∘ η` agrees with
evaluating the term in `freeAlgebra T α.A` along `η ∘ σ` and applying `α.a`. -/
theorem forward_generalisation_part1 (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T))
    {Y : Type u} (t : Term T.sig Y) (σ : Y → α.A) :
    α.a ((freeMonad T).η.app α.A ((forwardSigAlgebra T α).eval σ (liftTerm t))) =
      α.a ((freeAlgebra T α.A).toSigAlgebra.eval (fun y ↦ (freeMonad T).η.app α.A (σ y)) t) := by
  induction t with
  | var y =>
    rfl
  | op f ts ih =>
    have haea := CategoryTheory.types_congr_hom (semialgebra_a_comp_eta_comp_a α)
    calc
      α.a ((freeMonad T).η.app α.A ((forwardSigAlgebra T α).eval σ (liftTerm (.op f ts))))
        = α.a ((freeMonad T).η.app α.A
            (α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
              (freeMonad T).η.app α.A ((forwardSigAlgebra T α).eval σ (liftTerm (ts i)))))) :=
          rfl
      _ = α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
            (freeMonad T).η.app α.A ((forwardSigAlgebra T α).eval σ (liftTerm (ts i)))) :=
          haea _
      _ = α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
            (freeMonad T).η.app α.A
              (α.a ((freeMonad T).η.app α.A
                ((forwardSigAlgebra T α).eval σ (liftTerm (ts i)))))) :=
          formula_a_opX T α f _
      _ = α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
            (freeMonad T).η.app α.A
              (α.a ((freeAlgebra T α.A).toSigAlgebra.eval
                (fun y ↦ (freeMonad T).η.app α.A (σ y)) (ts i)))) := by
          simp_rw [ih]
      _ = α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
            (freeAlgebra T α.A).toSigAlgebra.eval
              (fun y ↦ (freeMonad T).η.app α.A (σ y)) (ts i)) :=
          (formula_a_opX T α f _).symm
      _ = α.a ((freeAlgebra T α.A).toSigAlgebra.eval
            (fun y ↦ (freeMonad T).η.app α.A (σ y)) (.op f ts)) :=
          rfl

/-- For any base term `t` of depth at least `1`, evaluating `liftTerm t` in `forwardSigAlgebra T α`
is fixed by `α.a ∘ η`. -/
theorem forward_generalisation_part2 (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T))
    {Y : Type u} {t : Term T.sig Y} (ht : 1 ≤ t.depth) (σ : Y → α.A) :
    α.a ((freeMonad T).η.app α.A ((forwardSigAlgebra T α).eval σ (liftTerm t))) =
      (forwardSigAlgebra T α).eval σ (liftTerm t) := by
  cases t with
  | var _ => simp at ht
  | op f ts =>
    exact CategoryTheory.types_congr_hom (semialgebra_a_comp_eta_comp_a α)
      ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
        (freeMonad T).η.app α.A ((forwardSigAlgebra T α).eval σ (liftTerm (ts i))))

/-- For any base term `t` of depth at least `1`, evaluation of `liftTerm t` in
`forwardSigAlgebra T α` under `σ` equals `α.a` applied to evaluation of `t` in `freeAlgebra T α.A`
under `η ∘ σ`. -/
theorem forward_generalisation (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T))
    {Y : Type u} {t : Term T.sig Y} (ht : 1 ≤ t.depth) (σ : Y → α.A) :
    (forwardSigAlgebra T α).eval σ (liftTerm t) =
      α.a ((freeAlgebra T α.A).toSigAlgebra.eval (fun y ↦ (freeMonad T).η.app α.A (σ y)) t) :=
  (forward_generalisation_part2 T α ht σ).symm.trans (forward_generalisation_part1 T α t σ)

/-- The forward algebra `forwardSigAlgebra T α` satisfies all equations of `semifreeTheory T`. -/
theorem forwardSigAlgebra_models (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T)) :
    (forwardSigAlgebra T α).Models (semifreeTheory T).eqs := by
  have h1 : ∀ x : α.A,
      (forwardSigAlgebra T α).interp .newA
        (fun _ ↦ (forwardSigAlgebra T α).interp .newA fun _ ↦ x) =
        (forwardSigAlgebra T α).interp .newA fun _ ↦ x := fun x ↦
    CategoryTheory.types_congr_hom (semialgebra_a_comp_eta_comp_a α) ((freeMonad T).η.app α.A x)
  have h2 : ∀ (f : T.sig.Op) (xs : Fin (T.sig.arity f) → α.A),
      (forwardSigAlgebra T α).interp .newA
        (fun _ ↦ (forwardSigAlgebra T α).interp (.old f) xs) =
        (forwardSigAlgebra T α).interp (.old f) xs := fun f xs ↦
    CategoryTheory.types_congr_hom (semialgebra_a_comp_eta_comp_a α)
      ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦ (freeMonad T).η.app α.A (xs i))
  have h3 : ∀ (f : T.sig.Op) (xs : Fin (T.sig.arity f) → α.A),
      (forwardSigAlgebra T α).interp (.old f)
        (fun i ↦ (forwardSigAlgebra T α).interp .newA fun _ ↦ xs i) =
        (forwardSigAlgebra T α).interp (.old f) xs := fun f xs ↦
    (formula_a_opX T α f fun i ↦ (freeMonad T).η.app α.A (xs i)).symm
  have hBase : (forwardSigAlgebra T α).Models {e | SemifreeBaseEq T e} :=
    (sigAlgebra_models_semifreeBaseEq_iff T (forwardSigAlgebra T α)).mpr ⟨h1, h2, h3⟩
  refine (sigAlgebra_models_semifreeTheory_iff T (forwardSigAlgebra T α)).mpr ⟨h1, h2, h3, ?_⟩
  intro s t hmem σ
  have heval : ∀ u : Term T.sig Variables,
      (forwardSigAlgebra T α).eval
        (fun v ↦ (forwardSigAlgebra T α).interp .newA fun _ ↦ σ v) (liftTerm u) =
        α.a ((freeAlgebra T α.A).toSigAlgebra.eval
          (fun v ↦ (freeMonad T).η.app α.A (σ v)) u) := by
    intro u
    cases u with
    | var _ => rfl
    | op f us =>
      have hu : 1 ≤ (Term.op f us).depth := Term.depth_op_pos f us
      have hsub : (forwardSigAlgebra T α).eval
          (fun v ↦ (forwardSigAlgebra T α).interp .newA fun _ ↦ σ v) (liftTerm (.op f us)) =
          (forwardSigAlgebra T α).eval σ ((liftTerm (.op f us)).subst substNewA) := by
        simp only [SigAlgebra.eval_subst, eval_substNewA]
      exact hsub.trans
        ((eval_semifree_generalisation T (forwardSigAlgebra T α) hBase hu σ).2.trans
          (forward_generalisation T α hu σ))
  rw [heval s, heval t]
  exact congrArg α.a
    ((freeAlgebra T α.A).models (s, t) hmem (fun v ↦ (freeMonad T).η.app α.A (σ v)))

/-- The `(semifreeTheory T)`-algebra obtained from a `(freeMonad T)`-semialgebra `α`. -/
noncomputable def forwardAlg (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T)) :
    TheoryAlgebra (semifreeTheory T) where
  toSigAlgebra := forwardSigAlgebra T α
  models := forwardSigAlgebra_models T α

@[simp]
theorem forwardAlg_toSigAlgebra (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T)) :
    (forwardAlg T α).toSigAlgebra = forwardSigAlgebra T α :=
  rfl

/-- A morphism of `(freeMonad T)`-semialgebras acts by the same underlying function as a
homomorphism of the associated `(semifreeTheory T)`-algebras. -/
noncomputable def forwardHom (T : AlgTheory.{u}) {α β : Semialgebra (freeMonad T)} (g : α ⟶ β) :
    forwardAlg T α ⟶ forwardAlg T β where
  toFun := g.f
  map_op' op xs := by
    cases op with
    | newA =>
      have hnat := CategoryTheory.types_congr_hom ((freeMonad T).η.naturality g.f) (xs 0)
      have hhom := CategoryTheory.types_congr_hom g.h ((freeMonad T).η.app α.A (xs 0))
      exact hhom.symm.trans (congrArg β.a hnat.symm)
    | old f =>
      have hhom := CategoryTheory.types_congr_hom g.h
        ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦ (freeMonad T).η.app α.A (xs i))
      have hnat : ∀ i : Fin (T.sig.arity f),
          ((freeMonad T).map g.f) ((freeMonad T).η.app α.A (xs i)) =
            (freeMonad T).η.app β.A (g.f (xs i)) := fun i ↦
        (CategoryTheory.types_congr_hom ((freeMonad T).η.naturality g.f) (xs i)).symm
      calc
        g.f (α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
            (freeMonad T).η.app α.A (xs i)))
          = β.a (((freeMonad T).map g.f)
              ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
                (freeMonad T).η.app α.A (xs i))) := hhom.symm
        _ = β.a ((freeAlgebra T β.A).toSigAlgebra.interp f fun i ↦
              ((freeMonad T).map g.f) ((freeMonad T).η.app α.A (xs i))) :=
            congrArg β.a (freeMonad_map_map_op T g.f f _)
        _ = β.a ((freeAlgebra T β.A).toSigAlgebra.interp f fun i ↦
              (freeMonad T).η.app β.A (g.f (xs i))) := by
            simp_rw [hnat]

@[simp]
theorem forwardHom_toFun (T : AlgTheory.{u}) {α β : Semialgebra (freeMonad T)} (g : α ⟶ β) :
    (forwardHom T g).toFun = g.f :=
  rfl

/-- The forward functor from `(freeMonad T)`-semialgebras to `(semifreeTheory T)`-algebras. -/
noncomputable def forwardFunctor (T : AlgTheory.{u}) :
    Semialgebra (freeMonad T) ⥤ TheoryAlgebra (semifreeTheory T) where
  obj := forwardAlg T
  map g := forwardHom T g
  map_id _ := TheoryAlgebra.Hom.ext rfl
  map_comp _ _ := TheoryAlgebra.Hom.ext rfl

@[simp]
theorem forwardFunctor_obj (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T)) :
    (forwardFunctor T).obj α = forwardAlg T α :=
  rfl

@[simp]
theorem forwardFunctor_map (T : AlgTheory.{u}) {α β : Semialgebra (freeMonad T)} (g : α ⟶ β) :
    (forwardFunctor T).map g = forwardHom T g :=
  rfl

/-! ### Backward Functor from `(Σ^s, E^s)`-Algebras to `T`-Semialgebras -/

/-- The underlying action `(freeMonad T).obj A.toSigAlgebra.carrier → A.toSigAlgebra.carrier`
constructed from a `(semifreeTheory T)`-algebra `A` by descending term evaluation along `x ↦ a(x)`
to the congruence quotient `termSetoid T A.toSigAlgebra.carrier`. -/
def backwardAction (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T)) :
    (freeMonad T).obj A.toSigAlgebra.carrier → A.toSigAlgebra.carrier :=
  @Quotient.lift _ _ (termSetoid T A.toSigAlgebra.carrier)
    (fun t ↦ A.toSigAlgebra.eval
      (fun x ↦ A.toSigAlgebra.interp .newA fun _ ↦ x) (liftTerm t))
    (fun _ _ h ↦ eval_eq_of_termRel_semifree T h A id)

@[simp]
theorem backwardAction_mk (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T))
    (t : Term T.sig A.toSigAlgebra.carrier) :
    backwardAction T A (Quotient.mk (termSetoid T A.toSigAlgebra.carrier) t) =
      A.toSigAlgebra.eval (fun x ↦ A.toSigAlgebra.interp .newA fun _ ↦ x) (liftTerm t) :=
  rfl

/-- Composing `backwardAction T A` with the unit `(freeMonad T).η` yields the interpretation of
the fresh unary operation `.newA`. -/
theorem backwardAction_eta (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T))
    (x : A.toSigAlgebra.carrier) :
    backwardAction T A ((freeMonad T).η.app A.toSigAlgebra.carrier x) =
      A.toSigAlgebra.interp .newA (fun _ ↦ x) :=
  rfl

/-- Applying `backwardAction T A` to a free-algebra operation `.op f` factors through the base
operation `.old f` applied to the images of the arguments under `backwardAction T A`. -/
theorem backwardAction_op (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T))
    (f : T.sig.Op) (cs : Fin (T.sig.arity f) → (freeMonad T).obj A.toSigAlgebra.carrier) :
    backwardAction T A ((freeAlgebra T A.toSigAlgebra.carrier).toSigAlgebra.interp f cs) =
      A.toSigAlgebra.interp (.old f) (fun i ↦ backwardAction T A (cs i)) := by
  have hcs : ∀ i : Fin (T.sig.arity f),
      Quotient.mk (termSetoid T A.toSigAlgebra.carrier) (Quotient.out (cs i)) = cs i :=
    fun i ↦ Quotient.out_eq (cs i)
  calc
    backwardAction T A ((freeAlgebra T A.toSigAlgebra.carrier).toSigAlgebra.interp f cs)
      = backwardAction T A (Quotient.mk (termSetoid T A.toSigAlgebra.carrier)
          (.op f fun i ↦ Quotient.out (cs i))) := by
        simp_rw [← freeAlgebra_interp_mk, hcs]
    _ = A.toSigAlgebra.interp (.old f)
          (fun i ↦ backwardAction T A
            (Quotient.mk (termSetoid T A.toSigAlgebra.carrier) (Quotient.out (cs i)))) := rfl
    _ = A.toSigAlgebra.interp (.old f) (fun i ↦ backwardAction T A (cs i)) := by
        simp_rw [hcs]

/-- The backward action `backwardAction T A` satisfies the Eilenberg–Moore semialgebra
associativity axiom for `freeMonad T`. -/
theorem backwardAction_assoc (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T)) :
    (freeMonad T).μ.app A.toSigAlgebra.carrier ≫ TypeCat.ofHom (backwardAction T A) =
      (freeMonad T).map (TypeCat.ofHom (backwardAction T A)) ≫
        TypeCat.ofHom (backwardAction T A) := by
  let α : (freeMonad T).obj A.toSigAlgebra.carrier ⟶ A.toSigAlgebra.carrier :=
    TypeCat.ofHom (backwardAction T A)
  ext c
  induction c using Quotient.inductionOn with
  | h t =>
    change backwardAction T A
        ((freeMonad T).μ.app A.toSigAlgebra.carrier
          (Quotient.mk (termSetoid T ((freeMonad T).obj A.toSigAlgebra.carrier)) t)) =
      backwardAction T A
        (((freeMonad T).map α)
          (Quotient.mk (termSetoid T ((freeMonad T).obj A.toSigAlgebra.carrier)) t))
    induction t with
    | var c' =>
      have hunit : (freeMonad T).μ.app A.toSigAlgebra.carrier
          ((freeMonad T).η.app ((freeMonad T).obj A.toSigAlgebra.carrier) c') = c' :=
        CategoryTheory.types_congr_hom ((freeMonad T).left_unit A.toSigAlgebra.carrier) c'
      have hnat : ((freeMonad T).map α)
          ((freeMonad T).η.app ((freeMonad T).obj A.toSigAlgebra.carrier) c') =
          (freeMonad T).η.app A.toSigAlgebra.carrier (backwardAction T A c') :=
        (CategoryTheory.types_congr_hom ((freeMonad T).η.naturality α) c').symm
      change backwardAction T A
          ((freeMonad T).μ.app A.toSigAlgebra.carrier
            ((freeMonad T).η.app ((freeMonad T).obj A.toSigAlgebra.carrier) c')) =
        backwardAction T A
          (((freeMonad T).map α)
            ((freeMonad T).η.app ((freeMonad T).obj A.toSigAlgebra.carrier) c'))
      rw [hunit, hnat]
      induction c' using Quotient.inductionOn with
      | h s =>
        cases s with
        | var x =>
          exact (backwardAction_eta T A x).trans
            ((A.semifree_newA_idem x).symm.trans
              (backwardAction_eta T A (A.toSigAlgebra.interp .newA fun _ ↦ x)).symm)
        | op f ss =>
          let cs : Fin (T.sig.arity f) → (freeMonad T).obj A.toSigAlgebra.carrier :=
            fun i ↦ Quotient.mk (termSetoid T A.toSigAlgebra.carrier) (ss i)
          have hmk := freeAlgebra_interp_mk T A.toSigAlgebra.carrier f ss
          have hop := backwardAction_op T A f cs
          rw [← hmk, hop, backwardAction_eta]
          exact (A.semifree_newA_old f fun i ↦ backwardAction T A (cs i)).symm
    | op f ts ih =>
      let cs : Fin (T.sig.arity f) →
          (freeMonad T).obj ((freeMonad T).obj A.toSigAlgebra.carrier) :=
        fun i ↦ Quotient.mk (termSetoid T ((freeMonad T).obj A.toSigAlgebra.carrier)) (ts i)
      have hmk := freeAlgebra_interp_mk T ((freeMonad T).obj A.toSigAlgebra.carrier) f ts
      calc
        backwardAction T A ((freeMonad T).μ.app A.toSigAlgebra.carrier
            (Quotient.mk (termSetoid T ((freeMonad T).obj A.toSigAlgebra.carrier)) (.op f ts)))
          = backwardAction T A ((freeMonad T).μ.app A.toSigAlgebra.carrier
              ((freeAlgebra T ((freeMonad T).obj A.toSigAlgebra.carrier)).toSigAlgebra.interp f
                cs)) :=
            congrArg (fun z ↦ backwardAction T A ((freeMonad T).μ.app A.toSigAlgebra.carrier z))
              hmk.symm
        _ = backwardAction T A ((freeAlgebra T A.toSigAlgebra.carrier).toSigAlgebra.interp f
              fun i ↦ (freeMonad T).μ.app A.toSigAlgebra.carrier (cs i)) :=
            congrArg (backwardAction T A) (freeMonad_mu_map_op T A.toSigAlgebra.carrier f cs)
        _ = A.toSigAlgebra.interp (.old f) fun i ↦
              backwardAction T A ((freeMonad T).μ.app A.toSigAlgebra.carrier (cs i)) :=
            backwardAction_op T A f _
        _ = A.toSigAlgebra.interp (.old f) fun i ↦
              backwardAction T A (((freeMonad T).map α) (cs i)) :=
            congrArg (A.toSigAlgebra.interp (.old f)) (funext ih)
        _ = backwardAction T A ((freeAlgebra T A.toSigAlgebra.carrier).toSigAlgebra.interp f
              fun i ↦ ((freeMonad T).map α) (cs i)) :=
            (backwardAction_op T A f _).symm
        _ = backwardAction T A (((freeMonad T).map α)
              ((freeAlgebra T ((freeMonad T).obj A.toSigAlgebra.carrier)).toSigAlgebra.interp f
                cs)) :=
            congrArg (backwardAction T A) (freeMonad_map_map_op T α f cs).symm
        _ = backwardAction T A (((freeMonad T).map α)
              (Quotient.mk (termSetoid T ((freeMonad T).obj A.toSigAlgebra.carrier)) (.op f ts))) :=
            congrArg (fun z ↦ backwardAction T A (((freeMonad T).map α) z)) hmk

/-- The `(freeMonad T)`-semialgebra obtained from a `(semifreeTheory T)`-algebra `A`. -/
def backwardSemialgebra (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T)) :
    Semialgebra (freeMonad T) where
  A := A.toSigAlgebra.carrier
  a := TypeCat.ofHom (backwardAction T A)
  assoc := backwardAction_assoc T A

@[simp]
theorem backwardSemialgebra_A (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T)) :
    (backwardSemialgebra T A).A = A.toSigAlgebra.carrier :=
  rfl

@[simp]
theorem backwardSemialgebra_a (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T)) :
    (backwardSemialgebra T A).a = TypeCat.ofHom (backwardAction T A) :=
  rfl

/-- A homomorphism of `(semifreeTheory T)`-algebras induces a morphism of the associated
`(freeMonad T)`-semialgebras with the same underlying function. -/
def backwardHom (T : AlgTheory.{u}) {A B : TheoryAlgebra (semifreeTheory T)} (g : A ⟶ B) :
    backwardSemialgebra T A ⟶ backwardSemialgebra T B where
  f := TypeCat.ofHom g.toFun
  h := by
    let gf : A.toSigAlgebra.carrier ⟶ B.toSigAlgebra.carrier := TypeCat.ofHom g.toFun
    dsimp only [backwardSemialgebra]
    ext c
    induction c using Quotient.inductionOn with
    | h t =>
      change backwardAction T B
          (((freeMonad T).map gf) (Quotient.mk (termSetoid T A.toSigAlgebra.carrier) t)) =
        g.toFun (backwardAction T A (Quotient.mk (termSetoid T A.toSigAlgebra.carrier) t))
      induction t with
      | var x =>
        have hnat := CategoryTheory.types_congr_hom ((freeMonad T).η.naturality gf) x
        exact (congrArg (backwardAction T B) hnat.symm).trans
          ((backwardAction_eta T B (g.toFun x)).trans
            ((g.map_op' .newA (fun _ ↦ x)).symm.trans
              (congrArg g.toFun (backwardAction_eta T A x).symm)))
      | op f ts ih =>
        let cs : Fin (T.sig.arity f) → (freeMonad T).obj A.toSigAlgebra.carrier :=
          fun i ↦ Quotient.mk (termSetoid T A.toSigAlgebra.carrier) (ts i)
        have hmk := freeAlgebra_interp_mk T A.toSigAlgebra.carrier f ts
        calc
          backwardAction T B
              (((freeMonad T).map gf)
                (Quotient.mk (termSetoid T A.toSigAlgebra.carrier) (.op f ts)))
            = backwardAction T B
                (((freeMonad T).map gf)
                  ((freeAlgebra T A.toSigAlgebra.carrier).toSigAlgebra.interp f cs)) :=
              congrArg (fun z ↦ backwardAction T B (((freeMonad T).map gf) z)) hmk.symm
          _ = backwardAction T B
                ((freeAlgebra T B.toSigAlgebra.carrier).toSigAlgebra.interp f fun i ↦
                  ((freeMonad T).map gf) (cs i)) :=
              congrArg (backwardAction T B) (freeMonad_map_map_op T gf f cs)
          _ = B.toSigAlgebra.interp (.old f) fun i ↦
                backwardAction T B (((freeMonad T).map gf) (cs i)) :=
              backwardAction_op T B f _
          _ = B.toSigAlgebra.interp (.old f) fun i ↦ g.toFun (backwardAction T A (cs i)) :=
              congrArg (B.toSigAlgebra.interp (.old f)) (funext ih)
          _ = g.toFun (A.toSigAlgebra.interp (.old f) fun i ↦ backwardAction T A (cs i)) :=
              (g.map_op' (.old f) _).symm
          _ = g.toFun (backwardAction T A
                ((freeAlgebra T A.toSigAlgebra.carrier).toSigAlgebra.interp f cs)) :=
              congrArg g.toFun (backwardAction_op T A f cs).symm
          _ = g.toFun (backwardAction T A
                (Quotient.mk (termSetoid T A.toSigAlgebra.carrier) (.op f ts))) :=
              congrArg (fun z ↦ g.toFun (backwardAction T A z)) hmk

@[simp]
theorem backwardHom_f (T : AlgTheory.{u}) {A B : TheoryAlgebra (semifreeTheory T)} (g : A ⟶ B) :
    (backwardHom T g).f = TypeCat.ofHom g.toFun :=
  rfl

/-- The backward functor from `(semifreeTheory T)`-algebras to `(freeMonad T)`-semialgebras. -/
def backwardFunctor (T : AlgTheory.{u}) :
    TheoryAlgebra (semifreeTheory T) ⥤ Semialgebra (freeMonad T) where
  obj := backwardSemialgebra T
  map g := backwardHom T g
  map_id _ := Semialgebra.Hom.ext rfl
  map_comp _ _ := Semialgebra.Hom.ext rfl

@[simp]
theorem backwardFunctor_obj (T : AlgTheory.{u}) (A : TheoryAlgebra (semifreeTheory T)) :
    (backwardFunctor T).obj A = backwardSemialgebra T A :=
  rfl

@[simp]
theorem backwardFunctor_map (T : AlgTheory.{u}) {A B : TheoryAlgebra (semifreeTheory T)}
    (g : A ⟶ B) :
    (backwardFunctor T).map g = backwardHom T g :=
  rfl

/-! ### Mutual Inverses, Concrete Isomorphism, and Main Theorems -/

private theorem backwardSemialgebra_forwardAlg (T : AlgTheory.{u})
    (α : Semialgebra (freeMonad T)) :
    (forwardFunctor T ⋙ backwardFunctor T).obj α = (𝟭 (Semialgebra (freeMonad T))).obj α := by
  cases α with
  | mk X a assoc =>
    dsimp [forwardFunctor, backwardFunctor, backwardSemialgebra, forwardAlg]
    congr 1
    ext c
    induction c using Quotient.inductionOn with
    | h t =>
      let α₀ : Semialgebra (freeMonad T) := ⟨X, a, assoc⟩
      change backwardAction T (forwardAlg T α₀) (Quotient.mk (termSetoid T X) t) =
        a (Quotient.mk (termSetoid T X) t)
      induction t with
      | var _ => rfl
      | op f ts ih =>
        let cs : Fin (T.sig.arity f) → (freeMonad T).obj X :=
          fun i ↦ Quotient.mk (termSetoid T X) (ts i)
        have hmk := freeAlgebra_interp_mk T X f ts
        have h3 : (fun i ↦ (freeMonad T).η.app X (backwardAction T (forwardAlg T α₀) (cs i))) =
            (fun i ↦ (freeMonad T).η.app X (a (cs i))) :=
          funext fun i ↦ congrArg ((freeMonad T).η.app X) (ih i)
        exact (congrArg (backwardAction T (forwardAlg T α₀)) hmk.symm).trans
          ((backwardAction_op T (forwardAlg T α₀) f cs).trans
            ((congrArg (fun zs ↦ a ((freeAlgebra T X).toSigAlgebra.interp f zs)) h3).trans
              ((formula_a_opX T α₀ f cs).symm.trans (congrArg a hmk))))

private theorem semialgebra_eqToHom_f {T : AlgTheory.{u}}
    {U V : Semialgebra (freeMonad T)} (h : U = V) (hA : U.A = V.A) :
    (eqToHom h).f = eqToHom hA := by subst h; rfl

/-- The composite `forwardFunctor T ⋙ backwardFunctor T` is strictly the identity functor on
`Semialgebra (freeMonad T)`. -/
theorem forwardFunctor_comp_backwardFunctor (T : AlgTheory.{u}) :
    forwardFunctor T ⋙ backwardFunctor T = 𝟭 (Semialgebra (freeMonad T)) := by
  apply CategoryTheory.Functor.ext
  case h_obj => exact backwardSemialgebra_forwardAlg T
  case h_map =>
    intro α β g
    apply Semialgebra.Hom.ext
    rw [Semialgebra.comp_f, Semialgebra.comp_f,
      semialgebra_eqToHom_f (backwardSemialgebra_forwardAlg T α) rfl,
      semialgebra_eqToHom_f (backwardSemialgebra_forwardAlg T β).symm rfl]
    change g.f = 𝟙 α.A ≫ g.f ≫ 𝟙 β.A
    simp

private theorem forwardAlg_backwardSemialgebra (T : AlgTheory.{u})
    (A : TheoryAlgebra (semifreeTheory T)) :
    (backwardFunctor T ⋙ forwardFunctor T).obj A =
      (𝟭 (TheoryAlgebra (semifreeTheory T))).obj A := by
  refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
  funext op xs
  cases op with
  | newA =>
    exact (backwardAction_eta T A (xs 0)).trans
      (congrArg (A.toSigAlgebra.interp .newA) (funext fun i ↦ by rw [Fin.eq_zero i]))
  | old f =>
    exact (backwardAction_op T A f fun i ↦
      (freeMonad T).η.app A.toSigAlgebra.carrier (xs i)).trans
      ((congrArg (A.toSigAlgebra.interp (.old f))
        (funext fun i ↦ backwardAction_eta T A (xs i))).trans (A.semifree_old_newA f xs))

private theorem theoryAlgebra_eqToHom_toFun {T : AlgTheory.{u}}
    {U V : TheoryAlgebra (semifreeTheory T)} (h : U = V)
    (hC : U.toSigAlgebra.carrier = V.toSigAlgebra.carrier) :
    (eqToHom h).toFun = cast hC := by subst h; rfl

/-- The composite `backwardFunctor T ⋙ forwardFunctor T` is strictly the identity functor on
`TheoryAlgebra (semifreeTheory T)`. -/
theorem backwardFunctor_comp_forwardFunctor (T : AlgTheory.{u}) :
    backwardFunctor T ⋙ forwardFunctor T = 𝟭 (TheoryAlgebra (semifreeTheory T)) := by
  apply CategoryTheory.Functor.ext
  case h_obj => exact forwardAlg_backwardSemialgebra T
  case h_map =>
    intro A B g
    apply TheoryAlgebra.Hom.ext
    ext x
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      TheoryAlgebra.Hom.comp_toFun, Function.comp_apply]
    rw [theoryAlgebra_eqToHom_toFun (forwardAlg_backwardSemialgebra T A) rfl,
      theoryAlgebra_eqToHom_toFun (forwardAlg_backwardSemialgebra T B).symm rfl]
    rfl

/-- Concrete isomorphism over `Type u` between the category of `(freeMonad T)`-semialgebras and
the category of `(semifreeTheory T)`-algebras. -/
noncomputable def semialgebraConcreteIsoSemifreeTheoryAlgebra (T : AlgTheory.{u}) :
    ConcreteCategoryIso (Semialgebra.forget (freeMonad T))
      (TheoryAlgebra.forget (semifreeTheory T)) where
  hom := forwardFunctor T
  inv := backwardFunctor T
  hom_inv_id := forwardFunctor_comp_backwardFunctor T
  inv_hom_id := backwardFunctor_comp_forwardFunctor T
  forget_hom := rfl

@[simp]
theorem semialgebraConcreteIsoSemifreeTheoryAlgebra_hom (T : AlgTheory.{u}) :
    (semialgebraConcreteIsoSemifreeTheoryAlgebra T).hom = forwardFunctor T :=
  rfl

@[simp]
theorem semialgebraConcreteIsoSemifreeTheoryAlgebra_inv (T : AlgTheory.{u}) :
    (semialgebraConcreteIsoSemifreeTheoryAlgebra T).inv = backwardFunctor T :=
  rfl

/-- For any algebraic theory `T = (Σ, E)`, the semifree algebraic theory `semifreeTheory T` is an
algebraic presentation of the semifree monad `semifreeMonad (freeMonad T)`. -/
theorem semifreeTheory_isAlgebraicPresentation_freeMonad (T : AlgTheory.{u}) :
    IsAlgebraicPresentation (semifreeTheory T) (semifreeMonad (freeMonad T)) :=
  (isAlgebraicPresentation_iff_concreteCategoryIso (semifreeTheory T)
    (semifreeMonad (freeMonad T))).mpr
    ⟨(semialgebraConcreteIsoSemifreeTheoryAlgebra T).symm.trans
      (semialgebraConcreteIsoSemifreeAlgebra (freeMonad T))⟩

/-- If an algebraic theory `T = (Σ, E)` is an algebraic presentation of a `Type u`-monad `M`, then
the semifree algebraic theory `semifreeTheory T` is an algebraic presentation of the semifree monad
`semifreeMonad M`. -/
theorem semifreeTheory_isAlgebraicPresentation {T : AlgTheory.{u}} {M : Monad (Type u)}
    (h : IsAlgebraicPresentation T M) :
    IsAlgebraicPresentation (semifreeTheory T) (semifreeMonad M) := by
  obtain ⟨iso⟩ := h
  obtain ⟨isoFree⟩ := semifreeTheory_isAlgebraicPresentation_freeMonad T
  exact ⟨isoFree.trans (semifreeMonadIso iso)⟩

end Papers.arxiv_2205_05392

end
