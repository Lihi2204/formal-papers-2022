module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, "Algebraic Presentation of Semifree
Monads", arXiv:2205.05392 (v1), https://arxiv.org/abs/2205.05392. Original paper copyright (c)
2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean
4; no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_05392.MonadsAndSemialgebras
public import Papers.arxiv_2205_05392.UniversalAlgebra

/-!
# Algebraic Presentation Equivalence and the Semifree Algebraic Theory

Formalization under standard Lean axioms of the concrete isomorphism between `(Σ, E)`-algebras
and Eilenberg–Moore algebras of the free monad `freeMonad T`, together with the semifree
algebraic theory `(Σ^s, E^s)` and its key syntactic and semantic lemmas from Aloïs Rosset,
Helle Hvid Hansen, and Jörg Endrullis, *Algebraic Presentation of Semifree Monads*
(`arXiv:2205.05392v1`).

## Main declarations

- **Concrete isomorphism for free monad algebras**:
  `theoryAlgebraConcreteIsoFreeMonadAlgebra`,
  `isAlgebraicPresentation_iff_concreteCategoryIso`.
- **Semifree signature, term lifting, and equations**:
  `SemifreeOp`, `semifreeSig`, `SigAlgebra.restrictOld`, `liftTerm`, `applyNewA`, `substNewA`,
  `SemifreeBaseEq`, `SemifreeEq`, `semifreeTheory`, `sigAlgebra_models_semifreeBaseEq_iff`,
  `sigAlgebra_models_semifreeTheory_iff`.
- **Depth `≥ 1` generalisation and deduction tree adaptation**:
  `derives_base_generalisation2`, `derives_base_generalisation3`,
  `derives_semifree_generalisation2`, `derives_semifree_generalisation3`,
  `eval_semifree_generalisation`, `deduction_tree_adaptation`, `eval_eq_of_termRel_semifree`.
- **Semialgebra operation identity**:
  `formula_a_opX`.

## Source correspondence

- `main.tex` (`arXiv:2205.05392v1`):
  - Concrete isomorphism `Alg(Σ, E) ≅_c EM(T_{Σ,E})` (`\label{lem:alg-pres-equiv}`, L411–418):
    `theoryAlgebraConcreteIsoFreeMonadAlgebra`,
    `isAlgebraicPresentation_iff_concreteCategoryIso`.
  - Semifree algebraic theory `(Σ^s, E^s)` (`\label{def:Sigmas_Es}`, L563–573):
    `SemifreeOp`, `semifreeSig`, `liftTerm`, `applyNewA`, `substNewA`, `SemifreeBaseEq`,
    `SemifreeEq`, `semifreeTheory`.
  - Depth `≥ 1` generalisation of equations `(4)` and `(5)`
    (`\label{lem:generalisation_eq_23}`, L611–620; `appendix.tex` L572–596):
    `derives_base_generalisation2`, `derives_base_generalisation3`,
    `derives_semifree_generalisation2`, `derives_semifree_generalisation3`,
    `eval_semifree_generalisation`.
  - Deduction tree adaptation (`\label{lem:deduction_tree_adaptation}`, L628–635;
    `appendix.tex` L600–772):
    `deduction_tree_adaptation`, `eval_eq_of_termRel_semifree`.
  - Semialgebra operation identity (`\label{lem:formula_a_opX}`, L641–647;
    `appendix.tex` L776–792):
    `formula_a_opX`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2205_05392

open CategoryTheory

universe u

/-! ### Concrete Isomorphism Between `(Σ, E)`-Algebras and `T_{Σ,E}`-Algebras -/

private theorem freeMonad_inv_eval (T : AlgTheory.{u}) (X : (freeMonad T).Algebra)
    {Y : Type u} (ρ : Y → X.A) (t : Term T.sig Y) :
    SigAlgebra.eval
      { carrier := X.A
        interp := fun f xs ↦ X.a (Quotient.mk (termSetoid T X.A) (.op f fun i ↦ .var (xs i))) }
      ρ t =
      X.a (Quotient.mk (termSetoid T X.A) (t.rename ρ)) := by
  induction t with
  | var y =>
    simp only [SigAlgebra.eval_var, Term.rename_var, ← freeMonad_eta_app T X.A (ρ y)]
    exact (CategoryTheory.types_congr_hom X.unit (ρ y)).symm
  | op f ts ih =>
    simp only [SigAlgebra.eval_op, Term.rename_op]
    change X.a (Quotient.mk (termSetoid T X.A) (.op f fun i ↦ .var _)) = _
    simp_rw [ih]
    let u : Term T.sig ((freeMonad T).obj X.A) :=
      .op f fun i ↦ .var (Quotient.mk (termSetoid T X.A) ((ts i).rename ρ))
    have hmu : ((freeMonad T).μ.app X.A) (Quotient.mk (termSetoid T ((freeMonad T).obj X.A)) u) =
        Quotient.mk (termSetoid T X.A) (.op f fun i ↦ (ts i).rename ρ) :=
      (freeMonad_mu_mk T X.A u).trans (freeAlgebra_interp_mk T X.A f fun i ↦ (ts i).rename ρ)
    have hmap : ((freeMonad T).map X.a)
        (Quotient.mk (termSetoid T ((freeMonad T).obj X.A)) u) =
        Quotient.mk (termSetoid T X.A)
          (.op f fun i ↦ .var (X.a (Quotient.mk (termSetoid T X.A) ((ts i).rename ρ)))) :=
      freeMonad_map_mk T X.a u
    rw [← hmap, ← hmu]
    exact (CategoryTheory.types_congr_hom X.assoc
      (Quotient.mk (termSetoid T ((freeMonad T).obj X.A)) u)).symm

private theorem term_rename_eq_subst {sig : Signature.{u}} {X Y : Type u}
    (f : X → Y) (t : Term sig X) :
    t.rename f = t.subst (Term.var ∘ f) := by
  induction t with
  | var _ => rfl
  | op g ts ih => simp only [Term.rename_op, Term.subst_op, ih]

/-- Concrete isomorphism between the category `TheoryAlgebra T` of `(Σ, E)`-algebras and the
category `(freeMonad T).Algebra` of Eilenberg–Moore algebras for the free monad `freeMonad T`. -/
def theoryAlgebraConcreteIsoFreeMonadAlgebra (T : AlgTheory.{u}) :
    ConcreteCategoryIso (TheoryAlgebra.forget T) (freeMonad T).forget where
  hom :=
    { obj := fun A ↦
        { A := A.toSigAlgebra.carrier
          a := TypeCat.ofHom (freeLift A id).toFun
          unit := by
            ext x
            exact (congrArg (freeLift A id).toFun
              (freeMonad_eta_app T A.toSigAlgebra.carrier x)).trans
              (freeLift_mk A id (.var x))
          assoc := by
            ext c
            induction c using Quotient.inductionOn with
            | h t =>
              exact (congrArg (freeLift A id).toFun
                  (freeMonad_mu_mk T A.toSigAlgebra.carrier t)).trans
                ((SigAlgebra.hom_eval (freeLift A id).toSigAlgebraHom id t).trans
                  ((SigAlgebra.eval_rename A.toSigAlgebra id (freeLift A id).toFun t).symm.trans
                    ((freeLift_mk A id (t.rename (freeLift A id).toFun)).symm.trans
                      (congrArg (freeLift A id).toFun
                        (freeMonad_map_mk T (TypeCat.ofHom (freeLift A id).toFun) t).symm)))) }
      map := fun {A B} g ↦
        { f := TypeCat.ofHom g.toFun
          h := by
            ext c
            induction c using Quotient.inductionOn with
            | h t =>
              exact (congrArg (freeLift B id).toFun
                  (freeMonad_map_mk T (TypeCat.ofHom g.toFun) t)).trans
                ((freeLift_mk B id (t.rename g.toFun)).trans
                  ((SigAlgebra.eval_rename B.toSigAlgebra id g.toFun t).trans
                    ((SigAlgebra.hom_eval g.toSigAlgebraHom id t).symm.trans
                      (congrArg g.toFun (freeLift_mk A id t).symm)))) }
      map_id := fun _ ↦ by
        ext
        rfl
      map_comp := fun _ _ ↦ by
        ext
        rfl }
  inv :=
    { obj := fun X ↦
        { toSigAlgebra :=
            { carrier := X.A
              interp := fun f xs ↦
                X.a (Quotient.mk (termSetoid T X.A) (.op f fun i ↦ .var (xs i))) }
          models := by
            intro ⟨s, t⟩ hmem σ
            rw [freeMonad_inv_eval, freeMonad_inv_eval, term_rename_eq_subst, term_rename_eq_subst]
            exact congrArg X.a (Quotient.sound (TermRel.ax hmem (Term.var ∘ σ))) }
      map := fun {X Y} g ↦
        { toFun := g.f
          map_op' := fun f xs ↦ by
            have hg := CategoryTheory.types_congr_hom g.h
              (Quotient.mk (termSetoid T X.A) (.op f fun i ↦ .var (xs i)))
            exact hg.symm.trans
              (congrArg Y.a (freeMonad_map_mk T g.f (.op f fun i ↦ .var (xs i)))) }
      map_id := fun _ ↦ by
        apply TheoryAlgebra.Hom.ext
        rfl
      map_comp := fun _ _ ↦ by
        apply TheoryAlgebra.Hom.ext
        rfl }
  hom_inv_id := by
    apply CategoryTheory.Functor.ext
    case h_obj =>
      intro A
      refine TheoryAlgebra.ext (SigAlgebra.ext rfl (heq_of_eq ?_))
      funext f xs
      exact freeLift_mk A id (.op f fun i ↦ .var (xs i))
    case h_map =>
      intro A B g
      apply TheoryAlgebra.Hom.ext
      ext x
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        TheoryAlgebra.Hom.comp_toFun, Function.comp_apply]
      have hEq : ∀ {U V : TheoryAlgebra T} (h : U = V),
          (eqToHom h).toFun = cast (congrArg (fun C ↦ C.toSigAlgebra.carrier) h) := by
        intro U V h
        subst h
        rfl
      rw [hEq, hEq]
      simp
  inv_hom_id := by
    apply CategoryTheory.Functor.ext
    case h_obj =>
      intro X
      cases X with
      | mk A a unit assoc =>
        dsimp
        congr 1
        ext c
        induction c using Quotient.inductionOn with
        | h t =>
          let alg : TheoryAlgebra T :=
            { toSigAlgebra :=
                { carrier := A
                  interp := fun f xs ↦
                    a (Quotient.mk (termSetoid T A) (.op f fun i ↦ .var (xs i))) }
              models := by
                rintro ⟨s, t'⟩ hmem σ
                exact (freeMonad_inv_eval T ⟨A, a, unit, assoc⟩ σ s).trans
                  ((congrArg a (Quotient.sound
                    (term_rename_eq_subst σ s ▸ term_rename_eq_subst σ t' ▸
                      TermRel.ax hmem (Term.var ∘ σ)))).trans
                    (freeMonad_inv_eval T ⟨A, a, unit, assoc⟩ σ t').symm) }
          exact (freeLift_mk alg id t).trans
            ((freeMonad_inv_eval T ⟨A, a, unit, assoc⟩ id t).trans
              (congrArg (fun u ↦ a (Quotient.mk (termSetoid T A) u)) (Term.rename_id t)))
    case h_map =>
      intro X Y g
      ext x
      have hEq : ∀ {U V : (freeMonad T).Algebra} (h : U = V),
          (eqToHom h).f = eqToHom (congrArg Monad.Algebra.A h) := by
        intro U V h
        subst h
        rfl
      rw [Monad.Algebra.comp_f, Monad.Algebra.comp_f, hEq, hEq]
      simp
  forget_hom := rfl

@[simp]
theorem theoryAlgebraConcreteIsoFreeMonadAlgebra_hom_obj_A (T : AlgTheory.{u})
    (A : TheoryAlgebra T) :
    ((theoryAlgebraConcreteIsoFreeMonadAlgebra T).hom.obj A).A = A.toSigAlgebra.carrier :=
  rfl

/-- Evaluation of the algebra structure map on quotient classes under the forward concrete
isomorphism `theoryAlgebraConcreteIsoFreeMonadAlgebra`. -/
theorem theoryAlgebraConcreteIsoFreeMonadAlgebra_hom_obj_a_mk (T : AlgTheory.{u})
    (A : TheoryAlgebra T) (t : Term T.sig A.toSigAlgebra.carrier) :
    ((theoryAlgebraConcreteIsoFreeMonadAlgebra T).hom.obj A).a
      (Quotient.mk (termSetoid T A.toSigAlgebra.carrier) t) =
      A.toSigAlgebra.eval id t :=
  freeLift_mk A id t

@[simp]
theorem theoryAlgebraConcreteIsoFreeMonadAlgebra_hom_map_f (T : AlgTheory.{u})
    {A B : TheoryAlgebra T} (g : A ⟶ B) :
    ((theoryAlgebraConcreteIsoFreeMonadAlgebra T).hom.map g).f = TypeCat.ofHom g.toFun :=
  rfl

@[simp]
theorem theoryAlgebraConcreteIsoFreeMonadAlgebra_inv_obj_carrier (T : AlgTheory.{u})
    (X : (freeMonad T).Algebra) :
    ((theoryAlgebraConcreteIsoFreeMonadAlgebra T).inv.obj X).toSigAlgebra.carrier = X.A :=
  rfl

@[simp]
theorem theoryAlgebraConcreteIsoFreeMonadAlgebra_inv_obj_interp (T : AlgTheory.{u})
    (X : (freeMonad T).Algebra) (f : T.sig.Op) (xs : Fin (T.sig.arity f) → X.A) :
    ((theoryAlgebraConcreteIsoFreeMonadAlgebra T).inv.obj X).toSigAlgebra.interp f xs =
      X.a (Quotient.mk (termSetoid T X.A) (.op f fun i ↦ .var (xs i))) :=
  rfl

@[simp]
theorem theoryAlgebraConcreteIsoFreeMonadAlgebra_inv_obj_eval (T : AlgTheory.{u})
    (X : (freeMonad T).Algebra) {Y : Type u} (ρ : Y → X.A) (t : Term T.sig Y) :
    ((theoryAlgebraConcreteIsoFreeMonadAlgebra T).inv.obj X).toSigAlgebra.eval ρ t =
      X.a (Quotient.mk (termSetoid T X.A) (t.rename ρ)) :=
  freeMonad_inv_eval T X ρ t

@[simp]
theorem theoryAlgebraConcreteIsoFreeMonadAlgebra_inv_map_toFun (T : AlgTheory.{u})
    {X Y : (freeMonad T).Algebra} (g : X ⟶ Y) :
    ((theoryAlgebraConcreteIsoFreeMonadAlgebra T).inv.map g).toFun = g.f :=
  rfl

/-- An algebraic theory `T = (Σ, E)` is an algebraic presentation of a `Type u`-monad `M` if
and only if `TheoryAlgebra T` and `M.Algebra` are concretely isomorphic over `Type u`. -/
theorem isAlgebraicPresentation_iff_concreteCategoryIso (T : AlgTheory.{u})
    (M : Monad (Type u)) :
    IsAlgebraicPresentation T M ↔
      Nonempty (ConcreteCategoryIso (TheoryAlgebra.forget T) M.forget) := by
  constructor
  · rintro ⟨iso⟩
    obtain ⟨e⟩ := (monadIsoIffConcreteCategoryIso_type (freeMonad T) M).mp ⟨iso⟩
    exact ⟨(theoryAlgebraConcreteIsoFreeMonadAlgebra T).trans e⟩
  · rintro ⟨e⟩
    exact (monadIsoIffConcreteCategoryIso_type (freeMonad T) M).mpr
      ⟨(theoryAlgebraConcreteIsoFreeMonadAlgebra T).symm.trans e⟩

/-! ### The Semifree Algebraic Theory `(Σ^s, E^s)` -/

/-- Operation symbols of the semifree signature `Σ^s = Σ ⊎ {a : 1}`: either an original
operation symbol `.old f` from `sig.Op` or the fresh unary operation symbol `.newA`. -/
inductive SemifreeOp (sig : Signature.{u}) : Type u
  /-- An operation symbol inherited from the base signature `sig`. -/
  | old : sig.Op → SemifreeOp sig
  /-- The fresh unary operation symbol `a : 1`. -/
  | newA : SemifreeOp sig

/-- The semifree signature `Σ^s` associated to `sig`, adjoining a unary operation `.newA`. -/
@[reducible]
def semifreeSig (sig : Signature.{u}) : Signature.{u} where
  Op := SemifreeOp sig
  arity
    | .old f => sig.arity f
    | .newA => 1

/-- Restrict a `(semifreeSig sig)`-algebra to a `sig`-algebra by keeping `.old` operations. -/
def SigAlgebra.restrictOld {sig : Signature.{u}} (A : SigAlgebra (semifreeSig sig)) :
    SigAlgebra sig where
  carrier := A.carrier
  interp f xs := A.interp (.old f) xs

@[simp]
theorem SigAlgebra.restrictOld_carrier {sig : Signature.{u}}
    (A : SigAlgebra (semifreeSig sig)) :
    A.restrictOld.carrier = A.carrier :=
  rfl

@[simp]
theorem SigAlgebra.restrictOld_interp {sig : Signature.{u}}
    (A : SigAlgebra (semifreeSig sig)) (f : sig.Op)
    (xs : Fin (sig.arity f) → A.carrier) :
    A.restrictOld.interp f xs = A.interp (.old f) xs :=
  rfl

/-- Embed a `sig`-term over `X` into a `(semifreeSig sig)`-term over `X`. -/
def liftTerm {sig : Signature.{u}} {X : Type u} :
    Term sig X → Term (semifreeSig sig) X
  | .var x => .var x
  | .op f ts => .op (.old f) fun i ↦ liftTerm (ts i)

@[simp]
theorem liftTerm_var {sig : Signature.{u}} {X : Type u} (x : X) :
    liftTerm (.var x : Term sig X) = .var x :=
  rfl

@[simp]
theorem liftTerm_op {sig : Signature.{u}} {X : Type u}
    (f : sig.Op) (ts : Fin (sig.arity f) → Term sig X) :
    liftTerm (.op f ts) = .op (.old f) fun i ↦ liftTerm (ts i) :=
  rfl

@[simp]
theorem liftTerm_subst {sig : Signature.{u}} {X Y : Type u}
    (σ : X → Term sig Y) (t : Term sig X) :
    liftTerm (t.subst σ) = (liftTerm t).subst (fun x ↦ liftTerm (σ x)) := by
  induction t with
  | var _ => rfl
  | op f ts ih => simp [ih]

@[simp]
theorem liftTerm_rename {sig : Signature.{u}} {X Y : Type u}
    (f : X → Y) (t : Term sig X) :
    liftTerm (t.rename f) = (liftTerm t).rename f := by
  induction t with
  | var _ => rfl
  | op g ts ih => simp [ih]

@[simp]
theorem depth_liftTerm {sig : Signature.{u}} {X : Type u} (t : Term sig X) :
    (liftTerm t).depth = t.depth := by
  induction t with
  | var _ => rfl
  | op f ts ih => simp [ih]

@[simp]
theorem eval_liftTerm {sig : Signature.{u}} (A : SigAlgebra (semifreeSig sig))
    {X : Type u} (ρ : X → A.carrier) (t : Term sig X) :
    A.eval ρ (liftTerm t) = A.restrictOld.eval ρ t := by
  induction t with
  | var _ => rfl
  | op f ts ih =>
    simp [ih]
    rfl

/-- Apply the unary operation symbol `.newA` to a `(semifreeSig sig)`-term. -/
def applyNewA {sig : Signature.{u}} {X : Type u}
    (t : Term (semifreeSig sig) X) : Term (semifreeSig sig) X :=
  .op .newA fun _ ↦ t

@[simp]
theorem applyNewA_subst {sig : Signature.{u}} {X Y : Type u}
    (σ : X → Term (semifreeSig sig) Y) (t : Term (semifreeSig sig) X) :
    (applyNewA t).subst σ = applyNewA (t.subst σ) :=
  rfl

@[simp]
theorem applyNewA_rename {sig : Signature.{u}} {X Y : Type u}
    (f : X → Y) (t : Term (semifreeSig sig) X) :
    (applyNewA t).rename f = applyNewA (t.rename f) :=
  rfl

@[simp]
theorem depth_applyNewA {sig : Signature.{u}} {X : Type u}
    (t : Term (semifreeSig sig) X) :
    (applyNewA t).depth = t.depth + 1 := by
  simp [applyNewA]

@[simp]
theorem eval_applyNewA {sig : Signature.{u}} (A : SigAlgebra (semifreeSig sig))
    {X : Type u} (ρ : X → A.carrier) (t : Term (semifreeSig sig) X) :
    A.eval ρ (applyNewA t) = A.interp .newA fun _ ↦ A.eval ρ t :=
  rfl

/-- Variable substitution sending each syntactic variable `v` to `a(v)`. -/
def substNewA {sig : Signature.{u}} (v : Variables.{u}) :
    Term (semifreeSig sig) Variables :=
  applyNewA (.var v)

@[simp]
theorem substNewA_subst {sig : Signature.{u}} {Y : Type u}
    (σ : Variables.{u} → Term (semifreeSig sig) Y) (v : Variables.{u}) :
    (substNewA v).subst σ = applyNewA (σ v) :=
  rfl

@[simp]
theorem substNewA_rename (sig : Signature.{u}) {Y : Type u}
    (f : Variables.{u} → Y) (v : Variables.{u}) :
    (substNewA (sig := sig) v).rename f = applyNewA (.var (f v)) :=
  rfl

@[simp]
theorem eval_substNewA {sig : Signature.{u}} (A : SigAlgebra (semifreeSig sig))
    (σ : Variables.{u} → A.carrier) (v : Variables.{u}) :
    A.eval σ (substNewA v) = A.interp .newA fun _ ↦ σ v :=
  rfl

/-- The three base equation schemas `(3)`, `(4)`, and `(5)` of the semifree algebraic theory
`(Σ^s, E^s)`: idempotence of `a`, absorption of `a` outside any operation `f`, and absorption
of `a` on immediate variable arguments of any operation `f`. -/
inductive SemifreeBaseEq (T : AlgTheory.{u}) : Equation (semifreeSig T.sig) → Prop
  /-- Idempotence `a(a(v₀)) = a(v₀)`. -/
  | idem : SemifreeBaseEq T
      (applyNewA (applyNewA (.var (varNat 0))), applyNewA (.var (varNat 0)))
  /-- Outer absorption `a(f(v₀, ..., v_{n-1})) = f(v₀, ..., v_{n-1})`. -/
  | aFront (f : T.sig.Op) : SemifreeBaseEq T
      (applyNewA (.op (.old f) fun i ↦ .var (varNat i.1)),
       .op (.old f) fun i ↦ .var (varNat i.1))
  /-- Inner argument absorption `f(a(v₀), ..., a(v_{n-1})) = f(v₀, ..., v_{n-1})`. -/
  | aInside (f : T.sig.Op) : SemifreeBaseEq T
      (.op (.old f) fun i ↦ applyNewA (.var (varNat i.1)),
       .op (.old f) fun i ↦ .var (varNat i.1))

/-- The full equation predicate `E^s` of the semifree algebraic theory `(Σ^s, E^s)`, extending
`SemifreeBaseEq T` with `s[v ↦ a(v)] = t[v ↦ a(v)]` for every `(s, t) ∈ T.eqs`. -/
inductive SemifreeEq (T : AlgTheory.{u}) : Equation (semifreeSig T.sig) → Prop
  /-- Base equation from `SemifreeBaseEq T`. -/
  | base {e} : SemifreeBaseEq T e → SemifreeEq T e
  /-- Equation `(s, t) ∈ T.eqs` instantiated with `v ↦ a(v)`. -/
  | aSubst {s t : Term T.sig Variables} :
      (s, t) ∈ T.eqs →
      SemifreeEq T ((liftTerm s).subst substNewA, (liftTerm t).subst substNewA)

/-- The semifree algebraic theory `(Σ^s, E^s)` associated to an algebraic theory `T = (Σ, E)`. -/
@[reducible]
def semifreeTheory (T : AlgTheory.{u}) : AlgTheory.{u} where
  sig := semifreeSig T.sig
  eqs := {e | SemifreeEq T e}

private theorem varNat_down (n : ℕ) : (varNat.{u} n).down = n :=
  rfl

/-- Operation-level characterization of `(semifreeSig T.sig)`-algebras modeling
`SemifreeBaseEq T`. -/
theorem sigAlgebra_models_semifreeBaseEq_iff (T : AlgTheory.{u})
    (A : SigAlgebra (semifreeSig T.sig)) :
    A.Models {e | SemifreeBaseEq T e} ↔
      (∀ x : A.carrier,
        A.interp .newA (fun _ ↦ A.interp .newA fun _ ↦ x) = A.interp .newA fun _ ↦ x) ∧
      (∀ (f : T.sig.Op) (xs : Fin (T.sig.arity f) → A.carrier),
        A.interp .newA (fun _ ↦ A.interp (.old f) xs) = A.interp (.old f) xs) ∧
      (∀ (f : T.sig.Op) (xs : Fin (T.sig.arity f) → A.carrier),
        A.interp (.old f) (fun i ↦ A.interp .newA fun _ ↦ xs i) = A.interp (.old f) xs) := by
  constructor
  · intro hA
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact hA _ SemifreeBaseEq.idem (fun _ ↦ x)
    · intro f xs
      let σ : Variables.{u} → A.carrier := fun v ↦
        if h : v.down < T.sig.arity f then xs ⟨v.down, h⟩ else A.interp (.old f) xs
      have hsat := hA _ (SemifreeBaseEq.aFront f) σ
      simpa [σ, varNat_down] using hsat
    · intro f xs
      let σ : Variables.{u} → A.carrier := fun v ↦
        if h : v.down < T.sig.arity f then xs ⟨v.down, h⟩ else A.interp (.old f) xs
      have hsat := hA _ (SemifreeBaseEq.aInside f) σ
      simpa [σ, varNat_down] using hsat
  · rintro ⟨hidem, haFront, haInside⟩ e he σ
    cases he with
    | idem => exact hidem (σ (varNat 0))
    | aFront f => exact haFront f (fun i ↦ σ (varNat i.1))
    | aInside f => exact haInside f (fun i ↦ σ (varNat i.1))

/-- Operation-level characterization of `(semifreeSig T.sig)`-algebras modeling
`(semifreeTheory T).eqs`. -/
theorem sigAlgebra_models_semifreeTheory_iff (T : AlgTheory.{u})
    (A : SigAlgebra (semifreeSig T.sig)) :
    A.Models (semifreeTheory T).eqs ↔
      (∀ x : A.carrier,
        A.interp .newA (fun _ ↦ A.interp .newA fun _ ↦ x) = A.interp .newA fun _ ↦ x) ∧
      (∀ (f : T.sig.Op) (xs : Fin (T.sig.arity f) → A.carrier),
        A.interp .newA (fun _ ↦ A.interp (.old f) xs) = A.interp (.old f) xs) ∧
      (∀ (f : T.sig.Op) (xs : Fin (T.sig.arity f) → A.carrier),
        A.interp (.old f) (fun i ↦ A.interp .newA fun _ ↦ xs i) = A.interp (.old f) xs) ∧
      (∀ (s t : Term T.sig Variables), (s, t) ∈ T.eqs → ∀ σ : Variables → A.carrier,
        A.eval (fun v ↦ A.interp .newA fun _ ↦ σ v) (liftTerm s) =
          A.eval (fun v ↦ A.interp .newA fun _ ↦ σ v) (liftTerm t)) := by
  constructor
  · intro hA
    have hBase : A.Models {e | SemifreeBaseEq T e} := fun e he ↦ hA e (SemifreeEq.base he)
    obtain ⟨hidem, haFront, haInside⟩ := (sigAlgebra_models_semifreeBaseEq_iff T A).mp hBase
    refine ⟨hidem, haFront, haInside, ?_⟩
    intro s t hmem σ
    simpa using hA _ (SemifreeEq.aSubst hmem) σ
  · rintro ⟨hidem, haFront, haInside, haSubst⟩ e he σ
    have hBase : A.Models {e | SemifreeBaseEq T e} :=
      (sigAlgebra_models_semifreeBaseEq_iff T A).mpr ⟨hidem, haFront, haInside⟩
    cases he with
    | base hb => exact hBase _ hb σ
    | aSubst hmem => simpa using haSubst _ _ hmem σ

/-- In any `(semifreeTheory T)`-algebra, the unary operation `a` is idempotent. -/
theorem TheoryAlgebra.semifree_newA_idem {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) (x : A.toSigAlgebra.carrier) :
    A.toSigAlgebra.interp .newA (fun _ ↦ A.toSigAlgebra.interp .newA fun _ ↦ x) =
      A.toSigAlgebra.interp .newA fun _ ↦ x :=
  ((sigAlgebra_models_semifreeTheory_iff T A.toSigAlgebra).mp A.models).1 x

/-- In any `(semifreeTheory T)`-algebra, `a` is absorbed outside any base operation `.old f`. -/
theorem TheoryAlgebra.semifree_newA_old {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) (f : T.sig.Op)
    (xs : Fin (T.sig.arity f) → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.interp .newA (fun _ ↦ A.toSigAlgebra.interp (.old f) xs) =
      A.toSigAlgebra.interp (.old f) xs :=
  ((sigAlgebra_models_semifreeTheory_iff T A.toSigAlgebra).mp A.models).2.1 f xs

/-- In any `(semifreeTheory T)`-algebra, `a` is absorbed on arguments of any base operation
`.old f`. -/
theorem TheoryAlgebra.semifree_old_newA {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) (f : T.sig.Op)
    (xs : Fin (T.sig.arity f) → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.interp (.old f) (fun i ↦ A.toSigAlgebra.interp .newA fun _ ↦ xs i) =
      A.toSigAlgebra.interp (.old f) xs :=
  ((sigAlgebra_models_semifreeTheory_iff T A.toSigAlgebra).mp A.models).2.2.1 f xs

/-- In any `(semifreeTheory T)`-algebra, every equation `(s, t) ∈ T.eqs` holds under valuations
factoring through `a`. -/
theorem TheoryAlgebra.semifree_eq_subst_newA {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) {s t : Term T.sig Variables} (h : (s, t) ∈ T.eqs)
    (σ : Variables → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.eval (fun v ↦ A.toSigAlgebra.interp .newA fun _ ↦ σ v) (liftTerm s) =
      A.toSigAlgebra.eval (fun v ↦ A.toSigAlgebra.interp .newA fun _ ↦ σ v) (liftTerm t) :=
  ((sigAlgebra_models_semifreeTheory_iff T A.toSigAlgebra).mp A.models).2.2.2 s t h σ

/-- Every `(semifreeTheory T)`-algebra models the base equation schema `SemifreeBaseEq T`. -/
theorem TheoryAlgebra.semifree_models_baseEq {T : AlgTheory.{u}}
    (A : TheoryAlgebra (semifreeTheory T)) :
    A.toSigAlgebra.Models {e | SemifreeBaseEq T e} :=
  fun _ he ↦ A.models _ (SemifreeEq.base he)

/-! ### Generalisation of Equations `(4)` and `(5)` to Terms of Depth `≥ 1` -/

private theorem derives_mono {sig : Signature.{u}} {E₁ E₂ : Set (Equation sig)}
    (hsub : E₁ ⊆ E₂) {s t : Term sig Variables} (h : Derives sig E₁ s t) :
    Derives sig E₂ s t := by
  induction h with
  | ax hmem => exact Derives.ax (hsub hmem)
  | refl u => exact Derives.refl u
  | symm _ ih => exact Derives.symm ih
  | trans _ _ ih₁ ih₂ => exact Derives.trans ih₁ ih₂
  | congr f _ ih => exact Derives.congr f ih
  | subst _ σ ih => exact Derives.subst ih σ

/-- Syntactic generalisation of equation `(4)` to any term `t` of depth at least `1` over
`SemifreeBaseEq T`: `a(t) = t` is derivable. -/
theorem derives_base_generalisation2 (T : AlgTheory.{u}) {t : Term T.sig Variables}
    (ht : 1 ≤ t.depth) :
    Derives (semifreeSig T.sig) {e | SemifreeBaseEq T e}
      (applyNewA (liftTerm t)) (liftTerm t) := by
  cases t with
  | var _ =>
    simp at ht
  | op f ts =>
    let τ : Variables.{u} → Term (semifreeSig T.sig) Variables.{u} := fun v ↦
      if h : v.down < T.sig.arity f then liftTerm (ts ⟨v.down, h⟩) else .var v
    have hax : Derives (semifreeSig T.sig) {e | SemifreeBaseEq T e}
        (applyNewA (.op (SemifreeOp.old f) fun i ↦ .var (varNat i.1)))
        (.op (SemifreeOp.old f) fun i ↦ .var (varNat i.1)) :=
      Derives.ax (SemifreeBaseEq.aFront f)
    simpa [τ, varNat_down] using Derives.subst hax τ

/-- Syntactic generalisation of equation `(5)` to any term `t` of depth at least `1` over
`SemifreeBaseEq T`: `t[v ↦ a(v)] = t` is derivable. -/
theorem derives_base_generalisation3 (T : AlgTheory.{u}) {t : Term T.sig Variables}
    (ht : 1 ≤ t.depth) :
    Derives (semifreeSig T.sig) {e | SemifreeBaseEq T e}
      ((liftTerm t).subst substNewA) (liftTerm t) := by
  induction t with
  | var _ =>
    simp at ht
  | op f ts ih =>
    have hargs : ∀ i : Fin (T.sig.arity f),
        Derives (semifreeSig T.sig) {e | SemifreeBaseEq T e}
          ((liftTerm (ts i)).subst substNewA) (applyNewA (liftTerm (ts i))) := by
      intro i
      rcases Nat.eq_zero_or_pos (ts i).depth with h0 | hpos
      · cases hti : ts i with
        | var w =>
          exact Derives.refl (applyNewA (.var w))
        | op g us =>
          simp [hti] at h0
      · exact Derives.trans (ih i hpos) (Derives.symm (derives_base_generalisation2 T hpos))
    have hcongr := Derives.congr (sig := semifreeSig T.sig) (SemifreeOp.old f) hargs
    let τ : Variables.{u} → Term (semifreeSig T.sig) Variables.{u} := fun v ↦
      if h : v.down < T.sig.arity f then liftTerm (ts ⟨v.down, h⟩) else .var v
    have hax : Derives (semifreeSig T.sig) {e | SemifreeBaseEq T e}
        (.op (SemifreeOp.old f) fun i ↦ applyNewA (.var (varNat i.1)))
        (.op (SemifreeOp.old f) fun i ↦ .var (varNat i.1)) :=
      Derives.ax (SemifreeBaseEq.aInside f)
    have hsub' : Derives (semifreeSig T.sig) {e | SemifreeBaseEq T e}
        (.op (SemifreeOp.old f) fun i ↦ applyNewA (liftTerm (ts i)))
        (liftTerm (.op f ts)) := by
      simpa [τ, varNat_down] using Derives.subst hax τ
    exact Derives.trans hcongr hsub'

/-- Syntactic generalisation of equation `(4)` in `(semifreeTheory T).eqs` for `1 ≤ t.depth`. -/
theorem derives_semifree_generalisation2 (T : AlgTheory.{u}) {t : Term T.sig Variables}
    (ht : 1 ≤ t.depth) :
    Derives (semifreeSig T.sig) (semifreeTheory T).eqs
      (applyNewA (liftTerm t)) (liftTerm t) :=
  derives_mono (fun _ ↦ SemifreeEq.base) (derives_base_generalisation2 T ht)

/-- Syntactic generalisation of equation `(5)` in `(semifreeTheory T).eqs` for `1 ≤ t.depth`. -/
theorem derives_semifree_generalisation3 (T : AlgTheory.{u}) {t : Term T.sig Variables}
    (ht : 1 ≤ t.depth) :
    Derives (semifreeSig T.sig) (semifreeTheory T).eqs
      ((liftTerm t).subst substNewA) (liftTerm t) :=
  derives_mono (fun _ ↦ SemifreeEq.base) (derives_base_generalisation3 T ht)

/-- Semantic generalisation of equations `(4)` and `(5)`: in any `(semifreeSig T.sig)`-algebra
modeling `SemifreeBaseEq T`, every term `t` of depth at least `1` satisfies `a(t) = t` and
`t[v ↦ a(v)] = t` under all variable assignments. -/
theorem eval_semifree_generalisation (T : AlgTheory.{u})
    (A : SigAlgebra (semifreeSig T.sig))
    (hA : A.Models {e | SemifreeBaseEq T e})
    {t : Term T.sig Variables} (ht : 1 ≤ t.depth)
    (σ : Variables → A.carrier) :
    A.eval σ (applyNewA (liftTerm t)) = A.eval σ (liftTerm t) ∧
      A.eval σ ((liftTerm t).subst substNewA) = A.eval σ (liftTerm t) :=
  ⟨(derives_base_generalisation2 T ht).sound A hA σ,
   (derives_base_generalisation3 T ht).sound A hA σ⟩

/-! ### Deduction Tree Adaptation and Congruence Evaluation -/

private theorem derives_semifree_subst_lift_newA (T : AlgTheory.{u})
    (σ : Variables.{u} → Term T.sig Variables.{u}) (u : Term T.sig Variables.{u}) :
    let τ : Variables.{u} → Term (semifreeSig T.sig) Variables.{u} :=
      fun v ↦ (liftTerm (σ v)).subst substNewA
    Derives (semifreeSig T.sig) (semifreeTheory T).eqs
      ((liftTerm u).subst τ)
      ((liftTerm u).subst fun v ↦ applyNewA (τ v)) := by
  intro τ
  rcases Nat.eq_zero_or_pos u.depth with h0 | hpos
  · cases u with
    | var v =>
      simp only [liftTerm_var, Term.subst_var]
      cases hsv : σ v with
      | var w =>
        simp only [τ, hsv, liftTerm_var, Term.subst_var]
        have hidem : Derives (semifreeSig T.sig) (semifreeTheory T).eqs
            (applyNewA (applyNewA (.var (varNat 0))))
            (applyNewA (.var (varNat 0))) :=
          Derives.ax (SemifreeEq.base (T := T) SemifreeBaseEq.idem)
        exact Derives.symm (Derives.subst hidem fun _ ↦ Term.var w)
      | op g us =>
        have hdepth : 1 ≤ (σ v).depth := by
          simp [hsv]
        have h3 := derives_semifree_generalisation3 T hdepth
        have h2 := derives_semifree_generalisation2 T hdepth
        have hcongr : Derives (semifreeSig T.sig) (semifreeTheory T).eqs
            (applyNewA (liftTerm (σ v))) (applyNewA (τ v)) :=
          Derives.congr (sig := semifreeSig T.sig) SemifreeOp.newA fun _ ↦ Derives.symm h3
        exact Derives.trans h3 (Derives.trans (Derives.symm h2) hcongr)
    | op g us =>
      simp at h0
  · have hsub : Derives (semifreeSig T.sig) (semifreeTheory T).eqs
        (((liftTerm u).subst substNewA).subst τ) ((liftTerm u).subst τ) :=
      Derives.subst (derives_semifree_generalisation3 T hpos) τ
    have hcomp : (((liftTerm u).subst substNewA).subst τ) =
        ((liftTerm u).subst fun v ↦ applyNewA (τ v)) := by
      simp
    exact Derives.symm (hcomp ▸ hsub)

/-- Deduction tree adaptation: any equational derivation `T.eqs ⊢ s = t` translates to a
derivation `(semifreeTheory T).eqs ⊢ s[v ↦ a(v)] = t[v ↦ a(v)]`. -/
theorem deduction_tree_adaptation (T : AlgTheory.{u}) {s t : Term T.sig Variables}
    (h : Derives T.sig T.eqs s t) :
    Derives (semifreeSig T.sig) (semifreeTheory T).eqs
      ((liftTerm s).subst substNewA) ((liftTerm t).subst substNewA) := by
  induction h with
  | ax hmem =>
    exact Derives.ax (SemifreeEq.aSubst hmem)
  | refl u =>
    exact Derives.refl ((liftTerm u).subst substNewA)
  | symm _ ih =>
    exact Derives.symm ih
  | trans _ _ ih₁ ih₂ =>
    exact Derives.trans ih₁ ih₂
  | congr f _ ih =>
    simpa using Derives.congr (sig := semifreeSig T.sig) (SemifreeOp.old f) ih
  | @subst s₀ t₀ _ σ ih =>
    let τ : Variables.{u} → Term (semifreeSig T.sig) Variables.{u} :=
      fun v ↦ (liftTerm (σ v)).subst substNewA
    have hsEq : (liftTerm (s₀.subst σ)).subst substNewA = (liftTerm s₀).subst τ := by
      simp [τ]
    have htEq : (liftTerm (t₀.subst σ)).subst substNewA = (liftTerm t₀).subst τ := by
      simp [τ]
    rw [hsEq, htEq]
    have hmid : Derives (semifreeSig T.sig) (semifreeTheory T).eqs
        ((liftTerm s₀).subst fun v ↦ applyNewA (τ v))
        ((liftTerm t₀).subst fun v ↦ applyNewA (τ v)) := by
      simpa using Derives.subst ih τ
    exact Derives.trans (derives_semifree_subst_lift_newA T σ s₀)
      (Derives.trans hmid (Derives.symm (derives_semifree_subst_lift_newA T σ t₀)))

/-- Evaluation in any `(semifreeTheory T)`-algebra along `x ↦ a(ρ x)` respects the congruence
`TermRel T.sig T.eqs X` generated by `T`. -/
theorem eval_eq_of_termRel_semifree (T : AlgTheory.{u}) {X : Type u}
    {s t : Term T.sig X} (h : TermRel T.sig T.eqs X s t)
    (A : TheoryAlgebra (semifreeTheory T)) (ρ : X → A.toSigAlgebra.carrier) :
    A.toSigAlgebra.eval (fun x ↦ A.toSigAlgebra.interp .newA fun _ ↦ ρ x) (liftTerm s) =
      A.toSigAlgebra.eval (fun x ↦ A.toSigAlgebra.interp .newA fun _ ↦ ρ x) (liftTerm t) := by
  obtain ⟨s', t', σ, hder, hs, ht⟩ := termRel_exists_subst_lift h
  have hder' := deduction_tree_adaptation T hder
  let ρ' : X → A.toSigAlgebra.carrier := fun x ↦ A.toSigAlgebra.interp .newA fun _ ↦ ρ x
  let τ : Variables → A.toSigAlgebra.carrier := fun v ↦ A.toSigAlgebra.eval ρ' (liftTerm (σ v))
  have hnewA : ∀ w : Term T.sig X,
      A.toSigAlgebra.interp .newA (fun _ ↦ A.toSigAlgebra.eval ρ' (liftTerm w)) =
        A.toSigAlgebra.eval ρ' (liftTerm w) := by
    intro w
    cases w with
    | var x =>
      exact A.semifree_newA_idem (ρ x)
    | op f us =>
      exact A.semifree_newA_old f fun i ↦ A.toSigAlgebra.eval ρ' (liftTerm (us i))
  have hsound := hder'.sound A.toSigAlgebra A.models τ
  have hτ : (fun v ↦ A.toSigAlgebra.interp .newA fun _ ↦ τ v) = τ := by
    funext v
    exact hnewA (σ v)
  have heval : ∀ u : Term T.sig Variables,
      A.toSigAlgebra.eval τ ((liftTerm u).subst substNewA) =
        A.toSigAlgebra.eval ρ' (liftTerm (u.subst σ)) := by
    intro u
    rw [SigAlgebra.eval_subst]
    simp only [eval_substNewA]
    rw [hτ, liftTerm_subst, SigAlgebra.eval_subst]
  rw [hs, ht, ← heval s', ← heval t']
  exact hsound

/-! ### Technical Semialgebra Identity -/

/-- For any `(freeMonad T)`-semialgebra `α`, applying `α.a` to an operation of the free algebra
`freeAlgebra T α.A` factors through `η_{α.A} ∘ α.a` on each argument. -/
theorem formula_a_opX (T : AlgTheory.{u}) (α : Semialgebra (freeMonad T))
    (f : T.sig.Op) (zs : Fin (T.sig.arity f) → (freeMonad T).obj α.A) :
    α.a ((freeAlgebra T α.A).toSigAlgebra.interp f zs) =
      α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
        (freeMonad T).η.app α.A (α.a (zs i))) := by
  have hunit : ∀ i : Fin (T.sig.arity f),
      zs i = ((freeMonad T).μ.app α.A)
        (((freeMonad T).η.app ((freeMonad T).obj α.A)) (zs i)) := fun i ↦
    (CategoryTheory.types_congr_hom ((freeMonad T).left_unit α.A) (zs i)).symm
  have h1 : (freeAlgebra T α.A).toSigAlgebra.interp f zs =
      ((freeMonad T).μ.app α.A) ((freeAlgebra T ((freeMonad T).obj α.A)).toSigAlgebra.interp f
        fun i ↦ ((freeMonad T).η.app ((freeMonad T).obj α.A)) (zs i)) := by
    rw [freeMonad_mu_map_op]
    simp_rw [← hunit]
  have hassoc := CategoryTheory.types_congr_hom α.assoc
    ((freeAlgebra T ((freeMonad T).obj α.A)).toSigAlgebra.interp f fun i ↦
      ((freeMonad T).η.app ((freeMonad T).obj α.A)) (zs i))
  have hnat : ∀ i : Fin (T.sig.arity f),
      ((freeMonad T).map α.a) (((freeMonad T).η.app ((freeMonad T).obj α.A)) (zs i)) =
        ((freeMonad T).η.app α.A) (α.a (zs i)) := fun i ↦
    (CategoryTheory.types_congr_hom ((freeMonad T).η.naturality α.a) (zs i)).symm
  calc
    α.a ((freeAlgebra T α.A).toSigAlgebra.interp f zs)
      = α.a (((freeMonad T).μ.app α.A)
          ((freeAlgebra T ((freeMonad T).obj α.A)).toSigAlgebra.interp f fun i ↦
            ((freeMonad T).η.app ((freeMonad T).obj α.A)) (zs i))) := congrArg α.a h1
    _ = α.a (((freeMonad T).map α.a)
          ((freeAlgebra T ((freeMonad T).obj α.A)).toSigAlgebra.interp f fun i ↦
            ((freeMonad T).η.app ((freeMonad T).obj α.A)) (zs i))) := hassoc
    _ = α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
          ((freeMonad T).map α.a) (((freeMonad T).η.app ((freeMonad T).obj α.A)) (zs i))) := by
        rw [freeMonad_map_map_op]
    _ = α.a ((freeAlgebra T α.A).toSigAlgebra.interp f fun i ↦
          ((freeMonad T).η.app α.A) (α.a (zs i))) := by
        simp_rw [hnat]

end Papers.arxiv_2205_05392

end
