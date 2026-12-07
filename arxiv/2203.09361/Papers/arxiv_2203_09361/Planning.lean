module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.Preliminaries
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# PDDL with Derived Predicates, eKABs, and Compilation Schemes

This module formalizes Definitions 2, 3, and 4 of Borgwardt et al. (`arXiv:2203.09361`,
Section 2):
- **Definition 2**: PDDL domain descriptions with stratified derived predicates, PDDL tasks,
  ground action applicability and application, and plans.
- **Definition 3**: eKAB domain descriptions, eKAB tasks (finite object set `O`, consistent
  initial state `I`, single closed-world goal atom), DL action applicability/application, and plans.
- Explicit bit-string encodings (`↪ List Bool`) compatible with `CslibFrontier` complexity classes.
- **Definition 4**: Compilation schemes `f = (f_δ, f_o, f_i, f_g)` from eKABs to PDDL,
  polynomial/exponential size bounds, and polynomial/linear/exact plan-size preservation.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Helper Conversion Between Ground Atoms and Atoms -/

/-- Lift a ground atom to a syntactic atom with constant terms. -/
@[expose]
def GroundAtom.toAtom (a : GroundAtom) : Atom :=
  ⟨a.pred, a.args.map Term.const⟩

theorem GroundAtom.ground_toAtom (a : GroundAtom) (θ : ℕ → ℕ) :
    a.toAtom.ground θ = a := by
  cases a with
  | mk p args =>
    simp only [GroundAtom.toAtom, Atom.ground_def, List.map_map]
    congr 1
    induction args with
    | nil => rfl
    | cons x xs ih => simp [Term.eval_eq2, ih]

/-- Build an assignment updating a base function on a list of parameter variables with values. -/
@[expose]
def assignParams : List ℕ → List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], _, θ => θ
  | _, [], θ => θ
  | v :: vs, o :: os, θ => Function.update (assignParams vs os θ) v o

theorem assignParams_mem_of_mem {vs os : List ℕ} {θ : ℕ → ℕ} {O : Finset ℕ}
    (hos : ∀ o ∈ os, o ∈ O) (hθall : ∀ v, θ v ∈ O) (x : ℕ) :
    assignParams vs os θ x ∈ O := by
  induction vs generalizing os with
  | nil => exact hθall x
  | cons v vs ih =>
    cases os with
    | nil => exact hθall x
    | cons o os =>
      simp only [assignParams, Function.update_apply]
      split_ifs
      · exact hos o List.mem_cons_self
      · exact ih (fun o' ho' => hos o' (List.mem_cons_of_mem _ ho'))

/-! ### Definition 2: PDDL with Derived Predicates -/

/-- A conditional effect `(y⃗, cond, add, del)` of a PDDL action. -/
structure PDDLEffect where
  /-- Effect variables `y⃗`. -/
  vars : List ℕ
  /-- Effect condition (FO formula over `P ∪ P_der`). -/
  cond : FOFormula
  /-- Atoms added (over base predicates `P`). -/
  add : List Atom
  /-- Atoms deleted (over base predicates `P`). -/
  del : List Atom
  deriving DecidableEq, Repr

/-- A PDDL action `(x⃗, pre, eff)`. -/
structure PDDLAction where
  /-- Action parameters `x⃗`. -/
  params : List ℕ
  /-- Precondition FO formula over `P ∪ P_der`. -/
  pre : FOFormula
  /-- Finite list of conditional effects. -/
  effs : List PDDLEffect
  deriving DecidableEq, Repr

/-- **Definition 2 (Domain)** (`preliminaries.tex:151`):
A PDDL domain description `(P, P_der, A, R)` with explicit finite stratum assignment table. -/
structure PDDLDomain where
  /-- Base (action-modifiable) predicates `P`. -/
  basePreds : List PredSym
  /-- Derived predicates `P_der` (disjoint from `P`). -/
  derPreds : List PredSym
  /-- Actions `A`. -/
  actions : List PDDLAction
  /-- Stratified derived-predicate rules `R`. -/
  rules : DatalogProgram
  /-- Number of strata. -/
  numStrata : ℕ
  /-- Finite stratum lookup table for predicates. -/
  strataTable : List (PredSym × ℕ)
  deriving DecidableEq, Repr

/-- Look up the stratum assigned to a predicate in a PDDL domain (defaulting to `0`). -/
@[expose]
def PDDLDomain.stratum (Δ : PDDLDomain) (p : PredSym) : ℕ :=
  match Δ.strataTable.find? (fun entry => entry.1 == p) with
  | some (_, k) => k
  | none => 0

/-- Well-formedness of a PDDL domain description: disjoint base/derived signatures, effects
only touch base predicates, rule heads are derived predicates, and `strataTable` is a valid
stratification. -/
@[expose]
def PDDLDomain.WellFormed (Δ : PDDLDomain) : Prop :=
  (∀ p ∈ Δ.basePreds, p ∉ Δ.derPreds) ∧
  (∀ a ∈ Δ.actions, ∀ e ∈ a.effs,
    (∀ at_ ∈ e.add, at_.pred ∈ Δ.basePreds) ∧ (∀ at_ ∈ e.del, at_.pred ∈ Δ.basePreds)) ∧
  (∀ r ∈ Δ.rules, r.head.pred ∈ Δ.derPreds) ∧
  (∀ r ∈ Δ.rules, Δ.stratum r.head.pred < Δ.numStrata) ∧
  (∀ r ∈ Δ.rules, ∀ l ∈ r.body, l.pos = true → Δ.stratum l.atom.pred ≤ Δ.stratum r.head.pred) ∧
  (∀ r ∈ Δ.rules, ∀ l ∈ r.body, l.pos = false → Δ.stratum l.atom.pred < Δ.stratum r.head.pred)

/-- Extract a `Stratification` from a well-formed PDDL domain. -/
@[expose]
def PDDLDomain.toStratification (Δ : PDDLDomain) (hwf : Δ.WellFormed) :
    Stratification Δ.rules where
  numStrata := Δ.numStrata
  stratum := Δ.stratum
  head_lt := hwf.2.2.2.1
  pos_le := hwf.2.2.2.2.1
  neg_lt := hwf.2.2.2.2.2

/-- **Definition 2 (Task)** (`preliminaries.tex:174`):
A PDDL planning task `(Δ, O, I, G)`. -/
structure PDDLTask where
  /-- Domain description `Δ`. -/
  domain : PDDLDomain
  /-- Finite object set `O`. -/
  objs : List ℕ
  /-- Initial state `I`. -/
  init : State
  /-- Closed FO goal formula `G`. -/
  goal : FOFormula
  deriving DecidableEq, Repr

/-- Well-formedness of a PDDL task. -/
@[expose]
def PDDLTask.WellFormed (task : PDDLTask) : Prop :=
  task.domain.WellFormed ∧
  task.domain.rules.consts ⊆ task.objs.toFinset ∧
  task.init.adom ⊆ task.objs.toFinset ∧
  task.goal.consts ⊆ task.objs.toFinset ∧
  ∀ a ∈ task.init, a.pred ∈ task.domain.basePreds

/-- A ground PDDL action step: an action schema paired with ground parameter values. -/
structure PDDLGroundStep where
  /-- Action schema. -/
  action : PDDLAction
  /-- Instantiation of `action.params` with objects from `O`. -/
  args : List ℕ
  deriving DecidableEq, Repr

/-- The least Herbrand model `R(s)` for a PDDL task on a semantic state `s : Set GroundAtom`. -/
@[expose]
def PDDLTask.derivedModel (task : PDDLTask) (s : Set GroundAtom) : Set GroundAtom :=
  task.domain.rules.evalStrata task.domain.stratum task.objs.toFinset s task.domain.numStrata

/-- Whether a ground PDDL step `g` is applicable in semantic state `s`. -/
@[expose]
def PDDLTask.Applicable (task : PDDLTask) (s : Set GroundAtom) (g : PDDLGroundStep) : Prop :=
  g.action ∈ task.domain.actions ∧
  g.args.length = g.action.params.length ∧
  (∀ o ∈ g.args, o ∈ task.objs.toFinset) ∧
  g.action.pre.evalCW task.objs.toFinset (task.derivedModel s)
    (assignParams g.action.params g.args (fun _ => 0))

/-- Effect firing condition for a PDDL effect `e` under ground action arguments `g` and
effect-variable substitution `σ` over `O`. -/
@[expose]
def PDDLTask.EffectFires (task : PDDLTask) (s : Set GroundAtom) (g : PDDLGroundStep)
    (e : PDDLEffect) (σ : ℕ → ℕ) : Prop :=
  e ∈ g.action.effs ∧
  (∀ v ∈ e.vars, σ v ∈ task.objs.toFinset) ∧
  (∀ v, v ∉ e.vars → σ v = assignParams g.action.params g.args (fun _ => 0) v) ∧
  e.cond.evalCW task.objs.toFinset (task.derivedModel s) σ

/-- Application `s⟦g⟧` of a ground PDDL action `g` to state `s` (`preliminaries.tex:200-206`). -/
@[expose]
def PDDLTask.apply (task : PDDLTask) (s : Set GroundAtom) (g : PDDLGroundStep) :
    Set GroundAtom :=
  { α | (∃ e σ, task.EffectFires s g e σ ∧ ∃ at_ ∈ e.add, α = at_.ground σ) ∨
        (α ∈ s ∧ ∀ e σ, task.EffectFires s g e σ → ∀ at_ ∈ e.del, α ≠ at_.ground σ) }

/-- Applicability and execution of a sequence of ground PDDL steps. -/
@[expose]
def PDDLTask.Executes (task : PDDLTask) :
    Set GroundAtom → List PDDLGroundStep → Set GroundAtom → Prop
  | s, [], s' => s' = s
  | s, g :: π, s' => task.Applicable s g ∧ task.Executes (task.apply s g) π s'

/-- A PDDL plan `π` is a sequence of ground steps applicable from `I` reaching a state `s'`
with `R(s') ⊨ G`. -/
@[expose]
def PDDLTask.IsPlan (task : PDDLTask) (π : List PDDLGroundStep) : Prop :=
  ∃ s', task.Executes { a | a ∈ task.init } π s' ∧
    task.goal.evalCW task.objs.toFinset (task.derivedModel s') (fun _ => 0)

/-- Existence of a PDDL plan. -/
@[expose]
def PDDLTask.HasPlan (task : PDDLTask) : Prop :=
  ∃ π, task.IsPlan π

/-- Existence of a PDDL plan of length at most `k`. -/
@[expose]
def PDDLTask.HasBoundedPlan (task : PDDLTask) (k : ℕ) : Prop :=
  ∃ π, π.length ≤ k ∧ task.IsPlan π

/-! ### Definition 3: eKABs -/

/-- A DL conditional effect `(y⃗, cond, add, del)` of an eKAB action. -/
structure EKABEffect where
  /-- Effect variables `y⃗`. -/
  vars : List ℕ
  /-- Effect condition (ECQ over `P`). -/
  cond : ECQ
  /-- Atoms added (over `P`). -/
  add : List Atom
  /-- Atoms deleted (over `P`). -/
  del : List Atom
  deriving DecidableEq, Repr

/-- A DL action `(x⃗, pre, eff)` of an eKAB. -/
structure EKABAction where
  /-- Action parameters `x⃗`. -/
  params : List ℕ
  /-- Precondition ECQ over `P`. -/
  pre : ECQ
  /-- Finite list of DL conditional effects. -/
  effs : List EKABEffect
  deriving DecidableEq, Repr

/-- **Definition 3 (Domain)** (`preliminaries.tex:219`):
An eKAB domain description `(P, A, T)`. -/
structure EKABDomain where
  /-- Finite list of predicates `P`. -/
  preds : List PredSym
  /-- Finite list of DL actions `A`. -/
  actions : List EKABAction
  /-- Background DL TBox `T`. -/
  tbox : TBox
  deriving DecidableEq, Repr

/-- **Definition 3 (Task)** (`preliminaries.tex:233, 281, 292`):
An eKAB task `(Δ, O, I, G)` with finite object set `O`, consistent initial state `I`, and
single closed-world goal atom `g(c⃗)`. -/
structure EKABTask where
  /-- eKAB domain description `Δ`. -/
  domain : EKABDomain
  /-- Finite object set `O`. -/
  objs : List ℕ
  /-- Initial state `I` (consistent with `T`). -/
  init : State
  /-- Single closed-world goal atom `g(c⃗)`. -/
  goal : GroundAtom
  deriving DecidableEq, Repr

/-- Free variables occurring in an ECQ (including explicit UCQ free variables). -/
@[expose]
def ECQ.freeVars : ECQ → Finset ℕ
  | .atom a => a.vars
  | .ucq _ fv => fv.toFinset
  | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex v φ => φ.freeVars.erase v

/-- Well-formedness of an eKAB task: initial state is consistent with `T`, all atoms in `init`,
`goal`, and effects use predicates from `Δ.preds` with matching arities, free variables of
preconditions/conditions/effects respect action/effect parameters (`preliminaries.tex:230-231`),
and `objs` contains all active objects. -/
@[expose]
def EKABTask.WellFormed (task : EKABTask) : Prop :=
  Consistent task.init task.domain.tbox ∧
  task.init.adom ⊆ task.objs.toFinset ∧
  task.goal.args.toFinset ⊆ task.objs.toFinset ∧
  task.goal.pred ∈ task.domain.preds ∧
  task.goal.args.length = task.goal.pred.arity ∧
  (∀ a ∈ task.init, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity) ∧
  (∀ act ∈ task.domain.actions, act.pre.freeVars ⊆ act.params.toFinset ∧
    ∀ e ∈ act.effs, e.cond.freeVars ⊆ act.params.toFinset ∪ e.vars.toFinset ∧
      (∀ at_ ∈ e.add, at_.pred ∈ task.domain.preds ∧ at_.args.length = at_.pred.arity ∧
        at_.consts ⊆ task.objs.toFinset ∧ at_.vars ⊆ act.params.toFinset ∪ e.vars.toFinset) ∧
      (∀ at_ ∈ e.del, at_.pred ∈ task.domain.preds ∧ at_.args.length = at_.pred.arity ∧
        at_.consts ⊆ task.objs.toFinset ∧ at_.vars ⊆ act.params.toFinset ∪ e.vars.toFinset))

/-- A ground DL action step. -/
structure EKABGroundStep where
  /-- DL action schema. -/
  action : EKABAction
  /-- Ground parameter instantiation from `O`. -/
  args : List ℕ
  deriving DecidableEq, Repr

/-- Open-world satisfaction of a `Set GroundAtom` state by an interpretation `I`. -/
@[expose]
def Interpretation.satisfiesStateSet {Δ : Type*} (I : Interpretation Δ) (s : Set GroundAtom) :
    Prop :=
  ∀ a ∈ s, I.interp a.pred (a.args.map I.const)

/-- Consistency of a `Set GroundAtom` state with a TBox `T`. -/
@[expose]
def ConsistentSet (s : Set GroundAtom) (T : TBox) : Prop :=
  ∃ (Δ : Type) (_ : Nonempty Δ) (I : Interpretation Δ), I.satisfiesStateSet s ∧ I.satisfiesTBox T

/-- Open-world entailment of a UCQ from a `Set GroundAtom` state and TBox `T`. -/
@[expose]
def EntailsUCQSet (s : Set GroundAtom) (T : TBox) (θ : ℕ → ℕ) (uq : UCQ) : Prop :=
  ∀ (Δ : Type) (_ : Nonempty Δ) (I : Interpretation Δ),
    I.satisfiesStateSet s → I.satisfiesTBox T → uq.evalOW I θ

/-- ECQ evaluation on a `Set GroundAtom` state over finite object domain `O`. -/
@[expose]
def ECQ.evalSet (O : Finset ℕ) (s : Set GroundAtom) (T : TBox) : (ℕ → ℕ) → ECQ → Prop
  | θ, .atom a => a.ground θ ∈ s
  | θ, .ucq q _ => EntailsUCQSet s T θ q
  | θ, .not φ => ¬ φ.evalSet O s T θ
  | θ, .and φ ψ => φ.evalSet O s T θ ∧ ψ.evalSet O s T θ
  | θ, .ex v φ => ∃ o ∈ O, φ.evalSet O s T (Function.update θ v o)

theorem satisfiesStateSet_list {Δ : Type*} (I : Interpretation Δ) (s : State) :
    I.satisfiesStateSet { a | a ∈ s } ↔ I.satisfiesState s :=
  (Iff.rfl : I.satisfiesStateSet { a | a ∈ s } ↔ I.satisfiesState s)

theorem consistentSet_list (s : State) (T : TBox) :
    ConsistentSet { a | a ∈ s } T ↔ Consistent s T := Iff.rfl

theorem entailsUCQSet_list (s : State) (T : TBox) (θ : ℕ → ℕ) (uq : UCQ) :
    EntailsUCQSet { a | a ∈ s } T θ uq ↔ EntailsUCQ s T θ uq := Iff.rfl

/-- Effect firing condition for an eKAB effect `e`. -/
@[expose]
def EKABTask.EffectFires (task : EKABTask) (s : Set GroundAtom) (g : EKABGroundStep)
    (e : EKABEffect) (σ : ℕ → ℕ) : Prop :=
  e ∈ g.action.effs ∧
  (∀ v ∈ e.vars, σ v ∈ task.objs.toFinset) ∧
  (∀ v, v ∉ e.vars → σ v = assignParams g.action.params g.args (fun _ => 0) v) ∧
  e.cond.evalSet task.objs.toFinset s task.domain.tbox σ

/-- Application `s⟦g⟧` of a ground DL action `g` to state `s` (`preliminaries.tex:245-253`). -/
@[expose]
def EKABTask.apply (task : EKABTask) (s : Set GroundAtom) (g : EKABGroundStep) :
    Set GroundAtom :=
  { α | (∃ e σ, task.EffectFires s g e σ ∧ ∃ at_ ∈ e.add, α = at_.ground σ) ∨
        (α ∈ s ∧ ∀ e σ, task.EffectFires s g e σ → ∀ at_ ∈ e.del, α ≠ at_.ground σ) }

/-- Applicability of a ground DL action `g` in state `s`: precondition holds AND the resulting
state `s⟦g⟧` is consistent with `T` (`preliminaries.tex:243`). -/
@[expose]
def EKABTask.Applicable (task : EKABTask) (s : Set GroundAtom) (g : EKABGroundStep) : Prop :=
  g.action ∈ task.domain.actions ∧
  g.args.length = g.action.params.length ∧
  (∀ o ∈ g.args, o ∈ task.objs.toFinset) ∧
  g.action.pre.evalSet task.objs.toFinset s task.domain.tbox
    (assignParams g.action.params g.args (fun _ => 0)) ∧
  ConsistentSet (task.apply s g) task.domain.tbox

/-- Execution of a sequence of ground DL steps. -/
@[expose]
def EKABTask.Executes (task : EKABTask) :
    Set GroundAtom → List EKABGroundStep → Set GroundAtom → Prop
  | s, [], s' => s' = s
  | s, g :: π, s' => task.Applicable s g ∧ task.Executes (task.apply s g) π s'

/-- An eKAB plan `π` is applicable from `I` and reaches a state containing the goal atom `G`. -/
@[expose]
def EKABTask.IsPlan (task : EKABTask) (π : List EKABGroundStep) : Prop :=
  ∃ s', task.Executes { a | a ∈ task.init } π s' ∧ task.goal ∈ s'

/-- Existence of an eKAB plan. -/
@[expose]
def EKABTask.HasPlan (task : EKABTask) : Prop :=
  ∃ π, task.IsPlan π

/-- Existence of an eKAB plan of length at most `k`. -/
@[expose]
def EKABTask.HasBoundedPlan (task : EKABTask) (k : ℕ) : Prop :=
  ∃ π, π.length ≤ k ∧ task.IsPlan π

/-! ### Bit-String Encodings into `List Bool` -/

/-- Helper to package an injective function into a `Function.Embedding`. -/
@[expose]
def mkEnc {α : Type*} (f : α → List Bool) (hf : Function.Injective f) : α ↪ List Bool :=
  ⟨f, hf⟩

/-- Encoding of `PredSym` as a pair of natural numbers. -/
@[expose]
def encPredSym : PredSym ↪ List Bool :=
  mkEnc (fun p => encPair encNat encNat (p.id, p.arity)) fun a b h => by
    have h' := (encPair encNat encNat).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Encoding of `Term`. -/
@[expose]
def encTerm : Term ↪ List Bool :=
  mkEnc (fun
    | .var v => false :: encNat v
    | .const c => true :: encNat c) fun a b h => by
    cases a <;> cases b
    · simp only [List.cons.injEq, true_and] at h
      exact congrArg Term.var (encNat.injective h)
    · simp at h
    · simp at h
    · simp only [List.cons.injEq, true_and] at h
      exact congrArg Term.const (encNat.injective h)

/-- Encoding of `Atom`. -/
@[expose]
def encAtom : Atom ↪ List Bool :=
  mkEnc (fun a => encPair encPredSym (encList encTerm) (a.pred, a.args)) fun a b h => by
    have h' := (encPair encPredSym (encList encTerm)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Encoding of `GroundAtom`. -/
@[expose]
def encGroundAtom : GroundAtom ↪ List Bool :=
  mkEnc (fun a => encPair encPredSym (encList encNat) (a.pred, a.args)) fun a b h => by
    have h' := (encPair encPredSym (encList encNat)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Encoding of `State`. -/
@[expose]
def encState : State ↪ List Bool :=
  encList encGroundAtom

/-- Prefix-tagged serializer for `FOFormula`. -/
@[expose]
def serializeFO : FOFormula → List Bool
  | .top => [false, false, false, false]
  | .bot => [false, false, false, true]
  | .atom a => false :: false :: true :: false :: encAtom a
  | .eq t₁ t₂ => false :: false :: true :: true :: encPair encTerm encTerm (t₁, t₂)
  | .not φ => false :: true :: false :: false :: serializeFO φ
  | .and φ ψ => false :: true :: false :: true :: (frame (serializeFO φ) ++ serializeFO ψ)
  | .or φ ψ => false :: true :: true :: false :: (frame (serializeFO φ) ++ serializeFO ψ)
  | .ex v φ => false :: true :: true :: true :: (frame (encNat v) ++ serializeFO φ)
  | .all v φ => true :: false :: false :: false :: (frame (encNat v) ++ serializeFO φ)

theorem serializeFO_injective : Function.Injective serializeFO := by
  intro φ
  induction φ with
  | top => intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq,
      Bool.false_eq_true, and_false, false_and] at h; rfl
  | bot => intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h; rfl
  | atom a =>
    intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    exact congrArg FOFormula.atom (encAtom.injective h)
  | eq t₁ t₂ =>
    intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := (encPair encTerm encTerm).injective h
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]
  | not φ ih =>
    intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    exact congrArg FOFormula.not (ih h)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := frame_append_inj h
    rw [ih₁ h'.1, ih₂ h'.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := frame_append_inj h
    rw [ih₁ h'.1, ih₂ h'.2]
  | ex v φ ih =>
    intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := frame_append_inj h
    rw [encNat.injective h'.1, ih h'.2]
  | all v φ ih =>
    intro ψ h; cases ψ <;> simp only [serializeFO, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := frame_append_inj h
    rw [encNat.injective h'.1, ih h'.2]

/-- Encoding of `FOFormula`. -/
@[expose]
def encFOFormula : FOFormula ↪ List Bool :=
  mkEnc serializeFO serializeFO_injective

/-- Encoding of `Literal`. -/
@[expose]
def encLiteral : Literal ↪ List Bool :=
  mkEnc (fun l => encPair encBool encAtom (l.pos, l.atom)) fun a b h => by
    have h' := (encPair encBool encAtom).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Encoding of `DatalogRule`. -/
@[expose]
def encDatalogRule : DatalogRule ↪ List Bool :=
  mkEnc (fun r => encPair encAtom (encList encLiteral) (r.head, r.body)) fun a b h => by
    have h' := (encPair encAtom (encList encLiteral)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Encoding of `DatalogProgram`. -/
@[expose]
def encDatalogProgram : DatalogProgram ↪ List Bool :=
  encList encDatalogRule

/-- Encoding of `PDDLEffect`. -/
@[expose]
def encPDDLEffect : PDDLEffect ↪ List Bool :=
  mkEnc (fun e =>
    encPair (encList encNat)
      (encPair encFOFormula (encPair (encList encAtom) (encList encAtom)))
      (e.vars, (e.cond, (e.add, e.del)))) fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair encFOFormula (encPair (encList encAtom) (encList encAtom)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-- Encoding of `PDDLAction`. -/
@[expose]
def encPDDLAction : PDDLAction ↪ List Bool :=
  mkEnc (fun a =>
    encPair (encList encNat) (encPair encFOFormula (encList encPDDLEffect))
      (a.params, (a.pre, a.effs))) fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair encFOFormula (encList encPDDLEffect))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]

/-- Encoding of `PDDLDomain`. -/
@[expose]
def encPDDLDomain : PDDLDomain ↪ List Bool :=
  mkEnc (fun d =>
    encPair (encList encPredSym)
      (encPair (encList encPredSym)
        (encPair (encList encPDDLAction)
          (encPair encDatalogProgram
            (encPair encNat (encList (encPair encPredSym encNat))))))
      (d.basePreds, (d.derPreds, (d.actions, (d.rules, (d.numStrata, d.strataTable))))))
    fun a b h => by
      have h' := (encPair (encList encPredSym)
        (encPair (encList encPredSym)
          (encPair (encList encPDDLAction)
            (encPair encDatalogProgram
              (encPair encNat (encList (encPair encPredSym encNat))))))).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2]

/-- Encoding of `PDDLTask`. -/
@[expose]
def encPDDLTask : PDDLTask ↪ List Bool :=
  mkEnc (fun t =>
    encPair encPDDLDomain (encPair (encList encNat) (encPair encState encFOFormula))
      (t.domain, (t.objs, (t.init, t.goal)))) fun a b h => by
    have h' := (encPair encPDDLDomain
      (encPair (encList encNat) (encPair encState encFOFormula))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-- Serializer for `CQAtom`. -/
@[expose]
def serializeCQAtom : CQAtom → List Bool
  | .top t => false :: false :: encTerm t
  | .bot t => false :: true :: encTerm t
  | .concept c t => true :: false :: encPair encNat encTerm (c, t)
  | .role r t₁ t₂ => true :: true :: encPair encNat (encPair encTerm encTerm) (r, (t₁, t₂))

theorem serializeCQAtom_injective : Function.Injective serializeCQAtom := by
  intro a b h
  cases a <;> cases b <;>
    simp only [serializeCQAtom, List.cons.injEq, true_and,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
  · exact congrArg CQAtom.top (encTerm.injective h)
  · exact congrArg CQAtom.bot (encTerm.injective h)
  · have h' := (encPair encNat encTerm).injective h
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]
  · have h' := (encPair encNat (encPair encTerm encTerm)).injective h
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]

/-- Encoding of `CQAtom`. -/
@[expose]
def encCQAtom : CQAtom ↪ List Bool :=
  mkEnc serializeCQAtom serializeCQAtom_injective

/-- Encoding of `CQ`. -/
@[expose]
def encCQ : CQ ↪ List Bool :=
  mkEnc (fun q => encPair (encList encNat) (encList encCQAtom) (q.exVars, q.atoms)) fun a b h => by
    have h' := (encPair (encList encNat) (encList encCQAtom)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

/-- Encoding of `UCQ`. -/
@[expose]
def encUCQ : UCQ ↪ List Bool :=
  encList encCQ

/-- Prefix-tagged serializer for `ECQ`. -/
@[expose]
def serializeECQ : ECQ → List Bool
  | .atom a => false :: false :: false :: encAtom a
  | .ucq q fv => false :: false :: true :: encPair encUCQ (encList encNat) (q, fv)
  | .not φ => false :: true :: false :: serializeECQ φ
  | .and φ ψ => false :: true :: true :: (frame (serializeECQ φ) ++ serializeECQ ψ)
  | .ex v φ => true :: false :: false :: (frame (encNat v) ++ serializeECQ φ)

theorem serializeECQ_injective : Function.Injective serializeECQ := by
  intro φ
  induction φ with
  | atom a =>
    intro ψ h; cases ψ <;>
      simp only [serializeECQ, List.cons.injEq, true_and,
        Bool.false_eq_true, and_false, false_and] at h
    exact congrArg ECQ.atom (encAtom.injective h)
  | ucq q fv =>
    intro ψ h; cases ψ <;>
      simp only [serializeECQ, List.cons.injEq, true_and,
        Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := (encPair encUCQ (encList encNat)).injective h
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]
  | not φ ih =>
    intro ψ h; cases ψ <;>
      simp only [serializeECQ, List.cons.injEq, true_and,
        Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    exact congrArg ECQ.not (ih h)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h; cases ψ <;>
      simp only [serializeECQ, List.cons.injEq, true_and,
        Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := frame_append_inj h
    rw [ih₁ h'.1, ih₂ h'.2]
  | ex v φ ih =>
    intro ψ h; cases ψ <;>
      simp only [serializeECQ, List.cons.injEq, true_and,
        Bool.false_eq_true, Bool.true_eq_false, and_false, false_and] at h
    have h' := frame_append_inj h
    rw [encNat.injective h'.1, ih h'.2]

/-- Encoding of `ECQ`. -/
@[expose]
def encECQ : ECQ ↪ List Bool :=
  mkEnc serializeECQ serializeECQ_injective

/-- Encoding of `EKABEffect`. -/
@[expose]
def encEKABEffect : EKABEffect ↪ List Bool :=
  mkEnc (fun e =>
    encPair (encList encNat)
      (encPair encECQ (encPair (encList encAtom) (encList encAtom)))
      (e.vars, (e.cond, (e.add, e.del)))) fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair encECQ (encPair (encList encAtom) (encList encAtom)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-- Encoding of `EKABAction`. -/
@[expose]
def encEKABAction : EKABAction ↪ List Bool :=
  mkEnc (fun a =>
    encPair (encList encNat) (encPair encECQ (encList encEKABEffect))
      (a.params, (a.pre, a.effs))) fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair encECQ (encList encEKABEffect))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]

/-- Encoding of `EKABDomain`. -/
@[expose]
def encEKABDomain : EKABDomain ↪ List Bool :=
  mkEnc (fun d =>
    encPair (encList encPredSym) (encPair (encList encEKABAction) (encList encFOFormula))
      (d.preds, (d.actions, d.tbox))) fun a b h => by
    have h' := (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]

/-- Encoding of `EKABTask`. -/
@[expose]
def encEKABTask : EKABTask ↪ List Bool :=
  mkEnc (fun t =>
    encPair encEKABDomain (encPair (encList encNat) (encPair encState encGroundAtom))
      (t.domain, (t.objs, (t.init, t.goal)))) fun a b h => by
    have h' := (encPair encEKABDomain
      (encPair (encList encNat) (encPair encState encGroundAtom))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-! ### Definition 4: Compilation Schemes -/

/-- **Definition 4** (`def:poly-rewr`, `preliminaries.tex:303`):
A compilation scheme `f = (f_δ, f_o, f_i, f_g)` from a class `Class` of eKAB domains to PDDL
with derived predicates. -/
structure CompilationScheme (Class : Set EKABDomain) where
  /-- Domain translation `f_δ`. -/
  fδ : EKABDomain → PDDLDomain
  /-- Additional objects `f_o`. -/
  fo : EKABDomain → List ℕ
  /-- Initial-state translation `f_i`. -/
  fi : List ℕ × State → State
  /-- Goal translation `f_g`. -/
  fg : List ℕ × GroundAtom → FOFormula
  /-- Induced PDDL task is well-formed on well-formed tasks in `Class`. -/
  wf_preserved : ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    (PDDLTask.mk (fδ task.domain) (task.objs ++ fo task.domain) (fi (task.objs, task.init))
      (fg (task.objs, task.goal))).WellFormed
  /-- Condition (A): plan existence equivalence. -/
  plan_iff : ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    (task.HasPlan ↔
      (PDDLTask.mk (fδ task.domain) (task.objs ++ fo task.domain) (fi (task.objs, task.init))
        (fg (task.objs, task.goal))).HasPlan)
  /-- Condition (B1): `f_i` is polynomial-time computable. -/
  fi_poly : ComputableInPolyTime fi (encPair (encList encNat) encState) encState
  /-- Condition (B2): `f_g` is polynomial-time computable. -/
  fg_poly : ComputableInPolyTime fg (encPair (encList encNat) encGroundAtom) encFOFormula

/-- Induced task transformation `F(task)` of a compilation scheme. -/
@[expose]
def CompilationScheme.compile {Class : Set EKABDomain} (f : CompilationScheme Class)
    (task : EKABTask) : PDDLTask :=
  ⟨f.fδ task.domain, task.objs ++ f.fo task.domain,
    f.fi (task.objs, task.init), f.fg (task.objs, task.goal)⟩

/-- A compilation scheme is **polynomial** if `‖f_δ(Δ)‖` and `‖f_o(Δ)‖` are bounded polynomially
in `‖Δ‖` (`preliminaries.tex:312`). -/
@[expose]
def CompilationScheme.IsPolynomial {Class : Set EKABDomain} (f : CompilationScheme Class) : Prop :=
  ∃ c d : ℕ, ∀ Δ ∈ Class, (encPDDLDomain (f.fδ Δ)).length + (encList encNat (f.fo Δ)).length ≤
      c * ((encEKABDomain Δ).length + 1) ^ d

/-- A compilation scheme is **exponential** if `‖f_δ(Δ)‖` and `‖f_o(Δ)‖` are bounded exponentially
in `‖Δ‖` (`preliminaries.tex:312`). -/
@[expose]
def CompilationScheme.IsExponential {Class : Set EKABDomain} (f : CompilationScheme Class) : Prop :=
  ∃ c d : ℕ, ∀ Δ ∈ Class, (encPDDLDomain (f.fδ Δ)).length + (encList encNat (f.fo Δ)).length ≤
      2 ^ (c * ((encEKABDomain Δ).length + 1) ^ d)

/-- A compilation scheme **preserves plan size polynomially** (`preliminaries.tex:314`). -/
@[expose]
def CompilationScheme.PreservesPlanSizePoly {Class : Set EKABDomain}
    (f : CompilationScheme Class) : Prop :=
  ∃ c n k : ℕ, 0 < c ∧ 0 < n ∧ ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    ∀ π, task.IsPlan π → ∃ π', (f.compile task).IsPlan π' ∧ π'.length ≤ c * π.length ^ n + k

/-- A compilation scheme **preserves plan size linearly** (`n = 1`, `preliminaries.tex:314`). -/
@[expose]
def CompilationScheme.PreservesPlanSizeLinear {Class : Set EKABDomain}
    (f : CompilationScheme Class) : Prop :=
  ∃ c k : ℕ, 0 < c ∧ ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    ∀ π, task.IsPlan π → ∃ π', (f.compile task).IsPlan π' ∧ π'.length ≤ c * π.length + k

/-- A compilation scheme **preserves plan size exactly** (`c = 1, n = 1`,
`preliminaries.tex:314`). -/
@[expose]
def CompilationScheme.PreservesPlanSizeExact {Class : Set EKABDomain}
    (f : CompilationScheme Class) : Prop :=
  ∃ k : ℕ, ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    ∀ π, task.IsPlan π → ∃ π', (f.compile task).IsPlan π' ∧ π'.length ≤ π.length + k

theorem CompilationScheme.PreservesPlanSizeExact.linear {Class : Set EKABDomain}
    {f : CompilationScheme Class} (h : f.PreservesPlanSizeExact) :
    f.PreservesPlanSizeLinear := by
  obtain ⟨k, hk⟩ := h
  exact ⟨1, k, Nat.one_pos, fun task hwf hC π hπ => by
    obtain ⟨π', hπ', hlen⟩ := hk task hwf hC π hπ
    exact ⟨π', hπ', by simpa only [one_mul] using hlen⟩⟩

theorem CompilationScheme.PreservesPlanSizeLinear.poly {Class : Set EKABDomain}
    {f : CompilationScheme Class} (h : f.PreservesPlanSizeLinear) :
    f.PreservesPlanSizePoly := by
  obtain ⟨c, k, hc, hk⟩ := h
  exact ⟨c, 1, k, hc, Nat.one_pos, fun task hwf hC π hπ => by
    obtain ⟨π', hπ', hlen⟩ := hk task hwf hC π hπ
    exact ⟨π', hπ', by simpa only [pow_one] using hlen⟩⟩

theorem assignParams_eq2 :
    ∀ (x : List ℕ) (x_1 : ℕ → ℕ), (x = [] → False) → assignParams x [] x_1 = x_1 :=
  assignParams.eq_2

theorem CompilationScheme.compile_def {Class : Set EKABDomain} (f : CompilationScheme Class)
    (task : EKABTask) :
    CompilationScheme.compile f task = (
  ⟨f.fδ task.domain, task.objs ++ f.fo task.domain,
    f.fi (task.objs, task.init), f.fg (task.objs, task.goal)⟩
  ) := rfl

theorem ECQ.evalSet_eq1 (O : Finset ℕ) (s : Set GroundAtom) (T : TBox) (x : ℕ → ℕ) (a : Atom) :
    ECQ.evalSet O s T x (ECQ.atom a) = (Atom.ground x a ∈ s) := rfl

theorem ECQ.evalSet_eq2 (O : Finset ℕ) (s : Set GroundAtom) (T : TBox) (x : ℕ → ℕ) (q : UCQ)
    (freeVars : List ℕ) :
    ECQ.evalSet O s T x (ECQ.ucq q freeVars) = EntailsUCQSet s T x q := rfl

theorem ECQ.evalSet_eq3 (O : Finset ℕ) (s : Set GroundAtom) (T : TBox) (x : ℕ → ℕ) (φ : ECQ) :
    ECQ.evalSet O s T x φ.not = ¬ECQ.evalSet O s T x φ := rfl

theorem ECQ.evalSet_eq4 (O : Finset ℕ) (s : Set GroundAtom) (T : TBox) (x : ℕ → ℕ) (φ ψ : ECQ) :
    ECQ.evalSet O s T x (φ.and ψ) = (ECQ.evalSet O s T x φ ∧ ECQ.evalSet O s T x ψ) := rfl

theorem ECQ.evalSet_eq5 (O : Finset ℕ) (s : Set GroundAtom) (T : TBox) (x : ℕ → ℕ) (v : ℕ)
    (φ : ECQ) :
    ECQ.evalSet O s T x (ECQ.ex v φ) =
        ∃ o ∈ O, ECQ.evalSet O s T (Function.update x v o) φ :=
  rfl

theorem ECQ.freeVars_eq1 (a : Atom) :
    (ECQ.atom a).freeVars = a.vars := rfl

theorem ECQ.freeVars_eq2 (q : UCQ) (fv : List ℕ) :
    (ECQ.ucq q fv).freeVars = fv.toFinset := rfl

theorem ECQ.freeVars_eq3 (φ : ECQ) :
    φ.not.freeVars = φ.freeVars := rfl

theorem ECQ.freeVars_eq4 (φ ψ : ECQ) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl

theorem ECQ.freeVars_eq5 (v : ℕ) (φ : ECQ) :
    (ECQ.ex v φ).freeVars = φ.freeVars.erase v := rfl

theorem EKABTask.EffectFires_def (task : EKABTask) (s : Set GroundAtom) (g : EKABGroundStep)
    (e : EKABEffect) (σ : ℕ → ℕ) :
    EKABTask.EffectFires task s g e σ = (
  e ∈ g.action.effs ∧
  (∀ v ∈ e.vars, σ v ∈ task.objs.toFinset) ∧
  (∀ v, v ∉ e.vars → σ v = assignParams g.action.params g.args (fun _ => 0) v) ∧
  e.cond.evalSet task.objs.toFinset s task.domain.tbox σ
  ) := rfl

theorem EKABTask.Executes_eq1 (task : EKABTask) (x x_1 : Set GroundAtom) :
    task.Executes x [] x_1 = (x_1 = x) := rfl

theorem EKABTask.Executes_eq2 (task : EKABTask) (x x_1 : Set GroundAtom) (g : EKABGroundStep)
    (π : List EKABGroundStep) :
    task.Executes x (g :: π) x_1 =
        (task.Applicable x g ∧ task.Executes (task.apply x g) π x_1) :=
  rfl

theorem EKABTask.WellFormed_def (task : EKABTask) :
    EKABTask.WellFormed task = (
  Consistent task.init task.domain.tbox ∧
  task.init.adom ⊆ task.objs.toFinset ∧
  task.goal.args.toFinset ⊆ task.objs.toFinset ∧
  task.goal.pred ∈ task.domain.preds ∧
  task.goal.args.length = task.goal.pred.arity ∧
  (∀ a ∈ task.init, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity) ∧
  (∀ act ∈ task.domain.actions, act.pre.freeVars ⊆ act.params.toFinset ∧
    ∀ e ∈ act.effs, e.cond.freeVars ⊆ act.params.toFinset ∪ e.vars.toFinset ∧
      (∀ at_ ∈ e.add, at_.pred ∈ task.domain.preds ∧ at_.args.length = at_.pred.arity ∧
        at_.consts ⊆ task.objs.toFinset ∧ at_.vars ⊆ act.params.toFinset ∪ e.vars.toFinset) ∧
      (∀ at_ ∈ e.del, at_.pred ∈ task.domain.preds ∧ at_.args.length = at_.pred.arity ∧
        at_.consts ⊆ task.objs.toFinset ∧ at_.vars ⊆ act.params.toFinset ∪ e.vars.toFinset))
  ) := rfl

theorem EKABTask.apply_def (task : EKABTask) (s : Set GroundAtom) (g : EKABGroundStep) :
    EKABTask.apply task s g = (
  { α | (∃ e σ, task.EffectFires s g e σ ∧ ∃ at_ ∈ e.add, α = at_.ground σ) ∨
        (α ∈ s ∧ ∀ e σ, task.EffectFires s g e σ → ∀ at_ ∈ e.del, α ≠ at_.ground σ) }
  ) := rfl

theorem GroundAtom.toAtom_def (a : GroundAtom) :
    GroundAtom.toAtom a = ⟨a.pred, a.args.map Term.const⟩ := rfl

theorem PDDLDomain.WellFormed_def (Δ : PDDLDomain) :
    PDDLDomain.WellFormed Δ = (
  (∀ p ∈ Δ.basePreds, p ∉ Δ.derPreds) ∧
  (∀ a ∈ Δ.actions, ∀ e ∈ a.effs,
    (∀ at_ ∈ e.add, at_.pred ∈ Δ.basePreds) ∧ (∀ at_ ∈ e.del, at_.pred ∈ Δ.basePreds)) ∧
  (∀ r ∈ Δ.rules, r.head.pred ∈ Δ.derPreds) ∧
  (∀ r ∈ Δ.rules, Δ.stratum r.head.pred < Δ.numStrata) ∧
  (∀ r ∈ Δ.rules, ∀ l ∈ r.body, l.pos = true → Δ.stratum l.atom.pred ≤ Δ.stratum r.head.pred) ∧
  (∀ r ∈ Δ.rules, ∀ l ∈ r.body, l.pos = false → Δ.stratum l.atom.pred < Δ.stratum r.head.pred)
) := rfl

theorem PDDLDomain.stratum_def (Δ : PDDLDomain) (p : PredSym) :
    PDDLDomain.stratum Δ p = (
  match Δ.strataTable.find? (fun entry => entry.1 == p) with
  | some (_, k) => k
  | none => 0
  ) := rfl

theorem PDDLTask.Applicable_def (task : PDDLTask) (s : Set GroundAtom) (g : PDDLGroundStep) :
    PDDLTask.Applicable task s g = (
  g.action ∈ task.domain.actions ∧
  g.args.length = g.action.params.length ∧
  (∀ o ∈ g.args, o ∈ task.objs.toFinset) ∧
  g.action.pre.evalCW task.objs.toFinset (task.derivedModel s)
    (assignParams g.action.params g.args (fun _ => 0))
  ) := rfl

theorem PDDLTask.EffectFires_def (task : PDDLTask) (s : Set GroundAtom) (g : PDDLGroundStep)
    (e : PDDLEffect) (σ : ℕ → ℕ) :
    PDDLTask.EffectFires task s g e σ = (
  e ∈ g.action.effs ∧
  (∀ v ∈ e.vars, σ v ∈ task.objs.toFinset) ∧
  (∀ v, v ∉ e.vars → σ v = assignParams g.action.params g.args (fun _ => 0) v) ∧
  e.cond.evalCW task.objs.toFinset (task.derivedModel s) σ
  ) := rfl

theorem PDDLTask.Executes_eq1 (task : PDDLTask) (x x_1 : Set GroundAtom) :
    task.Executes x [] x_1 = (x_1 = x) := rfl

theorem PDDLTask.Executes_eq2 (task : PDDLTask) (x x_1 : Set GroundAtom) (g : PDDLGroundStep)
    (π : List PDDLGroundStep) :
    task.Executes x (g :: π) x_1 =
        (task.Applicable x g ∧ task.Executes (task.apply x g) π x_1) :=
  rfl

theorem PDDLTask.IsPlan_def (task : PDDLTask) (π : List PDDLGroundStep) :
    PDDLTask.IsPlan task π = (
  ∃ s', task.Executes { a | a ∈ task.init } π s' ∧
    task.goal.evalCW task.objs.toFinset (task.derivedModel s') (fun _ => 0)
  ) := rfl

theorem PDDLTask.WellFormed_def (task : PDDLTask) :
    PDDLTask.WellFormed task = (
  task.domain.WellFormed ∧
  task.domain.rules.consts ⊆ task.objs.toFinset ∧
  task.init.adom ⊆ task.objs.toFinset ∧
  task.goal.consts ⊆ task.objs.toFinset ∧
  ∀ a ∈ task.init, a.pred ∈ task.domain.basePreds
  ) := rfl

theorem PDDLTask.apply_def (task : PDDLTask) (s : Set GroundAtom) (g : PDDLGroundStep) :
    PDDLTask.apply task s g = (
  { α | (∃ e σ, task.EffectFires s g e σ ∧ ∃ at_ ∈ e.add, α = at_.ground σ) ∨
        (α ∈ s ∧ ∀ e σ, task.EffectFires s g e σ → ∀ at_ ∈ e.del, α ≠ at_.ground σ) }
  ) := rfl

theorem PDDLTask.derivedModel_def (task : PDDLTask) (s : Set GroundAtom) :
    PDDLTask.derivedModel task s = (
  task.domain.rules.evalStrata task.domain.stratum task.objs.toFinset s task.domain.numStrata
  ) := rfl

theorem assignParams_eq1 (x : List ℕ) (x_1 : ℕ → ℕ) :
    assignParams [] x x_1 = x_1 := rfl

theorem assignParams_eq3 (x : ℕ → ℕ) (v : ℕ) (vs : List ℕ) (o : ℕ) (os : List ℕ) :
    assignParams (v :: vs) (o :: os) x = Function.update (assignParams vs os x) v o := rfl

theorem encCQ_def :
    encCQ = (
  mkEnc (fun q => encPair (encList encNat) (encList encCQAtom) (q.exVars, q.atoms)) fun a b h => by
    have h' := (encPair (encList encNat) (encList encCQAtom)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]
) := rfl

theorem encCQAtom_def : encCQAtom = mkEnc serializeCQAtom serializeCQAtom_injective := rfl

theorem encDatalogProgram_def : encDatalogProgram = encList encDatalogRule := rfl

theorem encECQ_def : encECQ = mkEnc serializeECQ serializeECQ_injective := rfl

theorem encEKABAction_def :
    encEKABAction = (
  mkEnc (fun a =>
    encPair (encList encNat) (encPair encECQ (encList encEKABEffect))
      (a.params, (a.pre, a.effs))) fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair encECQ (encList encEKABEffect))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]
) := rfl

theorem encEKABDomain_def :
    encEKABDomain = (
  mkEnc (fun d =>
    encPair (encList encPredSym) (encPair (encList encEKABAction) (encList encFOFormula))
      (d.preds, (d.actions, d.tbox))) fun a b h => by
    have h' := (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]
) := rfl

theorem encEKABEffect_def :
    encEKABEffect = (
  mkEnc (fun e =>
    encPair (encList encNat)
      (encPair encECQ (encPair (encList encAtom) (encList encAtom)))
      (e.vars, (e.cond, (e.add, e.del)))) fun a b h => by
    have h' := (encPair (encList encNat)
      (encPair encECQ (encPair (encList encAtom) (encList encAtom)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]
) := rfl

theorem encEKABTask_def :
    encEKABTask = (
  mkEnc (fun t =>
    encPair encEKABDomain (encPair (encList encNat) (encPair encState encGroundAtom))
      (t.domain, (t.objs, (t.init, t.goal)))) fun a b h => by
    have h' := (encPair encEKABDomain
      (encPair (encList encNat) (encPair encState encGroundAtom))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]
) := rfl

theorem encFOFormula_def : encFOFormula = mkEnc serializeFO serializeFO_injective := rfl

theorem encState_def : encState = encList encGroundAtom := rfl

theorem encTerm_def :
    encTerm = (
  mkEnc (fun
    | .var v => false :: encNat v
    | .const c => true :: encNat c) fun a b h => by
    cases a <;> cases b
    · simp only [List.cons.injEq, true_and] at h
      exact congrArg Term.var (encNat.injective h)
    · simp at h
    · simp at h
    · simp only [List.cons.injEq, true_and] at h
      exact congrArg Term.const (encNat.injective h)
) := rfl

theorem encUCQ_def : encUCQ = encList encCQ := rfl

theorem mkEnc_def {α : Type*} (f : α → List Bool) (hf : Function.Injective f) :
    mkEnc f hf = ⟨f, hf⟩ := rfl

theorem serializeCQAtom_eq1 (t : Term) :
    serializeCQAtom (CQAtom.top t) = false :: false :: encTerm t := rfl

theorem serializeCQAtom_eq2 (t : Term) :
    serializeCQAtom (CQAtom.bot t) = false :: true :: encTerm t := rfl

theorem serializeCQAtom_eq3 (c : ℕ) (t : Term) :
    serializeCQAtom (CQAtom.concept c t) =
        true :: false :: (encPair encNat encTerm) (c, t) :=
  rfl

theorem serializeCQAtom_eq4 (r : ℕ) (t₁ t₂ : Term) :
    serializeCQAtom (CQAtom.role r t₁ t₂) =
        true :: true :: (encPair encNat (encPair encTerm encTerm)) (r, t₁, t₂) :=
  rfl

theorem serializeECQ_eq1 (a : Atom) :
    serializeECQ (ECQ.atom a) = false :: false :: false :: encAtom a := rfl

theorem serializeECQ_eq2 (q : UCQ) (fv : List ℕ) :
    serializeECQ (ECQ.ucq q fv) =
        false :: false :: true :: (encPair encUCQ (encList encNat)) (q, fv) :=
  rfl

theorem serializeECQ_eq3 (φ : ECQ) :
    serializeECQ φ.not = false :: true :: false :: serializeECQ φ := rfl

theorem serializeECQ_eq4 (φ ψ : ECQ) :
    serializeECQ (φ.and ψ) =
        false :: true :: true :: (frame (serializeECQ φ) ++ serializeECQ ψ) :=
  rfl

theorem serializeECQ_eq5 (v : ℕ) (φ : ECQ) :
    serializeECQ (ECQ.ex v φ) =
        true :: false :: false :: (frame (encNat v) ++ serializeECQ φ) :=
  rfl

theorem serializeFO_eq1 :
    serializeFO FOFormula.top = [false, false, false, false] := rfl

theorem serializeFO_eq2 :
    serializeFO FOFormula.bot = [false, false, false, true] := rfl

theorem serializeFO_eq3 (a : Atom) :
    serializeFO (FOFormula.atom a) = false :: false :: true :: false :: encAtom a := rfl

theorem serializeFO_eq4 (t₁ t₂ : Term) :
    serializeFO (FOFormula.eq t₁ t₂) =
        false :: false :: true :: true :: (encPair encTerm encTerm) (t₁, t₂) :=
  rfl

theorem serializeFO_eq5 (φ : FOFormula) :
    serializeFO φ.not = false :: true :: false :: false :: serializeFO φ := rfl

theorem serializeFO_eq6 (φ ψ : FOFormula) :
    serializeFO (φ.and ψ) =
        false :: true :: false :: true :: (frame (serializeFO φ) ++ serializeFO ψ) :=
  rfl

theorem serializeFO_eq7 (φ ψ : FOFormula) :
    serializeFO (φ.or ψ) =
        false :: true :: true :: false :: (frame (serializeFO φ) ++ serializeFO ψ) :=
  rfl

theorem serializeFO_eq8 (v : ℕ) (φ : FOFormula) :
    serializeFO (FOFormula.ex v φ) =
        false :: true :: true :: true :: (frame (encNat v) ++ serializeFO φ) :=
  rfl

theorem serializeFO_eq9 (v : ℕ) (φ : FOFormula) :
    serializeFO (FOFormula.all v φ) =
        true :: false :: false :: false :: (frame (encNat v) ++ serializeFO φ) :=
  rfl

/-! ### Full FO-Rule PDDL with Derived Predicates (Definition 2, `preliminaries.tex:151-192`) -/

/-- A PDDL derived-predicate rule `P(x⃗) ← φ(x⃗)` with arbitrary FO formula body `φ`
(`preliminaries.tex:169-170`). -/
structure PDDLFORule where
  /-- Head derived predicate `P ∈ P_der`. -/
  headPred : PredSym
  /-- Distinct head parameter variables `x⃗` of length `headPred.arity`. -/
  headVars : List ℕ
  /-- Rule body FO formula `φ(x⃗)` over `P ∪ P_der` with free variables in `x⃗`. -/
  body : FOFormula
  deriving DecidableEq, Repr

/-- Constants occurring in a `PDDLFORule`. -/
@[expose]
def PDDLFORule.consts (r : PDDLFORule) : Finset ℕ :=
  r.body.consts

/-- **Definition 2 (Full FO-Rule PDDL Domain)** (`preliminaries.tex:151-173`):
A PDDL domain description `(P, P_der, A, R)` whose derived-predicate rules `R` have arbitrary
stratified FO bodies (under NNF polarity). -/
structure PDDLFODomain where
  /-- Base (action-modifiable) predicates `P`. -/
  basePreds : List PredSym
  /-- Derived predicates `P_der` (disjoint from `P`). -/
  derPreds : List PredSym
  /-- Actions `A`. -/
  actions : List PDDLAction
  /-- Stratified FO-body derived-predicate rules `R`. -/
  rules : List PDDLFORule
  /-- Number of strata. -/
  numStrata : ℕ
  /-- Finite stratum lookup table for predicates. -/
  strataTable : List (PredSym × ℕ)
  deriving DecidableEq, Repr

/-- Look up the stratum assigned to a predicate in a `PDDLFODomain` (defaulting to `0`). -/
@[expose]
def PDDLFODomain.stratum (Δ : PDDLFODomain) (p : PredSym) : ℕ :=
  match Δ.strataTable.find? (fun entry => entry.1 == p) with
  | some (_, k) => k
  | none => 0

/-- Well-formedness and NNF stratification of a `PDDLFODomain` (`preliminaries.tex:154-173`). -/
@[expose]
def PDDLFODomain.WellFormed (Δ : PDDLFODomain) : Prop :=
  (∀ p ∈ Δ.basePreds, p ∉ Δ.derPreds) ∧
  (∀ a ∈ Δ.actions, ∀ e ∈ a.effs,
    (∀ at_ ∈ e.add, at_.pred ∈ Δ.basePreds) ∧ (∀ at_ ∈ e.del, at_.pred ∈ Δ.basePreds)) ∧
  (∀ r ∈ Δ.rules,
    r.headPred ∈ Δ.derPreds ∧
    r.headVars.length = r.headPred.arity ∧
    r.headVars.Nodup ∧
    r.body.freeVars ⊆ r.headVars.toFinset ∧
    r.body.preds ⊆ (Δ.basePreds ++ Δ.derPreds).toFinset ∧
    Δ.stratum r.headPred < Δ.numStrata ∧
    ∀ qb ∈ r.body.nnfPredOccs true,
      if qb.2 then Δ.stratum qb.1 ≤ Δ.stratum r.headPred
      else Δ.stratum qb.1 < Δ.stratum r.headPred)

/-- **Definition 2 (Full FO-Rule PDDL Task)** (`preliminaries.tex:174-180`). -/
structure PDDLFOTask where
  /-- Domain description `Δ`. -/
  domain : PDDLFODomain
  /-- Finite object set `O`. -/
  objs : List ℕ
  /-- Initial state `I`. -/
  init : State
  /-- Closed FO goal formula `G`. -/
  goal : FOFormula
  deriving DecidableEq, Repr

/-- Well-formedness of a `PDDLFOTask`. -/
@[expose]
def PDDLFOTask.WellFormed (task : PDDLFOTask) : Prop :=
  task.domain.WellFormed ∧
  (∀ r ∈ task.domain.rules, r.consts ⊆ task.objs.toFinset) ∧
  task.init.adom ⊆ task.objs.toFinset ∧
  task.goal.consts ⊆ task.objs.toFinset ∧
  ∀ a ∈ task.init, a.pred ∈ task.domain.basePreds

/-- Monotone immediate-consequence operator for stratum `k` of FO-body rules `R` over `O`. -/
@[expose]
def stratumFOStep (R : List PDDLFORule) (stratum : PredSym → ℕ) (k : ℕ) (O : Finset ℕ)
    (Mprev : Set GroundAtom) : Set GroundAtom →o Set GroundAtom where
  toFun M := Mprev ∪ { a | ∃ r ∈ R, stratum r.headPred = k ∧
    (∀ qb ∈ r.body.nnfPredOccs true, if qb.2 then stratum qb.1 ≤ k else stratum qb.1 < k) ∧
    ∃ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ O) ∧
      r.body.evalCW O { x | if stratum x.pred < k then x ∈ Mprev else x ∈ M } θ ∧
      a = ⟨r.headPred, r.headVars.map θ⟩ }
  monotone' M₁ M₂ hM a ha := by
    rcases ha with hp | ⟨r, hr, hstr, hocc, θ, hθ, hbody, rfl⟩
    · exact Or.inl hp
    · refine Or.inr ⟨r, hr, hstr, hocc, θ, hθ, ?_, rfl⟩
      have hm := FOFormula.evalCW_mono_clamp O Mprev M₁ M₂ stratum k hM r.body true θ hocc
      simp only [↓reduceIte] at hm
      exact hm hbody

/-- Stratum-by-stratum least Herbrand model of FO-body rules `R`. -/
@[expose]
def evalFOStrata (R : List PDDLFORule) (stratum : PredSym → ℕ) (O : Finset ℕ)
    (base : Set GroundAtom) : ℕ → Set GroundAtom
  | 0 => base
  | k + 1 => OrderHom.lfp (stratumFOStep R stratum k O (evalFOStrata R stratum O base k))

/-- Least Herbrand model `R(s)` for a `PDDLFOTask`. -/
@[expose]
def PDDLFOTask.derivedModel (task : PDDLFOTask) (s : Set GroundAtom) : Set GroundAtom :=
  evalFOStrata task.domain.rules task.domain.stratum task.objs.toFinset s task.domain.numStrata

/-- Whether ground step `g` is applicable in semantic state `s` for a `PDDLFOTask`. -/
@[expose]
def PDDLFOTask.Applicable (task : PDDLFOTask) (s : Set GroundAtom) (g : PDDLGroundStep) : Prop :=
  g.action ∈ task.domain.actions ∧
  g.args.length = g.action.params.length ∧
  (∀ o ∈ g.args, o ∈ task.objs.toFinset) ∧
  g.action.pre.evalCW task.objs.toFinset (task.derivedModel s)
    (assignParams g.action.params g.args (fun _ => 0))

/-- Effect firing condition for a `PDDLFOTask`. -/
@[expose]
def PDDLFOTask.EffectFires (task : PDDLFOTask) (s : Set GroundAtom) (g : PDDLGroundStep)
    (e : PDDLEffect) (σ : ℕ → ℕ) : Prop :=
  e ∈ g.action.effs ∧
  (∀ v ∈ e.vars, σ v ∈ task.objs.toFinset) ∧
  (∀ v, v ∉ e.vars → σ v = assignParams g.action.params g.args (fun _ => 0) v) ∧
  e.cond.evalCW task.objs.toFinset (task.derivedModel s) σ

/-- Application `s⟦g⟧` of a ground step `g` in a `PDDLFOTask`. -/
@[expose]
def PDDLFOTask.apply (task : PDDLFOTask) (s : Set GroundAtom) (g : PDDLGroundStep) :
    Set GroundAtom :=
  { α | (∃ e σ, task.EffectFires s g e σ ∧ ∃ at_ ∈ e.add, α = at_.ground σ) ∨
        (α ∈ s ∧ ∀ e σ, task.EffectFires s g e σ → ∀ at_ ∈ e.del, α ≠ at_.ground σ) }

/-- Execution of a sequence of ground steps in a `PDDLFOTask`. -/
@[expose]
def PDDLFOTask.Executes (task : PDDLFOTask) :
    Set GroundAtom → List PDDLGroundStep → Set GroundAtom → Prop
  | s, [], s' => s' = s
  | s, g :: π, s' => task.Applicable s g ∧ task.Executes (task.apply s g) π s'

/-- Whether `π` is a valid plan for `task : PDDLFOTask`. -/
@[expose]
def PDDLFOTask.IsPlan (task : PDDLFOTask) (π : List PDDLGroundStep) : Prop :=
  ∃ s', task.Executes { a | a ∈ task.init } π s' ∧
    task.goal.evalCW task.objs.toFinset (task.derivedModel s') (fun _ => 0)

/-- Existence of a plan for `task : PDDLFOTask`. -/
@[expose]
def PDDLFOTask.HasPlan (task : PDDLFOTask) : Prop :=
  ∃ π, task.IsPlan π

/-- Encoding of `PDDLFORule`. -/
@[expose]
def encPDDLFORule : PDDLFORule ↪ List Bool :=
  mkEnc (fun r => encPair encPredSym (encPair (encList encNat) encFOFormula)
      (r.headPred, (r.headVars, r.body))) fun a b h => by
    have h' := (encPair encPredSym (encPair (encList encNat) encFOFormula)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2]

/-- Encoding of `PDDLFODomain`. -/
@[expose]
def encPDDLFODomain : PDDLFODomain ↪ List Bool :=
  mkEnc (fun d =>
    encPair (encList encPredSym)
      (encPair (encList encPredSym)
        (encPair (encList encPDDLAction)
          (encPair (encList encPDDLFORule)
            (encPair encNat (encList (encPair encPredSym encNat))))))
      (d.basePreds, (d.derPreds, (d.actions, (d.rules, (d.numStrata, d.strataTable))))))
    fun a b h => by
      have h' := (encPair (encList encPredSym)
        (encPair (encList encPredSym)
          (encPair (encList encPDDLAction)
            (encPair (encList encPDDLFORule)
              (encPair encNat (encList (encPair encPredSym encNat))))))).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2]

/-- Encoding of `PDDLFOTask`. -/
@[expose]
def encPDDLFOTask : PDDLFOTask ↪ List Bool :=
  mkEnc (fun t =>
    encPair encPDDLFODomain (encPair (encList encNat) (encPair encState encFOFormula))
      (t.domain, (t.objs, (t.init, t.goal)))) fun a b h => by
    have h' := (encPair encPDDLFODomain
      (encPair (encList encNat) (encPair encState encFOFormula))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

/-- **Definition 4 (for Full FO-Rule PDDL)** (`preliminaries.tex:303`):
Compilation scheme from eKABs to full FO-rule PDDL with derived predicates. -/
structure CompilationSchemeFO (Class : Set EKABDomain) where
  /-- Domain translation `f_δ`. -/
  fδ : EKABDomain → PDDLFODomain
  /-- Additional objects `f_o`. -/
  fo : EKABDomain → List ℕ
  /-- Initial-state translation `f_i`. -/
  fi : List ℕ × State → State
  /-- Goal translation `f_g`. -/
  fg : List ℕ × GroundAtom → FOFormula
  /-- Induced PDDL task is well-formed on well-formed tasks in `Class`. -/
  wf_preserved : ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    (PDDLFOTask.mk (fδ task.domain) (task.objs ++ fo task.domain) (fi (task.objs, task.init))
      (fg (task.objs, task.goal))).WellFormed
  /-- Condition (A): plan existence equivalence. -/
  plan_iff : ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    (task.HasPlan ↔
      (PDDLFOTask.mk (fδ task.domain) (task.objs ++ fo task.domain) (fi (task.objs, task.init))
        (fg (task.objs, task.goal))).HasPlan)
  /-- Condition (B1): `f_i` is polynomial-time computable. -/
  fi_poly : ComputableInPolyTime fi (encPair (encList encNat) encState) encState
  /-- Condition (B2): `f_g` is polynomial-time computable. -/
  fg_poly : ComputableInPolyTime fg (encPair (encList encNat) encGroundAtom) encFOFormula

/-- Induced task transformation `F(task)` of a `CompilationSchemeFO`. -/
@[expose]
def CompilationSchemeFO.compile {Class : Set EKABDomain} (f : CompilationSchemeFO Class)
    (task : EKABTask) : PDDLFOTask :=
  ⟨f.fδ task.domain, task.objs ++ f.fo task.domain,
    f.fi (task.objs, task.init), f.fg (task.objs, task.goal)⟩

/-- Polynomial size bound for `CompilationSchemeFO`. -/
@[expose]
def CompilationSchemeFO.IsPolynomial {Class : Set EKABDomain} (f : CompilationSchemeFO Class) :
    Prop :=
  ∃ c d : ℕ, ∀ Δ ∈ Class,
    (encPDDLFODomain (f.fδ Δ)).length + (encList encNat (f.fo Δ)).length ≤
      c * ((encEKABDomain Δ).length + 1) ^ d

/-- Polynomial plan-size preservation for `CompilationSchemeFO`. -/
@[expose]
def CompilationSchemeFO.PreservesPlanSizePoly {Class : Set EKABDomain}
    (f : CompilationSchemeFO Class) : Prop :=
  ∃ c n k : ℕ, 0 < c ∧ 0 < n ∧ ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    ∀ π, task.IsPlan π → ∃ π', (f.compile task).IsPlan π' ∧ π'.length ≤ c * π.length ^ n + k

/-- Exact plan-size preservation for `CompilationSchemeFO`. -/
@[expose]
def CompilationSchemeFO.PreservesPlanSizeExact {Class : Set EKABDomain}
    (f : CompilationSchemeFO Class) : Prop :=
  ∃ k : ℕ, ∀ task : EKABTask, task.WellFormed → task.domain ∈ Class →
    ∀ π, task.IsPlan π → ∃ π', (f.compile task).IsPlan π' ∧ π'.length ≤ π.length + k

theorem PDDLFORule.consts_def (r : PDDLFORule) :
    r.consts = r.body.consts := rfl

theorem PDDLFODomain.stratum_def (Δ : PDDLFODomain) (p : PredSym) :
    Δ.stratum p = (match Δ.strataTable.find? (fun entry => entry.1 == p) with
      | some (_, k) => k
      | none => 0) := rfl

theorem PDDLFODomain.WellFormed_def (Δ : PDDLFODomain) :
    Δ.WellFormed = (
      (∀ p ∈ Δ.basePreds, p ∉ Δ.derPreds) ∧
      (∀ a ∈ Δ.actions, ∀ e ∈ a.effs,
        (∀ at_ ∈ e.add, at_.pred ∈ Δ.basePreds) ∧ (∀ at_ ∈ e.del, at_.pred ∈ Δ.basePreds)) ∧
      (∀ r ∈ Δ.rules,
        r.headPred ∈ Δ.derPreds ∧
        r.headVars.length = r.headPred.arity ∧
        r.headVars.Nodup ∧
        r.body.freeVars ⊆ r.headVars.toFinset ∧
        r.body.preds ⊆ (Δ.basePreds ++ Δ.derPreds).toFinset ∧
        Δ.stratum r.headPred < Δ.numStrata ∧
        ∀ qb ∈ r.body.nnfPredOccs true,
          if qb.2 then Δ.stratum qb.1 ≤ Δ.stratum r.headPred
          else Δ.stratum qb.1 < Δ.stratum r.headPred)) := rfl

theorem PDDLFOTask.WellFormed_def (task : PDDLFOTask) :
    task.WellFormed = (
      task.domain.WellFormed ∧
      (∀ r ∈ task.domain.rules, r.consts ⊆ task.objs.toFinset) ∧
      task.init.adom ⊆ task.objs.toFinset ∧
      task.goal.consts ⊆ task.objs.toFinset ∧
      ∀ a ∈ task.init, a.pred ∈ task.domain.basePreds) := rfl

theorem stratumFOStep_def (R : List PDDLFORule) (stratum : PredSym → ℕ) (k : ℕ) (O : Finset ℕ)
    (Mprev M : Set GroundAtom) :
    stratumFOStep R stratum k O Mprev M =
      (Mprev ∪ { a | ∃ r ∈ R, stratum r.headPred = k ∧
        (∀ qb ∈ r.body.nnfPredOccs true, if qb.2 then stratum qb.1 ≤ k else stratum qb.1 < k) ∧
        ∃ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ O) ∧
          r.body.evalCW O { x | if stratum x.pred < k then x ∈ Mprev else x ∈ M } θ ∧
          a = ⟨r.headPred, r.headVars.map θ⟩ }) := rfl

theorem PDDLFOTask.derivedModel_def (task : PDDLFOTask) (s : Set GroundAtom) :
    task.derivedModel s = evalFOStrata task.domain.rules task.domain.stratum
      task.objs.toFinset s task.domain.numStrata := rfl

theorem PDDLFOTask.Applicable_def (task : PDDLFOTask) (s : Set GroundAtom)
    (g : PDDLGroundStep) :
    task.Applicable s g = (
      g.action ∈ task.domain.actions ∧
      g.args.length = g.action.params.length ∧
      (∀ o ∈ g.args, o ∈ task.objs.toFinset) ∧
      g.action.pre.evalCW task.objs.toFinset (task.derivedModel s)
        (assignParams g.action.params g.args (fun _ => 0))) := rfl

theorem PDDLFOTask.EffectFires_def (task : PDDLFOTask) (s : Set GroundAtom)
    (g : PDDLGroundStep) (e : PDDLEffect) (σ : ℕ → ℕ) :
    task.EffectFires s g e σ = (
      e ∈ g.action.effs ∧
      (∀ v ∈ e.vars, σ v ∈ task.objs.toFinset) ∧
      (∀ v, v ∉ e.vars → σ v = assignParams g.action.params g.args (fun _ => 0) v) ∧
      e.cond.evalCW task.objs.toFinset (task.derivedModel s) σ) := rfl

theorem PDDLFOTask.apply_def (task : PDDLFOTask) (s : Set GroundAtom) (g : PDDLGroundStep) :
    task.apply s g =
      { α | (∃ e σ, task.EffectFires s g e σ ∧ ∃ at_ ∈ e.add, α = at_.ground σ) ∨
            (α ∈ s ∧ ∀ e σ, task.EffectFires s g e σ → ∀ at_ ∈ e.del, α ≠ at_.ground σ) } :=
  rfl

theorem PDDLFOTask.IsPlan_def (task : PDDLFOTask) (π : List PDDLGroundStep) :
    task.IsPlan π = (∃ s', task.Executes { a | a ∈ task.init } π s' ∧
      task.goal.evalCW task.objs.toFinset (task.derivedModel s') (fun _ => 0)) := rfl

theorem CompilationSchemeFO.compile_def {Class : Set EKABDomain} (f : CompilationSchemeFO Class)
    (task : EKABTask) :
    f.compile task = ⟨f.fδ task.domain, task.objs ++ f.fo task.domain,
      f.fi (task.objs, task.init), f.fg (task.objs, task.goal)⟩ := rfl

end Papers.arxiv_2203_09361
