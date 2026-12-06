module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03043.PetriNet
public import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Integer Arithmetic Formulas and Petri Net Transition Encodings

Formalization of QF-LIA and quantified LIA formulas, substitution semantics, the Presburger
definability / semilinearity bridge, and Equations (1)–(6) (`main.tex:345-350`, `485-548`,
`657-666`) of Nicolas Amat, Silvano Dal Zilio, and Thomas Hujsa, *"Property Directed Reachability
for Generalized Petri Nets"* (`arXiv:2208.03043`).

## Main definitions

- `Papers.arxiv_2208_03043.RelOp`: linear comparison operators `=`, `≤`, `≥`.
- `Papers.arxiv_2208_03043.LinearExpr`: syntactic affine linear integer expressions over `V`.
- `Papers.arxiv_2208_03043.QFLIAFormula`: quantifier-free linear integer arithmetic formulas.
- `Papers.arxiv_2208_03043.BoundedLIAFormula`, `Papers.arxiv_2208_03043.LIAFormula`:
  quantified linear integer arithmetic formulas supporting `∃ k : ℕ` and `∀ k : ℕ` as needed for
  saturated transition-based generalization (`main.tex:657-666`).
- `Papers.arxiv_2208_03043.geqFormula`, `enblFormula`, `deltaFormula`, `eqFormula`,
  `fireFormula`, `transFormula`: syntactic QF-LIA encodings of Equations (1)–(6)
  (`main.tex:526-548`).

## Main results

- `Papers.arxiv_2208_03043.BoundedLIAFormula.eval_substFree`,
  `Papers.arxiv_2208_03043.BoundedLIAFormula.eval_substFreeInto`: capture-avoiding substitution
  semantics.
- `Papers.arxiv_2208_03043.BoundedLIAFormula.isSemilinearSet_sem`,
  `Papers.arxiv_2208_03043.BoundedLIAFormula.definable_sem`: every LIA formula defines a
  Presburger-definable semilinear subset of `P → ℕ`.
- `Papers.arxiv_2208_03043.models_geqFormula`, `enblFormula_eq_geqFormula_hurdle`,
  `models_enblFormula`, `models_deltaFormula`, `models_eqFormula`, `models_fireFormula`,
  `models_transFormula`: exact semantic characterizations of Equations (1)–(6).
-/

public section

namespace Papers.arxiv_2208_03043

universe u v w

/-- Relational comparison operators `=`, `≤`, `≥` for linear atomic constraints
(`main.tex:346-347`). -/
inductive RelOp : Type
  /-- Equality `=`. -/
  | eq
  /-- Less than or equal `≤`. -/
  | le
  /-- Greater than or equal `≥`. -/
  | ge
  deriving DecidableEq, Repr

/-- Semantics of a linear comparison operator on integers. -/
def RelOp.eval : RelOp → ℤ → ℤ → Prop
  | .eq, a, b => a = b
  | .le, a, b => a ≤ b
  | .ge, a, b => a ≥ b

@[simp]
theorem RelOp.eval_eq (a b : ℤ) : RelOp.eq.eval a b ↔ a = b := by rfl

@[simp]
theorem RelOp.eval_le (a b : ℤ) : RelOp.le.eval a b ↔ a ≤ b := by rfl

@[simp]
theorem RelOp.eval_ge (a b : ℤ) : RelOp.ge.eval a b ↔ a ≥ b := by rfl

/-- Syntactic affine linear expressions over variables `V` with integer coefficients
(`main.tex:347-349`, `531-534`, `629`, `642`). -/
inductive LinearExpr (V : Type u) : Type u
  /-- Integer constant. -/
  | const : ℤ → LinearExpr V
  /-- Variable occurrence. -/
  | var : V → LinearExpr V
  /-- Sum of two linear expressions. -/
  | add : LinearExpr V → LinearExpr V → LinearExpr V
  /-- Difference of two linear expressions. -/
  | sub : LinearExpr V → LinearExpr V → LinearExpr V
  /-- Scalar multiplication by an integer constant. -/
  | smul : ℤ → LinearExpr V → LinearExpr V
  deriving DecidableEq

namespace LinearExpr

variable {V : Type u} {W : Type v}

/-- Evaluate a linear expression under an integer assignment `env : V → ℤ`. -/
def eval (env : V → ℤ) : LinearExpr V → ℤ
  | .const c => c
  | .var v => env v
  | .add e₁ e₂ => e₁.eval env + e₂.eval env
  | .sub e₁ e₂ => e₁.eval env - e₂.eval env
  | .smul c e => c * e.eval env

@[simp]
theorem eval_const (env : V → ℤ) (c : ℤ) : (LinearExpr.const c).eval env = c := by rfl

@[simp]
theorem eval_var (env : V → ℤ) (v : V) : (LinearExpr.var v).eval env = env v := by rfl

@[simp]
theorem eval_add (env : V → ℤ) (e₁ e₂ : LinearExpr V) :
    (e₁.add e₂).eval env = e₁.eval env + e₂.eval env := by rfl

@[simp]
theorem eval_sub (env : V → ℤ) (e₁ e₂ : LinearExpr V) :
    (e₁.sub e₂).eval env = e₁.eval env - e₂.eval env := by rfl

@[simp]
theorem eval_smul (env : V → ℤ) (c : ℤ) (e : LinearExpr V) :
    (e.smul c).eval env = c * e.eval env := by rfl

/-- Rename variables along `f : V → W`. -/
def map (f : V → W) : LinearExpr V → LinearExpr W
  | .const c => .const c
  | .var v => .var (f v)
  | .add e₁ e₂ => .add (e₁.map f) (e₂.map f)
  | .sub e₁ e₂ => .sub (e₁.map f) (e₂.map f)
  | .smul c e => .smul c (e.map f)

/-- Simultaneous substitution of linear expressions `σ : V → LinearExpr W`
(`main.tex:491-495`). -/
def subst (σ : V → LinearExpr W) : LinearExpr V → LinearExpr W
  | .const c => .const c
  | .var v => σ v
  | .add e₁ e₂ => .add (e₁.subst σ) (e₂.subst σ)
  | .sub e₁ e₂ => .sub (e₁.subst σ) (e₂.subst σ)
  | .smul c e => .smul c (e.subst σ)

theorem eval_map (f : V → W) (env : W → ℤ) (e : LinearExpr V) :
    (e.map f).eval env = e.eval (env ∘ f) := by
  induction e with
  | const c => rfl
  | var v => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | smul c e ih => simp [map, ih]

theorem eval_subst (σ : V → LinearExpr W) (env : W → ℤ) (e : LinearExpr V) :
    (e.subst σ).eval env = e.eval (fun v ↦ (σ v).eval env) := by
  induction e with
  | const c => rfl
  | var v => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | smul c e ih => simp [subst, ih]

end LinearExpr

/-- Quantifier-free linear integer arithmetic (QF-LIA) formulas with variables in `V`
(`main.tex:345-350`). -/
inductive QFLIAFormula (V : Type u) : Type u
  /-- Atomic linear constraint `lhs ~ rhs`. -/
  | atom : RelOp → LinearExpr V → LinearExpr V → QFLIAFormula V
  /-- Logical truth `⊤`. -/
  | top : QFLIAFormula V
  /-- Logical falsehood `⊥`. -/
  | bot : QFLIAFormula V
  /-- Logical negation `¬φ`. -/
  | not : QFLIAFormula V → QFLIAFormula V
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and : QFLIAFormula V → QFLIAFormula V → QFLIAFormula V
  /-- Logical disjunction `φ ∨ ψ`. -/
  | or : QFLIAFormula V → QFLIAFormula V → QFLIAFormula V
  deriving DecidableEq

namespace QFLIAFormula

variable {V : Type u} {W : Type v}

/-- Evaluate a QF-LIA formula under an integer assignment `env : V → ℤ`. -/
def eval (env : V → ℤ) : QFLIAFormula V → Prop
  | .atom op e₁ e₂ => op.eval (e₁.eval env) (e₂.eval env)
  | .top => True
  | .bot => False
  | .not φ => ¬φ.eval env
  | .and φ ψ => φ.eval env ∧ ψ.eval env
  | .or φ ψ => φ.eval env ∨ ψ.eval env

@[simp]
theorem eval_atom (env : V → ℤ) (op : RelOp) (e₁ e₂ : LinearExpr V) :
    (QFLIAFormula.atom op e₁ e₂).eval env ↔ op.eval (e₁.eval env) (e₂.eval env) := by rfl

@[simp]
theorem eval_top (env : V → ℤ) : (QFLIAFormula.top : QFLIAFormula V).eval env ↔ True := by rfl

@[simp]
theorem eval_bot (env : V → ℤ) : (QFLIAFormula.bot : QFLIAFormula V).eval env ↔ False := by rfl

@[simp]
theorem eval_not (env : V → ℤ) (φ : QFLIAFormula V) :
    φ.not.eval env ↔ ¬φ.eval env := by rfl

@[simp]
theorem eval_and (env : V → ℤ) (φ ψ : QFLIAFormula V) :
    (φ.and ψ).eval env ↔ φ.eval env ∧ ψ.eval env := by rfl

@[simp]
theorem eval_or (env : V → ℤ) (φ ψ : QFLIAFormula V) :
    (φ.or ψ).eval env ↔ φ.eval env ∨ ψ.eval env := by rfl

/-- Satisfaction `m ⊨ F` of a QF-LIA formula by a natural-number marking `m : V → ℕ`
(`main.tex:497-499`). -/
def models (φ : QFLIAFormula V) (m : Marking V) : Prop :=
  φ.eval (fun v ↦ (m v : ℤ))

/-- Semantic set `⟦F⟧ = { m ∈ ℕ^V | m ⊨ F }` (`main.tex:500-501`). -/
def sem (φ : QFLIAFormula V) : Set (Marking V) :=
  { m | φ.models m }

@[simp]
theorem mem_sem_iff (φ : QFLIAFormula V) (m : Marking V) : m ∈ φ.sem ↔ φ.models m := by rfl

@[simp]
theorem models_atom (op : RelOp) (e₁ e₂ : LinearExpr V) (m : Marking V) :
    (QFLIAFormula.atom op e₁ e₂).models m ↔
      op.eval (e₁.eval (fun v ↦ (m v : ℤ))) (e₂.eval (fun v ↦ (m v : ℤ))) := by rfl

@[simp]
theorem models_top (m : Marking V) : (QFLIAFormula.top : QFLIAFormula V).models m ↔ True := by rfl

@[simp]
theorem models_bot (m : Marking V) : (QFLIAFormula.bot : QFLIAFormula V).models m ↔ False := by rfl

@[simp]
theorem models_not (φ : QFLIAFormula V) (m : Marking V) :
    φ.not.models m ↔ ¬φ.models m := by rfl

@[simp]
theorem models_and (φ ψ : QFLIAFormula V) (m : Marking V) :
    (φ.and ψ).models m ↔ φ.models m ∧ ψ.models m := by rfl

@[simp]
theorem models_or (φ ψ : QFLIAFormula V) (m : Marking V) :
    (φ.or ψ).models m ↔ φ.models m ∨ ψ.models m := by rfl

/-- Validity `⊨ F` (`⟦F⟧ = ℕ^V`, `main.tex:503-505`). -/
def Valid (φ : QFLIAFormula V) : Prop :=
  ∀ m : Marking V, φ.models m

/-- Satisfiability (`sat`, `⟦F⟧ ≠ ∅`). -/
def Sat (φ : QFLIAFormula V) : Prop :=
  ∃ m : Marking V, φ.models m

/-- Unsatisfiability (`unsat`, `⊭ F`, `⟦F⟧ = ∅`, `main.tex:505-506`). -/
def Unsat (φ : QFLIAFormula V) : Prop :=
  ∀ m : Marking V, ¬φ.models m

/-- Simultaneous substitution `F(α)` of linear expressions in a QF-LIA formula
(`main.tex:491-495`). -/
def subst (σ : V → LinearExpr W) : QFLIAFormula V → QFLIAFormula W
  | .atom op e₁ e₂ => .atom op (e₁.subst σ) (e₂.subst σ)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)

theorem eval_subst (σ : V → LinearExpr W) (env : W → ℤ) (φ : QFLIAFormula V) :
    (φ.subst σ).eval env ↔ φ.eval (fun v ↦ (σ v).eval env) := by
  induction φ with
  | atom op e₁ e₂ => simp [subst, LinearExpr.eval_subst]
  | top => simp [subst]
  | bot => simp [subst]
  | not φ ih => simp [subst, ih]
  | and φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Finite conjunction of a list of QF-LIA formulas. -/
def conjList : List (QFLIAFormula V) → QFLIAFormula V
  | [] => .top
  | φ :: fs => .and φ (conjList fs)

/-- Finite disjunction of a list of QF-LIA formulas. -/
def disjList : List (QFLIAFormula V) → QFLIAFormula V
  | [] => .bot
  | φ :: fs => .or φ (disjList fs)

theorem models_conjList (fs : List (QFLIAFormula V)) (m : Marking V) :
    (conjList fs).models m ↔ ∀ φ ∈ fs, φ.models m := by
  induction fs with
  | nil => simp [conjList]
  | cons φ fs ih =>
    simp only [conjList, models_and, ih, List.mem_cons, forall_eq_or_imp]

theorem models_disjList (fs : List (QFLIAFormula V)) (m : Marking V) :
    (disjList fs).models m ↔ ∃ φ ∈ fs, φ.models m := by
  induction fs with
  | nil => simp [disjList]
  | cons φ fs ih =>
    simp only [disjList, models_or, ih, List.mem_cons, exists_eq_or_imp]

end QFLIAFormula

/-- Quantified linear integer arithmetic formulas with free place variables in `V` and `n` bound
natural-number variables (`Fin n`), matching Mathlib's `FirstOrder.Language.BoundedFormula`
indexing (`main.tex:657-666`, `1008-1012`). -/
inductive BoundedLIAFormula (V : Type u) : ℕ → Type u
  /-- Atomic linear constraint `lhs ~ rhs` over free variables `V` and bound variables `Fin n`. -/
  | atom {n : ℕ} :
      RelOp → LinearExpr (V ⊕ Fin n) → LinearExpr (V ⊕ Fin n) → BoundedLIAFormula V n
  /-- Logical truth `⊤`. -/
  | top {n : ℕ} : BoundedLIAFormula V n
  /-- Logical falsehood `⊥`. -/
  | bot {n : ℕ} : BoundedLIAFormula V n
  /-- Logical negation `¬φ`. -/
  | not {n : ℕ} : BoundedLIAFormula V n → BoundedLIAFormula V n
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} : BoundedLIAFormula V n → BoundedLIAFormula V n → BoundedLIAFormula V n
  /-- Logical disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} : BoundedLIAFormula V n → BoundedLIAFormula V n → BoundedLIAFormula V n
  /-- Existential quantification `∃ k : ℕ, φ`. -/
  | existsNat {n : ℕ} : BoundedLIAFormula V (n + 1) → BoundedLIAFormula V n
  /-- Universal quantification `∀ k : ℕ, φ`. -/
  | forallNat {n : ℕ} : BoundedLIAFormula V (n + 1) → BoundedLIAFormula V n

/-- Closed-binder linear integer arithmetic formulas with free place variables in `V`
(`main.tex:657-666`). -/
abbrev LIAFormula (V : Type u) : Type u := BoundedLIAFormula V 0

namespace BoundedLIAFormula

variable {V : Type u} {W : Type v}

/-- Evaluate a `BoundedLIAFormula V n` under free assignment `env : V → ℤ` and bound
natural-number assignment `benv : Fin n → ℕ`. -/
def eval {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ) : BoundedLIAFormula V n → Prop
  | .atom op e₁ e₂ =>
      let full := Sum.elim env (fun i ↦ (benv i : ℤ))
      op.eval (e₁.eval full) (e₂.eval full)
  | .top => True
  | .bot => False
  | .not φ => ¬φ.eval env benv
  | .and φ ψ => φ.eval env benv ∧ ψ.eval env benv
  | .or φ ψ => φ.eval env benv ∨ ψ.eval env benv
  | .existsNat φ => ∃ k : ℕ, φ.eval env (Fin.snoc benv k)
  | .forallNat φ => ∀ k : ℕ, φ.eval env (Fin.snoc benv k)

@[simp]
theorem eval_atom {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ) (op : RelOp)
    (e₁ e₂ : LinearExpr (V ⊕ Fin n)) :
    (BoundedLIAFormula.atom op e₁ e₂).eval env benv ↔
      op.eval (e₁.eval (Sum.elim env (fun i ↦ (benv i : ℤ))))
        (e₂.eval (Sum.elim env (fun i ↦ (benv i : ℤ)))) := by rfl

@[simp]
theorem eval_top {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ) :
    (BoundedLIAFormula.top : BoundedLIAFormula V n).eval env benv ↔ True := by rfl

@[simp]
theorem eval_bot {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ) :
    (BoundedLIAFormula.bot : BoundedLIAFormula V n).eval env benv ↔ False := by rfl

@[simp]
theorem eval_not {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ) (φ : BoundedLIAFormula V n) :
    φ.not.eval env benv ↔ ¬φ.eval env benv := by rfl

@[simp]
theorem eval_and {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ) (φ ψ : BoundedLIAFormula V n) :
    (φ.and ψ).eval env benv ↔ φ.eval env benv ∧ ψ.eval env benv := by rfl

@[simp]
theorem eval_or {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ) (φ ψ : BoundedLIAFormula V n) :
    (φ.or ψ).eval env benv ↔ φ.eval env benv ∨ ψ.eval env benv := by rfl

@[simp]
theorem eval_existsNat {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ)
    (φ : BoundedLIAFormula V (n + 1)) :
    φ.existsNat.eval env benv ↔ ∃ k : ℕ, φ.eval env (Fin.snoc benv k) := by rfl

@[simp]
theorem eval_forallNat {n : ℕ} (env : V → ℤ) (benv : Fin n → ℕ)
    (φ : BoundedLIAFormula V (n + 1)) :
    φ.forallNat.eval env benv ↔ ∀ k : ℕ, φ.eval env (Fin.snoc benv k) := by rfl

/-- Simultaneous capture-avoiding substitution on free variables `V → LinearExpr W`, preserving all
bound variables `Fin n`. -/
def substFree (α : V → LinearExpr W) {n : ℕ} :
    BoundedLIAFormula V n → BoundedLIAFormula W n
  | .atom op e₁ e₂ =>
      let lift : V ⊕ Fin n → LinearExpr (W ⊕ Fin n) :=
        Sum.elim (fun v ↦ (α v).map Sum.inl) (fun i ↦ .var (Sum.inr i))
      .atom op (e₁.subst lift) (e₂.subst lift)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.substFree α)
  | .and φ ψ => .and (φ.substFree α) (ψ.substFree α)
  | .or φ ψ => .or (φ.substFree α) (ψ.substFree α)
  | .existsNat φ => .existsNat (φ.substFree α)
  | .forallNat φ => .forallNat (φ.substFree α)

/-- Simultaneous capture-avoiding substitution of free variables `V` into expressions over
`W ⊕ Fin m`, shifting inner bound variables `Fin n` by `m`. -/
def substFreeInto {m : ℕ} (α : V → LinearExpr (W ⊕ Fin m)) {n : ℕ} :
    BoundedLIAFormula V n → BoundedLIAFormula W (m + n)
  | .atom op e₁ e₂ =>
      let lift : V ⊕ Fin n → LinearExpr (W ⊕ Fin (m + n)) :=
        Sum.elim
          (fun v ↦ (α v).map (Sum.map id (Fin.castAdd n)))
          (fun i ↦ .var (Sum.inr (Fin.natAdd m i)))
      .atom op (e₁.subst lift) (e₂.subst lift)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.substFreeInto α)
  | .and φ ψ => .and (φ.substFreeInto α) (ψ.substFreeInto α)
  | .or φ ψ => .or (φ.substFreeInto α) (ψ.substFreeInto α)
  | .existsNat φ => .existsNat (φ.substFreeInto α)
  | .forallNat φ => .forallNat (φ.substFreeInto α)

theorem eval_substFree (α : V → LinearExpr W) {n : ℕ} (env : W → ℤ) (benv : Fin n → ℕ)
    (φ : BoundedLIAFormula V n) :
    (φ.substFree α).eval env benv ↔ φ.eval (fun v ↦ (α v).eval env) benv := by
  induction φ with
  | @atom k op e₁ e₂ =>
    simp only [substFree, eval_atom, LinearExpr.eval_subst]
    have hfun : (fun x : V ⊕ Fin k ↦
        (Sum.elim (fun v ↦ (α v).map Sum.inl) (fun i ↦ LinearExpr.var (Sum.inr i)) x).eval
          (Sum.elim env (fun i ↦ (benv i : ℤ)))) =
        Sum.elim (fun v ↦ (α v).eval env) (fun i ↦ (benv i : ℤ)) := by
      funext x
      cases x with
      | inl v =>
        simp only [Sum.elim_inl, LinearExpr.eval_map]
        rfl
      | inr i => simp
    rw [hfun]
  | top => simp [substFree]
  | bot => simp [substFree]
  | not φ ih => simp [substFree, ih]
  | and φ ψ ih₁ ih₂ => simp [substFree, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [substFree, ih₁, ih₂]
  | existsNat φ ih =>
    simp only [substFree, eval_existsNat]
    exact exists_congr fun k ↦ ih (Fin.snoc benv k)
  | forallNat φ ih =>
    simp only [substFree, eval_forallNat]
    exact forall_congr' fun k ↦ ih (Fin.snoc benv k)

private theorem fin_append_snoc {m n : ℕ} (b₁ : Fin m → ℕ) (b₂ : Fin n → ℕ) (k : ℕ) :
    Fin.snoc (Fin.append b₁ b₂) k = Fin.append b₁ (Fin.snoc b₂ k) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    change k = Fin.append b₁ (Fin.snoc b₂ k) (Fin.last (m + n))
    have hlast : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := by ext; simp [Fin.natAdd, Fin.last]
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) j
    · change Fin.append b₁ b₂ (Fin.castAdd n r) =
        Fin.append b₁ (Fin.snoc b₂ k) (Fin.castAdd (n + 1) r)
      rw [Fin.append_left, Fin.append_left]
    · change Fin.append b₁ b₂ (Fin.natAdd m r) =
        Fin.append b₁ (Fin.snoc b₂ k) (Fin.natAdd m r).castSucc
      have hsucc : (Fin.natAdd m r).castSucc = Fin.natAdd m r.castSucc := by
        ext; simp [Fin.natAdd]
      rw [hsucc, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

theorem eval_substFreeInto {m : ℕ} (α : V → LinearExpr (W ⊕ Fin m)) {n : ℕ}
    (env : W → ℤ) (b₁ : Fin m → ℕ) (b₂ : Fin n → ℕ) (φ : BoundedLIAFormula V n) :
    (φ.substFreeInto α).eval env (Fin.append b₁ b₂) ↔
      φ.eval (fun v ↦ (α v).eval (Sum.elim env (fun i ↦ (b₁ i : ℤ)))) b₂ := by
  induction φ with
  | @atom l op e₁ e₂ =>
    simp only [substFreeInto, eval_atom, LinearExpr.eval_subst]
    have hfun : (fun x : V ⊕ Fin l ↦
        (Sum.elim (fun v ↦ (α v).map (Sum.map id (Fin.castAdd l)))
          (fun i ↦ LinearExpr.var (Sum.inr (Fin.natAdd m i))) x).eval
          (Sum.elim env (fun i ↦ ((Fin.append b₁ b₂ i : ℕ) : ℤ)))) =
        Sum.elim (fun v ↦ (α v).eval (Sum.elim env (fun i ↦ (b₁ i : ℤ))))
          (fun i ↦ (b₂ i : ℤ)) := by
      funext x
      cases x with
      | inl v =>
        simp only [Sum.elim_inl, LinearExpr.eval_map]
        have hcomp : Sum.elim env (fun i ↦ ((Fin.append b₁ b₂ i : ℕ) : ℤ)) ∘
            Sum.map id (Fin.castAdd l) = Sum.elim env (fun i ↦ (b₁ i : ℤ)) := by
          funext y
          cases y with
          | inl w => rfl
          | inr i => simp [Fin.append_left]
        rw [hcomp]
      | inr i => simp [Fin.append_right]
    rw [hfun]
  | top => simp [substFreeInto]
  | bot => simp [substFreeInto]
  | not φ ih => simp [substFreeInto, ih]
  | and φ ψ ih₁ ih₂ => simp [substFreeInto, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [substFreeInto, ih₁, ih₂]
  | existsNat φ ih =>
    simp only [substFreeInto, eval_existsNat]
    exact exists_congr fun k ↦ by rw [fin_append_snoc, ih]
  | forallNat φ ih =>
    simp only [substFreeInto, eval_forallNat]
    exact forall_congr' fun k ↦ by rw [fin_append_snoc, ih]

end BoundedLIAFormula

/-- Embed a QF-LIA formula into `LIAFormula V` (zero bound variables). -/
def QFLIAFormula.toLIA {V : Type u} : QFLIAFormula V → LIAFormula V
  | .atom op e₁ e₂ => .atom op (e₁.map Sum.inl) (e₂.map Sum.inl)
  | .top => .top
  | .bot => .bot
  | .not φ => .not φ.toLIA
  | .and φ ψ => .and φ.toLIA ψ.toLIA
  | .or φ ψ => .or φ.toLIA ψ.toLIA

namespace BoundedLIAFormula

variable {V : Type u} {W : Type v}

/-- Satisfaction `m ⊨ F` of an LIA formula by a marking `m : V → ℕ` (`main.tex:497-499`). -/
def models (φ : LIAFormula V) (m : Marking V) : Prop :=
  φ.eval (fun v ↦ (m v : ℤ)) Fin.elim0

theorem models_iff_eval (φ : LIAFormula V) (m : Marking V) :
    φ.models m ↔ φ.eval (fun v ↦ (m v : ℤ)) Fin.elim0 := by rfl

/-- Semantic set `⟦F⟧ = { m ∈ ℕ^V | m ⊨ F }` (`main.tex:500-501`). -/
def sem (φ : LIAFormula V) : Set (Marking V) :=
  { m | φ.models m }

@[simp]
theorem mem_sem_iff (φ : LIAFormula V) (m : Marking V) : m ∈ φ.sem ↔ φ.models m := by rfl

@[simp]
theorem models_top (m : Marking V) : (BoundedLIAFormula.top : LIAFormula V).models m ↔ True := by
  rfl

@[simp]
theorem models_bot (m : Marking V) : (BoundedLIAFormula.bot : LIAFormula V).models m ↔ False := by
  rfl

@[simp]
theorem models_not (φ : LIAFormula V) (m : Marking V) :
    φ.not.models m ↔ ¬φ.models m := by rfl

@[simp]
theorem models_and (φ ψ : LIAFormula V) (m : Marking V) :
    (φ.and ψ).models m ↔ φ.models m ∧ ψ.models m := by rfl

@[simp]
theorem models_or (φ ψ : LIAFormula V) (m : Marking V) :
    (φ.or ψ).models m ↔ φ.models m ∨ ψ.models m := by rfl

@[simp]
theorem models_existsNat (φ : BoundedLIAFormula V 1) (m : Marking V) :
    φ.existsNat.models m ↔ ∃ k : ℕ, φ.eval (fun v ↦ (m v : ℤ)) (fun _ ↦ k) := by
  change (∃ k : ℕ, φ.eval (fun v ↦ (m v : ℤ)) (Fin.snoc Fin.elim0 k)) ↔ _
  refine exists_congr fun k ↦ ?_
  have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → ℕ) k = (fun _ ↦ k) := by
    funext i
    have hi : i = Fin.last 0 := by ext; omega
    rw [hi, Fin.snoc_last]
  rw [hsnoc]

@[simp]
theorem models_forallNat (φ : BoundedLIAFormula V 1) (m : Marking V) :
    φ.forallNat.models m ↔ ∀ k : ℕ, φ.eval (fun v ↦ (m v : ℤ)) (fun _ ↦ k) := by
  change (∀ k : ℕ, φ.eval (fun v ↦ (m v : ℤ)) (Fin.snoc Fin.elim0 k)) ↔ _
  refine forall_congr' fun k ↦ ?_
  have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → ℕ) k = (fun _ ↦ k) := by
    funext i
    have hi : i = Fin.last 0 := by ext; omega
    rw [hi, Fin.snoc_last]
  rw [hsnoc]

/-- `QFLIAFormula.toLIA` preserves satisfaction on every marking. -/
@[simp]
theorem models_toLIA (φ : QFLIAFormula V) (m : Marking V) :
    φ.toLIA.models m ↔ φ.models m := by
  induction φ with
  | atom op e₁ e₂ =>
    change op.eval ((e₁.map Sum.inl).eval _) ((e₂.map Sum.inl).eval _) ↔ _
    simp only [LinearExpr.eval_map]
    rfl
  | top => simp [QFLIAFormula.toLIA]
  | bot => simp [QFLIAFormula.toLIA]
  | not φ ih => simp [QFLIAFormula.toLIA, ih]
  | and φ ψ ih₁ ih₂ => simp [QFLIAFormula.toLIA, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [QFLIAFormula.toLIA, ih₁, ih₂]

/-- Validity `⊨ F` (`⟦F⟧ = ℕ^V`, `main.tex:503-505`). -/
def Valid (φ : LIAFormula V) : Prop :=
  ∀ m : Marking V, φ.models m

/-- Satisfiability (`sat`, `⟦F⟧ ≠ ∅`). -/
def Sat (φ : LIAFormula V) : Prop :=
  ∃ m : Marking V, φ.models m

/-- Unsatisfiability (`unsat`, `⊭ F`, `⟦F⟧ = ∅`, `main.tex:505-506`). -/
def Unsat (φ : LIAFormula V) : Prop :=
  ∀ m : Marking V, ¬φ.models m

theorem valid_iff (φ : LIAFormula V) : φ.Valid ↔ ∀ m : Marking V, φ.models m := by rfl

theorem sat_iff (φ : LIAFormula V) : φ.Sat ↔ ∃ m : Marking V, φ.models m := by rfl

theorem unsat_iff (φ : LIAFormula V) : φ.Unsat ↔ ∀ m : Marking V, ¬φ.models m := by rfl

theorem valid_iff_sem_eq_univ (φ : LIAFormula V) :
    φ.Valid ↔ φ.sem = Set.univ := by
  simp [Valid, sem, Set.eq_univ_iff_forall]

theorem unsat_iff_sem_eq_empty (φ : LIAFormula V) :
    φ.Unsat ↔ φ.sem = ∅ := by
  simp [Unsat, sem, Set.eq_empty_iff_forall_notMem]

theorem unsat_iff_not_sat (φ : LIAFormula V) :
    φ.Unsat ↔ ¬φ.Sat := by
  simp [Unsat, Sat]

/-- Simultaneous free-variable substitution `F(α)` on `LIAFormula` (`main.tex:491-495`). -/
def subst (α : V → LinearExpr W) (φ : LIAFormula V) : LIAFormula W :=
  φ.substFree α

theorem models_subst_of_marking {φ : LIAFormula V} {α : V → LinearExpr W}
    {m : Marking W} {m' : Marking V}
    (hm' : ∀ v, (m' v : ℤ) = (α v).eval (fun w ↦ (m w : ℤ))) :
    (φ.subst α).models m ↔ φ.models m' := by
  change (φ.substFree α).eval (fun w ↦ (m w : ℤ)) Fin.elim0 ↔
    φ.eval (fun v ↦ (m' v : ℤ)) Fin.elim0
  rw [BoundedLIAFormula.eval_substFree]
  have hfun : (fun v ↦ (α v).eval (fun w ↦ (m w : ℤ))) = (fun v ↦ (m' v : ℤ)) := by
    funext v; exact (hm' v).symm
  rw [hfun]

/-- Lift a single-state formula `F(p)` to unprimed variables `p` in `V ⊕ V` (`main.tex:515-517`). -/
def onLeft (φ : LIAFormula V) : LIAFormula (V ⊕ V) :=
  φ.subst (fun v ↦ .var (Sum.inl v))

/-- Lift a single-state formula `F(p')` to primed variables `p'` in `V ⊕ V` (`main.tex:515-517`). -/
def onRight (φ : LIAFormula V) : LIAFormula (V ⊕ V) :=
  φ.subst (fun v ↦ .var (Sum.inr v))

/-- Finite conjunction of a list of LIA formulas. -/
def conjList : List (LIAFormula V) → LIAFormula V
  | [] => .top
  | φ :: fs => .and φ (conjList fs)

/-- Finite disjunction of a list of LIA formulas. -/
def disjList : List (LIAFormula V) → LIAFormula V
  | [] => .bot
  | φ :: fs => .or φ (disjList fs)

theorem models_conjList (fs : List (LIAFormula V)) (m : Marking V) :
    (conjList fs).models m ↔ ∀ φ ∈ fs, φ.models m := by
  induction fs with
  | nil => simp [conjList]
  | cons φ fs ih =>
    simp only [conjList, models_and, ih, List.mem_cons, forall_eq_or_imp]

theorem models_disjList (fs : List (LIAFormula V)) (m : Marking V) :
    (disjList fs).models m ↔ ∃ φ ∈ fs, φ.models m := by
  induction fs with
  | nil => simp [disjList]
  | cons φ fs ih =>
    simp only [disjList, models_or, ih, List.mem_cons, exists_eq_or_imp]

end BoundedLIAFormula

/-- Pair two markings `(m, m')` as a marking on `P ⊕ P` (unprimed `Sum.inl`, primed `Sum.inr`). -/
def pairMarking {P : Type u} (m m' : Marking P) : Marking (P ⊕ P) :=
  Sum.elim m m'

@[simp]
theorem pairMarking_inl {P : Type u} (m m' : Marking P) (p : P) :
    pairMarking m m' (Sum.inl p) = m p := by rfl

@[simp]
theorem pairMarking_inr {P : Type u} (m m' : Marking P) (p : P) :
    pairMarking m m' (Sum.inr p) = m' p := by rfl

theorem BoundedLIAFormula.models_onLeft {P : Type u} (φ : LIAFormula P) (m m' : Marking P) :
    φ.onLeft.models (pairMarking m m') ↔ φ.models m :=
  BoundedLIAFormula.models_subst_of_marking fun _ ↦ rfl

theorem BoundedLIAFormula.models_onRight {P : Type u} (φ : LIAFormula P) (m m' : Marking P) :
    φ.onRight.models (pairMarking m m') ↔ φ.models m' :=
  BoundedLIAFormula.models_subst_of_marking fun _ ↦ rfl

/-- Helper converting `LIAFormula (P ⊕ P)` unsatisfiability to quantification over pairs of
markings `(m, m')`. -/
theorem BoundedLIAFormula.unsat_pair_iff {P : Type u} (φ : LIAFormula (P ⊕ P)) :
    φ.Unsat ↔ ∀ m m' : Marking P, ¬φ.models (pairMarking m m') := by
  constructor
  · intro h m m'
    exact h (pairMarking m m')
  · intro h mm
    have heq : mm = pairMarking (fun p ↦ mm (Sum.inl p)) (fun p ↦ mm (Sum.inr p)) := by
      funext x
      cases x <;> rfl
    rw [heq]
    exact h _ _

/-- Helper converting `LIAFormula (P ⊕ P)` satisfiability to existential quantification over pairs
of markings `(m, m')`. -/
theorem BoundedLIAFormula.sat_pair_iff {P : Type u} (φ : LIAFormula (P ⊕ P)) :
    φ.Sat ↔ ∃ m m' : Marking P, φ.models (pairMarking m m') := by
  constructor
  · rintro ⟨mm, hmm⟩
    refine ⟨fun p ↦ mm (Sum.inl p), fun p ↦ mm (Sum.inr p), ?_⟩
    have heq : pairMarking (fun p ↦ mm (Sum.inl p)) (fun p ↦ mm (Sum.inr p)) = mm := by
      funext x
      cases x <;> rfl
    rwa [heq]
  · rintro ⟨m, m', hm⟩
    exact ⟨pairMarking m m', hm⟩

/-! ### Presburger Definability and Semilinearity Bridge -/

section PresburgerBridge

open FirstOrder FirstOrder.Language FirstOrder.Language.presburger

/-- Decompose a `LinearExpr (V ⊕ Fin n)` into a pair `(pos, neg)` of Presburger arithmetic terms
such that `e.eval = pos.realize - neg.realize`. -/
private def linearExprToPresburgerTerms {V : Type u} {n : ℕ} :
    LinearExpr (V ⊕ Fin n) → presburger.Term (V ⊕ Fin n) × presburger.Term (V ⊕ Fin n)
  | .const c => if 0 ≤ c then ((c.toNat : presburger.Term _), 0) else (0, ((-c).toNat : _))
  | .var x => (.var x, 0)
  | .add e₁ e₂ =>
      let (p₁, n₁) := linearExprToPresburgerTerms e₁
      let (p₂, n₂) := linearExprToPresburgerTerms e₂
      (p₁ + p₂, n₁ + n₂)
  | .sub e₁ e₂ =>
      let (p₁, n₁) := linearExprToPresburgerTerms e₁
      let (p₂, n₂) := linearExprToPresburgerTerms e₂
      (p₁ + n₂, n₁ + p₂)
  | .smul c e =>
      let (p, q) := linearExprToPresburgerTerms e
      if 0 ≤ c then (c.toNat • p, c.toNat • q) else ((-c).toNat • q, (-c).toNat • p)

private theorem realize_linearExprToPresburgerTerms {V : Type u} {n : ℕ}
    (v : V ⊕ Fin n → ℕ) (e : LinearExpr (V ⊕ Fin n)) :
    ((linearExprToPresburgerTerms e).1.realize (M := ℕ) v : ℤ) -
      ((linearExprToPresburgerTerms e).2.realize (M := ℕ) v : ℤ) =
        e.eval (fun x ↦ (v x : ℤ)) := by
  induction e with
  | const c =>
    unfold linearExprToPresburgerTerms
    split_ifs with hc
    · simp only [realize_natCast, Nat.cast_id, realize_zero, Nat.cast_zero, sub_zero,
        LinearExpr.eval_const]
      omega
    · simp only [realize_zero, realize_natCast, Nat.cast_id, Nat.cast_zero, zero_sub,
        LinearExpr.eval_const]
      omega
  | var x =>
    simp [linearExprToPresburgerTerms, realize_zero]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [linearExprToPresburgerTerms, realize_add, Nat.cast_add, LinearExpr.eval_add]
    linarith
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [linearExprToPresburgerTerms, realize_add, Nat.cast_add, LinearExpr.eval_sub]
    linarith
  | smul c e ih =>
    unfold linearExprToPresburgerTerms
    split_ifs with hc
    · simp only [realize_nsmul, smul_eq_mul, Nat.cast_mul, LinearExpr.eval_smul]
      have hc' : (c.toNat : ℤ) = c := by omega
      rw [hc', ← ih]
      ring
    · simp only [realize_nsmul, smul_eq_mul, Nat.cast_mul, LinearExpr.eval_smul]
      have hc' : ((-c).toNat : ℤ) = -c := by omega
      rw [hc', ← ih]
      ring

/-- Lift a Presburger term over `V ⊕ Fin n` into `V ⊕ Fin (n + 1)` by casting bound variables. -/
private def liftPresburgerTerm {V : Type u} {n : ℕ} (t : presburger.Term (V ⊕ Fin n)) :
    presburger.Term (V ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

private theorem realize_liftPresburgerTerm {V : Type u} {n : ℕ}
    (v : V → ℕ) (xs : Fin n → ℕ) (k : ℕ) (t : presburger.Term (V ⊕ Fin n)) :
    (liftPresburgerTerm t).realize (M := ℕ) (Sum.elim v (Fin.snoc xs k)) =
      t.realize (M := ℕ) (Sum.elim v xs) := by
  simp only [liftPresburgerTerm, Term.realize_relabel]
  congr 1
  funext x
  cases x with
  | inl a => rfl
  | inr i => simp

/-- Translate a `BoundedLIAFormula V n` into Mathlib's `FirstOrder.Language.presburger`
`BoundedFormula V n`. -/
def BoundedLIAFormula.toPresburger {V : Type u} :
    {n : ℕ} → BoundedLIAFormula V n → presburger.BoundedFormula V n
  | _, .atom op e₁ e₂ =>
      let (p₁, n₁) := linearExprToPresburgerTerms e₁
      let (p₂, n₂) := linearExprToPresburgerTerms e₂
      let lhs := p₁ + n₂
      let rhs := p₂ + n₁
      match op with
      | .eq => lhs.bdEqual rhs
      | .le =>
          BoundedFormula.ex
            ((liftPresburgerTerm lhs + .var (Sum.inr (Fin.last _))).bdEqual
              (liftPresburgerTerm rhs))
      | .ge =>
          BoundedFormula.ex
            ((liftPresburgerTerm rhs + .var (Sum.inr (Fin.last _))).bdEqual
              (liftPresburgerTerm lhs))
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .not φ => ∼φ.toPresburger
  | _, .and φ ψ => φ.toPresburger ⊓ ψ.toPresburger
  | _, .or φ ψ => φ.toPresburger ⊔ ψ.toPresburger
  | _, .existsNat φ => BoundedFormula.ex φ.toPresburger
  | _, .forallNat φ => BoundedFormula.all φ.toPresburger

/-- Exact semantic agreement between `BoundedLIAFormula.eval` and Mathlib's
`FirstOrder.Language.presburger` realization on `ℕ`. -/
theorem BoundedLIAFormula.realize_toPresburger {V : Type u} {n : ℕ}
    (φ : BoundedLIAFormula V n) (v : V → ℕ) (xs : Fin n → ℕ) :
    φ.toPresburger.Realize v xs ↔ φ.eval (fun a ↦ (v a : ℤ)) xs := by
  induction φ with
  | @atom l op e₁ e₂ =>
    have h₁ := realize_linearExprToPresburgerTerms (Sum.elim v xs) e₁
    have h₂ := realize_linearExprToPresburgerTerms (Sum.elim v xs) e₂
    have helim : (fun x : V ⊕ Fin l ↦ ((Sum.elim v xs x : ℕ) : ℤ)) =
        Sum.elim (fun a ↦ (v a : ℤ)) (fun i ↦ (xs i : ℤ)) := by
      funext x; cases x <;> rfl
    rw [helim] at h₁ h₂
    cases op with
    | eq =>
      simp only [toPresburger, BoundedFormula.realize_bdEqual, realize_add, eval_atom,
        RelOp.eval_eq]
      omega
    | le =>
      simp only [toPresburger, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
        realize_add, realize_liftPresburgerTerm, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        eval_atom, RelOp.eval_le]
      constructor
      · rintro ⟨k, hk⟩
        omega
      · intro hle
        refine ⟨(linearExprToPresburgerTerms e₂).1.realize (M := ℕ) (Sum.elim v xs) +
          (linearExprToPresburgerTerms e₁).2.realize (M := ℕ) (Sum.elim v xs) -
          ((linearExprToPresburgerTerms e₁).1.realize (M := ℕ) (Sum.elim v xs) +
            (linearExprToPresburgerTerms e₂).2.realize (M := ℕ) (Sum.elim v xs)), ?_⟩
        omega
    | ge =>
      simp only [toPresburger, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
        realize_add, realize_liftPresburgerTerm, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
        eval_atom, RelOp.eval_ge]
      constructor
      · rintro ⟨k, hk⟩
        omega
      · intro hge
        refine ⟨(linearExprToPresburgerTerms e₁).1.realize (M := ℕ) (Sum.elim v xs) +
          (linearExprToPresburgerTerms e₂).2.realize (M := ℕ) (Sum.elim v xs) -
          ((linearExprToPresburgerTerms e₂).1.realize (M := ℕ) (Sum.elim v xs) +
            (linearExprToPresburgerTerms e₁).2.realize (M := ℕ) (Sum.elim v xs)), ?_⟩
        omega
  | top => simp [toPresburger]
  | bot => simp [toPresburger]
  | not φ ih => simp [toPresburger, ih]
  | and φ ψ ih₁ ih₂ => simp [toPresburger, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [toPresburger, ih₁, ih₂]
  | existsNat φ ih =>
    simp only [toPresburger, BoundedFormula.realize_ex, eval_existsNat]
    exact exists_congr fun k ↦ ih (Fin.snoc xs k)
  | forallNat φ ih =>
    simp only [toPresburger, BoundedFormula.realize_all, eval_forallNat]
    exact forall_congr' fun k ↦ ih (Fin.snoc xs k)

/-- Every `LIAFormula P` defines a Presburger-definable subset of `P → ℕ` in Mathlib's
`FirstOrder.Language.presburger`. -/
theorem BoundedLIAFormula.definable_sem {P : Type u} (φ : LIAFormula P) :
    (∅ : Set ℕ).Definable presburger φ.sem := by
  rw [Set.empty_definable_iff]
  refine ⟨φ.toPresburger, ?_⟩
  ext m
  simp only [BoundedLIAFormula.mem_sem_iff, Set.mem_ofPred_eq, Formula.Realize,
    BoundedLIAFormula.models]
  exact (BoundedLIAFormula.realize_toPresburger φ m Fin.elim0).symm

/-- Every `LIAFormula P` over a finite set of places defines a semilinear set (`IsSemilinearSet`)
in `ℕ^P` (`main.tex:402-404`, `657-666`). -/
theorem BoundedLIAFormula.isSemilinearSet_sem {P : Type u} [Finite P] (φ : LIAFormula P) :
    IsSemilinearSet φ.sem :=
  (definable_iff_isSemilinearSet (A := (∅ : Set ℕ))).mp φ.definable_sem

end PresburgerBridge

/-! ### Petri Net Linear Predicates — Equations (1)–(6) (`main.tex:526-548`) -/

section PetriNetFormulas

variable {P : Type u} {T : Type v}

/-- **Equation (1)** (`main.tex:527-528`):
`GEQ_m(p) := ⋀_{p ∈ P} (p ≥ m(p))`. -/
noncomputable def geqFormula [Fintype P] (m : Marking P) : QFLIAFormula P :=
  QFLIAFormula.conjList <|
    Finset.univ.toList.map fun p ↦
      QFLIAFormula.atom .ge (.var p) (.const (m p : ℤ))

/-- Semantic characterization of `GEQ_m`: `m' ⊨ GEQ_m ↔ m ≤ m'`. -/
theorem models_geqFormula [Fintype P] (m m' : Marking P) :
    (geqFormula m).models m' ↔ m ≤ m' := by
  unfold geqFormula
  rw [QFLIAFormula.models_conjList]
  constructor
  · intro h p
    have hmem : QFLIAFormula.atom .ge (.var p) (.const (m p : ℤ)) ∈
        Finset.univ.toList.map fun q ↦ QFLIAFormula.atom .ge (.var q) (.const (m q : ℤ)) :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
    have hp := h _ hmem
    simp only [QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_const,
      RelOp.eval_ge] at hp
    exact Int.ofNat_le.mp hp
  · intro hle φ hφ
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    simp only [QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_const,
      RelOp.eval_ge]
    exact Int.ofNat_le.mpr (hle p)

/-- Exact equality formula `EQ_m(p) := ⋀_{p ∈ P} (p = m(p))`, used for singleton initial-state
predicates `⟦𝕀⟧ = {m₀}` (`main.tex:687-688`). -/
noncomputable def eqMarkingFormula [Fintype P] (m : Marking P) : QFLIAFormula P :=
  QFLIAFormula.conjList <|
    Finset.univ.toList.map fun p ↦
      QFLIAFormula.atom .eq (.var p) (.const (m p : ℤ))

/-- Semantic characterization of `eqMarkingFormula`: `m' ⊨ EQ_m ↔ m' = m`. -/
theorem models_eqMarkingFormula [Fintype P] (m m' : Marking P) :
    (eqMarkingFormula m).models m' ↔ m' = m := by
  unfold eqMarkingFormula
  rw [QFLIAFormula.models_conjList]
  constructor
  · intro h
    ext p
    have hmem : QFLIAFormula.atom .eq (.var p) (.const (m p : ℤ)) ∈
        Finset.univ.toList.map fun q ↦ QFLIAFormula.atom .eq (.var q) (.const (m q : ℤ)) :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
    have hp := h _ hmem
    simp only [QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_const,
      RelOp.eval_eq] at hp
    exact Int.ofNat.inj hp
  · rintro rfl φ hφ
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    simp

/-- **Equation (2)** (`eq:enbl`, `main.tex:529-530`):
`ENBL_t(p) := ⋀_{p ∈ P} (p ≥ pre(t)(p))`. -/
noncomputable def enblFormula [Fintype P] (N : PetriNet P T) (t : T) : QFLIAFormula P :=
  QFLIAFormula.conjList <|
    Finset.univ.toList.map fun p ↦
      QFLIAFormula.atom .ge (.var p) (.const (N.pre t p : ℤ))

/-- Exact syntactic equality in Equation (2) (`eq:enbl`, `main.tex:530`):
`ENBL_t(p) = GEQ_{H(t)}(p)`. -/
theorem enblFormula_eq_geqFormula_hurdle [Fintype P] (N : PetriNet P T) (t : T) :
    enblFormula N t = geqFormula (N.hurdle [t]) := by
  change QFLIAFormula.conjList (Finset.univ.toList.map fun p ↦
    QFLIAFormula.atom .ge (.var p) (.const (N.pre t p : ℤ))) = geqFormula (N.hurdle [t])
  simp [geqFormula, PetriNet.hurdle_singleton]

/-- Semantic characterization of `ENBL_t`: `m ⊨ ENBL_t ↔ t` is enabled at `m`. -/
theorem models_enblFormula [Fintype P] (N : PetriNet P T) (t : T) (m : Marking P) :
    (enblFormula N t).models m ↔ N.IsEnabled t m := by
  rw [enblFormula_eq_geqFormula_hurdle N t, models_geqFormula, PetriNet.hurdle_singleton,
    PetriNet.isEnabled_iff]
  rfl

/-- **Equation (3)** (`eq:delta`, `main.tex:531-534`):
`Δ_t(p, p') := ⋀_{p ∈ P} (p' = p + post(t)(p) - pre(t)(p))`. -/
noncomputable def deltaFormula [Fintype P] (N : PetriNet P T) (t : T) : QFLIAFormula (P ⊕ P) :=
  QFLIAFormula.conjList <|
    Finset.univ.toList.map fun p ↦
      QFLIAFormula.atom .eq (.var (Sum.inr p))
        (.sub (.add (.var (Sum.inl p)) (.const (N.post t p : ℤ))) (.const (N.pre t p : ℤ)))

/-- Semantic characterization of `Δ_t`:
`(m, m') ⊨ Δ_t ↔ ∀ p, m'(p) = m(p) + Δ(t)(p)`. -/
theorem models_deltaFormula [Fintype P] (N : PetriNet P T) (t : T) (m m' : Marking P) :
    (deltaFormula N t).models (pairMarking m m') ↔
      ∀ p, (m' p : ℤ) = (m p : ℤ) + N.displacement t p := by
  unfold deltaFormula
  rw [QFLIAFormula.models_conjList]
  constructor
  · intro h p
    have hmem : QFLIAFormula.atom .eq (.var (Sum.inr p))
        (.sub (.add (.var (Sum.inl p)) (.const (N.post t p : ℤ))) (.const (N.pre t p : ℤ))) ∈
        Finset.univ.toList.map fun q ↦
          QFLIAFormula.atom .eq (.var (Sum.inr q))
            (.sub (.add (.var (Sum.inl q)) (.const (N.post t q : ℤ)))
              (.const (N.pre t q : ℤ))) :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
    have hp := h _ hmem
    simp only [QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_sub,
      LinearExpr.eval_add, LinearExpr.eval_const, pairMarking_inr, pairMarking_inl,
      RelOp.eval_eq] at hp
    rw [PetriNet.displacement_apply]
    linarith
  · intro hdisp φ hφ
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    have hp := hdisp p
    rw [PetriNet.displacement_apply] at hp
    simp only [QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_sub,
      LinearExpr.eval_add, LinearExpr.eval_const, pairMarking_inr, pairMarking_inl,
      RelOp.eval_eq]
    linarith

/-- **Equation (4)** (`main.tex:535-537`): `EQ(p, p') := ⋀_{p ∈ P} (p' = p)`. -/
noncomputable def eqFormula [Fintype P] : QFLIAFormula (P ⊕ P) :=
  QFLIAFormula.conjList <|
    Finset.univ.toList.map fun p ↦
      QFLIAFormula.atom .eq (.var (Sum.inr p)) (.var (Sum.inl p))

/-- Semantic characterization of `EQ`: `(m, m') ⊨ EQ ↔ m = m'`. -/
theorem models_eqFormula [Fintype P] (m m' : Marking P) :
    (eqFormula (P := P)).models (pairMarking m m') ↔ m = m' := by
  unfold eqFormula
  rw [QFLIAFormula.models_conjList]
  constructor
  · intro h
    ext p
    have hmem : QFLIAFormula.atom .eq (.var (Sum.inr p)) (.var (Sum.inl p)) ∈
        Finset.univ.toList.map fun q ↦
          QFLIAFormula.atom .eq (.var (Sum.inr q)) (.var (Sum.inl q)) :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
    have hp := h _ hmem
    simp only [QFLIAFormula.models_atom, LinearExpr.eval_var, pairMarking_inr, pairMarking_inl,
      RelOp.eval_eq] at hp
    exact (Int.ofNat.inj hp).symm
  · rintro rfl φ hφ
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    simp

/-- Helper lifting a QF-LIA formula over `P` to unprimed variables `Sum.inl` in `P ⊕ P`. -/
def QFLIAFormula.onLeft (φ : QFLIAFormula P) : QFLIAFormula (P ⊕ P) :=
  φ.subst (fun p ↦ .var (Sum.inl p))

theorem QFLIAFormula.models_onLeft (φ : QFLIAFormula P) (m m' : Marking P) :
    φ.onLeft.models (pairMarking m m') ↔ φ.models m := by
  change (φ.subst (fun p ↦ .var (Sum.inl p))).eval (fun x ↦ (pairMarking m m' x : ℤ)) ↔
    φ.eval (fun p ↦ (m p : ℤ))
  rw [QFLIAFormula.eval_subst]
  rfl

/-- **Equation (5)** (`main.tex:539-543`):
`FIRE_t(p, p') := EQ(p, p') ∨ (ENBL_t(p) ∧ Δ_t(p, p'))`. -/
noncomputable def fireFormula [Fintype P] (N : PetriNet P T) (t : T) : QFLIAFormula (P ⊕ P) :=
  .or eqFormula (.and (enblFormula N t).onLeft (deltaFormula N t))

/-- Semantic characterization of `FIRE_t`: `(m, m') ⊨ FIRE_t ↔ m = m' ∨ m -[t]-> m'`. -/
theorem models_fireFormula [Fintype P] (N : PetriNet P T) (t : T) (m m' : Marking P) :
    (fireFormula N t).models (pairMarking m m') ↔ m = m' ∨ N.Fires m t m' := by
  unfold fireFormula
  rw [QFLIAFormula.models_or, QFLIAFormula.models_and, models_eqFormula,
    QFLIAFormula.models_onLeft, models_enblFormula N t m, models_deltaFormula N t m m',
    PetriNet.fires_iff_displacement]

/-- **Equation (6)** (`main.tex:544-547`):
`T(p, p') := EQ(p, p') ∨ ⋁_{t ∈ T} (ENBL_t(p) ∧ Δ_t(p, p'))`. -/
noncomputable def transFormula [Fintype P] [Fintype T] (N : PetriNet P T) : QFLIAFormula (P ⊕ P) :=
  .or eqFormula <|
    QFLIAFormula.disjList <|
      Finset.univ.toList.map fun t ↦
        .and (enblFormula N t).onLeft (deltaFormula N t)

/-- Semantic characterization of `T(p, p')`:
`(m, m') ⊨ T ↔ m = m' ∨ ∃ t, m -[t]-> m'` (the reflexive closure of `N.toLTS.UnlabelledTr`). -/
theorem models_transFormula [Fintype P] [Fintype T] (N : PetriNet P T) (m m' : Marking P) :
    (transFormula N).models (pairMarking m m') ↔ m = m' ∨ N.toLTS.UnlabelledTr m m' := by
  unfold transFormula
  rw [QFLIAFormula.models_or, models_eqFormula, QFLIAFormula.models_disjList]
  refine or_congr_right ?_
  constructor
  · rintro ⟨φ, hφ, hm⟩
    rcases List.mem_map.mp hφ with ⟨t, _, rfl⟩
    rw [QFLIAFormula.models_and, QFLIAFormula.models_onLeft, models_enblFormula,
      models_deltaFormula] at hm
    exact ⟨t, (N.toLTS_tr m t m').mpr ((PetriNet.fires_iff_displacement N m t m').mpr hm)⟩
  · rintro ⟨t, htr⟩
    refine ⟨.and (enblFormula N t).onLeft (deltaFormula N t),
      List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩, ?_⟩
    rw [QFLIAFormula.models_and, QFLIAFormula.models_onLeft, models_enblFormula,
      models_deltaFormula]
    exact (PetriNet.fires_iff_displacement N m t m').mp ((N.toLTS_tr m t m').mp htr)

end PetriNetFormulas

end Papers.arxiv_2208_03043
