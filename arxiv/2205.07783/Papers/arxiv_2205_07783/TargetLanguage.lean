module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "Strong Equivalence of
   Logic Programs with Counting", arXiv:2205.07783, https://arxiv.org/abs/2205.07783. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07783.SyntaxSemantics
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Two-Sorted Target Language (`σ₀`, `σ₁`) and Grounding Operator `gr`

This module formalizes the two-sorted first-order languages over signatures `σ₀` and `σ₁`
(Sections 6--7 of Lifschitz, `arXiv:2205.07783`) together with the recursive grounding operator
`gr` into infinitary propositional formulas over extended precomputed atoms (Section 9).

## Main definitions

* `Papers.arxiv_2205_07783.IntTerm`, `GenTerm`: integer-sort and general-sort terms.
* `Papers.arxiv_2205_07783.Formula₀`, `AggPredIndex`, `Formula₁`: first-order formulas over
  `σ₀` and `σ₁` (with `Atleast^{X;V}_F` and `Atmost^{X;V}_F` predicates).
* `Papers.arxiv_2205_07783.ExtAtom`, `grEnv₀`, `gr₀`, `grEnv₁`, `gr₁`: extended precomputed
  atoms and the grounding operators `gr`.

## Main results

* `Papers.arxiv_2205_07783.grEnv₁_toFormula₁`: `gr₁` on `σ₀`-formulas factors through `gr₀`
  and `ExtAtom.base`.
* `Papers.arxiv_2205_07783.grEnv₀_substGenMap`, `grEnv₁_substGen`, `grEnv₁_substInt`:
  grounding commutes with capture-free term substitution.
-/

public section

namespace Papers.arxiv_2205_07783

/-! ### Two-Sorted Terms (`σ₀` and `σ₁`, Section 6) -/

/-- Terms of sort *integer*: integer variables, integer numerals, and `+`, `-`, `×`. -/
inductive IntTerm : Type
  | var : IntVar → IntTerm
  | num : ℤ → IntTerm
  | add : IntTerm → IntTerm → IntTerm
  | sub : IntTerm → IntTerm → IntTerm
  | mul : IntTerm → IntTerm → IntTerm
  deriving DecidableEq

/-- Terms of sort *general*: integer terms (subsort), general variables, and arbitrary
precomputed terms. -/
inductive GenTerm (Sym : Type) : Type
  | ofInt : IntTerm → GenTerm Sym
  | var : GenVar → GenTerm Sym
  | precomp : PrecomputedTerm Sym → GenTerm Sym
  deriving DecidableEq

namespace IntTerm

/-- Integer variables occurring in an integer term. -/
@[expose] def vars : IntTerm → Finset IntVar
  | .var i => {i}
  | .num _ => ∅
  | .add t₁ t₂ => vars t₁ ∪ vars t₂
  | .sub t₁ t₂ => vars t₁ ∪ vars t₂
  | .mul t₁ t₂ => vars t₁ ∪ vars t₂

/-- Substitution of an integer term for an integer variable. -/
@[expose] def substInt (t : IntTerm) (i : IntVar) (s : IntTerm) : IntTerm :=
  match t with
  | .var j => if j = i then s else .var j
  | .num n => .num n
  | .add t₁ t₂ => .add (t₁.substInt i s) (t₂.substInt i s)
  | .sub t₁ t₂ => .sub (t₁.substInt i s) (t₂.substInt i s)
  | .mul t₁ t₂ => .mul (t₁.substInt i s) (t₂.substInt i s)

/-- Ground evaluation of an integer term under an integer-variable assignment `ρi`. -/
@[expose] def eval (ρi : IntVar → ℤ) : IntTerm → ℤ
  | .var i => ρi i
  | .num n => n
  | .add t₁ t₂ => eval ρi t₁ + eval ρi t₂
  | .sub t₁ t₂ => eval ρi t₁ - eval ρi t₂
  | .mul t₁ t₂ => eval ρi t₁ * eval ρi t₂

@[simp] theorem eval_var (ρi : IntVar → ℤ) (i : IntVar) : eval ρi (.var i) = ρi i := by rfl
@[simp] theorem eval_num (ρi : IntVar → ℤ) (n : ℤ) : eval ρi (.num n) = n := by rfl
@[simp] theorem eval_add (ρi : IntVar → ℤ) (t₁ t₂ : IntTerm) :
    eval ρi (.add t₁ t₂) = eval ρi t₁ + eval ρi t₂ := by rfl
@[simp] theorem eval_sub (ρi : IntVar → ℤ) (t₁ t₂ : IntTerm) :
    eval ρi (.sub t₁ t₂) = eval ρi t₁ - eval ρi t₂ := by rfl
@[simp] theorem eval_mul (ρi : IntVar → ℤ) (t₁ t₂ : IntTerm) :
    eval ρi (.mul t₁ t₂) = eval ρi t₁ * eval ρi t₂ := by rfl

theorem eval_congr {ρ₁ ρ₂ : IntVar → ℤ} {t : IntTerm} (h : ∀ i ∈ t.vars, ρ₁ i = ρ₂ i) :
    t.eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | var i => exact h i (Finset.mem_singleton_self i)
  | num _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [eval_add]
    rw [ih₁ (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
      ih₂ (fun i hi ↦ h i (Finset.mem_union_right _ hi))]
  | sub t₁ t₂ ih₁ ih₂ =>
    simp only [eval_sub]
    rw [ih₁ (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
      ih₂ (fun i hi ↦ h i (Finset.mem_union_right _ hi))]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [eval_mul]
    rw [ih₁ (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
      ih₂ (fun i hi ↦ h i (Finset.mem_union_right _ hi))]

theorem eval_substInt (ρi : IntVar → ℤ) (i : IntVar) (s t : IntTerm) :
    (t.substInt i s).eval ρi = t.eval (Function.update ρi i (s.eval ρi)) := by
  induction t with
  | var j =>
    by_cases h : j = i
    · subst h; simp [substInt]
    · simp [substInt, h, Function.update_of_ne]
  | num _ => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [substInt, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ => simp [substInt, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [substInt, ih₁, ih₂]

end IntTerm

namespace GenTerm

variable {Sym : Type}

/-- General variables occurring in a general term. -/
@[expose] def genVars : GenTerm Sym → Finset GenVar
  | .ofInt _ => ∅
  | .var x => {x}
  | .precomp _ => ∅

/-- Integer variables occurring in a general term. -/
@[expose] def intVars : GenTerm Sym → Finset IntVar
  | .ofInt t => t.vars
  | .var _ => ∅
  | .precomp _ => ∅

@[simp] theorem genVars_ofInt (t : IntTerm) : (GenTerm.ofInt (Sym := Sym) t).genVars = ∅ := by rfl
@[simp] theorem genVars_var (x : GenVar) : (GenTerm.var (Sym := Sym) x).genVars = {x} := by rfl
@[simp] theorem genVars_precomp (r : PrecomputedTerm Sym) :
    (GenTerm.precomp r).genVars = ∅ := by rfl

@[simp] theorem intVars_ofInt (t : IntTerm) :
    (GenTerm.ofInt (Sym := Sym) t).intVars = t.vars := by rfl
@[simp] theorem intVars_var (x : GenVar) : (GenTerm.var (Sym := Sym) x).intVars = ∅ := by rfl
@[simp] theorem intVars_precomp (r : PrecomputedTerm Sym) :
    (GenTerm.precomp r).intVars = ∅ := by rfl

/-- Simultaneous general-variable substitution in a general term. -/
@[expose] def substGenMap (σ : GenVar → GenTerm Sym) : GenTerm Sym → GenTerm Sym
  | .ofInt t => .ofInt t
  | .var x => σ x
  | .precomp r => .precomp r

/-- Single general-variable substitution in a general term. -/
@[expose] def substGen (t : GenTerm Sym) (x : GenVar) (s : GenTerm Sym) : GenTerm Sym :=
  t.substGenMap (Function.update GenTerm.var x s)

@[simp] theorem substGen_var_self (x : GenVar) (s : GenTerm Sym) :
    (GenTerm.var x).substGen x s = s := by
  simp [substGen, substGenMap]

theorem substGen_var_ne {x y : GenVar} (h : y ≠ x) (s : GenTerm Sym) :
    (GenTerm.var y).substGen x s = .var y := by
  simp [substGen, substGenMap, Function.update_of_ne h]

@[simp] theorem substGen_ofInt (t : IntTerm) (x : GenVar) (s : GenTerm Sym) :
    (GenTerm.ofInt t).substGen x s = .ofInt t := by rfl

@[simp] theorem substGen_precomp (r : PrecomputedTerm Sym) (x : GenVar) (s : GenTerm Sym) :
    (GenTerm.precomp r).substGen x s = .precomp r := by rfl

/-- Single integer-variable substitution in a general term. -/
@[expose] def substInt (t : GenTerm Sym) (i : IntVar) (s : IntTerm) : GenTerm Sym :=
  match t with
  | .ofInt u => .ofInt (u.substInt i s)
  | .var x => .var x
  | .precomp r => .precomp r

/-- Ground evaluation of a general term under assignments `ρg`, `ρi`. -/
@[expose] def eval (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ) :
    GenTerm Sym → PrecomputedTerm Sym
  | .ofInt t => .num (t.eval ρi)
  | .var x => ρg x
  | .precomp r => r

@[simp] theorem eval_ofInt (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ) (t : IntTerm) :
    eval ρg ρi (.ofInt t) = .num (t.eval ρi) := by rfl
@[simp] theorem eval_var (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ) (x : GenVar) :
    eval ρg ρi (.var x) = ρg x := by rfl
@[simp] theorem eval_precomp (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (r : PrecomputedTerm Sym) : eval ρg ρi (.precomp r) = r := by rfl

theorem eval_congr {ρg₁ ρg₂ : GenVar → PrecomputedTerm Sym} {ρi₁ ρi₂ : IntVar → ℤ}
    {t : GenTerm Sym}
    (hg : ∀ x ∈ t.genVars, ρg₁ x = ρg₂ x)
    (hi : ∀ i ∈ t.intVars, ρi₁ i = ρi₂ i) :
    t.eval ρg₁ ρi₁ = t.eval ρg₂ ρi₂ := by
  cases t with
  | ofInt s => exact congrArg PrecomputedTerm.num (IntTerm.eval_congr hi)
  | var x => exact hg x (Finset.mem_singleton_self x)
  | precomp _ => rfl

theorem eval_substGenMap (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (σ : GenVar → GenTerm Sym) (t : GenTerm Sym) :
    (t.substGenMap σ).eval ρg ρi = t.eval (fun x ↦ (σ x).eval ρg ρi) ρi := by
  cases t <;> rfl

theorem eval_substGen (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (x : GenVar) (s t : GenTerm Sym) :
    (t.substGen x s).eval ρg ρi = t.eval (Function.update ρg x (s.eval ρg ρi)) ρi := by
  cases t with
  | ofInt _ => rfl
  | var y =>
    by_cases h : y = x
    · subst h; simp [substGen, substGenMap]
    · simp [substGen, substGenMap, Function.update_of_ne h]
  | precomp _ => rfl

theorem eval_substInt (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (i : IntVar) (s : IntTerm) (t : GenTerm Sym) :
    (t.substInt i s).eval ρg ρi = t.eval ρg (Function.update ρi i (s.eval ρi)) := by
  cases t with
  | ofInt u => simp [substInt, IntTerm.eval_substInt]
  | var _ => rfl
  | precomp _ => rfl

end GenTerm

/-! ### First-Order Formulas over `σ₀` (Section 6) -/

/-- First-order formulas over the two-sorted signature `σ₀` (Section 6 of `arXiv:2205.07783`). -/
inductive Formula₀ (Sym : Type) : Type
  | bot : Formula₀ Sym
  | top : Formula₀ Sym
  | pred : Sym → List (GenTerm Sym) → Formula₀ Sym
  | cmp : CmpOp → GenTerm Sym → GenTerm Sym → Formula₀ Sym
  | and : Formula₀ Sym → Formula₀ Sym → Formula₀ Sym
  | or : Formula₀ Sym → Formula₀ Sym → Formula₀ Sym
  | imp : Formula₀ Sym → Formula₀ Sym → Formula₀ Sym
  | forallGen : GenVar → Formula₀ Sym → Formula₀ Sym
  | existsGen : GenVar → Formula₀ Sym → Formula₀ Sym
  | forallInt : IntVar → Formula₀ Sym → Formula₀ Sym
  | existsInt : IntVar → Formula₀ Sym → Formula₀ Sym
  deriving DecidableEq

namespace Formula₀

variable {Sym : Type}

/-- Negation `¬F` over `σ₀`. -/
@[expose] def neg (F : Formula₀ Sym) : Formula₀ Sym := .imp F .bot

/-- Biconditional `F ↔ G` over `σ₀`. -/
@[expose] def iff (F G : Formula₀ Sym) : Formula₀ Sym := .and (.imp F G) (.imp G F)

/-- Universal quantification over a list of general variables. -/
@[expose] def forallGenList : List GenVar → Formula₀ Sym → Formula₀ Sym
  | [], F => F
  | x :: xs, F => .forallGen x (forallGenList xs F)

/-- Existential quantification over a list of general variables. -/
@[expose] def existsGenList : List GenVar → Formula₀ Sym → Formula₀ Sym
  | [], F => F
  | x :: xs, F => .existsGen x (existsGenList xs F)

/-- Conjunction of a list of `σ₀`-formulas. -/
@[expose] def conjList : List (Formula₀ Sym) → Formula₀ Sym
  | [] => .top
  | F :: Fs => .and F (conjList Fs)

/-- Disjunction of a list of `σ₀`-formulas. -/
@[expose] def disjList : List (Formula₀ Sym) → Formula₀ Sym
  | [] => .bot
  | F :: Fs => .or F (disjList Fs)

/-- Free general variables of a `σ₀`-formula. -/
@[expose] def freeGenVars : Formula₀ Sym → Finset GenVar
  | .bot | .top => ∅
  | .pred _ ts => ts.foldr (fun t acc ↦ t.genVars ∪ acc) ∅
  | .cmp _ t₁ t₂ => t₁.genVars ∪ t₂.genVars
  | .and F G | .or F G | .imp F G => freeGenVars F ∪ freeGenVars G
  | .forallGen x F | .existsGen x F => (freeGenVars F).erase x
  | .forallInt _ F | .existsInt _ F => freeGenVars F

/-- Free integer variables of a `σ₀`-formula. -/
@[expose] def freeIntVars : Formula₀ Sym → Finset IntVar
  | .bot | .top => ∅
  | .pred _ ts => ts.foldr (fun t acc ↦ t.intVars ∪ acc) ∅
  | .cmp _ t₁ t₂ => t₁.intVars ∪ t₂.intVars
  | .and F G | .or F G | .imp F G => freeIntVars F ∪ freeIntVars G
  | .forallGen _ F | .existsGen _ F => freeIntVars F
  | .forallInt i F | .existsInt i F => (freeIntVars F).erase i

/-- All general variables (free or bound) occurring in a `σ₀`-formula. -/
@[expose] def allGenVars : Formula₀ Sym → Finset GenVar
  | .bot | .top => ∅
  | .pred _ ts => ts.foldr (fun t acc ↦ t.genVars ∪ acc) ∅
  | .cmp _ t₁ t₂ => t₁.genVars ∪ t₂.genVars
  | .and F G | .or F G | .imp F G => allGenVars F ∪ allGenVars G
  | .forallGen x F | .existsGen x F => insert x (allGenVars F)
  | .forallInt _ F | .existsInt _ F => allGenVars F

/-- Simultaneous substitution of general terms for free general variables in a `σ₀`-formula. -/
@[expose] def substGenMap (σ : GenVar → GenTerm Sym) : Formula₀ Sym → Formula₀ Sym
  | .bot => .bot
  | .top => .top
  | .pred p ts => .pred p (ts.map (GenTerm.substGenMap σ))
  | .cmp op t₁ t₂ => .cmp op (t₁.substGenMap σ) (t₂.substGenMap σ)
  | .and F G => .and (substGenMap σ F) (substGenMap σ G)
  | .or F G => .or (substGenMap σ F) (substGenMap σ G)
  | .imp F G => .imp (substGenMap σ F) (substGenMap σ G)
  | .forallGen x F => .forallGen x (substGenMap (Function.update σ x (.var x)) F)
  | .existsGen x F => .existsGen x (substGenMap (Function.update σ x (.var x)) F)
  | .forallInt i F => .forallInt i (substGenMap σ F)
  | .existsInt i F => .existsInt i (substGenMap σ F)

/-- Capture-freedom condition for simultaneous general-variable substitution `σ` on `F`. -/
@[expose] def SubstitutableGenMap (σ : GenVar → GenTerm Sym) : Formula₀ Sym → Prop
  | .bot | .top | .pred _ _ | .cmp _ _ _ => True
  | .and F G | .or F G | .imp F G => SubstitutableGenMap σ F ∧ SubstitutableGenMap σ G
  | .forallGen x F | .existsGen x F =>
    SubstitutableGenMap (Function.update σ x (.var x)) F ∧
      ∀ y ∈ F.freeGenVars, y ≠ x → x ∉ (σ y).genVars
  | .forallInt i F | .existsInt i F =>
    SubstitutableGenMap σ F ∧ ∀ y ∈ F.freeGenVars, i ∉ (σ y).intVars

@[simp] theorem freeGenVars_bot : (Formula₀.bot (Sym := Sym)).freeGenVars = ∅ := by rfl
@[simp] theorem freeGenVars_top : (Formula₀.top (Sym := Sym)).freeGenVars = ∅ := by rfl
@[simp] theorem freeGenVars_pred (p : Sym) (ts : List (GenTerm Sym)) :
    (Formula₀.pred p ts).freeGenVars = ts.foldr (fun t acc ↦ t.genVars ∪ acc) ∅ := by rfl
@[simp] theorem freeGenVars_cmp (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    (Formula₀.cmp op t₁ t₂).freeGenVars = t₁.genVars ∪ t₂.genVars := by rfl
@[simp] theorem freeGenVars_and (F G : Formula₀ Sym) :
    (Formula₀.and F G).freeGenVars = F.freeGenVars ∪ G.freeGenVars := by rfl
@[simp] theorem freeGenVars_or (F G : Formula₀ Sym) :
    (Formula₀.or F G).freeGenVars = F.freeGenVars ∪ G.freeGenVars := by rfl
@[simp] theorem freeGenVars_imp (F G : Formula₀ Sym) :
    (Formula₀.imp F G).freeGenVars = F.freeGenVars ∪ G.freeGenVars := by rfl
@[simp] theorem freeGenVars_neg (F : Formula₀ Sym) :
    F.neg.freeGenVars = F.freeGenVars := by simp [neg, freeGenVars]
@[simp] theorem freeGenVars_forallGen (x : GenVar) (F : Formula₀ Sym) :
    (Formula₀.forallGen x F).freeGenVars = F.freeGenVars.erase x := by rfl
@[simp] theorem freeGenVars_existsGen (x : GenVar) (F : Formula₀ Sym) :
    (Formula₀.existsGen x F).freeGenVars = F.freeGenVars.erase x := by rfl
@[simp] theorem freeGenVars_forallInt (i : IntVar) (F : Formula₀ Sym) :
    (Formula₀.forallInt i F).freeGenVars = F.freeGenVars := by rfl
@[simp] theorem freeGenVars_existsInt (i : IntVar) (F : Formula₀ Sym) :
    (Formula₀.existsInt i F).freeGenVars = F.freeGenVars := by rfl

@[simp] theorem freeIntVars_bot : (Formula₀.bot (Sym := Sym)).freeIntVars = ∅ := by rfl
@[simp] theorem freeIntVars_top : (Formula₀.top (Sym := Sym)).freeIntVars = ∅ := by rfl
@[simp] theorem freeIntVars_pred (p : Sym) (ts : List (GenTerm Sym)) :
    (Formula₀.pred p ts).freeIntVars = ts.foldr (fun t acc ↦ t.intVars ∪ acc) ∅ := by rfl
@[simp] theorem freeIntVars_cmp (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    (Formula₀.cmp op t₁ t₂).freeIntVars = t₁.intVars ∪ t₂.intVars := by rfl
@[simp] theorem freeIntVars_and (F G : Formula₀ Sym) :
    (Formula₀.and F G).freeIntVars = F.freeIntVars ∪ G.freeIntVars := by rfl
@[simp] theorem freeIntVars_or (F G : Formula₀ Sym) :
    (Formula₀.or F G).freeIntVars = F.freeIntVars ∪ G.freeIntVars := by rfl
@[simp] theorem freeIntVars_imp (F G : Formula₀ Sym) :
    (Formula₀.imp F G).freeIntVars = F.freeIntVars ∪ G.freeIntVars := by rfl
@[simp] theorem freeIntVars_neg (F : Formula₀ Sym) :
    F.neg.freeIntVars = F.freeIntVars := by simp [neg, freeIntVars]
@[simp] theorem freeIntVars_forallGen (x : GenVar) (F : Formula₀ Sym) :
    (Formula₀.forallGen x F).freeIntVars = F.freeIntVars := by rfl
@[simp] theorem freeIntVars_existsGen (x : GenVar) (F : Formula₀ Sym) :
    (Formula₀.existsGen x F).freeIntVars = F.freeIntVars := by rfl
@[simp] theorem freeIntVars_forallInt (i : IntVar) (F : Formula₀ Sym) :
    (Formula₀.forallInt i F).freeIntVars = F.freeIntVars.erase i := by rfl
@[simp] theorem freeIntVars_existsInt (i : IntVar) (F : Formula₀ Sym) :
    (Formula₀.existsInt i F).freeIntVars = F.freeIntVars.erase i := by rfl

theorem freeGenVars_subset_allGenVars (F : Formula₀ Sym) : F.freeGenVars ⊆ F.allGenVars := by
  induction F with
  | bot | top | pred _ _ | cmp _ _ _ => exact Finset.Subset.refl _
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    exact Finset.union_subset_union ih1 ih2
  | forallGen x _ ih | existsGen x _ ih =>
    intro y hy
    exact Finset.mem_insert_of_mem (ih (Finset.mem_of_mem_erase hy))
  | forallInt _ _ ih | existsInt _ _ ih => exact ih

theorem freeGenVars_existsGenList (xs : List GenVar) (F : Formula₀ Sym) :
    (existsGenList xs F).freeGenVars = F.freeGenVars \ xs.toFinset := by
  induction xs with
  | nil => simp [existsGenList]
  | cons x xs ih =>
    ext y
    simp only [existsGenList, freeGenVars_existsGen, ih, Finset.mem_erase, Finset.mem_sdiff,
      List.toFinset_cons, Finset.mem_insert, not_or]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem freeIntVars_existsGenList (xs : List GenVar) (F : Formula₀ Sym) :
    (existsGenList xs F).freeIntVars = F.freeIntVars := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem freeGenVars_forallGenList (xs : List GenVar) (F : Formula₀ Sym) :
    (forallGenList xs F).freeGenVars = F.freeGenVars \ xs.toFinset := by
  induction xs with
  | nil => simp [forallGenList]
  | cons x xs ih =>
    ext y
    simp only [forallGenList, freeGenVars_forallGen, ih, Finset.mem_erase, Finset.mem_sdiff,
      List.toFinset_cons, Finset.mem_insert, not_or]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem freeIntVars_forallGenList (xs : List GenVar) (F : Formula₀ Sym) :
    (forallGenList xs F).freeIntVars = F.freeIntVars := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem freeGenVars_conjList (Fs : List (Formula₀ Sym)) :
    (conjList Fs).freeGenVars = Fs.foldr (fun F acc ↦ F.freeGenVars ∪ acc) ∅ := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih => simp [conjList, ih]

theorem freeIntVars_conjList (Fs : List (Formula₀ Sym)) :
    (conjList Fs).freeIntVars = Fs.foldr (fun F acc ↦ F.freeIntVars ∪ acc) ∅ := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih => simp [conjList, ih]

theorem freeGenVars_disjList (Fs : List (Formula₀ Sym)) :
    (disjList Fs).freeGenVars = Fs.foldr (fun F acc ↦ F.freeGenVars ∪ acc) ∅ := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih => simp [disjList, ih]

theorem freeIntVars_disjList (Fs : List (Formula₀ Sym)) :
    (disjList Fs).freeIntVars = Fs.foldr (fun F acc ↦ F.freeIntVars ∪ acc) ∅ := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih => simp [disjList, ih]

theorem substGenMap_freeGenVars_subset (σ : GenVar → GenTerm Sym) (F : Formula₀ Sym) :
    ∀ z ∈ (F.substGenMap σ).freeGenVars, ∃ y ∈ F.freeGenVars, z ∈ (σ y).genVars := by
  induction F generalizing σ with
  | bot | top => simp [substGenMap]
  | pred p ts =>
    intro z hz
    simp only [substGenMap, freeGenVars_pred] at hz ⊢
    have hfold : ∀ (w : GenVar) (ls : List (GenTerm Sym)),
        w ∈ ls.foldr (fun t acc ↦ t.genVars ∪ acc) ∅ ↔ ∃ t ∈ ls, w ∈ t.genVars := by
      intro w ls
      induction ls with
      | nil => simp
      | cons t ls ih => simp [ih]
    rw [hfold] at hz
    obtain ⟨_, ht, hz'⟩ := hz
    obtain ⟨t, htm, rfl⟩ := List.mem_map.1 ht
    cases t with
    | ofInt _ => simp [GenTerm.substGenMap] at hz'
    | precomp _ => simp [GenTerm.substGenMap] at hz'
    | var y =>
      exact ⟨y, (hfold y ts).2 ⟨.var y, htm, Finset.mem_singleton_self y⟩, hz'⟩
  | cmp op t₁ t₂ =>
    intro z hz
    simp only [substGenMap, freeGenVars_cmp, Finset.mem_union] at hz ⊢
    rcases hz with hz | hz
    · cases t₁ with
      | ofInt _ | precomp _ => simp [GenTerm.substGenMap] at hz
      | var y => exact ⟨y, Or.inl (Finset.mem_singleton_self y), hz⟩
    · cases t₂ with
      | ofInt _ | precomp _ => simp [GenTerm.substGenMap] at hz
      | var y => exact ⟨y, Or.inr (Finset.mem_singleton_self y), hz⟩
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    intro z hz
    simp only [substGenMap, freeGenVars_and, freeGenVars_or, freeGenVars_imp,
      Finset.mem_union] at hz ⊢
    rcases hz with hz | hz
    · obtain ⟨y, hy, hzy⟩ := ih1 σ z hz
      exact ⟨y, Or.inl hy, hzy⟩
    · obtain ⟨y, hy, hzy⟩ := ih2 σ z hz
      exact ⟨y, Or.inr hy, hzy⟩
  | forallGen x F ih | existsGen x F ih =>
    intro z hz
    simp only [substGenMap, freeGenVars_forallGen, freeGenVars_existsGen,
      Finset.mem_erase] at hz ⊢
    obtain ⟨y, hy, hzy⟩ := ih (Function.update σ x (.var x)) z hz.2
    by_cases hyx : y = x
    · subst hyx
      simp only [Function.update_self, GenTerm.genVars_var, Finset.mem_singleton] at hzy
      exact False.elim (hz.1 hzy)
    · rw [Function.update_of_ne hyx] at hzy
      exact ⟨y, ⟨hyx, hy⟩, hzy⟩
  | forallInt _ F ih | existsInt _ F ih =>
    exact ih σ

theorem substGenMap_freeIntVars_subset (σ : GenVar → GenTerm Sym)
    (hint : ∀ y, (σ y).intVars = ∅) (F : Formula₀ Sym) :
    (F.substGenMap σ).freeIntVars ⊆ F.freeIntVars := by
  induction F generalizing σ with
  | bot | top => exact Finset.Subset.refl _
  | pred p ts =>
    intro i hi
    simp only [substGenMap, freeIntVars_pred] at hi ⊢
    have hfold : ∀ (ls : List (GenTerm Sym)),
        i ∈ ls.foldr (fun t acc ↦ t.intVars ∪ acc) ∅ ↔ ∃ t ∈ ls, i ∈ t.intVars := by
      intro ls
      induction ls with
      | nil => simp
      | cons t ls ih => simp [ih]
    rw [hfold] at hi ⊢
    obtain ⟨_, ht, hi'⟩ := hi
    obtain ⟨t, htm, rfl⟩ := List.mem_map.1 ht
    cases t with
    | ofInt u => exact ⟨.ofInt u, htm, hi'⟩
    | precomp _ => simp [GenTerm.substGenMap] at hi'
    | var y =>
      rw [GenTerm.substGenMap, hint y] at hi'
      exact False.elim (Finset.notMem_empty i hi')
  | cmp op t₁ t₂ =>
    intro i hi
    simp only [substGenMap, freeIntVars_cmp, Finset.mem_union] at hi ⊢
    rcases hi with hi | hi
    · cases t₁ with
      | ofInt _ => exact Or.inl hi
      | precomp _ => simp [GenTerm.substGenMap] at hi
      | var y => rw [GenTerm.substGenMap, hint y] at hi; exact False.elim (Finset.notMem_empty i hi)
    · cases t₂ with
      | ofInt _ => exact Or.inr hi
      | precomp _ => simp [GenTerm.substGenMap] at hi
      | var y => rw [GenTerm.substGenMap, hint y] at hi; exact False.elim (Finset.notMem_empty i hi)
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    exact Finset.union_subset_union (ih1 σ hint) (ih2 σ hint)
  | forallGen x F ih | existsGen x F ih =>
    refine ih (Function.update σ x (.var x)) fun y ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Function.update_of_ne hyx, hint y]
  | forallInt i F ih | existsInt i F ih =>
    exact Finset.erase_subset_erase i (ih σ hint)

theorem substitutableGenMap_of_fresh_vars {σ : GenVar → GenTerm Sym} {F : Formula₀ Sym}
    (hgen : ∀ y ∈ F.freeGenVars, ∀ z ∈ (σ y).genVars, z = y ∨ z ∉ F.allGenVars)
    (hint : ∀ y, (σ y).intVars = ∅) :
    F.SubstitutableGenMap σ := by
  induction F generalizing σ with
  | bot | top | pred _ _ | cmp _ _ _ => trivial
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    refine ⟨ih1 ?_ hint, ih2 ?_ hint⟩
    · intro y hy z hz
      rcases hgen y (Finset.mem_union_left _ hy) z hz with rfl | hnot
      · exact Or.inl rfl
      · exact Or.inr fun hmem ↦ hnot (Finset.mem_union_left _ hmem)
    · intro y hy z hz
      rcases hgen y (Finset.mem_union_right _ hy) z hz with rfl | hnot
      · exact Or.inl rfl
      · exact Or.inr fun hmem ↦ hnot (Finset.mem_union_right _ hmem)
  | forallGen x F ih | existsGen x F ih =>
    constructor
    · refine ih ?_ ?_
      · intro y hy z hz
        by_cases hyx : y = x
        · subst hyx
          simp only [Function.update_self, GenTerm.genVars_var, Finset.mem_singleton] at hz
          exact Or.inl hz
        · rw [Function.update_of_ne hyx] at hz
          have hy' : y ∈ (Formula₀.forallGen x F).freeGenVars := Finset.mem_erase.2 ⟨hyx, hy⟩
          rcases hgen y hy' z hz with rfl | hnot
          · exact Or.inl rfl
          · exact Or.inr fun hmem ↦ hnot (Finset.mem_insert_of_mem hmem)
      · intro y
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [Function.update_of_ne hyx, hint y]
    · intro y hy hyx hxmem
      have hy' : y ∈ (Formula₀.forallGen x F).freeGenVars := Finset.mem_erase.2 ⟨hyx, hy⟩
      rcases hgen y hy' x hxmem with rfl | hnot
      · exact hyx rfl
      · exact hnot (Finset.mem_insert_self x _)
  | forallInt i F ih | existsInt i F ih =>
    exact ⟨ih hgen hint, fun y _ hi ↦ by rw [hint y] at hi; exact Finset.notMem_empty i hi⟩

end Formula₀

/-! ### Extended Signature `σ₁` and Formulas `Formula₁` (Section 7) -/

/-- Index identifying a counting predicate constant `Atleast^{X;V}_F` or `Atmost^{X;V}_F`
in signature `σ₁` (Section 7, Eq. (8) of `arXiv:2205.07783`). -/
@[ext]
structure AggPredIndex (Sym : Type) : Type where
  /-- Counted general variables `X`. -/ xs : List GenVar
  /-- Parameter general variables `V`. -/ vs : List GenVar
  /-- Body `σ₀`-formula `F`. -/ formula : Formula₀ Sym
  nodup_xs : xs.Nodup
  nodup_vs : vs.Nodup
  disjoint_xs_vs : ∀ x ∈ xs, x ∉ vs
  freeGenVars_subset : ∀ x ∈ formula.freeGenVars, x ∈ xs ∨ x ∈ vs
  freeIntVars_empty : formula.freeIntVars = ∅

/-- First-order formulas over the extended signature `σ₁` (Section 7 of `arXiv:2205.07783`). -/
inductive Formula₁ (Sym : Type) : Type
  | bot : Formula₁ Sym
  | top : Formula₁ Sym
  | pred : Sym → List (GenTerm Sym) → Formula₁ Sym
  | cmp : CmpOp → GenTerm Sym → GenTerm Sym → Formula₁ Sym
  | atleast : (idx : AggPredIndex Sym) → (Fin idx.vs.length → GenTerm Sym) → GenTerm Sym →
      Formula₁ Sym
  | atmost : (idx : AggPredIndex Sym) → (Fin idx.vs.length → GenTerm Sym) → GenTerm Sym →
      Formula₁ Sym
  | and : Formula₁ Sym → Formula₁ Sym → Formula₁ Sym
  | or : Formula₁ Sym → Formula₁ Sym → Formula₁ Sym
  | imp : Formula₁ Sym → Formula₁ Sym → Formula₁ Sym
  | forallGen : GenVar → Formula₁ Sym → Formula₁ Sym
  | existsGen : GenVar → Formula₁ Sym → Formula₁ Sym
  | forallInt : IntVar → Formula₁ Sym → Formula₁ Sym
  | existsInt : IntVar → Formula₁ Sym → Formula₁ Sym

/-- Canonical inclusion of `σ₀`-formulas into `σ₁`-formulas. -/
@[expose] def Formula₀.toFormula₁ {Sym : Type} : Formula₀ Sym → Formula₁ Sym
  | .bot => .bot
  | .top => .top
  | .pred p ts => .pred p ts
  | .cmp op t₁ t₂ => .cmp op t₁ t₂
  | .and F G => .and F.toFormula₁ G.toFormula₁
  | .or F G => .or F.toFormula₁ G.toFormula₁
  | .imp F G => .imp F.toFormula₁ G.toFormula₁
  | .forallGen x F => .forallGen x F.toFormula₁
  | .existsGen x F => .existsGen x F.toFormula₁
  | .forallInt i F => .forallInt i F.toFormula₁
  | .existsInt i F => .existsInt i F.toFormula₁

namespace Formula₁

variable {Sym : Type}

/-- Negation `¬F` over `σ₁`. -/
@[expose] def neg (F : Formula₁ Sym) : Formula₁ Sym := .imp F .bot

/-- Biconditional `F ↔ G` over `σ₁`. -/
@[expose] def iff (F G : Formula₁ Sym) : Formula₁ Sym := .and (.imp F G) (.imp G F)

/-- Universal quantification over a list of general variables. -/
@[expose] def forallGenList : List GenVar → Formula₁ Sym → Formula₁ Sym
  | [], F => F
  | x :: xs, F => .forallGen x (forallGenList xs F)

/-- Existential quantification over a list of general variables. -/
@[expose] def existsGenList : List GenVar → Formula₁ Sym → Formula₁ Sym
  | [], F => F
  | x :: xs, F => .existsGen x (existsGenList xs F)

/-- Free general variables of a `σ₁`-formula. -/
@[expose] def freeGenVars : Formula₁ Sym → Finset GenVar
  | .bot | .top => ∅
  | .pred _ ts => ts.foldr (fun t acc ↦ t.genVars ∪ acc) ∅
  | .cmp _ t₁ t₂ => t₁.genVars ∪ t₂.genVars
  | .atleast _ ts c => (Finset.univ.biUnion fun i ↦ (ts i).genVars) ∪ c.genVars
  | .atmost _ ts c => (Finset.univ.biUnion fun i ↦ (ts i).genVars) ∪ c.genVars
  | .and F G | .or F G | .imp F G => freeGenVars F ∪ freeGenVars G
  | .forallGen x F | .existsGen x F => (freeGenVars F).erase x
  | .forallInt _ F | .existsInt _ F => freeGenVars F

/-- Free integer variables of a `σ₁`-formula. -/
@[expose] def freeIntVars : Formula₁ Sym → Finset IntVar
  | .bot | .top => ∅
  | .pred _ ts => ts.foldr (fun t acc ↦ t.intVars ∪ acc) ∅
  | .cmp _ t₁ t₂ => t₁.intVars ∪ t₂.intVars
  | .atleast _ ts c => (Finset.univ.biUnion fun i ↦ (ts i).intVars) ∪ c.intVars
  | .atmost _ ts c => (Finset.univ.biUnion fun i ↦ (ts i).intVars) ∪ c.intVars
  | .and F G | .or F G | .imp F G => freeIntVars F ∪ freeIntVars G
  | .forallGen _ F | .existsGen _ F => freeIntVars F
  | .forallInt i F | .existsInt i F => (freeIntVars F).erase i

/-- A `σ₁`-formula is a sentence if it has no free general or integer variables. -/
@[expose] def IsSentence (F : Formula₁ Sym) : Prop :=
  F.freeGenVars = ∅ ∧ F.freeIntVars = ∅

/-- Substitution of a general term for a free general variable in a `σ₁`-formula. -/
@[expose] def substGen (F : Formula₁ Sym) (x : GenVar) (s : GenTerm Sym) : Formula₁ Sym :=
  match F with
  | .bot => .bot
  | .top => .top
  | .pred p ts => .pred p (ts.map (fun t ↦ t.substGen x s))
  | .cmp op t₁ t₂ => .cmp op (t₁.substGen x s) (t₂.substGen x s)
  | .atleast idx ts c => .atleast idx (fun i ↦ (ts i).substGen x s) (c.substGen x s)
  | .atmost idx ts c => .atmost idx (fun i ↦ (ts i).substGen x s) (c.substGen x s)
  | .and F G => .and (F.substGen x s) (G.substGen x s)
  | .or F G => .or (F.substGen x s) (G.substGen x s)
  | .imp F G => .imp (F.substGen x s) (G.substGen x s)
  | .forallGen y F => if y = x then .forallGen y F else .forallGen y (F.substGen x s)
  | .existsGen y F => if y = x then .existsGen y F else .existsGen y (F.substGen x s)
  | .forallInt i F => .forallInt i (F.substGen x s)
  | .existsInt i F => .existsInt i (F.substGen x s)

/-- Substitution of an integer term for a free integer variable in a `σ₁`-formula. -/
@[expose] def substInt (F : Formula₁ Sym) (i : IntVar) (s : IntTerm) : Formula₁ Sym :=
  match F with
  | .bot => .bot
  | .top => .top
  | .pred p ts => .pred p (ts.map (fun t ↦ t.substInt i s))
  | .cmp op t₁ t₂ => .cmp op (t₁.substInt i s) (t₂.substInt i s)
  | .atleast idx ts c => .atleast idx (fun k ↦ (ts k).substInt i s) (c.substInt i s)
  | .atmost idx ts c => .atmost idx (fun k ↦ (ts k).substInt i s) (c.substInt i s)
  | .and F G => .and (F.substInt i s) (G.substInt i s)
  | .or F G => .or (F.substInt i s) (G.substInt i s)
  | .imp F G => .imp (F.substInt i s) (G.substInt i s)
  | .forallGen y F => .forallGen y (F.substInt i s)
  | .existsGen y F => .existsGen y (F.substInt i s)
  | .forallInt j F => if j = i then .forallInt j F else .forallInt j (F.substInt i s)
  | .existsInt j F => if j = i then .existsInt j F else .existsInt j (F.substInt i s)

/-- Capture-freedom condition: `s` is substitutable (free) for general variable `x` in `F`. -/
@[expose] def SubstitutableGen (x : GenVar) (s : GenTerm Sym) : Formula₁ Sym → Prop
  | .bot | .top | .pred _ _ | .cmp _ _ _ | .atleast _ _ _ | .atmost _ _ _ => True
  | .and F G | .or F G | .imp F G => SubstitutableGen x s F ∧ SubstitutableGen x s G
  | .forallGen y F | .existsGen y F =>
    y = x ∨ x ∉ F.freeGenVars ∨ (y ∉ s.genVars ∧ SubstitutableGen x s F)
  | .forallInt i F | .existsInt i F =>
    x ∉ F.freeGenVars ∨ (i ∉ s.intVars ∧ SubstitutableGen x s F)

/-- Capture-freedom condition: `s` is substitutable (free) for integer variable `i` in `F`. -/
@[expose] def SubstitutableInt (i : IntVar) (s : IntTerm) : Formula₁ Sym → Prop
  | .bot | .top | .pred _ _ | .cmp _ _ _ | .atleast _ _ _ | .atmost _ _ _ => True
  | .and F G | .or F G | .imp F G => SubstitutableInt i s F ∧ SubstitutableInt i s G
  | .forallGen _ F | .existsGen _ F => SubstitutableInt i s F
  | .forallInt j F | .existsInt j F =>
    j = i ∨ i ∉ F.freeIntVars ∨ (j ∉ s.vars ∧ SubstitutableInt i s F)

@[simp] theorem freeGenVars_bot : (Formula₁.bot (Sym := Sym)).freeGenVars = ∅ := by rfl
@[simp] theorem freeGenVars_top : (Formula₁.top (Sym := Sym)).freeGenVars = ∅ := by rfl
@[simp] theorem freeGenVars_pred (p : Sym) (ts : List (GenTerm Sym)) :
    (Formula₁.pred p ts).freeGenVars = ts.foldr (fun t acc ↦ t.genVars ∪ acc) ∅ := by rfl
@[simp] theorem freeGenVars_cmp (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    (Formula₁.cmp op t₁ t₂).freeGenVars = t₁.genVars ∪ t₂.genVars := by rfl
@[simp] theorem freeGenVars_atleast (idx : AggPredIndex Sym) (ts : Fin idx.vs.length → GenTerm Sym)
    (c : GenTerm Sym) :
    (Formula₁.atleast idx ts c).freeGenVars =
      (Finset.univ.biUnion fun i ↦ (ts i).genVars) ∪ c.genVars := by rfl
@[simp] theorem freeGenVars_atmost (idx : AggPredIndex Sym) (ts : Fin idx.vs.length → GenTerm Sym)
    (c : GenTerm Sym) :
    (Formula₁.atmost idx ts c).freeGenVars =
      (Finset.univ.biUnion fun i ↦ (ts i).genVars) ∪ c.genVars := by rfl
@[simp] theorem freeGenVars_and (F G : Formula₁ Sym) :
    (Formula₁.and F G).freeGenVars = F.freeGenVars ∪ G.freeGenVars := by rfl
@[simp] theorem freeGenVars_or (F G : Formula₁ Sym) :
    (Formula₁.or F G).freeGenVars = F.freeGenVars ∪ G.freeGenVars := by rfl
@[simp] theorem freeGenVars_imp (F G : Formula₁ Sym) :
    (Formula₁.imp F G).freeGenVars = F.freeGenVars ∪ G.freeGenVars := by rfl
@[simp] theorem freeGenVars_neg (F : Formula₁ Sym) :
    F.neg.freeGenVars = F.freeGenVars := by simp [neg, freeGenVars]
@[simp] theorem freeGenVars_iff (F G : Formula₁ Sym) :
    (F.iff G).freeGenVars = F.freeGenVars ∪ G.freeGenVars := by
  simp [iff, Finset.union_comm]
@[simp] theorem freeGenVars_forallGen (x : GenVar) (F : Formula₁ Sym) :
    (Formula₁.forallGen x F).freeGenVars = F.freeGenVars.erase x := by rfl
@[simp] theorem freeGenVars_existsGen (x : GenVar) (F : Formula₁ Sym) :
    (Formula₁.existsGen x F).freeGenVars = F.freeGenVars.erase x := by rfl
@[simp] theorem freeGenVars_forallInt (i : IntVar) (F : Formula₁ Sym) :
    (Formula₁.forallInt i F).freeGenVars = F.freeGenVars := by rfl
@[simp] theorem freeGenVars_existsInt (i : IntVar) (F : Formula₁ Sym) :
    (Formula₁.existsInt i F).freeGenVars = F.freeGenVars := by rfl

@[simp] theorem freeIntVars_bot : (Formula₁.bot (Sym := Sym)).freeIntVars = ∅ := by rfl
@[simp] theorem freeIntVars_top : (Formula₁.top (Sym := Sym)).freeIntVars = ∅ := by rfl
@[simp] theorem freeIntVars_pred (p : Sym) (ts : List (GenTerm Sym)) :
    (Formula₁.pred p ts).freeIntVars = ts.foldr (fun t acc ↦ t.intVars ∪ acc) ∅ := by rfl
@[simp] theorem freeIntVars_cmp (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    (Formula₁.cmp op t₁ t₂).freeIntVars = t₁.intVars ∪ t₂.intVars := by rfl
@[simp] theorem freeIntVars_atleast (idx : AggPredIndex Sym) (ts : Fin idx.vs.length → GenTerm Sym)
    (c : GenTerm Sym) :
    (Formula₁.atleast idx ts c).freeIntVars =
      (Finset.univ.biUnion fun i ↦ (ts i).intVars) ∪ c.intVars := by rfl
@[simp] theorem freeIntVars_atmost (idx : AggPredIndex Sym) (ts : Fin idx.vs.length → GenTerm Sym)
    (c : GenTerm Sym) :
    (Formula₁.atmost idx ts c).freeIntVars =
      (Finset.univ.biUnion fun i ↦ (ts i).intVars) ∪ c.intVars := by rfl
@[simp] theorem freeIntVars_and (F G : Formula₁ Sym) :
    (Formula₁.and F G).freeIntVars = F.freeIntVars ∪ G.freeIntVars := by rfl
@[simp] theorem freeIntVars_or (F G : Formula₁ Sym) :
    (Formula₁.or F G).freeIntVars = F.freeIntVars ∪ G.freeIntVars := by rfl
@[simp] theorem freeIntVars_imp (F G : Formula₁ Sym) :
    (Formula₁.imp F G).freeIntVars = F.freeIntVars ∪ G.freeIntVars := by rfl
@[simp] theorem freeIntVars_neg (F : Formula₁ Sym) :
    F.neg.freeIntVars = F.freeIntVars := by simp [neg, freeIntVars]
@[simp] theorem freeIntVars_iff (F G : Formula₁ Sym) :
    (F.iff G).freeIntVars = F.freeIntVars ∪ G.freeIntVars := by
  simp [iff, Finset.union_comm]
@[simp] theorem freeIntVars_forallGen (x : GenVar) (F : Formula₁ Sym) :
    (Formula₁.forallGen x F).freeIntVars = F.freeIntVars := by rfl
@[simp] theorem freeIntVars_existsGen (x : GenVar) (F : Formula₁ Sym) :
    (Formula₁.existsGen x F).freeIntVars = F.freeIntVars := by rfl
@[simp] theorem freeIntVars_forallInt (i : IntVar) (F : Formula₁ Sym) :
    (Formula₁.forallInt i F).freeIntVars = F.freeIntVars.erase i := by rfl
@[simp] theorem freeIntVars_existsInt (i : IntVar) (F : Formula₁ Sym) :
    (Formula₁.existsInt i F).freeIntVars = F.freeIntVars.erase i := by rfl

theorem freeGenVars_toFormula₁ (F : Formula₀ Sym) :
    F.toFormula₁.freeGenVars = F.freeGenVars := by
  induction F with
  | bot | top | pred _ _ | cmp _ _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    simp [Formula₀.toFormula₁, ih1, ih2]
  | forallGen _ _ ih | existsGen _ _ ih =>
    simp [Formula₀.toFormula₁, ih]
  | forallInt _ _ ih | existsInt _ _ ih =>
    simp [Formula₀.toFormula₁, ih]

theorem freeIntVars_toFormula₁ (F : Formula₀ Sym) :
    F.toFormula₁.freeIntVars = F.freeIntVars := by
  induction F with
  | bot | top | pred _ _ | cmp _ _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    simp [Formula₀.toFormula₁, ih1, ih2]
  | forallGen _ _ ih | existsGen _ _ ih =>
    simp [Formula₀.toFormula₁, ih]
  | forallInt _ _ ih | existsInt _ _ ih =>
    simp [Formula₀.toFormula₁, ih]

theorem freeGenVars_forallGenList (xs : List GenVar) (F : Formula₁ Sym) :
    (forallGenList xs F).freeGenVars = F.freeGenVars \ xs.toFinset := by
  induction xs with
  | nil => simp [forallGenList]
  | cons x xs ih =>
    ext y
    simp only [forallGenList, freeGenVars_forallGen, ih, Finset.mem_erase, Finset.mem_sdiff,
      List.toFinset_cons, Finset.mem_insert, not_or]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem freeIntVars_forallGenList (xs : List GenVar) (F : Formula₁ Sym) :
    (forallGenList xs F).freeIntVars = F.freeIntVars := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

end Formula₁

/-! ### Grounding Operator `gr` (Section 9) -/

/-- Extended precomputed atoms: precomputed atoms plus ground `Atleast` and `Atmost` atoms
(Section 9 of `arXiv:2205.07783`). -/
inductive ExtAtom (Sym : Type) : Type
  | base : PrecomputedAtom Sym → ExtAtom Sym
  | atleast : (idx : AggPredIndex Sym) → (Fin idx.vs.length → PrecomputedTerm Sym) →
      PrecomputedTerm Sym → ExtAtom Sym
  | atmost : (idx : AggPredIndex Sym) → (Fin idx.vs.length → PrecomputedTerm Sym) →
      PrecomputedTerm Sym → ExtAtom Sym

section Grounding

variable {Sym : Type} [DecidableEq Sym]

/-- Grounding of a `σ₀`-formula under assignments `ρg`, `ρi` into an infinitary propositional
formula over precomputed atoms. -/
@[expose] def grEnv₀ (ord : PrecomputedOrder Sym) (ρg : GenVar → PrecomputedTerm Sym)
    (ρi : IntVar → ℤ) : Formula₀ Sym → InfFormula (PrecomputedAtom Sym)
  | .bot => .bot
  | .top => .top
  | .pred p ts => .atom ⟨p, ts.map (GenTerm.eval ρg ρi)⟩
  | .cmp op t₁ t₂ => if evalCmp ord op (t₁.eval ρg ρi) (t₂.eval ρg ρi) then .top else .bot
  | .and F G => .binAnd (grEnv₀ ord ρg ρi F) (grEnv₀ ord ρg ρi G)
  | .or F G => .binOr (grEnv₀ ord ρg ρi F) (grEnv₀ ord ρg ρi G)
  | .imp F G => .imp (grEnv₀ ord ρg ρi F) (grEnv₀ ord ρg ρi G)
  | .forallGen x F => .conj fun r : PrecomputedTerm Sym ↦ grEnv₀ ord (Function.update ρg x r) ρi F
  | .existsGen x F => .disj fun r : PrecomputedTerm Sym ↦ grEnv₀ ord (Function.update ρg x r) ρi F
  | .forallInt i F => .conj fun n : ℤ ↦ grEnv₀ ord ρg (Function.update ρi i n) F
  | .existsInt i F => .disj fun n : ℤ ↦ grEnv₀ ord ρg (Function.update ρi i n) F

/-- Grounding of a `σ₀`-sentence. -/
@[expose] def gr₀ (ord : PrecomputedOrder Sym) (F : Formula₀ Sym) :
    InfFormula (PrecomputedAtom Sym) :=
  grEnv₀ ord (fun _ ↦ .inf) (fun _ ↦ 0) F

/-- Grounding of a `σ₁`-formula under assignments `ρg`, `ρi` into an infinitary propositional
formula over extended precomputed atoms (Section 9 of `arXiv:2205.07783`). -/
@[expose] def grEnv₁ (ord : PrecomputedOrder Sym) (ρg : GenVar → PrecomputedTerm Sym)
    (ρi : IntVar → ℤ) : Formula₁ Sym → InfFormula (ExtAtom Sym)
  | .bot => .bot
  | .top => .top
  | .pred p ts => .atom (.base ⟨p, ts.map (GenTerm.eval ρg ρi)⟩)
  | .cmp op t₁ t₂ => if evalCmp ord op (t₁.eval ρg ρi) (t₂.eval ρg ρi) then .top else .bot
  | .atleast idx ts c => .atom (.atleast idx (fun i ↦ (ts i).eval ρg ρi) (c.eval ρg ρi))
  | .atmost idx ts c => .atom (.atmost idx (fun i ↦ (ts i).eval ρg ρi) (c.eval ρg ρi))
  | .and F G => .binAnd (grEnv₁ ord ρg ρi F) (grEnv₁ ord ρg ρi G)
  | .or F G => .binOr (grEnv₁ ord ρg ρi F) (grEnv₁ ord ρg ρi G)
  | .imp F G => .imp (grEnv₁ ord ρg ρi F) (grEnv₁ ord ρg ρi G)
  | .forallGen x F => .conj fun r : PrecomputedTerm Sym ↦ grEnv₁ ord (Function.update ρg x r) ρi F
  | .existsGen x F => .disj fun r : PrecomputedTerm Sym ↦ grEnv₁ ord (Function.update ρg x r) ρi F
  | .forallInt i F => .conj fun n : ℤ ↦ grEnv₁ ord ρg (Function.update ρi i n) F
  | .existsInt i F => .disj fun n : ℤ ↦ grEnv₁ ord ρg (Function.update ρi i n) F

/-- Grounding operator `gr(F)` on `σ₁`-sentences (Section 9 of `arXiv:2205.07783`). -/
@[expose] def gr₁ (ord : PrecomputedOrder Sym) (F : Formula₁ Sym) : InfFormula (ExtAtom Sym) :=
  grEnv₁ ord (fun _ ↦ .inf) (fun _ ↦ 0) F

@[simp] theorem grEnv₀_bot (ord : PrecomputedOrder Sym) (ρg ρi) :
    grEnv₀ ord ρg ρi .bot = .bot := by rfl
@[simp] theorem grEnv₀_top (ord : PrecomputedOrder Sym) (ρg ρi) :
    grEnv₀ ord ρg ρi .top = .top := by rfl
@[simp] theorem grEnv₀_pred (ord : PrecomputedOrder Sym) (ρg ρi) (p : Sym)
    (ts : List (GenTerm Sym)) :
    grEnv₀ ord ρg ρi (.pred p ts) = .atom ⟨p, ts.map (GenTerm.eval ρg ρi)⟩ := by rfl
@[simp] theorem grEnv₀_cmp (ord : PrecomputedOrder Sym) (ρg ρi) (op : CmpOp)
    (t₁ t₂ : GenTerm Sym) :
    grEnv₀ ord ρg ρi (.cmp op t₁ t₂) =
      if evalCmp ord op (t₁.eval ρg ρi) (t₂.eval ρg ρi) then .top else .bot := by rfl
@[simp] theorem grEnv₀_and (ord : PrecomputedOrder Sym) (ρg ρi) (F G : Formula₀ Sym) :
    grEnv₀ ord ρg ρi (.and F G) = .binAnd (grEnv₀ ord ρg ρi F) (grEnv₀ ord ρg ρi G) := by rfl
@[simp] theorem grEnv₀_or (ord : PrecomputedOrder Sym) (ρg ρi) (F G : Formula₀ Sym) :
    grEnv₀ ord ρg ρi (.or F G) = .binOr (grEnv₀ ord ρg ρi F) (grEnv₀ ord ρg ρi G) := by rfl
@[simp] theorem grEnv₀_imp (ord : PrecomputedOrder Sym) (ρg ρi) (F G : Formula₀ Sym) :
    grEnv₀ ord ρg ρi (.imp F G) = .imp (grEnv₀ ord ρg ρi F) (grEnv₀ ord ρg ρi G) := by rfl
@[simp] theorem grEnv₀_neg (ord : PrecomputedOrder Sym) (ρg ρi) (F : Formula₀ Sym) :
    grEnv₀ ord ρg ρi F.neg = .neg (grEnv₀ ord ρg ρi F) := by rfl
@[simp] theorem grEnv₀_forallGen (ord : PrecomputedOrder Sym) (ρg ρi) (x : GenVar)
    (F : Formula₀ Sym) :
    grEnv₀ ord ρg ρi (.forallGen x F) =
      .conj fun r : PrecomputedTerm Sym ↦ grEnv₀ ord (Function.update ρg x r) ρi F := by rfl
@[simp] theorem grEnv₀_existsGen (ord : PrecomputedOrder Sym) (ρg ρi) (x : GenVar)
    (F : Formula₀ Sym) :
    grEnv₀ ord ρg ρi (.existsGen x F) =
      .disj fun r : PrecomputedTerm Sym ↦ grEnv₀ ord (Function.update ρg x r) ρi F := by rfl
@[simp] theorem grEnv₀_forallInt (ord : PrecomputedOrder Sym) (ρg ρi) (i : IntVar)
    (F : Formula₀ Sym) :
    grEnv₀ ord ρg ρi (.forallInt i F) =
      .conj fun n : ℤ ↦ grEnv₀ ord ρg (Function.update ρi i n) F := by rfl
@[simp] theorem grEnv₀_existsInt (ord : PrecomputedOrder Sym) (ρg ρi) (i : IntVar)
    (F : Formula₀ Sym) :
    grEnv₀ ord ρg ρi (.existsInt i F) =
      .disj fun n : ℤ ↦ grEnv₀ ord ρg (Function.update ρi i n) F := by rfl

@[simp] theorem grEnv₁_bot (ord : PrecomputedOrder Sym) (ρg ρi) :
    grEnv₁ ord ρg ρi .bot = .bot := by rfl
@[simp] theorem grEnv₁_top (ord : PrecomputedOrder Sym) (ρg ρi) :
    grEnv₁ ord ρg ρi .top = .top := by rfl
@[simp] theorem grEnv₁_pred (ord : PrecomputedOrder Sym) (ρg ρi) (p : Sym)
    (ts : List (GenTerm Sym)) :
    grEnv₁ ord ρg ρi (.pred p ts) = .atom (.base ⟨p, ts.map (GenTerm.eval ρg ρi)⟩) := by rfl
@[simp] theorem grEnv₁_cmp (ord : PrecomputedOrder Sym) (ρg ρi) (op : CmpOp)
    (t₁ t₂ : GenTerm Sym) :
    grEnv₁ ord ρg ρi (.cmp op t₁ t₂) =
      if evalCmp ord op (t₁.eval ρg ρi) (t₂.eval ρg ρi) then .top else .bot := by rfl
@[simp] theorem grEnv₁_atleast (ord : PrecomputedOrder Sym) (ρg ρi) (idx : AggPredIndex Sym)
    (ts : Fin idx.vs.length → GenTerm Sym) (c : GenTerm Sym) :
    grEnv₁ ord ρg ρi (.atleast idx ts c) =
      .atom (.atleast idx (fun i ↦ (ts i).eval ρg ρi) (c.eval ρg ρi)) := by rfl
@[simp] theorem grEnv₁_atmost (ord : PrecomputedOrder Sym) (ρg ρi) (idx : AggPredIndex Sym)
    (ts : Fin idx.vs.length → GenTerm Sym) (c : GenTerm Sym) :
    grEnv₁ ord ρg ρi (.atmost idx ts c) =
      .atom (.atmost idx (fun i ↦ (ts i).eval ρg ρi) (c.eval ρg ρi)) := by rfl
@[simp] theorem grEnv₁_and (ord : PrecomputedOrder Sym) (ρg ρi) (F G : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (.and F G) = .binAnd (grEnv₁ ord ρg ρi F) (grEnv₁ ord ρg ρi G) := by rfl
@[simp] theorem grEnv₁_or (ord : PrecomputedOrder Sym) (ρg ρi) (F G : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (.or F G) = .binOr (grEnv₁ ord ρg ρi F) (grEnv₁ ord ρg ρi G) := by rfl
@[simp] theorem grEnv₁_imp (ord : PrecomputedOrder Sym) (ρg ρi) (F G : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (.imp F G) = .imp (grEnv₁ ord ρg ρi F) (grEnv₁ ord ρg ρi G) := by rfl
@[simp] theorem grEnv₁_neg (ord : PrecomputedOrder Sym) (ρg ρi) (F : Formula₁ Sym) :
    grEnv₁ ord ρg ρi F.neg = .neg (grEnv₁ ord ρg ρi F) := by rfl
@[simp] theorem grEnv₁_iff (ord : PrecomputedOrder Sym) (ρg ρi) (F G : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (F.iff G) = .iff (grEnv₁ ord ρg ρi F) (grEnv₁ ord ρg ρi G) := by rfl
@[simp] theorem grEnv₁_forallGen (ord : PrecomputedOrder Sym) (ρg ρi) (x : GenVar)
    (F : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (.forallGen x F) =
      .conj fun r : PrecomputedTerm Sym ↦ grEnv₁ ord (Function.update ρg x r) ρi F := by rfl
@[simp] theorem grEnv₁_existsGen (ord : PrecomputedOrder Sym) (ρg ρi) (x : GenVar)
    (F : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (.existsGen x F) =
      .disj fun r : PrecomputedTerm Sym ↦ grEnv₁ ord (Function.update ρg x r) ρi F := by rfl
@[simp] theorem grEnv₁_forallInt (ord : PrecomputedOrder Sym) (ρg ρi) (i : IntVar)
    (F : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (.forallInt i F) =
      .conj fun n : ℤ ↦ grEnv₁ ord ρg (Function.update ρi i n) F := by rfl
@[simp] theorem grEnv₁_existsInt (ord : PrecomputedOrder Sym) (ρg ρi) (i : IntVar)
    (F : Formula₁ Sym) :
    grEnv₁ ord ρg ρi (.existsInt i F) =
      .disj fun n : ℤ ↦ grEnv₁ ord ρg (Function.update ρi i n) F := by rfl

omit [DecidableEq Sym] in
private theorem mem_foldr_genVars {x : GenVar} {ls : List (GenTerm Sym)} :
    x ∈ ls.foldr (fun t acc ↦ t.genVars ∪ acc) ∅ ↔ ∃ t ∈ ls, x ∈ t.genVars := by
  induction ls with
  | nil => simp
  | cons t ls ih => simp [ih]

omit [DecidableEq Sym] in
private theorem mem_foldr_intVars {i : IntVar} {ls : List (GenTerm Sym)} :
    i ∈ ls.foldr (fun t acc ↦ t.intVars ∪ acc) ∅ ↔ ∃ t ∈ ls, i ∈ t.intVars := by
  induction ls with
  | nil => simp
  | cons t ls ih => simp [ih]

theorem grEnv₁_toFormula₁ (ord : PrecomputedOrder Sym)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ) (F : Formula₀ Sym) :
    grEnv₁ ord ρg ρi F.toFormula₁ = (grEnv₀ ord ρg ρi F).mapAtom ExtAtom.base := by
  induction F generalizing ρg ρi with
  | bot => simp [Formula₀.toFormula₁]
  | top => simp [Formula₀.toFormula₁]
  | pred _ _ => simp [Formula₀.toFormula₁]
  | cmp op t₁ t₂ =>
    simp only [Formula₀.toFormula₁, grEnv₁_cmp, grEnv₀_cmp]
    split_ifs <;> simp
  | and F G ih1 ih2 => simp [Formula₀.toFormula₁, ih1, ih2]
  | or F G ih1 ih2 => simp [Formula₀.toFormula₁, ih1, ih2]
  | imp F G ih1 ih2 => simp [Formula₀.toFormula₁, ih1, ih2]
  | forallGen x F ih =>
    simp only [Formula₀.toFormula₁, grEnv₁_forallGen, grEnv₀_forallGen, InfFormula.mapAtom_conj]
    congr 1; funext r; exact ih (Function.update ρg x r) ρi
  | existsGen x F ih =>
    simp only [Formula₀.toFormula₁, grEnv₁_existsGen, grEnv₀_existsGen, InfFormula.mapAtom_disj]
    congr 1; funext r; exact ih (Function.update ρg x r) ρi
  | forallInt i F ih =>
    simp only [Formula₀.toFormula₁, grEnv₁_forallInt, grEnv₀_forallInt, InfFormula.mapAtom_conj]
    congr 1; funext n; exact ih ρg (Function.update ρi i n)
  | existsInt i F ih =>
    simp only [Formula₀.toFormula₁, grEnv₁_existsInt, grEnv₀_existsInt, InfFormula.mapAtom_disj]
    congr 1; funext n; exact ih ρg (Function.update ρi i n)

theorem grEnv₀_congr (ord : PrecomputedOrder Sym)
    {ρg₁ ρg₂ : GenVar → PrecomputedTerm Sym} {ρi₁ ρi₂ : IntVar → ℤ} {F : Formula₀ Sym}
    (hg : ∀ x ∈ F.freeGenVars, ρg₁ x = ρg₂ x)
    (hi : ∀ i ∈ F.freeIntVars, ρi₁ i = ρi₂ i) :
    grEnv₀ ord ρg₁ ρi₁ F = grEnv₀ ord ρg₂ ρi₂ F := by
  induction F generalizing ρg₁ ρg₂ ρi₁ ρi₂ with
  | bot | top => rfl
  | pred p ts =>
    simp only [grEnv₀_pred]
    congr 2
    exact List.map_congr_left fun t ht ↦ GenTerm.eval_congr
      (fun x hx ↦ hg x (mem_foldr_genVars.2 ⟨t, ht, hx⟩))
      (fun i hmem ↦ hi i (mem_foldr_intVars.2 ⟨t, ht, hmem⟩))
  | cmp op t₁ t₂ =>
    simp only [grEnv₀_cmp]
    rw [GenTerm.eval_congr
        (fun x hx ↦ hg x (Finset.mem_union_left _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_left _ hmem)),
      GenTerm.eval_congr
        (fun x hx ↦ hg x (Finset.mem_union_right _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_right _ hmem))]
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    simp only [grEnv₀_and, grEnv₀_or, grEnv₀_imp]
    rw [ih1 (fun x hx ↦ hg x (Finset.mem_union_left _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_left _ hmem)),
      ih2 (fun x hx ↦ hg x (Finset.mem_union_right _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_right _ hmem))]
  | forallGen x F ih | existsGen x F ih =>
    simp only [grEnv₀_forallGen, grEnv₀_existsGen]
    congr 1; funext r
    refine ih (fun y hy ↦ ?_) hi
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Function.update_of_ne hyx, hg y (Finset.mem_erase.2 ⟨hyx, hy⟩)]
  | forallInt i F ih | existsInt i F ih =>
    simp only [grEnv₀_forallInt, grEnv₀_existsInt]
    congr 1; funext n
    refine ih hg (fun j hj ↦ ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hi j (Finset.mem_erase.2 ⟨hji, hj⟩)]

theorem grEnv₁_congr (ord : PrecomputedOrder Sym)
    {ρg₁ ρg₂ : GenVar → PrecomputedTerm Sym} {ρi₁ ρi₂ : IntVar → ℤ} {F : Formula₁ Sym}
    (hg : ∀ x ∈ F.freeGenVars, ρg₁ x = ρg₂ x)
    (hi : ∀ i ∈ F.freeIntVars, ρi₁ i = ρi₂ i) :
    grEnv₁ ord ρg₁ ρi₁ F = grEnv₁ ord ρg₂ ρi₂ F := by
  induction F generalizing ρg₁ ρg₂ ρi₁ ρi₂ with
  | bot | top => rfl
  | pred p ts =>
    simp only [grEnv₁_pred]
    congr 3
    exact List.map_congr_left fun t ht ↦ GenTerm.eval_congr
      (fun x hx ↦ hg x (mem_foldr_genVars.2 ⟨t, ht, hx⟩))
      (fun i hmem ↦ hi i (mem_foldr_intVars.2 ⟨t, ht, hmem⟩))
  | cmp op t₁ t₂ =>
    simp only [grEnv₁_cmp]
    rw [GenTerm.eval_congr
        (fun x hx ↦ hg x (Finset.mem_union_left _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_left _ hmem)),
      GenTerm.eval_congr
        (fun x hx ↦ hg x (Finset.mem_union_right _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_right _ hmem))]
  | atleast idx ts c | atmost idx ts c =>
    simp only [grEnv₁_atleast, grEnv₁_atmost]
    congr 2
    · funext k
      exact GenTerm.eval_congr
        (fun x hx ↦ hg x (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hx⟩)))
        (fun i hmem ↦ hi i (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hmem⟩)))
    · exact GenTerm.eval_congr
        (fun x hx ↦ hg x (Finset.mem_union_right _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_right _ hmem))
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    simp only [grEnv₁_and, grEnv₁_or, grEnv₁_imp]
    rw [ih1 (fun x hx ↦ hg x (Finset.mem_union_left _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_left _ hmem)),
      ih2 (fun x hx ↦ hg x (Finset.mem_union_right _ hx))
        (fun i hmem ↦ hi i (Finset.mem_union_right _ hmem))]
  | forallGen x F ih | existsGen x F ih =>
    simp only [grEnv₁_forallGen, grEnv₁_existsGen]
    congr 1; funext r
    refine ih (fun y hy ↦ ?_) hi
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Function.update_of_ne hyx, hg y (Finset.mem_erase.2 ⟨hyx, hy⟩)]
  | forallInt i F ih | existsInt i F ih =>
    simp only [grEnv₁_forallInt, grEnv₁_existsInt]
    congr 1; funext n
    refine ih hg (fun j hj ↦ ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hi j (Finset.mem_erase.2 ⟨hji, hj⟩)]

theorem grEnv₁_eq_gr₁_of_isSentence (ord : PrecomputedOrder Sym)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {F : Formula₁ Sym} (h : F.IsSentence) :
    grEnv₁ ord ρg ρi F = gr₁ ord F :=
  grEnv₁_congr ord
    (fun x hx ↦ by rw [h.1] at hx; exact False.elim (Finset.notMem_empty x hx))
    (fun i hi ↦ by rw [h.2] at hi; exact False.elim (Finset.notMem_empty i hi))

theorem grEnv₀_substGenMap (ord : PrecomputedOrder Sym)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (σ : GenVar → GenTerm Sym) {F : Formula₀ Sym} (hsub : F.SubstitutableGenMap σ) :
    grEnv₀ ord ρg ρi (F.substGenMap σ) =
      grEnv₀ ord (fun x ↦ (σ x).eval ρg ρi) ρi F := by
  induction F generalizing ρg ρi σ with
  | bot | top => rfl
  | pred p ts =>
    simp only [Formula₀.substGenMap, grEnv₀_pred, List.map_map]
    congr 2
    exact List.map_congr_left fun t _ ↦ GenTerm.eval_substGenMap ρg ρi σ t
  | cmp op t₁ t₂ =>
    simp only [Formula₀.substGenMap, grEnv₀_cmp, GenTerm.eval_substGenMap]
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    simp only [Formula₀.substGenMap, grEnv₀_and, grEnv₀_or, grEnv₀_imp,
      ih1 ρg ρi σ hsub.1, ih2 ρg ρi σ hsub.2]
  | forallGen x F ih | existsGen x F ih =>
    simp only [Formula₀.substGenMap, grEnv₀_forallGen, grEnv₀_existsGen]
    congr 1; funext r
    rw [ih (Function.update ρg x r) ρi (Function.update σ x (.var x)) hsub.1]
    refine grEnv₀_congr ord (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
      exact GenTerm.eval_congr
        (fun z hz ↦ Function.update_of_ne (fun (hzx : z = x) ↦ hsub.2 y hy hyx (hzx ▸ hz)) _ _)
        (fun _ _ ↦ rfl)
  | forallInt i F ih | existsInt i F ih =>
    simp only [Formula₀.substGenMap, grEnv₀_forallInt, grEnv₀_existsInt]
    congr 1; funext n
    rw [ih ρg (Function.update ρi i n) σ hsub.1]
    refine grEnv₀_congr ord (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    exact GenTerm.eval_congr (fun _ _ ↦ rfl)
      (fun j hj ↦ Function.update_of_ne (fun (hji : j = i) ↦ hsub.2 y hy (hji ▸ hj)) _ _)

private theorem grEnv₁_substGen_of_not_mem (ord : PrecomputedOrder Sym)
    (x : GenVar) (s : GenTerm Sym) {G : Formula₁ Sym} (hG : x ∉ G.freeGenVars) :
    ∀ (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ),
      grEnv₁ ord ρg ρi (G.substGen x s) = grEnv₁ ord ρg ρi G := by
  induction G with
  | bot | top => intro _ _; rfl
  | pred p ts =>
    intro ρg ρi
    simp only [Formula₁.substGen, grEnv₁_pred, List.map_map]
    congr 3
    refine List.map_congr_left fun t ht ↦ ?_
    rw [Function.comp_apply, GenTerm.eval_substGen]
    refine GenTerm.eval_congr (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    exact Function.update_of_ne (fun (hzx : z = x) ↦ hG (mem_foldr_genVars.2 ⟨t, ht, hzx ▸ hz⟩)) _ _
  | cmp op t₁ t₂ =>
    intro ρg ρi
    simp only [Formula₁.substGen, grEnv₁_cmp, GenTerm.eval_substGen]
    have h1x : x ∉ t₁.genVars := fun hx ↦ hG (Finset.mem_union_left _ hx)
    have h2x : x ∉ t₂.genVars := fun hx ↦ hG (Finset.mem_union_right _ hx)
    rw [GenTerm.eval_congr (fun z hz ↦ Function.update_of_ne (fun (h : z = x) ↦ h1x (h ▸ hz)) _ _)
        (fun _ _ ↦ rfl),
      GenTerm.eval_congr (fun z hz ↦ Function.update_of_ne (fun (h : z = x) ↦ h2x (h ▸ hz)) _ _)
        (fun _ _ ↦ rfl)]
  | atleast idx ts c | atmost idx ts c =>
    intro ρg ρi
    simp only [Formula₁.substGen, grEnv₁_atleast, grEnv₁_atmost, GenTerm.eval_substGen]
    congr 2
    · funext k
      have hkx : x ∉ (ts k).genVars := fun hx ↦
        hG (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hx⟩))
      exact GenTerm.eval_congr
        (fun z hz ↦ Function.update_of_ne (fun (h : z = x) ↦ hkx (h ▸ hz)) _ _)
        (fun _ _ ↦ rfl)
    · have hcx : x ∉ c.genVars := fun hx ↦ hG (Finset.mem_union_right _ hx)
      exact GenTerm.eval_congr
        (fun z hz ↦ Function.update_of_ne (fun (h : z = x) ↦ hcx (h ▸ hz)) _ _)
        (fun _ _ ↦ rfl)
  | and G₁ G₂ ih₁ ih₂ | or G₁ G₂ ih₁ ih₂ | imp G₁ G₂ ih₁ ih₂ =>
    intro ρg ρi
    simp only [Formula₁.substGen, grEnv₁_and, grEnv₁_or, grEnv₁_imp]
    rw [ih₁ (fun hx ↦ hG (Finset.mem_union_left _ hx)),
      ih₂ (fun hx ↦ hG (Finset.mem_union_right _ hx))]
  | forallGen w G₁ ih₁ | existsGen w G₁ ih₁ =>
    intro ρg ρi
    simp only [Formula₁.substGen]
    by_cases hwx : w = x
    · simp [hwx]
    · simp only [hwx, ↓reduceIte, grEnv₁_forallGen, grEnv₁_existsGen]
      congr 1; funext r'
      exact ih₁ (fun hx ↦ hG (Finset.mem_erase.2 ⟨Ne.symm hwx, hx⟩)) _ _
  | forallInt j G₁ ih₁ | existsInt j G₁ ih₁ =>
    intro ρg ρi
    simp only [Formula₁.substGen, grEnv₁_forallInt, grEnv₁_existsInt]
    congr 1; funext n'
    exact ih₁ hG _ _

theorem grEnv₁_substGen (ord : PrecomputedOrder Sym)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (x : GenVar) (s : GenTerm Sym) {F : Formula₁ Sym} (hsub : F.SubstitutableGen x s) :
    grEnv₁ ord ρg ρi (F.substGen x s) =
      grEnv₁ ord (Function.update ρg x (s.eval ρg ρi)) ρi F := by
  induction F generalizing ρg ρi with
  | bot | top => rfl
  | pred p ts =>
    simp only [Formula₁.substGen, grEnv₁_pred, List.map_map]
    congr 3
    exact List.map_congr_left fun t _ ↦ GenTerm.eval_substGen ρg ρi x s t
  | cmp op t₁ t₂ =>
    simp only [Formula₁.substGen, grEnv₁_cmp, GenTerm.eval_substGen]
  | atleast idx ts c | atmost idx ts c =>
    simp only [Formula₁.substGen, grEnv₁_atleast, grEnv₁_atmost, GenTerm.eval_substGen]
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    simp only [Formula₁.substGen, grEnv₁_and, grEnv₁_or, grEnv₁_imp,
      ih1 ρg ρi hsub.1, ih2 ρg ρi hsub.2]
  | forallGen y F ih | existsGen y F ih =>
    simp only [Formula₁.substGen]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, grEnv₁_forallGen, grEnv₁_existsGen]
      congr 1; funext r
      refine grEnv₁_congr ord (fun z _ ↦ ?_) (fun _ _ ↦ rfl)
      by_cases hzy : z = y
      · subst hzy; simp
      · simp [Function.update_of_ne hzy]
    · simp only [hyx, ↓reduceIte, grEnv₁_forallGen, grEnv₁_existsGen]
      congr 1; funext r
      rcases hsub with h | hnot | ⟨hyNotS, hsubF⟩
      · exact False.elim (hyx h)
      · rw [grEnv₁_substGen_of_not_mem ord x s hnot (Function.update ρg y r) ρi]
        refine grEnv₁_congr ord (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
        by_cases hzy : z = y
        · subst hzy; simp
        · have hzx : z ≠ x := fun hEq ↦ hnot (hEq ▸ hz)
          simp [Function.update_of_ne hzy, Function.update_of_ne hzx]
      · rw [ih (Function.update ρg y r) ρi hsubF]
        have hs : s.eval (Function.update ρg y r) ρi = s.eval ρg ρi :=
          GenTerm.eval_congr
            (fun z hz ↦ Function.update_of_ne (fun (hzy : z = y) ↦ hyNotS (hzy ▸ hz)) _ _)
            (fun _ _ ↦ rfl)
        rw [hs]
        refine grEnv₁_congr ord (fun z _ ↦ ?_) (fun _ _ ↦ rfl)
        by_cases hzy : z = y
        · subst hzy; simp [Function.update_of_ne hyx]
        · by_cases hzx : z = x
          · subst hzx; simp [Function.update_of_ne hzy]
          · simp [Function.update_of_ne hzy, Function.update_of_ne hzx]
  | forallInt i F ih | existsInt i F ih =>
    simp only [Formula₁.substGen, grEnv₁_forallInt, grEnv₁_existsInt]
    congr 1; funext n
    rcases hsub with hnot | ⟨hiNotS, hsubF⟩
    · rw [grEnv₁_substGen_of_not_mem ord x s hnot ρg (Function.update ρi i n)]
      refine grEnv₁_congr ord (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
      have hzx : z ≠ x := fun hEq ↦ hnot (hEq ▸ hz)
      exact (Function.update_of_ne hzx _ _).symm
    · rw [ih ρg (Function.update ρi i n) hsubF]
      have hs : s.eval ρg (Function.update ρi i n) = s.eval ρg ρi :=
        GenTerm.eval_congr (fun _ _ ↦ rfl)
          (fun j hj ↦ Function.update_of_ne (fun (hji : j = i) ↦ hiNotS (hji ▸ hj)) _ _)
      rw [hs]

private theorem grEnv₁_substInt_of_not_mem (ord : PrecomputedOrder Sym)
    (i : IntVar) (s : IntTerm) {G : Formula₁ Sym} (hG : i ∉ G.freeIntVars) :
    ∀ (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ),
      grEnv₁ ord ρg ρi (G.substInt i s) = grEnv₁ ord ρg ρi G := by
  induction G with
  | bot | top => intro _ _; rfl
  | pred p ts =>
    intro ρg ρi
    simp only [Formula₁.substInt, grEnv₁_pred, List.map_map]
    congr 3
    refine List.map_congr_left fun t ht ↦ ?_
    rw [Function.comp_apply, GenTerm.eval_substInt]
    refine GenTerm.eval_congr (fun _ _ ↦ rfl) (fun j hj ↦ ?_)
    exact Function.update_of_ne (fun (hji : j = i) ↦ hG (mem_foldr_intVars.2 ⟨t, ht, hji ▸ hj⟩)) _ _
  | cmp op t₁ t₂ =>
    intro ρg ρi
    simp only [Formula₁.substInt, grEnv₁_cmp, GenTerm.eval_substInt]
    have h1i : i ∉ t₁.intVars := fun hi ↦ hG (Finset.mem_union_left _ hi)
    have h2i : i ∉ t₂.intVars := fun hi ↦ hG (Finset.mem_union_right _ hi)
    rw [GenTerm.eval_congr (fun _ _ ↦ rfl)
        (fun j hj ↦ Function.update_of_ne (fun (h : j = i) ↦ h1i (h ▸ hj)) _ _),
      GenTerm.eval_congr (fun _ _ ↦ rfl)
        (fun j hj ↦ Function.update_of_ne (fun (h : j = i) ↦ h2i (h ▸ hj)) _ _)]
  | atleast idx ts c | atmost idx ts c =>
    intro ρg ρi
    simp only [Formula₁.substInt, grEnv₁_atleast, grEnv₁_atmost, GenTerm.eval_substInt]
    congr 2
    · funext k
      have hki : i ∉ (ts k).intVars := fun hi ↦
        hG (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hi⟩))
      exact GenTerm.eval_congr (fun _ _ ↦ rfl)
        (fun j hj ↦ Function.update_of_ne (fun (h : j = i) ↦ hki (h ▸ hj)) _ _)
    · have hci : i ∉ c.intVars := fun hi ↦ hG (Finset.mem_union_right _ hi)
      exact GenTerm.eval_congr (fun _ _ ↦ rfl)
        (fun j hj ↦ Function.update_of_ne (fun (h : j = i) ↦ hci (h ▸ hj)) _ _)
  | and G₁ G₂ ih₁ ih₂ | or G₁ G₂ ih₁ ih₂ | imp G₁ G₂ ih₁ ih₂ =>
    intro ρg ρi
    simp only [Formula₁.substInt, grEnv₁_and, grEnv₁_or, grEnv₁_imp]
    rw [ih₁ (fun hi ↦ hG (Finset.mem_union_left _ hi)),
      ih₂ (fun hi ↦ hG (Finset.mem_union_right _ hi))]
  | forallGen w G₁ ih₁ | existsGen w G₁ ih₁ =>
    intro ρg ρi
    simp only [Formula₁.substInt, grEnv₁_forallGen, grEnv₁_existsGen]
    congr 1; funext r'
    exact ih₁ hG _ _
  | forallInt j G₁ ih₁ | existsInt j G₁ ih₁ =>
    intro ρg ρi
    simp only [Formula₁.substInt]
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte, grEnv₁_forallInt, grEnv₁_existsInt]
      congr 1; funext n'
      exact ih₁ (fun hi ↦ hG (Finset.mem_erase.2 ⟨Ne.symm hji, hi⟩)) _ _

theorem grEnv₁_substInt (ord : PrecomputedOrder Sym)
    (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (i : IntVar) (s : IntTerm) {F : Formula₁ Sym} (hsub : F.SubstitutableInt i s) :
    grEnv₁ ord ρg ρi (F.substInt i s) =
      grEnv₁ ord ρg (Function.update ρi i (s.eval ρi)) F := by
  induction F generalizing ρg ρi with
  | bot | top => rfl
  | pred p ts =>
    simp only [Formula₁.substInt, grEnv₁_pred, List.map_map]
    congr 3
    exact List.map_congr_left fun t _ ↦ GenTerm.eval_substInt ρg ρi i s t
  | cmp op t₁ t₂ =>
    simp only [Formula₁.substInt, grEnv₁_cmp, GenTerm.eval_substInt]
  | atleast idx ts c | atmost idx ts c =>
    simp only [Formula₁.substInt, grEnv₁_atleast, grEnv₁_atmost, GenTerm.eval_substInt]
  | and F G ih1 ih2 | or F G ih1 ih2 | imp F G ih1 ih2 =>
    simp only [Formula₁.substInt, grEnv₁_and, grEnv₁_or, grEnv₁_imp,
      ih1 ρg ρi hsub.1, ih2 ρg ρi hsub.2]
  | forallGen y F ih | existsGen y F ih =>
    simp only [Formula₁.substInt, grEnv₁_forallGen, grEnv₁_existsGen]
    congr 1; funext r
    exact ih (Function.update ρg y r) ρi hsub
  | forallInt j F ih | existsInt j F ih =>
    simp only [Formula₁.substInt]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, grEnv₁_forallInt, grEnv₁_existsInt]
      congr 1; funext n
      refine grEnv₁_congr ord (fun _ _ ↦ rfl) (fun k _ ↦ ?_)
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj]
    · simp only [hji, ↓reduceIte, grEnv₁_forallInt, grEnv₁_existsInt]
      congr 1; funext n
      rcases hsub with h | hnot | ⟨hjNotS, hsubF⟩
      · exact False.elim (hji h)
      · rw [grEnv₁_substInt_of_not_mem ord i s hnot ρg (Function.update ρi j n)]
        refine grEnv₁_congr ord (fun _ _ ↦ rfl) (fun k hk ↦ ?_)
        by_cases hkj : k = j
        · subst hkj; simp
        · have hki : k ≠ i := fun hEq ↦ hnot (hEq ▸ hk)
          simp [Function.update_of_ne hkj, Function.update_of_ne hki]
      · rw [ih ρg (Function.update ρi j n) hsubF]
        have hs : s.eval (Function.update ρi j n) = s.eval ρi :=
          IntTerm.eval_congr fun k hk ↦
            Function.update_of_ne (fun (hkj : k = j) ↦ hjNotS (hkj ▸ hk)) _ _
        rw [hs]
        refine grEnv₁_congr ord (fun _ _ ↦ rfl) (fun k _ ↦ ?_)
        by_cases hkj : k = j
        · subst hkj; simp [Function.update_of_ne hji]
        · by_cases hki : k = i
          · subst hki; simp [Function.update_of_ne hkj]
          · simp [Function.update_of_ne hkj, Function.update_of_ne hki]

@[simp] theorem gr₁_top (ord : PrecomputedOrder Sym) : gr₁ ord (.top : Formula₁ Sym) = .top := by
  rfl

@[simp] theorem gr₁_and (ord : PrecomputedOrder Sym) (F G : Formula₁ Sym) :
    gr₁ ord (.and F G) = .binAnd (gr₁ ord F) (gr₁ ord G) := by rfl

theorem htSat_grEnv₀_cmp (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    HTSat H T (grEnv₀ ord ρg ρi (.cmp op t₁ t₂)) ↔
      evalCmp ord op (t₁.eval ρg ρi) (t₂.eval ρg ρi) := by
  simp only [grEnv₀_cmp]
  split_ifs with h <;> simp [h]

theorem htSat_grEnv₀_conjList (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (Fs : List (Formula₀ Sym)) :
    HTSat H T (grEnv₀ ord ρg ρi (Formula₀.conjList Fs)) ↔
      ∀ F ∈ Fs, HTSat H T (grEnv₀ ord ρg ρi F) := by
  induction Fs with
  | nil => simp [Formula₀.conjList]
  | cons F Fs ih => simp [Formula₀.conjList, ih]

theorem htSat_grEnv₀_disjList (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (Fs : List (Formula₀ Sym)) :
    HTSat H T (grEnv₀ ord ρg ρi (Formula₀.disjList Fs)) ↔
      ∃ F ∈ Fs, HTSat H T (grEnv₀ ord ρg ρi F) := by
  induction Fs with
  | nil => simp [Formula₀.disjList]
  | cons F Fs ih => simp [Formula₀.disjList, ih]

theorem htSat_grEnv₀_forallGenList (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {xs : List GenVar} (hnodup : xs.Nodup) (F : Formula₀ Sym) :
    HTSat H T (grEnv₀ ord ρg ρi (Formula₀.forallGenList xs F)) ↔
      ∀ v : Fin xs.length → PrecomputedTerm Sym,
        HTSat H T (grEnv₀ ord (bindTuple xs v ρg) ρi F) := by
  induction xs generalizing ρg with
  | nil => exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnodup
    simp only [Formula₀.forallGenList, grEnv₀_forallGen, htSat_conj, ih _ hnodup.2]
    exact ⟨fun h v ↦ by
        have hv := h (v 0) (fun i ↦ v i.succ)
        rwa [bindTuple_update_comm _ _ hnodup.1] at hv,
      fun h r v' ↦ by rw [bindTuple_update_comm _ _ hnodup.1]; exact h (Fin.cons r v')⟩

theorem htSat_grEnv₀_existsGenList (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {xs : List GenVar} (hnodup : xs.Nodup) (F : Formula₀ Sym) :
    HTSat H T (grEnv₀ ord ρg ρi (Formula₀.existsGenList xs F)) ↔
      ∃ v : Fin xs.length → PrecomputedTerm Sym,
        HTSat H T (grEnv₀ ord (bindTuple xs v ρg) ρi F) := by
  induction xs generalizing ρg with
  | nil => exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnodup
    simp only [Formula₀.existsGenList, grEnv₀_existsGen, htSat_disj, ih _ hnodup.2]
    exact ⟨fun ⟨r, v', hv⟩ ↦ ⟨Fin.cons r v', by rwa [bindTuple_update_comm _ _ hnodup.1] at hv⟩,
      fun ⟨v, hv⟩ ↦ ⟨v 0, fun i ↦ v i.succ, by rwa [bindTuple_update_comm _ _ hnodup.1]⟩⟩

theorem htSat_grEnv₁_forallGenList (ord : PrecomputedOrder Sym)
    (H T : Set (ExtAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {xs : List GenVar} (hnodup : xs.Nodup) (F : Formula₁ Sym) :
    HTSat H T (grEnv₁ ord ρg ρi (Formula₁.forallGenList xs F)) ↔
      ∀ v : Fin xs.length → PrecomputedTerm Sym,
        HTSat H T (grEnv₁ ord (bindTuple xs v ρg) ρi F) := by
  induction xs generalizing ρg with
  | nil => exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnodup
    simp only [Formula₁.forallGenList, grEnv₁_forallGen, htSat_conj, ih _ hnodup.2]
    exact ⟨fun h v ↦ by
        have hv := h (v 0) (fun i ↦ v i.succ)
        rwa [bindTuple_update_comm _ _ hnodup.1] at hv,
      fun h r v' ↦ by rw [bindTuple_update_comm _ _ hnodup.1]; exact h (Fin.cons r v')⟩

theorem equivHTInf_grEnv₁_forallGenList (ord : PrecomputedOrder Sym)
    (Ax : Set (InfFormula (ExtAtom Sym))) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    {xs : List GenVar} (hnodup : xs.Nodup) (F : Formula₁ Sym) :
    EquivHTInf Ax (grEnv₁ ord ρg ρi (Formula₁.forallGenList xs F))
      (.conj fun v : Fin xs.length → PrecomputedTerm Sym ↦
        grEnv₁ ord (bindTuple xs v ρg) ρi F) := by
  refine EquivHTInf.mono_ax (Set.empty_subset Ax) ((equivHTInf_iff_htSat _ _).2 fun H T _ ↦ ?_)
  simp only [htSat_grEnv₁_forallGenList ord H T ρg ρi hnodup F, htSat_conj]

end Grounding

end Papers.arxiv_2205_07783

end
