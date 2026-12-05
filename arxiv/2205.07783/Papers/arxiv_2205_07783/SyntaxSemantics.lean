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

public import Papers.arxiv_2205_07783.InfinitaryHT
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Mini-gringo with Counting: Syntax and Semantics

This module formalizes the abstract syntax and infinitary-formula semantics `τ` of mini-`gringo`
with counting (`MGC`) programs from Sections 2--5 of Lifschitz (`arXiv:2205.07783`), including
precomputed terms with an abstract valid total order (plus the standard `gringo` order instance),
multi-valued ground term evaluation `[t]`, pure rules, the translation `τ`, and strong equivalence
of `MGC` programs.

## Main definitions

* `Papers.arxiv_2205_07783.PrecomputedTerm`, `PrecomputedOrder`, `gringoOrder`: precomputed
  terms (`inf`, numerals `n : ℤ`, symbolic constants, `sup`) and total orders with `inf` least,
  `sup` greatest, and contiguous standardly ordered numerals.
* `Papers.arxiv_2205_07783.Term`, `Term.values`, `Term.singleValue?`: mini-`gringo` terms with
  `+`, `-`, `×`, `/`, `\`, `..` and their finite value sets `[t]`.
* `Papers.arxiv_2205_07783.AggregateElement`, `AggregateAtom`, `Rule`, `PureRule`, `MGCProgram`:
  abstract syntax of pure rules and `MGC` programs.
* `Papers.arxiv_2205_07783.tauBasicBodyItem`, `tauAggAtom`, `tauRule`, `tauProgram`:
  translation `τ` into infinitary propositional formulas over precomputed atoms.
* `Papers.arxiv_2205_07783.StronglyEquivProgram`: strong equivalence of `MGC` programs.

## Main results

* `Papers.arxiv_2205_07783.PrecomputedOrder.trichotomy`: every precomputed term is either a
  numeral, strictly less than every numeral, or strictly greater than every numeral.
* `Papers.arxiv_2205_07783.Term.card_values_le_one_of_intervalFree`: interval-free ground terms
  have at most one value.
* `Papers.arxiv_2205_07783.stableModel_append_iff_of_stronglyEquiv`: strongly equivalent `MGC`
  programs have the same stable models in any program context.
-/

public section

namespace Papers.arxiv_2205_07783

/-- General variables (identified with mini-`gringo` variables). -/
abbrev GenVar : Type := ℕ

/-- Integer variables (second sort in the target first-order language). -/
abbrev IntVar : Type := ℕ

/-- Precomputed terms: `inf`, numerals corresponding to integers, symbolic constants, and `sup`
(Section 2 of `arXiv:2205.07783`). -/
inductive PrecomputedTerm (Sym : Type) : Type
  | inf : PrecomputedTerm Sym
  | num : ℤ → PrecomputedTerm Sym
  | sym : Sym → PrecomputedTerm Sym
  | sup : PrecomputedTerm Sym
  deriving DecidableEq

/-- A valid total order on precomputed terms (Section 2 of `arXiv:2205.07783`): `inf` is least,
`sup` is greatest, and numerals are contiguous and ordered in the standard way. -/
structure PrecomputedOrder (Sym : Type) extends LinearOrder (PrecomputedTerm Sym) where
  inf_le : ∀ r : PrecomputedTerm Sym, le .inf r
  le_sup : ∀ r : PrecomputedTerm Sym, le r .sup
  num_le_num_iff : ∀ m n : ℤ, le (.num m) (.num n) ↔ m ≤ n
  num_contiguous : ∀ (m n : ℤ) (r : PrecomputedTerm Sym),
    le (.num m) r → le r (.num n) → ∃ k : ℤ, r = .num k

namespace PrecomputedOrder

variable {Sym : Type} (ord : PrecomputedOrder Sym)

theorem num_lt_num_iff (m n : ℤ) : ord.lt (.num m) (.num n) ↔ m < n := by
  let _ := ord.toLinearOrder
  rw [lt_iff_le_not_ge, ord.num_le_num_iff, ord.num_le_num_iff, lt_iff_le_not_ge]

theorem num_le_zero_iff (n : ℤ) : ord.le (.num n) (.num 0) ↔ n ≤ 0 :=
  ord.num_le_num_iff n 0

/-- Trichotomy of precomputed terms relative to numerals: every precomputed term is either a
numeral, strictly less than every numeral, or strictly greater than every numeral. -/
theorem trichotomy (r : PrecomputedTerm Sym) :
    (∃ n : ℤ, r = .num n) ∨
    (∀ n : ℤ, ord.lt r (.num n)) ∨
    (∀ n : ℤ, ord.lt (.num n) r) := by
  let _ := ord.toLinearOrder
  by_cases hnum : ∃ n : ℤ, r = .num n
  · exact Or.inl hnum
  · right
    by_cases hbelow : ∀ n : ℤ, r < .num n
    · exact Or.inl hbelow
    · right
      push Not at hbelow
      obtain ⟨m, hm⟩ := hbelow
      intro n
      by_contra hnot
      have hle : r ≤ .num n := not_lt.1 hnot
      exact hnum (ord.num_contiguous m n r hm hle)

/-- Every precomputed term is either a positive numeral, `≤ num 0`, or strictly greater than all
numerals (matches the three cases of `∃_{≥ r}` in Section 7). -/
theorem atleast_cases (r : PrecomputedTerm Sym) :
    (∃ n : ℕ, 0 < n ∧ r = .num n) ∨
    ord.le r (.num 0) ∨
    (∀ n : ℤ, ord.lt (.num n) r) := by
  let _ := ord.toLinearOrder
  rcases ord.trichotomy r with ⟨k, rfl⟩ | hlt | hgt
  · by_cases hk : 0 < k
    · exact Or.inl ⟨k.toNat, by omega, by congr 1; omega⟩
    · exact Or.inr (Or.inl ((ord.num_le_num_iff k 0).2 (by omega)))
  · exact Or.inr (Or.inl (le_of_lt (hlt 0)))
  · exact Or.inr (Or.inr hgt)

/-- Every precomputed term is either a nonnegative numeral, `< num 0`, or strictly greater than all
numerals (matches the three cases of `∃_{≤ r}` in Section 7). -/
theorem atmost_cases (r : PrecomputedTerm Sym) :
    (∃ n : ℕ, r = .num n) ∨
    ord.lt r (.num 0) ∨
    (∀ n : ℤ, ord.lt (.num n) r) := by
  let _ := ord.toLinearOrder
  rcases ord.trichotomy r with ⟨k, rfl⟩ | hlt | hgt
  · by_cases hk : 0 ≤ k
    · exact Or.inl ⟨k.toNat, by congr 1; omega⟩
    · exact Or.inr (Or.inl ((ord.num_lt_num_iff k 0).2 (by omega)))
  · exact Or.inr (Or.inl (hlt 0))
  · exact Or.inr (Or.inr hgt)

end PrecomputedOrder

/-- The standard `gringo` total order on precomputed terms:
`inf < ... < -1 < 0 < 1 < ... < symbolic constants < sup`. -/
def gringoLE {Sym : Type} [LinearOrder Sym] :
    PrecomputedTerm Sym → PrecomputedTerm Sym → Prop
  | .inf, _ => True
  | .num _, .inf => False
  | .num m, .num n => m ≤ n
  | .num _, .sym _ => True
  | .num _, .sup => True
  | .sym _, .inf => False
  | .sym _, .num _ => False
  | .sym s₁, .sym s₂ => s₁ ≤ s₂
  | .sym _, .sup => True
  | .sup, .sup => True
  | .sup, _ => False

private instance instDecidableGringoLE {Sym : Type} [LinearOrder Sym] :
    DecidableRel (gringoLE (Sym := Sym))
  | .inf, _ => isTrue trivial
  | .num _, .inf => isFalse not_false
  | .num m, .num n => inferInstanceAs (Decidable (m ≤ n))
  | .num _, .sym _ => isTrue trivial
  | .num _, .sup => isTrue trivial
  | .sym _, .inf => isFalse not_false
  | .sym _, .num _ => isFalse not_false
  | .sym s₁, .sym s₂ => inferInstanceAs (Decidable (s₁ ≤ s₂))
  | .sym _, .sup => isTrue trivial
  | .sup, .inf => isFalse not_false
  | .sup, .num _ => isFalse not_false
  | .sup, .sym _ => isFalse not_false
  | .sup, .sup => isTrue trivial

/-- Standard `gringo` `PrecomputedOrder` for any linearly ordered set of symbolic constants. -/
def gringoOrder {Sym : Type} [LinearOrder Sym] : PrecomputedOrder Sym where
  le := gringoLE
  le_refl a := by cases a <;> simp [gringoLE]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [gringoLE] at hab hbc ⊢
    · exact le_trans hab hbc
    · exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [gringoLE] at hab hba
    · rfl
    · exact congrArg PrecomputedTerm.num (le_antisymm hab hba)
    · exact congrArg PrecomputedTerm.sym (le_antisymm hab hba)
    · rfl
  le_total a b := by
    cases a <;> cases b <;> simp only [gringoLE, true_or, or_true]
    · exact le_total _ _
    · exact le_total _ _
  toDecidableLE := instDecidableGringoLE
  inf_le r := by cases r <;> trivial
  le_sup r := by cases r <;> trivial
  num_le_num_iff m n := Iff.rfl
  num_contiguous m n r hm hn := by
    cases r with
    | inf => exact False.elim hm
    | num k => exact ⟨k, rfl⟩
    | sym _ => exact False.elim hn
    | sup => exact False.elim hn

/-- The six comparison symbols `=`, `≠`, `<`, `>`, `≤`, `≥` (Eq. (1) of `arXiv:2205.07783`). -/
inductive CmpOp : Type
  | eq | ne | lt | gt | le | ge
  deriving DecidableEq

/-- Evaluation of a comparison symbol on precomputed terms under `ord`. -/
@[expose] def evalCmp {Sym : Type} (ord : PrecomputedOrder Sym) :
    CmpOp → PrecomputedTerm Sym → PrecomputedTerm Sym → Prop
  | .eq, r₁, r₂ => r₁ = r₂
  | .ne, r₁, r₂ => r₁ ≠ r₂
  | .lt, r₁, r₂ => ord.lt r₁ r₂
  | .gt, r₁, r₂ => ord.lt r₂ r₁
  | .le, r₁, r₂ => ord.le r₁ r₂
  | .ge, r₁, r₂ => ord.le r₂ r₁

@[simp] theorem evalCmp_eq {Sym : Type} (ord : PrecomputedOrder Sym) (r₁ r₂ : PrecomputedTerm Sym) :
    evalCmp ord .eq r₁ r₂ ↔ r₁ = r₂ := Iff.rfl
@[simp] theorem evalCmp_ne {Sym : Type} (ord : PrecomputedOrder Sym) (r₁ r₂ : PrecomputedTerm Sym) :
    evalCmp ord .ne r₁ r₂ ↔ r₁ ≠ r₂ := Iff.rfl
@[simp] theorem evalCmp_lt {Sym : Type} (ord : PrecomputedOrder Sym) (r₁ r₂ : PrecomputedTerm Sym) :
    evalCmp ord .lt r₁ r₂ ↔ ord.lt r₁ r₂ := Iff.rfl
@[simp] theorem evalCmp_gt {Sym : Type} (ord : PrecomputedOrder Sym) (r₁ r₂ : PrecomputedTerm Sym) :
    evalCmp ord .gt r₁ r₂ ↔ ord.lt r₂ r₁ := Iff.rfl
@[simp] theorem evalCmp_le {Sym : Type} (ord : PrecomputedOrder Sym) (r₁ r₂ : PrecomputedTerm Sym) :
    evalCmp ord .le r₁ r₂ ↔ ord.le r₁ r₂ := Iff.rfl
@[simp] theorem evalCmp_ge {Sym : Type} (ord : PrecomputedOrder Sym) (r₁ r₂ : PrecomputedTerm Sym) :
    evalCmp ord .ge r₁ r₂ ↔ ord.le r₂ r₁ := Iff.rfl

instance instDecidableEvalCmp {Sym : Type} [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (op : CmpOp) (r₁ r₂ : PrecomputedTerm Sym) : Decidable (evalCmp ord op r₁ r₂) := by
  let _ := ord.toLinearOrder
  cases op
  · exact inferInstanceAs (Decidable (r₁ = r₂))
  · exact inferInstanceAs (Decidable (r₁ ≠ r₂))
  · exact ord.toDecidableLT r₁ r₂
  · exact ord.toDecidableLT r₂ r₁
  · exact ord.toDecidableLE r₁ r₂
  · exact ord.toDecidableLE r₂ r₁

/-- The six binary term operations of mini-`gringo`: `+`, `-`, `×`, `/`, `\`, `..` (Section 2). -/
inductive BinOp : Type
  | add | sub | mul | div | mod | interval
  deriving DecidableEq

/-- Mini-`gringo` terms formed from precomputed terms, general variables, and the six binary
operations (Section 2 of `arXiv:2205.07783`). -/
inductive Term (Sym : Type) : Type
  | precomp : PrecomputedTerm Sym → Term Sym
  | var : GenVar → Term Sym
  | binOp : BinOp → Term Sym → Term Sym → Term Sym
  deriving DecidableEq

namespace Term

variable {Sym : Type}

/-- Set of general variables occurring in a mini-`gringo` term. -/
def vars : Term Sym → Finset GenVar
  | .precomp _ => ∅
  | .var x => {x}
  | .binOp _ t₁ t₂ => vars t₁ ∪ vars t₂

@[simp] theorem vars_precomp (r : PrecomputedTerm Sym) : (Term.precomp r).vars = ∅ := by rfl
@[simp] theorem vars_var (x : GenVar) : (Term.var (Sym := Sym) x).vars = {x} := by rfl
@[simp] theorem vars_binOp (op : BinOp) (t₁ t₂ : Term Sym) :
    (Term.binOp op t₁ t₂).vars = t₁.vars ∪ t₂.vars := by rfl

/-- A term is ground if no variable occurs in it. -/
def IsGround (t : Term Sym) : Prop := t.vars = ∅

theorem isGround_iff (t : Term Sym) : t.IsGround ↔ t.vars = ∅ := Iff.rfl

/-- A term is interval-free if it does not contain `..` (Section 3). -/
@[expose] def IsIntervalFree : Term Sym → Prop
  | .precomp _ => True
  | .var _ => True
  | .binOp .interval _ _ => False
  | .binOp _ t₁ t₂ => IsIntervalFree t₁ ∧ IsIntervalFree t₂

instance instDecidableIsIntervalFree : (t : Term Sym) → Decidable t.IsIntervalFree
  | .precomp _ => isTrue trivial
  | .var _ => isTrue trivial
  | .binOp .interval _ _ => isFalse not_false
  | .binOp .add t₁ t₂ =>
    @instDecidableAnd _ _ (instDecidableIsIntervalFree t₁) (instDecidableIsIntervalFree t₂)
  | .binOp .sub t₁ t₂ =>
    @instDecidableAnd _ _ (instDecidableIsIntervalFree t₁) (instDecidableIsIntervalFree t₂)
  | .binOp .mul t₁ t₂ =>
    @instDecidableAnd _ _ (instDecidableIsIntervalFree t₁) (instDecidableIsIntervalFree t₂)
  | .binOp .div t₁ t₂ =>
    @instDecidableAnd _ _ (instDecidableIsIntervalFree t₁) (instDecidableIsIntervalFree t₂)
  | .binOp .mod t₁ t₂ =>
    @instDecidableAnd _ _ (instDecidableIsIntervalFree t₁) (instDecidableIsIntervalFree t₂)

/-- Total substitution of precomputed terms for all variables in a term. -/
@[expose] def subst (σ : GenVar → PrecomputedTerm Sym) : Term Sym → Term Sym
  | .precomp r => .precomp r
  | .var x => .precomp (σ x)
  | .binOp op t₁ t₂ => .binOp op (subst σ t₁) (subst σ t₂)

@[simp] theorem subst_precomp (σ : GenVar → PrecomputedTerm Sym) (r : PrecomputedTerm Sym) :
    (Term.precomp r).subst σ = .precomp r := by rfl
@[simp] theorem subst_var (σ : GenVar → PrecomputedTerm Sym) (x : GenVar) :
    (Term.var x).subst σ = .precomp (σ x) := by rfl
@[simp] theorem subst_binOp (σ : GenVar → PrecomputedTerm Sym) (op : BinOp) (t₁ t₂ : Term Sym) :
    (Term.binOp op t₁ t₂).subst σ = .binOp op (t₁.subst σ) (t₂.subst σ) := by rfl

/-- Partial substitution of precomputed terms for selected variables in a term. -/
@[expose] def substPartial (σ : GenVar → Option (PrecomputedTerm Sym)) : Term Sym → Term Sym
  | .precomp r => .precomp r
  | .var x =>
    match σ x with
    | some r => .precomp r
    | none => .var x
  | .binOp op t₁ t₂ => .binOp op (substPartial σ t₁) (substPartial σ t₂)

theorem substPartial_var_none {σ : GenVar → Option (PrecomputedTerm Sym)} {x : GenVar}
    (h : σ x = none) : (Term.var x).substPartial σ = .var x := by
  simp [substPartial, h]

theorem substPartial_var_some {σ : GenVar → Option (PrecomputedTerm Sym)} {x : GenVar}
    {r : PrecomputedTerm Sym} (h : σ x = some r) :
    (Term.var x).substPartial σ = .precomp r := by
  simp [substPartial, h]

theorem isGround_subst (σ : GenVar → PrecomputedTerm Sym) (t : Term Sym) :
    (t.subst σ).IsGround := by
  induction t with
  | precomp _ => rfl
  | var _ => rfl
  | binOp _ t₁ t₂ ih₁ ih₂ =>
    change (t₁.subst σ).vars ∪ (t₂.subst σ).vars = ∅
    rw [ih₁, ih₂, Finset.union_empty]

theorem subst_eq_self_of_isGround {t : Term Sym} (hg : t.IsGround)
    (σ : GenVar → PrecomputedTerm Sym) : t.subst σ = t := by
  induction t with
  | precomp _ => rfl
  | var x =>
    exfalso
    have hx : x ∈ ({x} : Finset GenVar) := Finset.mem_singleton_self x
    rw [show ({x} : Finset GenVar) = ∅ from hg] at hx
    exact Finset.notMem_empty x hx
  | binOp op t₁ t₂ ih₁ ih₂ =>
    have h12 : t₁.vars ∪ t₂.vars = ∅ := hg
    rw [Finset.union_eq_empty] at h12
    simp only [subst, ih₁ h12.1, ih₂ h12.2]

theorem isIntervalFree_subst (σ : GenVar → PrecomputedTerm Sym) {t : Term Sym}
    (h : t.IsIntervalFree) : (t.subst σ).IsIntervalFree := by
  induction t with
  | precomp _ => trivial
  | var _ => trivial
  | binOp op t₁ t₂ ih₁ ih₂ =>
    cases op with
    | interval => exact False.elim h
    | _ => exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem isIntervalFree_substPartial (σ : GenVar → Option (PrecomputedTerm Sym)) {t : Term Sym}
    (h : t.IsIntervalFree) : (t.substPartial σ).IsIntervalFree := by
  induction t with
  | precomp _ => trivial
  | var x =>
    simp only [substPartial]
    cases σ x <;> trivial
  | binOp op t₁ t₂ ih₁ ih₂ =>
    cases op with
    | interval => exact False.elim h
    | _ => exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem subst_congr {σ₁ σ₂ : GenVar → PrecomputedTerm Sym} {t : Term Sym}
    (h : ∀ x ∈ t.vars, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | precomp _ => rfl
  | var x =>
    simp only [subst]
    exact congrArg Term.precomp (h x (Finset.mem_singleton_self x))
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [subst]
    rw [ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]

theorem subst_substPartial (σ : GenVar → PrecomputedTerm Sym)
    (τ : GenVar → Option (PrecomputedTerm Sym)) (t : Term Sym) :
    (t.substPartial τ).subst σ = t.subst (fun x ↦ (τ x).getD (σ x)) := by
  induction t with
  | precomp _ => rfl
  | var x =>
    simp only [substPartial, subst]
    cases τ x <;> rfl
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [substPartial, subst, ih₁, ih₂]

theorem substPartial_eq_subst {τ : GenVar → Option (PrecomputedTerm Sym)}
    {σ : GenVar → PrecomputedTerm Sym} {t : Term Sym}
    (h : ∀ x ∈ t.vars, τ x = some (σ x)) :
    t.substPartial τ = t.subst σ := by
  induction t with
  | precomp _ => rfl
  | var x =>
    simp only [substPartial, subst, h x (Finset.mem_singleton_self x)]
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [substPartial, subst]
    rw [ih₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ih₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]

theorem vars_substPartial_subset (τ : GenVar → Option (PrecomputedTerm Sym)) (t : Term Sym) :
    (t.substPartial τ).vars ⊆ t.vars := by
  induction t with
  | precomp _ => exact Finset.Subset.refl _
  | var x =>
    simp only [substPartial, vars]
    cases τ x
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  | binOp _ t₁ t₂ ih₁ ih₂ =>
    exact Finset.union_subset_union ih₁ ih₂

theorem mem_vars_substPartial {τ : GenVar → Option (PrecomputedTerm Sym)} {t : Term Sym}
    {x : GenVar} : x ∈ (t.substPartial τ).vars ↔ x ∈ t.vars ∧ τ x = none := by
  induction t with
  | precomp _ => simp [substPartial, vars]
  | var y =>
    simp only [substPartial, vars, Finset.mem_singleton]
    cases hy : τ y with
    | none =>
      simp only [vars, Finset.mem_singleton, iff_self_and]
      rintro rfl
      exact hy
    | some r =>
      simp only [vars, Finset.notMem_empty, false_iff, not_and]
      rintro rfl
      simp [hy]
  | binOp _ t₁ t₂ ih₁ ih₂ =>
    simp only [substPartial, vars, Finset.mem_union, ih₁, ih₂]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl ⟨h, h2⟩) (fun h ↦ Or.inr ⟨h, h2⟩)⟩

/-- Helper combining two finite sets of precomputed terms by an integer-valued operation. -/
private def combineInt [DecidableEq Sym] (s₁ s₂ : Finset (PrecomputedTerm Sym))
    (f : ℤ → ℤ → Finset ℤ) : Finset (PrecomputedTerm Sym) :=
  s₁.biUnion fun r₁ ↦
    match r₁ with
    | .num m =>
      s₂.biUnion fun r₂ ↦
        match r₂ with
        | .num n => (f m n).image PrecomputedTerm.num
        | _ => ∅
    | _ => ∅

/-- The finite set `[t]` of values of a ground mini-`gringo` term `t` (Lifschitz et al. 2019,
Section 3; reviewed in Section 3 of `arXiv:2205.07783`). Division and modulo use floor division
(`Int.fdiv`, `Int.fmod`) with empty value set on division by zero. -/
def values [DecidableEq Sym] : Term Sym → Finset (PrecomputedTerm Sym)
  | .precomp r => {r}
  | .var _ => ∅
  | .binOp .add t₁ t₂ => combineInt (values t₁) (values t₂) (fun m n ↦ {m + n})
  | .binOp .sub t₁ t₂ => combineInt (values t₁) (values t₂) (fun m n ↦ {m - n})
  | .binOp .mul t₁ t₂ => combineInt (values t₁) (values t₂) (fun m n ↦ {m * n})
  | .binOp .div t₁ t₂ =>
    combineInt (values t₁) (values t₂) (fun m n ↦ if n = 0 then ∅ else {Int.fdiv m n})
  | .binOp .mod t₁ t₂ =>
    combineInt (values t₁) (values t₂) (fun m n ↦ if n = 0 then ∅ else {Int.fmod m n})
  | .binOp .interval t₁ t₂ =>
    combineInt (values t₁) (values t₂) (fun m n ↦ Finset.Icc m n)

/-- Computable single-value evaluation for ground interval-free terms. -/
@[expose] def singleValue? : Term Sym → Option (PrecomputedTerm Sym)
  | .precomp r => some r
  | .var _ => none
  | .binOp .interval _ _ => none
  | .binOp op t₁ t₂ =>
    match singleValue? t₁, singleValue? t₂ with
    | some (.num m), some (.num n) =>
      match op with
      | .add => some (.num (m + n))
      | .sub => some (.num (m - n))
      | .mul => some (.num (m * n))
      | .div => if n = 0 then none else some (.num (Int.fdiv m n))
      | .mod => if n = 0 then none else some (.num (Int.fmod m n))
      | .interval => none
    | _, _ => none

private theorem mem_combineInt [DecidableEq Sym] {s₁ s₂ : Finset (PrecomputedTerm Sym)}
    {f : ℤ → ℤ → Finset ℤ} {r : PrecomputedTerm Sym} :
    r ∈ combineInt s₁ s₂ f ↔
      ∃ m n k : ℤ, PrecomputedTerm.num m ∈ s₁ ∧ PrecomputedTerm.num n ∈ s₂ ∧
        k ∈ f m n ∧ r = .num k := by
  simp only [combineInt, Finset.mem_biUnion]
  constructor
  · rintro ⟨r₁, hr₁, hr₂⟩
    cases r₁ with
    | num m =>
      simp only [Finset.mem_biUnion] at hr₂
      rcases hr₂ with ⟨r₂, hr₂, hr₃⟩
      cases r₂ with
      | num n =>
        simp only [Finset.mem_image] at hr₃
        rcases hr₃ with ⟨k, hk, rfl⟩
        exact ⟨m, n, k, hr₁, hr₂, hk, rfl⟩
      | _ => exact False.elim (Finset.notMem_empty _ hr₃)
    | _ => exact False.elim (Finset.notMem_empty _ hr₂)
  · rintro ⟨m, n, k, hm, hn, hk, rfl⟩
    refine ⟨.num m, hm, ?_⟩
    simp only [Finset.mem_biUnion]
    exact ⟨.num n, hn, Finset.mem_image.2 ⟨k, hk, rfl⟩⟩

theorem mem_values_precomp [DecidableEq Sym] (r x : PrecomputedTerm Sym) :
    x ∈ (Term.precomp r).values ↔ x = r := by
  simp only [values, Finset.mem_singleton]

private theorem mem_values_arith_aux [DecidableEq Sym] (f : ℤ → ℤ → ℤ)
    (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ combineInt t₁.values t₂.values (fun m n ↦ {f m n}) ↔
      ∃ m n : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ x = .num (f m n) := by
  simp only [mem_combineInt, Finset.mem_singleton]
  exact ⟨fun ⟨m, n, k, hm, hn, hk, hx⟩ ↦ ⟨m, n, hm, hn, hk ▸ hx⟩,
    fun ⟨m, n, hm, hn, hx⟩ ↦ ⟨m, n, f m n, hm, hn, rfl, hx⟩⟩

theorem mem_values_add [DecidableEq Sym] (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ (Term.binOp .add t₁ t₂).values ↔
      ∃ m n : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ x = .num (m + n) :=
  mem_values_arith_aux (· + ·) t₁ t₂ x

theorem mem_values_sub [DecidableEq Sym] (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ (Term.binOp .sub t₁ t₂).values ↔
      ∃ m n : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ x = .num (m - n) :=
  mem_values_arith_aux (· - ·) t₁ t₂ x

theorem mem_values_mul [DecidableEq Sym] (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ (Term.binOp .mul t₁ t₂).values ↔
      ∃ m n : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ x = .num (m * n) :=
  mem_values_arith_aux (· * ·) t₁ t₂ x

private theorem mem_values_divmod_aux [DecidableEq Sym] (f : ℤ → ℤ → ℤ)
    (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ combineInt t₁.values t₂.values (fun m n ↦ if n = 0 then ∅ else {f m n}) ↔
      ∃ m n : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ n ≠ 0 ∧ x = .num (f m n) := by
  simp only [mem_combineInt]
  constructor
  · rintro ⟨m, n, k, hm, hn, hk, hx⟩
    by_cases h0 : n = 0
    · simp [h0] at hk
    · simp only [h0, ↓reduceIte, Finset.mem_singleton] at hk
      exact ⟨m, n, hm, hn, h0, hk ▸ hx⟩
  · rintro ⟨m, n, hm, hn, h0, hx⟩
    exact ⟨m, n, f m n, hm, hn, by simp [h0], hx⟩

theorem mem_values_div [DecidableEq Sym] (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ (Term.binOp .div t₁ t₂).values ↔
      ∃ m n : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ n ≠ 0 ∧ x = .num (Int.fdiv m n) :=
  mem_values_divmod_aux Int.fdiv t₁ t₂ x

theorem mem_values_mod [DecidableEq Sym] (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ (Term.binOp .mod t₁ t₂).values ↔
      ∃ m n : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ n ≠ 0 ∧ x = .num (Int.fmod m n) :=
  mem_values_divmod_aux Int.fmod t₁ t₂ x

theorem mem_values_interval [DecidableEq Sym] (t₁ t₂ : Term Sym) (x : PrecomputedTerm Sym) :
    x ∈ (Term.binOp .interval t₁ t₂).values ↔
      ∃ m n k : ℤ, .num m ∈ t₁.values ∧ .num n ∈ t₂.values ∧ m ≤ k ∧ k ≤ n ∧ x = .num k := by
  simp only [values, mem_combineInt, Finset.mem_Icc, and_assoc]

/-- For an interval-free term `t`, `t.values` is the finset corresponding to `t.singleValue?`. -/
theorem values_eq_of_intervalFree [DecidableEq Sym] {t : Term Sym} (h : t.IsIntervalFree) :
    t.values = match t.singleValue? with | some c => {c} | none => ∅ := by
  induction t with
  | precomp r => rfl
  | var _ => rfl
  | binOp op t₁ t₂ ih₁ ih₂ =>
    cases op with
    | interval => exact False.elim h
    | add | sub | mul =>
      ext x
      first | rw [mem_values_add] | rw [mem_values_sub] | rw [mem_values_mul]
      simp only [singleValue?, ih₁ h.1, ih₂ h.2]
      cases t₁.singleValue? with
      | none => simp
      | some r₁ =>
        cases r₁ with
        | num m =>
          cases t₂.singleValue? with
          | none => simp
          | some r₂ => cases r₂ <;> simp
        | _ => simp
    | div | mod =>
      ext x
      first | rw [mem_values_div] | rw [mem_values_mod]
      simp only [singleValue?, ih₁ h.1, ih₂ h.2]
      cases t₁.singleValue? with
      | none => simp
      | some r₁ =>
        cases r₁ with
        | num m =>
          cases t₂.singleValue? with
          | none => simp
          | some r₂ =>
            cases r₂ with
            | num n => by_cases h0 : n = 0 <;> simp [h0]
            | _ => simp
        | _ => simp

/-- Interval-free terms have at most one value (Section 3 of `arXiv:2205.07783`). -/
theorem card_values_le_one_of_intervalFree [DecidableEq Sym] {t : Term Sym}
    (h : t.IsIntervalFree) : t.values.card ≤ 1 := by
  rw [values_eq_of_intervalFree h]
  cases t.singleValue? <;> simp

theorem singleValue?_eq_some_iff [DecidableEq Sym] {t : Term Sym} (h : t.IsIntervalFree)
    (c : PrecomputedTerm Sym) : t.singleValue? = some c ↔ t.values = {c} := by
  rw [values_eq_of_intervalFree h]
  cases t.singleValue? with
  | none =>
    simp only [reduceCtorEq, false_iff]
    exact (Finset.singleton_ne_empty c).symm
  | some d =>
    simp only [Option.some.injEq, Finset.singleton_inj]

theorem singleValue?_eq_none_iff [DecidableEq Sym] {t : Term Sym} (h : t.IsIntervalFree) :
    t.singleValue? = none ↔ t.values = ∅ := by
  rw [values_eq_of_intervalFree h]
  cases t.singleValue? with
  | none => simp
  | some c =>
    simp only [reduceCtorEq, false_iff]
    exact Finset.singleton_ne_empty c

end Term

/-! ### Atoms, Literals, Comparisons, Aggregate Elements, Pure Rules, and MGC Programs -/

/-- A mini-`gringo` atom `p(t₁, ..., tₙ)` (Section 2). -/
@[ext]
structure Atom (Sym : Type) : Type where
  /-- Predicate symbol. -/ pred : Sym
  /-- Argument term list. -/ args : List (Term Sym)
  deriving DecidableEq

/-- A mini-`gringo` literal: an atom preceded by 0, 1, or 2 occurrences of `not` (Section 2). -/
inductive Literal (Sym : Type) : Type
  | pos : Atom Sym → Literal Sym
  | neg : Atom Sym → Literal Sym
  | negNeg : Atom Sym → Literal Sym
  deriving DecidableEq

/-- A mini-`gringo` comparison `t₁ ≺ t₂` (Section 2). -/
@[ext]
structure Comparison (Sym : Type) : Type where
  /-- Comparison operator. -/ op : CmpOp
  /-- Left-hand term. -/ lhs : Term Sym
  /-- Right-hand term. -/ rhs : Term Sym
  deriving DecidableEq

/-- A basic body element: either a literal or a comparison. -/
inductive BasicBodyItem (Sym : Type) : Type
  | lit : Literal Sym → BasicBodyItem Sym
  | cmp : Comparison Sym → BasicBodyItem Sym
  deriving DecidableEq

section BasicSyntaxOps

variable {Sym : Type}

/-- Variables occurring in a list of terms. -/
def termListVars : List (Term Sym) → Finset GenVar
  | [] => ∅
  | t :: ts => t.vars ∪ termListVars ts

@[simp] theorem termListVars_nil : termListVars ([] : List (Term Sym)) = ∅ := by rfl
@[simp] theorem termListVars_cons (t : Term Sym) (ts : List (Term Sym)) :
    termListVars (t :: ts) = t.vars ∪ termListVars ts := by rfl

/-- Variables occurring in an atom. -/
def Atom.vars (a : Atom Sym) : Finset GenVar := termListVars a.args

@[simp] theorem atom_vars_eq (a : Atom Sym) : a.vars = termListVars a.args := by rfl

/-- Variables occurring in a literal. -/
def Literal.vars : Literal Sym → Finset GenVar
  | .pos a | .neg a | .negNeg a => a.vars

@[simp] theorem literal_vars_pos (a : Atom Sym) : (Literal.pos a).vars = a.vars := by rfl
@[simp] theorem literal_vars_neg (a : Atom Sym) : (Literal.neg a).vars = a.vars := by rfl
@[simp] theorem literal_vars_negNeg (a : Atom Sym) : (Literal.negNeg a).vars = a.vars := by rfl

/-- Variables occurring in a comparison. -/
def Comparison.vars (c : Comparison Sym) : Finset GenVar := c.lhs.vars ∪ c.rhs.vars

@[simp] theorem comparison_vars_eq (c : Comparison Sym) : c.vars = c.lhs.vars ∪ c.rhs.vars := by rfl

/-- Variables occurring in a basic body item. -/
def BasicBodyItem.vars : BasicBodyItem Sym → Finset GenVar
  | .lit l => l.vars
  | .cmp c => c.vars

@[simp] theorem basicBodyItem_vars_lit (l : Literal Sym) : (BasicBodyItem.lit l).vars = l.vars := by
  rfl
@[simp] theorem basicBodyItem_vars_cmp (c : Comparison Sym) :
    (BasicBodyItem.cmp c).vars = c.vars := by rfl

/-- Variables occurring in a conjunction (list) of basic body items. -/
def basicBodyListVars : List (BasicBodyItem Sym) → Finset GenVar
  | [] => ∅
  | b :: bs => b.vars ∪ basicBodyListVars bs

@[simp] theorem basicBodyListVars_nil : basicBodyListVars ([] : List (BasicBodyItem Sym)) = ∅ := by
  rfl
@[simp] theorem basicBodyListVars_cons (b : BasicBodyItem Sym) (bs : List (BasicBodyItem Sym)) :
    basicBodyListVars (b :: bs) = b.vars ∪ basicBodyListVars bs := by rfl

/-- Total substitution in an atom. -/
@[expose] def Atom.subst (σ : GenVar → PrecomputedTerm Sym) (a : Atom Sym) : Atom Sym :=
  ⟨a.pred, a.args.map (Term.subst σ)⟩

@[simp] theorem atom_subst_pred (σ : GenVar → PrecomputedTerm Sym) (a : Atom Sym) :
    (a.subst σ).pred = a.pred := by rfl
@[simp] theorem atom_subst_args (σ : GenVar → PrecomputedTerm Sym) (a : Atom Sym) :
    (a.subst σ).args = a.args.map (Term.subst σ) := by rfl

/-- Partial substitution in an atom. -/
@[expose] def Atom.substPartial (σ : GenVar → Option (PrecomputedTerm Sym)) (a : Atom Sym) :
    Atom Sym :=
  ⟨a.pred, a.args.map (Term.substPartial σ)⟩

/-- Total substitution in a literal. -/
@[expose] def Literal.subst (σ : GenVar → PrecomputedTerm Sym) : Literal Sym → Literal Sym
  | .pos a => .pos (a.subst σ)
  | .neg a => .neg (a.subst σ)
  | .negNeg a => .negNeg (a.subst σ)

@[simp] theorem literal_subst_pos (σ : GenVar → PrecomputedTerm Sym) (a : Atom Sym) :
    (Literal.pos a).subst σ = .pos (a.subst σ) := by rfl
@[simp] theorem literal_subst_neg (σ : GenVar → PrecomputedTerm Sym) (a : Atom Sym) :
    (Literal.neg a).subst σ = .neg (a.subst σ) := by rfl
@[simp] theorem literal_subst_negNeg (σ : GenVar → PrecomputedTerm Sym) (a : Atom Sym) :
    (Literal.negNeg a).subst σ = .negNeg (a.subst σ) := by rfl

/-- Partial substitution in a literal. -/
@[expose] def Literal.substPartial (σ : GenVar → Option (PrecomputedTerm Sym)) :
    Literal Sym → Literal Sym
  | .pos a => .pos (a.substPartial σ)
  | .neg a => .neg (a.substPartial σ)
  | .negNeg a => .negNeg (a.substPartial σ)

/-- Total substitution in a comparison. -/
@[expose] def Comparison.subst (σ : GenVar → PrecomputedTerm Sym) (c : Comparison Sym) :
    Comparison Sym :=
  ⟨c.op, c.lhs.subst σ, c.rhs.subst σ⟩

@[simp] theorem comparison_subst_op (σ : GenVar → PrecomputedTerm Sym) (c : Comparison Sym) :
    (c.subst σ).op = c.op := by rfl
@[simp] theorem comparison_subst_lhs (σ : GenVar → PrecomputedTerm Sym) (c : Comparison Sym) :
    (c.subst σ).lhs = c.lhs.subst σ := by rfl
@[simp] theorem comparison_subst_rhs (σ : GenVar → PrecomputedTerm Sym) (c : Comparison Sym) :
    (c.subst σ).rhs = c.rhs.subst σ := by rfl

/-- Partial substitution in a comparison. -/
@[expose] def Comparison.substPartial (σ : GenVar → Option (PrecomputedTerm Sym))
    (c : Comparison Sym) : Comparison Sym :=
  ⟨c.op, c.lhs.substPartial σ, c.rhs.substPartial σ⟩

/-- Total substitution in a basic body item. -/
@[expose] def BasicBodyItem.subst (σ : GenVar → PrecomputedTerm Sym) :
    BasicBodyItem Sym → BasicBodyItem Sym
  | .lit l => .lit (l.subst σ)
  | .cmp c => .cmp (c.subst σ)

@[simp] theorem basicBodyItem_subst_lit (σ : GenVar → PrecomputedTerm Sym) (l : Literal Sym) :
    (BasicBodyItem.lit l).subst σ = .lit (l.subst σ) := by rfl
@[simp] theorem basicBodyItem_subst_cmp (σ : GenVar → PrecomputedTerm Sym) (c : Comparison Sym) :
    (BasicBodyItem.cmp c).subst σ = .cmp (c.subst σ) := by rfl

/-- Partial substitution in a basic body item. -/
@[expose] def BasicBodyItem.substPartial (σ : GenVar → Option (PrecomputedTerm Sym)) :
    BasicBodyItem Sym → BasicBodyItem Sym
  | .lit l => .lit (l.substPartial σ)
  | .cmp c => .cmp (c.substPartial σ)

/-- Groundness of a basic body item. -/
def BasicBodyItem.IsGround (b : BasicBodyItem Sym) : Prop := b.vars = ∅

theorem BasicBodyItem.isGround_iff (b : BasicBodyItem Sym) : b.IsGround ↔ b.vars = ∅ := Iff.rfl

theorem mem_termListVars {ts : List (Term Sym)} {x : GenVar} :
    x ∈ termListVars ts ↔ ∃ t ∈ ts, x ∈ t.vars := by
  induction ts with
  | nil => simp [termListVars]
  | cons t ts ih => simp [termListVars, ih]

theorem mem_basicBodyListVars {bs : List (BasicBodyItem Sym)} {x : GenVar} :
    x ∈ basicBodyListVars bs ↔ ∃ b ∈ bs, x ∈ b.vars := by
  induction bs with
  | nil => simp [basicBodyListVars]
  | cons b bs ih => simp [basicBodyListVars, ih]

theorem mem_vars_atom_substPartial {σ : GenVar → Option (PrecomputedTerm Sym)} {a : Atom Sym}
    {x : GenVar} : x ∈ (a.substPartial σ).vars ↔ x ∈ a.vars ∧ σ x = none := by
  simp only [Atom.vars, Atom.substPartial, mem_termListVars, List.mem_map]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hx⟩ ↦ let h := Term.mem_vars_substPartial.1 hx; ⟨⟨t, ht, h.1⟩, h.2⟩,
    fun ⟨⟨t, ht, hxt⟩, hσ⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, Term.mem_vars_substPartial.2 ⟨hxt, hσ⟩⟩⟩

theorem mem_vars_basicBodyItem_substPartial {σ : GenVar → Option (PrecomputedTerm Sym)}
    {b : BasicBodyItem Sym} {x : GenVar} :
    x ∈ (b.substPartial σ).vars ↔ x ∈ b.vars ∧ σ x = none := by
  cases b with
  | lit l => cases l <;> exact mem_vars_atom_substPartial
  | cmp c =>
    simp only [BasicBodyItem.vars, BasicBodyItem.substPartial, Comparison.vars,
      Comparison.substPartial, Finset.mem_union, Term.mem_vars_substPartial]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl ⟨h, h2⟩) (fun h ↦ Or.inr ⟨h, h2⟩)⟩

theorem mem_basicBodyListVars_substPartial {σ : GenVar → Option (PrecomputedTerm Sym)}
    {bs : List (BasicBodyItem Sym)} {x : GenVar} :
    x ∈ basicBodyListVars (bs.map (BasicBodyItem.substPartial σ)) ↔
      x ∈ basicBodyListVars bs ∧ σ x = none := by
  simp only [mem_basicBodyListVars, List.mem_map]
  exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hx⟩ ↦
      let h := mem_vars_basicBodyItem_substPartial.1 hx; ⟨⟨b, hb, h.1⟩, h.2⟩,
    fun ⟨⟨b, hb, hxb⟩, hσ⟩ ↦ ⟨_, ⟨b, hb, rfl⟩, mem_vars_basicBodyItem_substPartial.2 ⟨hxb, hσ⟩⟩⟩

theorem basicBodyItem_subst_congr {σ₁ σ₂ : GenVar → PrecomputedTerm Sym} {b : BasicBodyItem Sym}
    (h : ∀ x ∈ b.vars, σ₁ x = σ₂ x) : b.subst σ₁ = b.subst σ₂ := by
  have hatom : ∀ (a : Atom Sym), (∀ x ∈ a.vars, σ₁ x = σ₂ x) → a.subst σ₁ = a.subst σ₂ := by
    intro a ha
    exact Atom.ext rfl (List.map_congr_left fun t ht ↦ Term.subst_congr fun x hx ↦
      ha x (mem_termListVars.2 ⟨t, ht, hx⟩))
  cases b with
  | lit l =>
    cases l with
    | pos a => exact congrArg (BasicBodyItem.lit ∘ Literal.pos) (hatom a h)
    | neg a => exact congrArg (BasicBodyItem.lit ∘ Literal.neg) (hatom a h)
    | negNeg a => exact congrArg (BasicBodyItem.lit ∘ Literal.negNeg) (hatom a h)
  | cmp c =>
    simp only [BasicBodyItem.subst, Comparison.subst]
    congr 1
    exact Comparison.ext rfl
      (Term.subst_congr fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (Term.subst_congr fun x hx ↦ h x (Finset.mem_union_right _ hx))

theorem basicBodyItem_subst_substPartial (σ : GenVar → PrecomputedTerm Sym)
    (τ : GenVar → Option (PrecomputedTerm Sym)) (b : BasicBodyItem Sym) :
    (b.substPartial τ).subst σ = b.subst (fun x ↦ (τ x).getD (σ x)) := by
  cases b with
  | lit l =>
    cases l <;>
      simp [BasicBodyItem.subst, BasicBodyItem.substPartial, Literal.subst, Literal.substPartial,
        Atom.subst, Atom.substPartial, Term.subst_substPartial]
  | cmp c =>
    simp [BasicBodyItem.subst, BasicBodyItem.substPartial, Comparison.subst,
      Comparison.substPartial, Term.subst_substPartial]

theorem atom_substPartial_eq_subst {τ : GenVar → Option (PrecomputedTerm Sym)}
    {σ : GenVar → PrecomputedTerm Sym} {a : Atom Sym}
    (h : ∀ x ∈ a.vars, τ x = some (σ x)) :
    a.substPartial τ = a.subst σ :=
  Atom.ext rfl (List.map_congr_left fun t ht ↦
    Term.substPartial_eq_subst fun x hx ↦ h x (mem_termListVars.2 ⟨t, ht, hx⟩))

theorem basicBodyItem_substPartial_eq_subst {τ : GenVar → Option (PrecomputedTerm Sym)}
    {σ : GenVar → PrecomputedTerm Sym} {b : BasicBodyItem Sym}
    (h : ∀ x ∈ b.vars, τ x = some (σ x)) :
    b.substPartial τ = b.subst σ := by
  cases b with
  | lit l =>
    cases l with
    | pos a => exact congrArg (BasicBodyItem.lit ∘ Literal.pos) (atom_substPartial_eq_subst h)
    | neg a => exact congrArg (BasicBodyItem.lit ∘ Literal.neg) (atom_substPartial_eq_subst h)
    | negNeg a => exact congrArg (BasicBodyItem.lit ∘ Literal.negNeg) (atom_substPartial_eq_subst h)
  | cmp c =>
    simp only [BasicBodyItem.substPartial, BasicBodyItem.subst, Comparison.substPartial,
      Comparison.subst]
    congr 1
    exact Comparison.ext rfl
      (Term.substPartial_eq_subst fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (Term.substPartial_eq_subst fun x hx ↦ h x (Finset.mem_union_right _ hx))

theorem basicBodyItem_subst_eq_self_of_isGround {b : BasicBodyItem Sym} (hg : b.IsGround)
    (σ : GenVar → PrecomputedTerm Sym) : b.subst σ = b := by
  cases b with
  | lit l =>
    have hmap : ∀ (a : Atom Sym), a.vars = ∅ → a.subst σ = a := by
      intro a ha
      cases a with
      | mk p args =>
        refine Atom.ext rfl ?_
        calc
          args.map (Term.subst σ) = args.map id := by
            refine List.map_congr_left fun t ht ↦ Term.subst_eq_self_of_isGround ?_ σ
            ext x
            simp only [Finset.notMem_empty, iff_false]
            intro hx
            have hxa : x ∈ termListVars args := mem_termListVars.2 ⟨t, ht, hx⟩
            rw [show termListVars args = ∅ from ha] at hxa
            exact Finset.notMem_empty x hxa
          _ = args := List.map_id args
    cases l with
    | pos a => exact congrArg (BasicBodyItem.lit ∘ Literal.pos) (hmap a hg)
    | neg a => exact congrArg (BasicBodyItem.lit ∘ Literal.neg) (hmap a hg)
    | negNeg a => exact congrArg (BasicBodyItem.lit ∘ Literal.negNeg) (hmap a hg)
  | cmp c =>
    have h12 : c.lhs.vars ∪ c.rhs.vars = ∅ := hg
    rw [Finset.union_eq_empty] at h12
    cases c
    simp only [BasicBodyItem.subst, Comparison.subst,
      Term.subst_eq_self_of_isGround h12.1, Term.subst_eq_self_of_isGround h12.2]

end BasicSyntaxOps

/-- An aggregate element `X : L` (Section 4 of `arXiv:2205.07783`), where `X` is a list of
distinct general variables and `L` is a conjunction of literals and comparisons such that every
variable in `X` occurs in `L`. -/
@[ext]
structure AggregateElement (Sym : Type) : Type where
  /-- Tuple of distinct counted variables `X`. -/ vars : List GenVar
  /-- Conjunction `L` of literals and comparisons. -/ body : List (BasicBodyItem Sym)
  nodup_vars : vars.Nodup
  vars_subset : ∀ x ∈ vars, x ∈ basicBodyListVars body

/-- Comparison operator in a `#count` aggregate atom (`≥` or `≤`, Eq. (3) of `arXiv:2205.07783`). -/
inductive AggOp : Type
  | ge | le
  deriving DecidableEq

/-- A `#count` aggregate atom `count{E} ≥ t` or `count{E} ≤ t` with an interval-free bound term `t`
(Section 4 of `arXiv:2205.07783`). -/
@[ext]
structure AggregateAtom (Sym : Type) : Type where
  /-- Aggregate element `E`. -/ elem : AggregateElement Sym
  /-- Bound comparison operator (`≥` or `≤`). -/ op : AggOp
  /-- Interval-free bound term `t`. -/ bound : Term Sym
  intervalFree : bound.IsIntervalFree

/-- A body element of a rule in mini-`gringo` with counting: a literal, a comparison, or a
`#count` aggregate atom. -/
inductive BodyItem (Sym : Type) : Type
  | basic : BasicBodyItem Sym → BodyItem Sym
  | agg : AggregateAtom Sym → BodyItem Sym

/-- The head of a mini-`gringo` rule: basic atom `p(t)`, choice atom `{p(t)}`, or empty
constraint (Section 2). -/
inductive RuleHead (Sym : Type) : Type
  | basic : Atom Sym → RuleHead Sym
  | choice : Atom Sym → RuleHead Sym
  | constraint : RuleHead Sym
  deriving DecidableEq

/-- A rule in mini-`gringo` with counting: `Head ← Body` (Sections 2 and 4). -/
@[ext]
structure Rule (Sym : Type) : Type where
  /-- Rule head. -/ head : RuleHead Sym
  /-- Rule body items. -/ body : List (BodyItem Sym)

section RuleVariables

variable {Sym : Type}

/-- Variables occurring in the head of a rule. -/
def RuleHead.vars : RuleHead Sym → Finset GenVar
  | .basic a => a.vars
  | .choice a => a.vars
  | .constraint => ∅

@[simp] theorem ruleHead_vars_basic (a : Atom Sym) : (RuleHead.basic a).vars = a.vars := by rfl
@[simp] theorem ruleHead_vars_choice (a : Atom Sym) : (RuleHead.choice a).vars = a.vars := by rfl
@[simp] theorem ruleHead_vars_constraint : (RuleHead.constraint (Sym := Sym)).vars = ∅ := by rfl

/-- Variables occurring in a body item outside aggregate elements (i.e. contributing to global
variables). -/
def BodyItem.outerVars : BodyItem Sym → Finset GenVar
  | .basic b => b.vars
  | .agg a => a.bound.vars

@[simp] theorem bodyItem_outerVars_basic (b : BasicBodyItem Sym) :
    (BodyItem.basic b).outerVars = b.vars := by rfl
@[simp] theorem bodyItem_outerVars_agg (a : AggregateAtom Sym) :
    (BodyItem.agg a).outerVars = a.bound.vars := by rfl

/-- Global variables of a rule `R`: variables that have at least one occurrence outside aggregate
elements (Section 4 of `arXiv:2205.07783`). -/
def Rule.globalVars (R : Rule Sym) : Finset GenVar :=
  R.head.vars ∪ R.body.foldr (fun b acc ↦ b.outerVars ∪ acc) ∅

/-- All variables occurring inside aggregate elements of `R`. -/
def Rule.aggElemVars (R : Rule Sym) : Finset GenVar :=
  R.body.foldr (fun b acc ↦
    match b with
    | .basic _ => acc
    | .agg a => basicBodyListVars a.elem.body ∪ acc) ∅

/-- Local variables of a rule `R`: variables occurring in `R` whose every occurrence is inside an
aggregate element (Section 4). -/
def Rule.localVars (R : Rule Sym) : Finset GenVar :=
  R.aggElemVars \ R.globalVars

/-- A rule is *pure* if for every aggregate element `X : L` in its body, every variable in `X`
is local (equivalently, not global) in `R` (Section 4 of `arXiv:2205.07783`). -/
def Rule.IsPure (R : Rule Sym) : Prop :=
  ∀ a : AggregateAtom Sym, BodyItem.agg a ∈ R.body → ∀ x ∈ a.elem.vars, x ∉ R.globalVars

theorem Rule.isPure_iff {R : Rule Sym} :
    R.IsPure ↔ ∀ a : AggregateAtom Sym, BodyItem.agg a ∈ R.body →
      ∀ x ∈ a.elem.vars, x ∉ R.globalVars :=
  Iff.rfl

theorem Rule.IsPure.not_mem_globalVars {R : Rule Sym} (h : R.IsPure) {a : AggregateAtom Sym}
    (ha : BodyItem.agg a ∈ R.body) {x : GenVar} (hx : x ∈ a.elem.vars) :
    x ∉ R.globalVars :=
  h a ha x hx

/-- A rule is *closed* if it has no global variables (Section 5). -/
def Rule.IsClosed (R : Rule Sym) : Prop := R.globalVars = ∅

/-- A pure rule in mini-`gringo` with counting (Section 4). -/
@[ext]
structure PureRule (Sym : Type) : Type where
  /-- Underlying mini-`gringo` rule. -/ rule : Rule Sym
  pure : rule.IsPure

/-- A program in mini-`gringo` with counting (`MGC` program): a finite list of pure rules
(Section 4 of `arXiv:2205.07783`). -/
abbrev MGCProgram (Sym : Type) : Type := List (PureRule Sym)

theorem mem_foldr_outerVars {bs : List (BodyItem Sym)} {x : GenVar} :
    x ∈ bs.foldr (fun b acc ↦ b.outerVars ∪ acc) ∅ ↔ ∃ b ∈ bs, x ∈ b.outerVars := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [ih]

theorem mem_globalVars {R : Rule Sym} {x : GenVar} :
    x ∈ R.globalVars ↔ x ∈ R.head.vars ∨ ∃ b ∈ R.body, x ∈ b.outerVars := by
  simp [Rule.globalVars, mem_foldr_outerVars]

theorem basic_vars_subset_globalVars {R : Rule Sym} {b : BasicBodyItem Sym}
    (hb : BodyItem.basic b ∈ R.body) : b.vars ⊆ R.globalVars := by
  intro x hx
  exact Finset.mem_union_right _ (mem_foldr_outerVars.2 ⟨.basic b, hb, hx⟩)

theorem agg_bound_vars_subset_globalVars {R : Rule Sym} {a : AggregateAtom Sym}
    (ha : BodyItem.agg a ∈ R.body) : a.bound.vars ⊆ R.globalVars := by
  intro x hx
  exact Finset.mem_union_right _ (mem_foldr_outerVars.2 ⟨.agg a, ha, hx⟩)

theorem head_vars_subset_globalVars (R : Rule Sym) : R.head.vars ⊆ R.globalVars :=
  Finset.subset_union_left

/-- Partial substitution into an aggregate atom, assuming none of `a.elem.vars` is substituted. -/
@[expose] def AggregateAtom.substPartial (σ : GenVar → Option (PrecomputedTerm Sym))
    (a : AggregateAtom Sym) (hkeep : ∀ x ∈ a.elem.vars, σ x = none) : AggregateAtom Sym where
  elem := {
    vars := a.elem.vars
    body := a.elem.body.map (BasicBodyItem.substPartial σ)
    nodup_vars := a.elem.nodup_vars
    vars_subset := fun x hx ↦
      mem_basicBodyListVars_substPartial.2 ⟨a.elem.vars_subset x hx, hkeep x hx⟩
  }
  op := a.op
  bound := a.bound.substPartial σ
  intervalFree := Term.isIntervalFree_substPartial σ a.intervalFree

/-- Substituting precomputed terms for a subset of global variables of a pure rule yields a rule. -/
@[expose] def Rule.substGlobal (σ : GenVar → Option (PrecomputedTerm Sym))
    (R : Rule Sym) (hdom : ∀ x, σ x ≠ none → x ∈ R.globalVars) (hpure : R.IsPure) : Rule Sym where
  head :=
    match R.head with
    | .basic a => .basic (a.substPartial σ)
    | .choice a => .choice (a.substPartial σ)
    | .constraint => .constraint
  body := R.body.attach.map fun ⟨item, hitem⟩ ↦
    match item with
    | .basic b => .basic (b.substPartial σ)
    | .agg a => .agg (a.substPartial σ fun x hx ↦ by
        by_contra hne
        exact hpure a hitem x hx (hdom x hne))

theorem Rule.substGlobal_head_basic (σ : GenVar → Option (PrecomputedTerm Sym)) (R : Rule Sym)
    (hdom : ∀ x, σ x ≠ none → x ∈ R.globalVars) (hpure : R.IsPure) {a : Atom Sym}
    (hhd : R.head = .basic a) : (R.substGlobal σ hdom hpure).head = .basic (a.substPartial σ) := by
  simp [Rule.substGlobal, hhd]

theorem Rule.substGlobal_head_choice (σ : GenVar → Option (PrecomputedTerm Sym)) (R : Rule Sym)
    (hdom : ∀ x, σ x ≠ none → x ∈ R.globalVars) (hpure : R.IsPure) {a : Atom Sym}
    (hhd : R.head = .choice a) :
    (R.substGlobal σ hdom hpure).head = .choice (a.substPartial σ) := by
  simp [Rule.substGlobal, hhd]

theorem Rule.substGlobal_head_constraint (σ : GenVar → Option (PrecomputedTerm Sym)) (R : Rule Sym)
    (hdom : ∀ x, σ x ≠ none → x ∈ R.globalVars) (hpure : R.IsPure)
    (hhd : R.head = .constraint) : (R.substGlobal σ hdom hpure).head = .constraint := by
  simp [Rule.substGlobal, hhd]

theorem Rule.substGlobal_body (σ : GenVar → Option (PrecomputedTerm Sym)) (R : Rule Sym)
    (hdom : ∀ x, σ x ≠ none → x ∈ R.globalVars) (hpure : R.IsPure) :
    (R.substGlobal σ hdom hpure).body = R.body.attach.map fun ⟨item, hitem⟩ ↦
      match item with
      | .basic b => .basic (b.substPartial σ)
      | .agg a => .agg (a.substPartial σ fun x hx ↦ by
          by_contra hne
          exact hpure a hitem x hx (hdom x hne)) := by rfl

end RuleVariables

/-! ### Tuple-Binding Helpers and Infinitary Semantics `τ` (Sections 3 and 5) -/

section SemanticsTau

variable {Sym : Type}

/-- Canonical duplicate-free sorted list of variables from a finite set. -/
@[expose] def sortedVars (s : Finset GenVar) : List GenVar :=
  s.sort (· ≤ ·)

theorem mem_sortedVars {s : Finset GenVar} {x : GenVar} : x ∈ sortedVars s ↔ x ∈ s :=
  Finset.mem_sort (· ≤ ·)

theorem nodup_sortedVars (s : Finset GenVar) : (sortedVars s).Nodup :=
  s.sort_nodup (· ≤ ·)

theorem sortedVars_empty : sortedVars (∅ : Finset GenVar) = [] :=
  Finset.sort_empty (· ≤ ·)

theorem sortedVars_singleton (x : GenVar) : sortedVars ({x} : Finset GenVar) = [x] :=
  Finset.sort_singleton (· ≤ ·) x

/-- Update a total valuation along a list of variables and a matching tuple of precomputed terms. -/
@[expose] def bindTuple (xs : List GenVar) (vs : Fin xs.length → PrecomputedTerm Sym)
    (base : GenVar → PrecomputedTerm Sym) : GenVar → PrecomputedTerm Sym :=
  match xs with
  | [] => base
  | x :: xs' =>
    Function.update
      (bindTuple xs' (fun i ↦ vs i.succ) base)
      x (vs 0)

/-- Build a partial substitution mapping `xs[i] ↦ some (vs i)` and `none` elsewhere. -/
@[expose] def bindTuplePartial (xs : List GenVar) (vs : Fin xs.length → PrecomputedTerm Sym) :
    GenVar → Option (PrecomputedTerm Sym) :=
  match xs with
  | [] => fun _ ↦ none
  | x :: xs' =>
    Function.update
      (bindTuplePartial xs' (fun i ↦ vs i.succ))
      x (some (vs 0))

theorem bindTuple_get {xs : List GenVar} (hnodup : xs.Nodup)
    (vs : Fin xs.length → PrecomputedTerm Sym) (base : GenVar → PrecomputedTerm Sym)
    (i : Fin xs.length) : bindTuple xs vs base (xs.get i) = vs i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnodup
    refine Fin.cases ?_ ?_ i
    · change Function.update (bindTuple xs' (fun i ↦ vs i.succ) base) x (vs 0) x = vs 0
      simp only [Function.update_self]
    · intro j
      simp only [bindTuple, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
      have hne : xs'[j.val] ≠ x := fun heq ↦ hnodup.1 (heq ▸ List.getElem_mem j.isLt)
      rw [Function.update_of_ne hne]
      exact ih hnodup.2 (fun k ↦ vs k.succ) j

theorem bindTuple_of_not_mem {xs : List GenVar}
    (vs : Fin xs.length → PrecomputedTerm Sym) (base : GenVar → PrecomputedTerm Sym)
    {y : GenVar} (hy : y ∉ xs) : bindTuple xs vs base y = base y := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    simp only [List.mem_cons, not_or] at hy
    simp only [bindTuple, Function.update_of_ne hy.1]
    exact ih (fun k ↦ vs k.succ) hy.2

theorem bindTuplePartial_get {xs : List GenVar} (hnodup : xs.Nodup)
    (vs : Fin xs.length → PrecomputedTerm Sym) (i : Fin xs.length) :
    bindTuplePartial xs vs (xs.get i) = some (vs i) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs' ih =>
    rw [List.nodup_cons] at hnodup
    refine Fin.cases ?_ ?_ i
    · change Function.update (bindTuplePartial xs' (fun i ↦ vs i.succ)) x (some (vs 0)) x =
        some (vs 0)
      simp only [Function.update_self]
    · intro j
      simp only [bindTuplePartial, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
      have hne : xs'[j.val] ≠ x := fun heq ↦ hnodup.1 (heq ▸ List.getElem_mem j.isLt)
      rw [Function.update_of_ne hne]
      exact ih hnodup.2 (fun k ↦ vs k.succ) j

theorem bindTuplePartial_of_not_mem {xs : List GenVar}
    (vs : Fin xs.length → PrecomputedTerm Sym) {y : GenVar} (hy : y ∉ xs) :
    bindTuplePartial xs vs y = none := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    simp only [List.mem_cons, not_or] at hy
    simp only [bindTuplePartial, Function.update_of_ne hy.1]
    exact ih (fun k ↦ vs k.succ) hy.2

theorem bindTuplePartial_getD {xs : List GenVar} (vs : Fin xs.length → PrecomputedTerm Sym)
    (base : GenVar → PrecomputedTerm Sym) (y : GenVar) :
    (bindTuplePartial xs vs y).getD (base y) = bindTuple xs vs base y := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    by_cases hy : y = x
    · subst hy
      simp [bindTuplePartial, bindTuple]
    · simp [bindTuplePartial, bindTuple, Function.update_of_ne hy, ih]

theorem bindTuple_update_comm {xs : List GenVar} (vs : Fin xs.length → PrecomputedTerm Sym)
    (base : GenVar → PrecomputedTerm Sym) {x : GenVar} (hx : x ∉ xs) (r : PrecomputedTerm Sym) :
    bindTuple xs vs (Function.update base x r) = Function.update (bindTuple xs vs base) x r := by
  funext y
  induction xs with
  | nil => rfl
  | cons z xs' ih =>
    simp only [List.mem_cons, not_or] at hx
    by_cases hyz : y = z
    · subst hyz
      simp [bindTuple, Function.update_of_ne (Ne.symm hx.1)]
    · by_cases hyx : y = x
      · subst hyx
        simp [bindTuple, Function.update_of_ne hx.1, ih (fun i ↦ vs i.succ) hx.2]
      · simp [bindTuple, Function.update_of_ne hyz, Function.update_of_ne hyx,
          ih (fun i ↦ vs i.succ) hx.2]

/-- A precomputed atom `p(r₁, ..., rₙ)` where all arguments are precomputed terms (Section 3). -/
@[ext]
structure PrecomputedAtom (Sym : Type) : Type where
  /-- Predicate symbol. -/ pred : Sym
  /-- List of precomputed argument terms. -/ args : List (PrecomputedTerm Sym)
  deriving DecidableEq

/-- Value-tuple membership `r ∈ [t]` for lists of ground mini-`gringo` terms (Section 3). -/
@[expose] def TupleValues [DecidableEq Sym] (ts : List (Term Sym))
    (rs : List (PrecomputedTerm Sym)) : Prop :=
  List.Forall₂ (fun t r ↦ r ∈ t.values) ts rs

/-- Translation `τ` on a ground basic body item (literal or comparison; Section 3). -/
@[expose] def tauBasicBodyItem [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    BasicBodyItem Sym → InfFormula (PrecomputedAtom Sym)
  | .lit (.pos a) =>
    .disj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
      .atom ⟨a.pred, r.1⟩
  | .lit (.neg a) =>
    .disj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
      .neg (.atom ⟨a.pred, r.1⟩)
  | .lit (.negNeg a) =>
    .disj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
      .neg (.neg (.atom ⟨a.pred, r.1⟩))
  | .cmp c =>
    if ∃ r₁ ∈ c.lhs.values, ∃ r₂ ∈ c.rhs.values, evalCmp ord c.op r₁ r₂ then .top else .bot

/-- Translation `τ` on a conjunction of ground basic body items (Section 3). -/
@[expose] def tauBasicBodyList [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    List (BasicBodyItem Sym) → InfFormula (PrecomputedAtom Sym)
  | [] => .top
  | b :: bs => .binAnd (tauBasicBodyItem ord b) (tauBasicBodyList ord bs)

/-- Translation `τ` on a closed `#count` aggregate atom `count{X : L} ≺ t` where `t` is ground
and interval-free (Section 5, Eqs. (6) and (7) of `arXiv:2205.07783`). -/
@[expose] def tauAggAtom [DecidableEq Sym] (ord : PrecomputedOrder Sym) (a : AggregateAtom Sym) :
    InfFormula (PrecomputedAtom Sym) :=
  match a.bound.singleValue? with
  | none => .bot
  | some c =>
    let k := a.elem.vars.length
    let W := sortedVars (basicBodyListVars a.elem.body \ a.elem.vars.toFinset)
    let elemInst (x : Fin k → PrecomputedTerm Sym) : InfFormula (PrecomputedAtom Sym) :=
      .disj fun w : Fin W.length → PrecomputedTerm Sym ↦
        let σ := bindTuple a.elem.vars x (bindTuple W w (fun _ ↦ .inf))
        tauBasicBodyList ord (a.elem.body.map (BasicBodyItem.subst σ))
    match a.op with
    | .ge =>
      .disj fun Δ : {S : Finset (Fin k → PrecomputedTerm Sym) // ord.le c (.num S.card)} ↦
        .conj fun x : {u // u ∈ Δ.1} ↦ elemInst x.1
    | .le =>
      .conj fun Δ : {S : Finset (Fin k → PrecomputedTerm Sym) // ord.lt c (.num S.card)} ↦
        .neg (.conj fun x : {u // u ∈ Δ.1} ↦ elemInst x.1)

/-- Translation `τ` on a conjunction of closed body items (literals, comparisons, and aggregate
atoms). -/
@[expose] def tauBodyList [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    List (BodyItem Sym) → InfFormula (PrecomputedAtom Sym)
  | [] => .top
  | .basic b :: bs => .binAnd (tauBasicBodyItem ord b) (tauBodyList ord bs)
  | .agg a :: bs => .binAnd (tauAggAtom ord a) (tauBodyList ord bs)

/-- Translation `τ` on a closed rule (Sections 3 and 5, Eqs. (2)--(4)). -/
@[expose] def tauClosedRule [DecidableEq Sym] (ord : PrecomputedOrder Sym) (R : Rule Sym) :
    InfFormula (PrecomputedAtom Sym) :=
  let bodyF := tauBodyList ord R.body
  match R.head with
  | .basic a =>
    .imp bodyF
      (.conj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
        .atom ⟨a.pred, r.1⟩)
  | .choice a =>
    .imp bodyF
      (.conj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
        .binOr (.atom ⟨a.pred, r.1⟩) (.neg (.atom ⟨a.pred, r.1⟩)))
  | .constraint => .neg bodyF

/-- Translation `τ(R)` of any pure rule `R`: the conjunction of `τ(R₀)` over all closed rules
`R₀` obtained from `R` by substituting precomputed terms for all global variables (Section 5 and
Eq. (17) of `arXiv:2205.07783`). -/
@[expose] def tauRule [DecidableEq Sym] (ord : PrecomputedOrder Sym) (R : PureRule Sym) :
    InfFormula (PrecomputedAtom Sym) :=
  let V := sortedVars R.rule.globalVars
  .conj fun v : Fin V.length → PrecomputedTerm Sym ↦
    tauClosedRule ord
      (R.rule.substGlobal (bindTuplePartial V v)
        (fun x hx ↦ by
          by_contra hnot
          have hnotV : x ∉ V := fun hmem ↦ hnot (mem_sortedVars.1 hmem)
          exact hx (bindTuplePartial_of_not_mem v hnotV))
        R.pure)

/-- Translation `τ(P)` of an `MGC` program `P` (Section 5 of `arXiv:2205.07783`). -/
@[expose] def tauProgram [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    MGCProgram Sym → InfFormula (PrecomputedAtom Sym)
  | [] => .top
  | R :: Rs => .binAnd (tauRule ord R) (tauProgram ord Rs)

@[simp]
theorem tupleValues_nil [DecidableEq Sym] {rs : List (PrecomputedTerm Sym)} :
    TupleValues ([] : List (Term Sym)) rs ↔ rs = [] := by
  simp [TupleValues]

theorem tupleValues_cons [DecidableEq Sym] {t : Term Sym} {ts : List (Term Sym)}
    {rs : List (PrecomputedTerm Sym)} :
    TupleValues (t :: ts) rs ↔
      ∃ r rs', rs = r :: rs' ∧ r ∈ t.values ∧ TupleValues ts rs' := by
  unfold TupleValues
  constructor
  · intro h
    cases h with
    | cons hr hrest => exact ⟨_, _, rfl, hr, hrest⟩
  · rintro ⟨r, rs', rfl, hr, hrest⟩
    exact List.Forall₂.cons hr hrest

theorem tupleValues_length [DecidableEq Sym] {ts : List (Term Sym)}
    {rs : List (PrecomputedTerm Sym)} (h : TupleValues ts rs) :
    ts.length = rs.length :=
  List.Forall₂.length_eq h

theorem tauBasicBodyItem_pos [DecidableEq Sym] (ord : PrecomputedOrder Sym) (a : Atom Sym) :
    tauBasicBodyItem ord (.lit (.pos a)) =
      .disj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
        .atom ⟨a.pred, r.1⟩ := by rfl
theorem tauBasicBodyItem_neg [DecidableEq Sym] (ord : PrecomputedOrder Sym) (a : Atom Sym) :
    tauBasicBodyItem ord (.lit (.neg a)) =
      .disj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
        .neg (.atom ⟨a.pred, r.1⟩) := by rfl
theorem tauBasicBodyItem_negNeg [DecidableEq Sym] (ord : PrecomputedOrder Sym) (a : Atom Sym) :
    tauBasicBodyItem ord (.lit (.negNeg a)) =
      .disj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
        .neg (.neg (.atom ⟨a.pred, r.1⟩)) := by rfl
theorem tauBasicBodyItem_cmp [DecidableEq Sym] (ord : PrecomputedOrder Sym) (c : Comparison Sym) :
    tauBasicBodyItem ord (.cmp c) =
      if ∃ r₁ ∈ c.lhs.values, ∃ r₂ ∈ c.rhs.values, evalCmp ord c.op r₁ r₂ then .top else .bot := by
  rfl

@[simp] theorem tauBasicBodyList_nil [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    tauBasicBodyList ord ([] : List (BasicBodyItem Sym)) = .top := by rfl
@[simp] theorem tauBasicBodyList_cons [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (b : BasicBodyItem Sym) (bs : List (BasicBodyItem Sym)) :
    tauBasicBodyList ord (b :: bs) =
      .binAnd (tauBasicBodyItem ord b) (tauBasicBodyList ord bs) := by rfl

theorem tauAggAtom_none [DecidableEq Sym] (ord : PrecomputedOrder Sym) {a : AggregateAtom Sym}
    (h : a.bound.singleValue? = none) : tauAggAtom ord a = .bot := by simp [tauAggAtom, h]

theorem tauAggAtom_some_ge [DecidableEq Sym] (ord : PrecomputedOrder Sym) {a : AggregateAtom Sym}
    {c : PrecomputedTerm Sym} (hc : a.bound.singleValue? = some c) (hop : a.op = .ge) :
    tauAggAtom ord a =
      let k := a.elem.vars.length
      let W := sortedVars (basicBodyListVars a.elem.body \ a.elem.vars.toFinset)
      .disj fun Δ : {S : Finset (Fin k → PrecomputedTerm Sym) // ord.le c (.num S.card)} ↦
        .conj fun x : {u // u ∈ Δ.1} ↦
          .disj fun w : Fin W.length → PrecomputedTerm Sym ↦
            tauBasicBodyList ord (a.elem.body.map (BasicBodyItem.subst
              (bindTuple a.elem.vars x.1 (bindTuple W w (fun _ ↦ .inf))))) := by
  simp [tauAggAtom, hc, hop]

theorem tauAggAtom_some_le [DecidableEq Sym] (ord : PrecomputedOrder Sym) {a : AggregateAtom Sym}
    {c : PrecomputedTerm Sym} (hc : a.bound.singleValue? = some c) (hop : a.op = .le) :
    tauAggAtom ord a =
      let k := a.elem.vars.length
      let W := sortedVars (basicBodyListVars a.elem.body \ a.elem.vars.toFinset)
      .conj fun Δ : {S : Finset (Fin k → PrecomputedTerm Sym) // ord.lt c (.num S.card)} ↦
        .neg (.conj fun x : {u // u ∈ Δ.1} ↦
          .disj fun w : Fin W.length → PrecomputedTerm Sym ↦
            tauBasicBodyList ord (a.elem.body.map (BasicBodyItem.subst
              (bindTuple a.elem.vars x.1 (bindTuple W w (fun _ ↦ .inf)))))) := by
  simp [tauAggAtom, hc, hop]

@[simp] theorem tauBodyList_nil [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    tauBodyList ord ([] : List (BodyItem Sym)) = .top := by rfl
@[simp] theorem tauBodyList_basic [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (b : BasicBodyItem Sym) (bs : List (BodyItem Sym)) :
    tauBodyList ord (.basic b :: bs) = .binAnd (tauBasicBodyItem ord b) (tauBodyList ord bs) := by
  rfl
@[simp] theorem tauBodyList_agg [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (a : AggregateAtom Sym) (bs : List (BodyItem Sym)) :
    tauBodyList ord (.agg a :: bs) = .binAnd (tauAggAtom ord a) (tauBodyList ord bs) := by rfl

theorem tauClosedRule_basic [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (a : Atom Sym) (body : List (BodyItem Sym)) :
    tauClosedRule ord ⟨.basic a, body⟩ =
      .imp (tauBodyList ord body)
        (.conj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
          .atom ⟨a.pred, r.1⟩) := by rfl
theorem tauClosedRule_choice [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (a : Atom Sym) (body : List (BodyItem Sym)) :
    tauClosedRule ord ⟨.choice a, body⟩ =
      .imp (tauBodyList ord body)
        (.conj fun r : {rs : List (PrecomputedTerm Sym) // TupleValues a.args rs} ↦
          .binOr (.atom ⟨a.pred, r.1⟩) (.neg (.atom ⟨a.pred, r.1⟩))) := by rfl
theorem tauClosedRule_constraint [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (body : List (BodyItem Sym)) :
    tauClosedRule ord ⟨.constraint, body⟩ = .neg (tauBodyList ord body) := by rfl

theorem tauRule_eq_conj [DecidableEq Sym] (ord : PrecomputedOrder Sym) (R : PureRule Sym) :
    tauRule ord R =
      let V := sortedVars R.rule.globalVars
      .conj fun v : Fin V.length → PrecomputedTerm Sym ↦
        tauClosedRule ord (R.rule.substGlobal (bindTuplePartial V v) (fun x hx ↦ by
          by_contra hnot
          exact hx (bindTuplePartial_of_not_mem v fun hmem ↦ hnot (mem_sortedVars.1 hmem)))
          R.pure) := by rfl

@[simp] theorem tauProgram_nil [DecidableEq Sym] (ord : PrecomputedOrder Sym) :
    tauProgram ord ([] : MGCProgram Sym) = .top := by rfl
@[simp] theorem tauProgram_cons [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (R : PureRule Sym) (Rs : MGCProgram Sym) :
    tauProgram ord (R :: Rs) = .binAnd (tauRule ord R) (tauProgram ord Rs) := by rfl

/-- Two `MGC` programs `P₁`, `P₂` are strongly equivalent iff `τ(P₁)` and `τ(P₂)` are strongly
equivalent infinitary propositional formulas (Section 9 of `arXiv:2205.07783`). -/
def StronglyEquivProgram [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (P₁ P₂ : MGCProgram Sym) : Prop :=
  StronglyEquivFormula (tauProgram ord P₁) (tauProgram ord P₂)

theorem stronglyEquivProgram_iff [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (P₁ P₂ : MGCProgram Sym) :
    StronglyEquivProgram ord P₁ P₂ ↔ StronglyEquivFormula (tauProgram ord P₁) (tauProgram ord P₂) :=
  Iff.rfl

theorem htSat_tauProgram_append [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (H T : Set (PrecomputedAtom Sym)) (P₁ P₂ : MGCProgram Sym) :
    HTSat H T (tauProgram ord (P₁ ++ P₂)) ↔
      HTSat H T (.binAnd (tauProgram ord P₁) (tauProgram ord P₂)) := by
  induction P₁ with
  | nil => simp [tauProgram]
  | cons R Rs ih =>
    simp only [List.cons_append, tauProgram, htSat_binAnd, ih, and_assoc]

theorem classicalSat_tauProgram_append [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    (I : Set (PrecomputedAtom Sym)) (P₁ P₂ : MGCProgram Sym) :
    ClassicalSat I (tauProgram ord (P₁ ++ P₂)) ↔
      ClassicalSat I (.binAnd (tauProgram ord P₁) (tauProgram ord P₂)) := by
  rw [← htSat_self_iff_classicalSat, ← htSat_self_iff_classicalSat]
  exact htSat_tauProgram_append ord I I P₁ P₂

/-- Context-replacement property of strong equivalence (Section 9 of `arXiv:2205.07783`):
strongly equivalent `MGC` programs have the same stable models when combined with any `MGC`
program `P`. -/
theorem stableModel_append_iff_of_stronglyEquiv [DecidableEq Sym] (ord : PrecomputedOrder Sym)
    {P₁ P₂ : MGCProgram Sym} (h : StronglyEquivProgram ord P₁ P₂)
    (P : MGCProgram Sym) (I : Set (PrecomputedAtom Sym)) :
    StableModel I (tauProgram ord (P₁ ++ P)) ↔ StableModel I (tauProgram ord (P₂ ++ P)) := by
  have h1 : StableModel I (tauProgram ord (P₁ ++ P)) ↔
      StableModel I (.binAnd (tauProgram ord P₁) (tauProgram ord P)) := by
    simp only [stableModel_iff_equilibrium, classicalSat_tauProgram_append, htSat_tauProgram_append]
  have h2 : StableModel I (tauProgram ord (P₂ ++ P)) ↔
      StableModel I (.binAnd (tauProgram ord P₂) (tauProgram ord P)) := by
    simp only [stableModel_iff_equilibrium, classicalSat_tauProgram_append, htSat_tauProgram_append]
  rw [h1, h2]
  exact h.stableModel_binAnd_iff (tauProgram ord P) I

/-! #### Sanity checks for ground term evaluation (Section 3 of `arXiv:2205.07783`) -/

private example :
    (Term.binOp .div (.precomp (.num 2)) (.precomp (.num 2)) : Term String).values = {.num 1} := by
  decide
private example :
    (Term.binOp .div (.precomp (.num 2)) (.precomp (.num 0)) : Term String).values = ∅ := by decide
private example :
    (Term.binOp .interval (.precomp (.num 0)) (.precomp (.num 2)) : Term String).values =
      {.num 0, .num 1, .num 2} := by decide

end SemanticsTau

end Papers.arxiv_2205_07783

end
