module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana de Almeida Borges, "Towards a Coq
   formalization of a quantified modal logic", arXiv:2206.03358 (v1),
   https://arxiv.org/abs/2206.03358v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.List

/-!
# Quantified Strictly Positive Modal Formulas and Substitution

This module formalizes the syntax of the quantified strictly positive modal language underlying the
Quantified Reflection Calculus with one modality ($\mathsf{QRC}_1$) under standard Lean axioms.
Variables are natural numbers, relational signatures specify finite types of constant symbols and
predicate symbols with assigned arities, terms are variables or constants, and formulas are built
from $\top$, atomic predicate applications, conjunction, the modal diamond $\Diamond$, and universal
quantification $\forall$.

Following the formalization design of the source paper, term substitution `Formula.sub` is defined
as an unguarded total syntactic operation accompanied by the decidable capture-freeness predicate
`Formula.FreeFor` ensuring that no free variable of the replacement term becomes bound under a
universal quantifier. We also provide simultaneous variable substitution `Formula.substVars`,
finite subformula sets `Formula.subformulas`, countability and decidable equality instances,
fresh-variable round-trip lemmas, and concrete binder-capture benchmark examples.

## Main declarations

* `Papers.arxiv_2206_03358.VarName`: variable names represented by `ℕ`.
* `Papers.arxiv_2206_03358.Signature`: finite relational signature with constant and predicate
  symbols and predicate arities.
* `Papers.arxiv_2206_03358.Term`: first-order terms (`var` or `const`), together with `fv`,
  `consts`, `sub`, `substVars`, `equivSum`, `DecidableEq`, and `Countable`.
* `Papers.arxiv_2206_03358.Formula`: strictly positive quantified modal formulas (`top`, `atom`,
  `conj`, `diam`, `all`), together with `DecidableEq` and `Countable` instances.
* `Papers.arxiv_2206_03358.Formula.fv`, `boundVars`, `allVars`, `consts`, `modalDepth`,
  `complexity`, `subformulas`: syntactic invariants of formulas.
* `Papers.arxiv_2206_03358.Formula.sub`, `Formula.FreeFor`, `Formula.substVars`: unguarded term
  substitution, decidable capture-freeness predicate, and capture-avoiding simultaneous variable
  substitution on free occurrences.
* `Papers.arxiv_2206_03358.binaryPredSig`, `binaryPred_not_freeFor_capture`,
  `binaryPred_freeFor_renamed`, `binaryPred_renamed_sub`: concrete benchmark signature with a single
  binary relation symbol witnessing binder capture and fresh-variable renaming.

## Source correspondence

* Section 2 (`\label{sec:language}`, lines 286–298): `VarName`, `Signature`, `Term`, `Formula`,
  decidable equality and countability instances (`eqType`, `countType`), `Formula.fv`,
  `Formula.sub`, and `Formula.FreeFor` (`freefor`).
* Section 2.1 (lines 299–316): behavior of `Formula.sub` and `Formula.FreeFor` under universal
  binders, including the binder-capture benchmark $(\forall y\, S(x, y))[x \leftarrow y]$ vs.
  fresh renaming $\forall z\, S(y, z)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_03358

/-! ### Variable names, fresh variables, and signatures -/

/-- Variable names in the quantified modal language, represented by natural numbers. -/
abbrev VarName : Type := ℕ

/-- Produces a variable name strictly greater than every variable in the finite set `S`. -/
def freshVar (S : Finset VarName) : VarName := S.sup id + 1

theorem freshVar_def (S : Finset VarName) : freshVar S = S.sup id + 1 := rfl

/-- The variable `freshVar S` does not belong to `S`. -/
@[simp, grind .]
theorem freshVar_notMem (S : Finset VarName) : freshVar S ∉ S :=
  fun h ↦ Nat.not_succ_le_self (S.sup id) (Finset.le_sup (f := id) h)

/-- A finite relational signature without positive-arity function symbols, consisting of finite
types of constant symbols and predicate symbols with decidable equality and an arity function on
predicate symbols. -/
structure Signature : Type 1 where
  /-- Type of constant symbols of the signature. -/
  Consts : Type
  /-- Type of predicate (relation) symbols of the signature. -/
  Preds : Type
  /-- Finiteness of the set of constant symbols. -/
  [fintypeConsts : Fintype Consts]
  /-- Decidable equality on constant symbols. -/
  [decEqConsts : DecidableEq Consts]
  /-- Finiteness of the set of predicate symbols. -/
  [fintypePreds : Fintype Preds]
  /-- Decidable equality on predicate symbols. -/
  [decEqPreds : DecidableEq Preds]
  /-- Arity assigned to each predicate symbol. -/
  arity : Preds → ℕ

attribute [instance] Signature.fintypeConsts Signature.decEqConsts
  Signature.fintypePreds Signature.decEqPreds

/-! ### Terms and term substitution -/

/-- A term over a relational signature `sig` is either a variable or a constant symbol. -/
inductive Term (sig : Signature) : Type
  /-- A variable term. -/
  | var (x : VarName) : Term sig
  /-- A constant symbol term. -/
  | const (c : sig.Consts) : Term sig
  deriving DecidableEq

namespace Term

section Basic

variable {sig : Signature}

/-- Default term over any signature, given by variable `0`. -/
instance instInhabited (sig : Signature) : Inhabited (Term sig) := ⟨.var 0⟩

/-- Canonical equivalence between `Term sig` and `VarName ⊕ sig.Consts`. -/
def equivSum {sig : Signature} : Term sig ≃ VarName ⊕ sig.Consts where
  toFun | .var x => .inl x | .const c => .inr c
  invFun | .inl x => .var x | .inr c => .const c
  left_inv t := by cases t <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =]
theorem equivSum_apply_var (x : VarName) : equivSum (var x : Term sig) = .inl x := rfl
@[simp, grind =]
theorem equivSum_apply_const (c : sig.Consts) : equivSum (const c : Term sig) = .inr c := rfl
@[simp, grind =]
theorem equivSum_symm_apply_inl (x : VarName) :
    (equivSum (sig := sig)).symm (.inl x) = var x := rfl
@[simp, grind =]
theorem equivSum_symm_apply_inr (c : sig.Consts) :
    (equivSum (sig := sig)).symm (.inr c) = const c := rfl

/-- Countability of terms over any signature `sig`. -/
instance instCountable (sig : Signature) : Countable (Term sig) :=
  Term.equivSum.injective.countable

/-- Finite set of variables occurring in a term (`{x}` for `var x`, empty for `const c`). -/
def fv : Term sig → Finset VarName
  | .var x => {x}
  | .const _ => ∅

theorem fv_def (t : Term sig) : t.fv = match t with | .var x => {x} | .const _ => ∅ := by
  cases t <;> rfl

@[simp, grind =] theorem fv_var (x : VarName) : (var x : Term sig).fv = {x} := rfl
@[simp, grind =] theorem fv_const (c : sig.Consts) : (const c : Term sig).fv = ∅ := rfl

/-- A variable `x` belongs to `t.fv` if and only if `t = .var x`. -/
theorem mem_fv_iff {t : Term sig} {x : VarName} : x ∈ t.fv ↔ t = var x := by
  cases t <;> simp [eq_comm]

/-- Finite set of constant symbols occurring in a term (`{c}` for `const c`, empty for `var x`). -/
def consts : Term sig → Finset sig.Consts
  | .var _ => ∅
  | .const c => {c}

theorem consts_def (t : Term sig) : t.consts = match t with | .var _ => ∅ | .const c => {c} := by
  cases t <;> rfl

@[simp, grind =] theorem consts_var (x : VarName) : (var x : Term sig).consts = ∅ := rfl
@[simp, grind =] theorem consts_const (c : sig.Consts) : (const c : Term sig).consts = {c} := rfl

/-- A constant `c` belongs to `t.consts` if and only if `t = .const c`. -/
theorem mem_consts_iff {t : Term sig} {c : sig.Consts} : c ∈ t.consts ↔ t = const c := by
  cases t <;> simp [eq_comm]

/-- Term substitution `u[t₁ ← t₂]`: replaces `u` by `t₂` when `u = t₁`, and leaves `u` unchanged
otherwise. -/
def sub (u t₁ t₂ : Term sig) : Term sig := if u = t₁ then t₂ else u

theorem sub_def (u t₁ t₂ : Term sig) : u.sub t₁ t₂ = if u = t₁ then t₂ else u := rfl

@[simp, grind =]
theorem sub_self (t₁ t₂ : Term sig) : t₁.sub t₁ t₂ = t₂ := by simp [sub_def]

/-- When `u ≠ t₁`, substituting `t₂` for `t₁` leaves `u` unchanged. -/
@[grind =]
theorem sub_of_ne {u t₁ : Term sig} (h : u ≠ t₁) (t₂ : Term sig) : u.sub t₁ t₂ = u := by
  simp [sub_def, h]

@[simp, grind =]
theorem sub_same_term (u t : Term sig) : u.sub t t = u := by
  rw [sub_def]; split_ifs with h <;> simp [h]

/-- Replacing a variable `x` by `x` itself leaves any term unchanged. -/
theorem sub_var_self (u : Term sig) (x : VarName) : u.sub (var x) (var x) = u :=
  sub_same_term u (var x)

@[simp, grind =]
theorem const_sub_var (c : sig.Consts) (x : VarName) (t : Term sig) :
    (const c).sub (var x) t = const c :=
  sub_of_ne (by simp) t

@[simp, grind =]
theorem var_sub_const (x : VarName) (c : sig.Consts) (t : Term sig) :
    (var x).sub (const c) t = var x :=
  sub_of_ne (by simp) t

/-- Substituting for a variable not in `u.fv` leaves `u` unchanged. -/
theorem sub_eq_self_of_not_mem_fv {u : Term sig} {x : VarName} (hx : x ∉ u.fv) (t : Term sig) :
    u.sub (var x) t = u :=
  sub_of_ne (fun h ↦ hx (mem_fv_iff.mpr h)) t

/-- Substituting for a constant not in `u.consts` leaves `u` unchanged. -/
theorem sub_const_eq_self_of_not_mem_consts {u : Term sig} {c : sig.Consts}
    (hc : c ∉ u.consts) (t : Term sig) : u.sub (const c) t = u :=
  sub_of_ne (fun h ↦ hc (mem_consts_iff.mpr h)) t

/-- Variables of `u[t₁ ← t₂]` are contained in `u.fv ∪ t₂.fv`. -/
theorem fv_sub_subset (u t₁ t₂ : Term sig) : (u.sub t₁ t₂).fv ⊆ u.fv ∪ t₂.fv := by
  rw [sub_def]; split_ifs
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left

/-- Variables of `u[x ← t]` are contained in `(u.fv \ {x}) ∪ t.fv`. -/
theorem fv_sub_var_subset (u : Term sig) (x : VarName) (t : Term sig) :
    (u.sub (var x) t).fv ⊆ u.fv.erase x ∪ t.fv := by
  cases u with
  | var y =>
    by_cases hxy : y = x
    · subst hxy; simp
    · rw [sub_of_ne (fun h ↦ hxy (var.inj h))]
      intro v hv
      simp only [fv_var, Finset.mem_singleton] at hv
      subst hv
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxy, by simp⟩)
  | const _ => simp

/-- Every variable in `u.fv \ {x}` remains in `(u.sub (.var x) t).fv`. -/
theorem erase_fv_subset_fv_sub_var (u : Term sig) (x : VarName) (t : Term sig) :
    u.fv.erase x ⊆ (u.sub (var x) t).fv := by
  intro v hv
  rcases Finset.mem_erase.mp hv with ⟨hvx, hvu⟩
  rw [mem_fv_iff] at hvu; subst hvu
  rw [sub_of_ne (fun h ↦ hvx (var.inj h))]; simp

/-- Constants of `u[t₁ ← t₂]` are contained in `u.consts ∪ t₂.consts`. -/
theorem consts_sub_subset (u t₁ t₂ : Term sig) : (u.sub t₁ t₂).consts ⊆ u.consts ∪ t₂.consts := by
  rw [sub_def]; split_ifs
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left

@[simp, grind =]
theorem consts_sub_var_var (u : Term sig) (x z : VarName) :
    (u.sub (var x) (var z)).consts = u.consts := by
  cases u with
  | var _ => rw [sub_def]; split_ifs <;> rfl
  | const _ => simp

/-- Renaming `x` to a fresh variable `z ∉ u.fv` and then `z` back to `x` recovers `u`. -/
theorem sub_var_cancel_of_not_mem_fv {u : Term sig} {z : VarName} (hz : z ∉ u.fv) (x : VarName) :
    (u.sub (var x) (var z)).sub (var z) (var x) = u := by
  cases u with
  | var y =>
    have hzy : y ≠ z := fun h ↦ hz (by simp [h])
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [sub_of_ne (fun h ↦ hyx (var.inj h)), sub_of_ne (fun h ↦ hzy (var.inj h))]
  | const _ => simp

/-- Simultaneous variable substitution on a term: maps `var x` to `σ x` and preserves constants. -/
def substVars (σ : VarName → Term sig) : Term sig → Term sig
  | .var x => σ x
  | .const c => .const c

theorem substVars_def (σ : VarName → Term sig) (t : Term sig) :
    t.substVars σ = match t with | .var x => σ x | .const c => .const c := by
  cases t <;> rfl

@[simp, grind =]
theorem substVars_var_apply (σ : VarName → Term sig) (x : VarName) :
    (var x).substVars σ = σ x := rfl

@[simp, grind =]
theorem substVars_const (σ : VarName → Term sig) (c : sig.Consts) :
    (const c).substVars σ = const c := rfl

/-- Simultaneous substitution with the identity variable map `Term.var` is the identity on terms. -/
@[simp, grind =]
theorem substVars_var (t : Term sig) : t.substVars Term.var = t := by cases t <;> rfl

/-- Simultaneous variable substitution on a term depends only on its values on `t.fv`. -/
theorem substVars_congr_fv {t : Term sig} {σ₁ σ₂ : VarName → Term sig}
    (h : ∀ x ∈ t.fv, σ₁ x = σ₂ x) : t.substVars σ₁ = t.substVars σ₂ := by
  cases t with
  | var x => exact h x (by simp)
  | const _ => rfl

/-- Free variables of `t.substVars σ` are contained in `⋃_{x ∈ t.fv} (σ x).fv`. -/
theorem fv_substVars_subset (t : Term sig) (σ : VarName → Term sig) :
    (t.substVars σ).fv ⊆ t.fv.biUnion fun x ↦ (σ x).fv := by
  cases t <;> simp

/-- Constants of `t.substVars σ` are contained in `t.consts ∪ ⋃_{x ∈ t.fv} (σ x).consts`. -/
theorem consts_substVars_subset (t : Term sig) (σ : VarName → Term sig) :
    (t.substVars σ).consts ⊆ t.consts ∪ t.fv.biUnion fun x ↦ (σ x).consts := by
  cases t <;> simp

/-- Substituting `d` for `x` after `Function.update σ x (.var x)` agrees with
`Function.update σ x d` whenever `x` does not occur in `σ v` for any `v ∈ t.fv` with `v ≠ x`. -/
theorem sub_substVars_update_var {t : Term sig} {σ : VarName → Term sig} {x : VarName}
    (d : Term sig) (hσ : ∀ v ∈ t.fv, v ≠ x → x ∉ (σ v).fv) :
    (t.substVars (Function.update σ x (var x))).sub (var x) d =
      t.substVars (Function.update σ x d) := by
  cases t with
  | const _ => simp
  | var v =>
    by_cases hvx : v = x
    · subst hvx; simp
    · simp only [substVars_var_apply, Function.update_of_ne hvx]
      exact sub_eq_self_of_not_mem_fv (hσ v (by simp) hvx) d

end Basic

end Term

/-! ### Quantified strictly positive modal formulas -/

/-- Strictly positive quantified modal formulas over a relational signature `sig`, generated by
verum `⊤`, atomic relation applications, conjunction, modal diamond `◇`, and universal
quantification `∀`. -/
inductive Formula (sig : Signature) : Type
  /-- The verum constant `⊤`. -/
  | top : Formula sig
  /-- Atomic predicate application `P(t₀, …, t_{n-1})`. -/
  | atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) : Formula sig
  /-- Conjunction `φ ∧ ψ` of two strictly positive formulas. -/
  | conj (φ ψ : Formula sig) : Formula sig
  /-- Modal diamond `◇φ` of a strictly positive formula. -/
  | diam (φ : Formula sig) : Formula sig
  /-- Universal quantification `∀ x, φ` over a variable `x`. -/
  | all (x : VarName) (φ : Formula sig) : Formula sig

namespace Formula

section Instances

variable {sig : Signature}

/-- Default formula over any signature, given by `⊤`. -/
instance instInhabited (sig : Signature) : Inhabited (Formula sig) := ⟨.top⟩

/-- Recursive decision procedure for equality of formulas over `sig`. -/
def decEq (φ ψ : Formula sig) : Decidable (φ = ψ) :=
  match φ, ψ with
  | .top, .top => isTrue rfl
  | .atom P₁ ts₁, .atom P₂ ts₂ =>
    if hP : P₁ = P₂ then
      match P₂, ts₂, hP with
      | _, ts₂, rfl =>
        if hts : ∀ i, ts₁ i = ts₂ i then
          isTrue (congrArg (atom P₁) (funext hts))
        else
          isFalse fun h ↦ hts fun i ↦ by injection h with _ h'; exact congrFun h' i
    else
      isFalse fun h ↦ by injection h with h' _; exact hP h'
  | .conj φ₁ ψ₁, .conj φ₂ ψ₂ =>
    match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse fun h ↦ by injection h with h₁' _; exact h₁ h₁'
    | _, isFalse h₂ => isFalse fun h ↦ by injection h with _ h₂'; exact h₂ h₂'
  | .diam φ₁, .diam φ₂ =>
    match decEq φ₁ φ₂ with
    | isTrue h₁ => isTrue (congrArg diam h₁)
    | isFalse h₁ => isFalse fun h ↦ by injection h with h₁'; exact h₁ h₁'
  | .all x₁ φ₁, .all x₂ φ₂ =>
    if hx : x₁ = x₂ then
      match decEq φ₁ φ₂ with
      | isTrue hφ => isTrue (by rw [hx, hφ])
      | isFalse hφ => isFalse fun h ↦ by injection h with _ hφ'; exact hφ hφ'
    else
      isFalse fun h ↦ by injection h with hx' _; exact hx hx'
  | .top, .atom _ _ | .top, .conj _ _ | .top, .diam _ | .top, .all _ _
  | .atom _ _, .top | .atom _ _, .conj _ _ | .atom _ _, .diam _ | .atom _ _, .all _ _
  | .conj _ _, .top | .conj _ _, .atom _ _ | .conj _ _, .diam _ | .conj _ _, .all _ _
  | .diam _, .top | .diam _, .atom _ _ | .diam _, .conj _ _ | .diam _, .all _ _
  | .all _ _, .top | .all _ _, .atom _ _ | .all _ _, .conj _ _ | .all _ _, .diam _ =>
    isFalse fun h ↦ by cases h

/-- Decidable equality on `Formula sig`. -/
instance instDecidableEq (sig : Signature) : DecidableEq (Formula sig) := decEq

/-- Number of binary/unary logical connectives in a formula, used for structural induction measures
and parser fuel bounds. -/
def complexity : Formula sig → ℕ
  | .top => 0
  | .atom _ _ => 0
  | .conj φ ψ => φ.complexity + ψ.complexity + 1
  | .diam φ => φ.complexity + 1
  | .all _ φ => φ.complexity + 1

theorem complexity_def (φ : Formula sig) :
    φ.complexity =
      match φ with
      | .top => 0 | .atom _ _ => 0 | .conj φ₁ φ₂ => φ₁.complexity + φ₂.complexity + 1
      | .diam φ₁ => φ₁.complexity + 1 | .all _ φ₁ => φ₁.complexity + 1 := by
  cases φ <;> rfl

@[simp, grind =] theorem complexity_top : (top : Formula sig).complexity = 0 := rfl
@[simp, grind =]
theorem complexity_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).complexity = 0 := rfl
@[simp, grind =]
theorem complexity_conj (φ ψ : Formula sig) :
    (conj φ ψ).complexity = φ.complexity + ψ.complexity + 1 := rfl
@[simp, grind =]
theorem complexity_diam (φ : Formula sig) : (diam φ).complexity = φ.complexity + 1 := rfl
@[simp, grind =]
theorem complexity_all (x : VarName) (φ : Formula sig) :
    (all x φ).complexity = φ.complexity + 1 := rfl

/-! ### Polish-prefix encoding and countability of `Formula sig` -/

/-- Token alphabet for Polish-prefix serialization of formulas. -/
abbrev EncodeToken (sig : Signature) : Type := ℕ ⊕ sig.Preds ⊕ Term sig

/-- Appends an `n`-tuple of terms as tokens onto an accumulator list. -/
def encodeTerms : {n : ℕ} → (Fin n → Term sig) → List (EncodeToken sig) → List (EncodeToken sig)
  | 0, _, acc => acc
  | _ + 1, ts, acc => .inr (.inr (ts 0)) :: encodeTerms (Fin.tail ts) acc

/-- Parses an `n`-tuple of terms from the front of a token list. -/
def decodeTerms :
    (n : ℕ) → List (EncodeToken sig) → Option ((Fin n → Term sig) × List (EncodeToken sig))
  | 0, rest => some (Fin.elim0, rest)
  | n + 1, .inr (.inr t) :: rest =>
    match decodeTerms n rest with
    | some (ts, rest') => some (Fin.cons t ts, rest')
    | none => none
  | _ + 1, _ => none

private lemma length_le_encodeTerms {n : ℕ} (ts : Fin n → Term sig)
    (acc : List (EncodeToken sig)) : acc.length ≤ (encodeTerms ts acc).length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ _ ih =>
    simp only [encodeTerms, List.length_cons]
    exact Nat.le_succ_of_le (ih (Fin.tail ts))

private lemma decodeTerms_encodeTerms {n : ℕ} (ts : Fin n → Term sig)
    (acc : List (EncodeToken sig)) : decodeTerms n (encodeTerms ts acc) = some (ts, acc) := by
  induction n with
  | zero =>
    have hts : (Fin.elim0 : Fin 0 → Term sig) = ts := funext fun i ↦ i.elim0
    simp [encodeTerms, decodeTerms, hts]
  | succ _ ih => simp [encodeTerms, decodeTerms, ih (Fin.tail ts), Fin.cons_self_tail]

/-- Accumulator-passing Polish-prefix serializer for formulas. -/
def encodeAux : Formula sig → List (EncodeToken sig) → List (EncodeToken sig)
  | .top, acc => .inl 0 :: acc
  | .atom P ts, acc => .inl 1 :: .inr (.inl P) :: encodeTerms ts acc
  | .conj φ ψ, acc => .inl 2 :: encodeAux φ (encodeAux ψ acc)
  | .diam φ, acc => .inl 3 :: encodeAux φ acc
  | .all x φ, acc => .inl 4 :: .inl x :: encodeAux φ acc

/-- Fuel-bounded Polish-prefix parser returning a formula and unconsumed token suffix. -/
def decodeAux : ℕ → List (EncodeToken sig) → Option (Formula sig × List (EncodeToken sig))
  | 0, _ => none
  | _ + 1, .inl 0 :: rest => some (.top, rest)
  | _ + 1, .inl 1 :: .inr (.inl P) :: rest =>
    match decodeTerms (sig.arity P) rest with
    | some (ts, rest') => some (.atom P ts, rest')
    | none => none
  | fuel + 1, .inl 2 :: rest =>
    match decodeAux fuel rest with
    | some (φ, rest₁) =>
      match decodeAux fuel rest₁ with
      | some (ψ, rest₂) => some (.conj φ ψ, rest₂)
      | none => none
    | none => none
  | fuel + 1, .inl 3 :: rest =>
    match decodeAux fuel rest with
    | some (φ, rest') => some (.diam φ, rest')
    | none => none
  | fuel + 1, .inl 4 :: .inl x :: rest =>
    match decodeAux fuel rest with
    | some (φ, rest') => some (.all x φ, rest')
    | none => none
  | _ + 1, _ => none

private lemma complexity_succ_le_length_encodeAux (φ : Formula sig)
    (acc : List (EncodeToken sig)) : φ.complexity + 1 + acc.length ≤ (encodeAux φ acc).length := by
  induction φ generalizing acc with
  | top => simp only [complexity_top, encodeAux, List.length_cons]; omega
  | atom P ts =>
    simp only [complexity_atom, encodeAux, List.length_cons]
    have h := length_le_encodeTerms ts acc; omega
  | conj φ ψ ihφ ihψ =>
    simp only [complexity_conj, encodeAux, List.length_cons]
    have h₁ := ihφ (encodeAux ψ acc); have h₂ := ihψ acc; omega
  | diam φ ih =>
    simp only [complexity_diam, encodeAux, List.length_cons]; have h := ih acc; omega
  | all x φ ih =>
    simp only [complexity_all, encodeAux, List.length_cons]; have h := ih acc; omega

private lemma decodeAux_encodeAux (φ : Formula sig) (acc : List (EncodeToken sig))
    (fuel : ℕ) (hfuel : φ.complexity + 1 ≤ fuel) :
    decodeAux fuel (encodeAux φ acc) = some (φ, acc) := by
  induction φ generalizing acc fuel with
  | top =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0); rfl
  | atom P ts =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp [encodeAux, decodeAux, decodeTerms_encodeTerms]
  | conj φ ψ ihφ ihψ =>
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp only [complexity_conj] at hfuel
    simp [encodeAux, decodeAux, ihφ (encodeAux ψ acc) fuel' (by omega), ihψ acc fuel' (by omega)]
  | diam φ ih =>
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp only [complexity_diam] at hfuel
    simp [encodeAux, decodeAux, ih acc fuel' (by omega)]
  | all x φ ih =>
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp only [complexity_all] at hfuel
    simp [encodeAux, decodeAux, ih acc fuel' (by omega)]

/-- Polish-prefix encoding of formulas into token lists. -/
def encode (φ : Formula sig) : List (EncodeToken sig) := encodeAux φ []

/-- Left-inverse decoder from token lists back to formulas. -/
def decode (l : List (EncodeToken sig)) : Option (Formula sig) :=
  (decodeAux l.length l).map Prod.fst

/-- `decode` is a left inverse of `encode` on `Formula sig`. -/
theorem decode_encode (φ : Formula sig) : decode (encode φ) = some φ := by
  have hlen : φ.complexity + 1 ≤ (encode φ).length := by
    simpa [encode] using complexity_succ_le_length_encodeAux φ []
  rw [decode, encode, decodeAux_encodeAux φ [] (encodeAux φ []).length hlen]
  rfl

/-- Polish-prefix encoding `Formula.encode` is injective. -/
theorem encode_injective : Function.Injective (encode (sig := sig)) := fun φ ψ h ↦ by
  have hdec : decode (encode φ) = decode (encode ψ) := congrArg decode h
  rw [decode_encode, decode_encode] at hdec
  exact Option.some.inj hdec

/-- Countability of strictly positive quantified modal formulas over any signature `sig`. -/
instance instCountable (sig : Signature) : Countable (Formula sig) :=
  encode_injective.countable

end Instances

/-! ### Free variables, bound variables, constants, and modal depth -/

section SyntacticInvariants

variable {sig : Signature}

/-- Finite set of free variables $\mathrm{fv}(\varphi)$ of a formula. -/
def fv : Formula sig → Finset VarName
  | .top => ∅
  | .atom _ ts => Finset.univ.biUnion fun i ↦ (ts i).fv
  | .conj φ ψ => φ.fv ∪ ψ.fv
  | .diam φ => φ.fv
  | .all x φ => φ.fv.erase x

theorem fv_def (φ : Formula sig) :
    φ.fv =
      match φ with
      | .top => ∅ | .atom _ ts => Finset.univ.biUnion fun i ↦ (ts i).fv
      | .conj φ₁ φ₂ => φ₁.fv ∪ φ₂.fv | .diam φ₁ => φ₁.fv | .all x φ₁ => φ₁.fv.erase x := by
  cases φ <;> rfl

@[simp, grind =] theorem fv_top : (top : Formula sig).fv = ∅ := rfl
@[simp, grind =]
theorem fv_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).fv = Finset.univ.biUnion fun i ↦ (ts i).fv := rfl
@[simp, grind =] theorem fv_conj (φ ψ : Formula sig) : (conj φ ψ).fv = φ.fv ∪ ψ.fv := rfl
@[simp, grind =] theorem fv_diam (φ : Formula sig) : (diam φ).fv = φ.fv := rfl
@[simp, grind =] theorem fv_all (x : VarName) (φ : Formula sig) : (all x φ).fv = φ.fv.erase x := rfl

/-- Finite set of variables appearing in quantifier binders of a formula. -/
def boundVars : Formula sig → Finset VarName
  | .top => ∅
  | .atom _ _ => ∅
  | .conj φ ψ => φ.boundVars ∪ ψ.boundVars
  | .diam φ => φ.boundVars
  | .all x φ => insert x φ.boundVars

theorem boundVars_def (φ : Formula sig) :
    φ.boundVars =
      match φ with
      | .top => ∅ | .atom _ _ => ∅ | .conj φ₁ φ₂ => φ₁.boundVars ∪ φ₂.boundVars
      | .diam φ₁ => φ₁.boundVars | .all x φ₁ => insert x φ₁.boundVars := by
  cases φ <;> rfl

@[simp, grind =] theorem boundVars_top : (top : Formula sig).boundVars = ∅ := rfl
@[simp, grind =]
theorem boundVars_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).boundVars = ∅ := rfl
@[simp, grind =]
theorem boundVars_conj (φ ψ : Formula sig) : (conj φ ψ).boundVars = φ.boundVars ∪ ψ.boundVars := rfl
@[simp, grind =] theorem boundVars_diam (φ : Formula sig) : (diam φ).boundVars = φ.boundVars := rfl
@[simp, grind =]
theorem boundVars_all (x : VarName) (φ : Formula sig) :
    (all x φ).boundVars = insert x φ.boundVars := rfl

/-- Finite set of all variables (free or bound) occurring in a formula. -/
def allVars (φ : Formula sig) : Finset VarName := φ.fv ∪ φ.boundVars

theorem allVars_def (φ : Formula sig) : φ.allVars = φ.fv ∪ φ.boundVars := rfl

@[simp, grind =]
theorem allVars_top : (top : Formula sig).allVars = ∅ := by simp [allVars_def]

@[simp, grind =]
theorem allVars_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).allVars = Finset.univ.biUnion fun i ↦ (ts i).fv := by simp [allVars_def]

@[simp, grind =]
theorem allVars_conj (φ ψ : Formula sig) : (conj φ ψ).allVars = φ.allVars ∪ ψ.allVars := by
  ext v; simp only [allVars_def, fv_conj, boundVars_conj, Finset.mem_union]; grind

@[simp, grind =]
theorem allVars_diam (φ : Formula sig) : (diam φ).allVars = φ.allVars := rfl

@[simp, grind =]
theorem allVars_all (x : VarName) (φ : Formula sig) :
    (all x φ).allVars = insert x φ.allVars := by
  ext v
  simp only [allVars_def, fv_all, boundVars_all, Finset.mem_union, Finset.mem_erase,
    Finset.mem_insert]
  by_cases hvx : v = x <;> simp [hvx]

/-- Free variables of `φ` form a subset of `φ.allVars`. -/
theorem fv_subset_allVars (φ : Formula sig) : φ.fv ⊆ φ.allVars := Finset.subset_union_left

/-- Bound variables of `φ` form a subset of `φ.allVars`. -/
theorem boundVars_subset_allVars (φ : Formula sig) : φ.boundVars ⊆ φ.allVars :=
  Finset.subset_union_right

/-- Finite set of constant symbols occurring anywhere in a formula. -/
def consts : Formula sig → Finset sig.Consts
  | .top => ∅
  | .atom _ ts => Finset.univ.biUnion fun i ↦ (ts i).consts
  | .conj φ ψ => φ.consts ∪ ψ.consts
  | .diam φ => φ.consts
  | .all _ φ => φ.consts

theorem consts_def (φ : Formula sig) :
    φ.consts =
      match φ with
      | .top => ∅ | .atom _ ts => Finset.univ.biUnion fun i ↦ (ts i).consts
      | .conj φ₁ φ₂ => φ₁.consts ∪ φ₂.consts | .diam φ₁ => φ₁.consts | .all _ φ₁ => φ₁.consts := by
  cases φ <;> rfl

@[simp, grind =] theorem consts_top : (top : Formula sig).consts = ∅ := rfl
@[simp, grind =]
theorem consts_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).consts = Finset.univ.biUnion fun i ↦ (ts i).consts := rfl
@[simp, grind =]
theorem consts_conj (φ ψ : Formula sig) : (conj φ ψ).consts = φ.consts ∪ ψ.consts := rfl
@[simp, grind =] theorem consts_diam (φ : Formula sig) : (diam φ).consts = φ.consts := rfl
@[simp, grind =]
theorem consts_all (x : VarName) (φ : Formula sig) : (all x φ).consts = φ.consts := rfl

/-- Modal nesting depth of `◇` connectives in a formula. -/
def modalDepth : Formula sig → ℕ
  | .top => 0
  | .atom _ _ => 0
  | .conj φ ψ => max φ.modalDepth ψ.modalDepth
  | .diam φ => φ.modalDepth + 1
  | .all _ φ => φ.modalDepth

theorem modalDepth_def (φ : Formula sig) :
    φ.modalDepth =
      match φ with
      | .top => 0 | .atom _ _ => 0 | .conj φ₁ φ₂ => max φ₁.modalDepth φ₂.modalDepth
      | .diam φ₁ => φ₁.modalDepth + 1 | .all _ φ₁ => φ₁.modalDepth := by
  cases φ <;> rfl

@[simp, grind =] theorem modalDepth_top : (top : Formula sig).modalDepth = 0 := rfl
@[simp, grind =]
theorem modalDepth_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).modalDepth = 0 := rfl
@[simp, grind =]
theorem modalDepth_conj (φ ψ : Formula sig) :
    (conj φ ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl
@[simp, grind =]
theorem modalDepth_diam (φ : Formula sig) : (diam φ).modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =]
theorem modalDepth_all (x : VarName) (φ : Formula sig) : (all x φ).modalDepth = φ.modalDepth := rfl

end SyntacticInvariants

/-! ### Unguarded term substitution `Formula.sub` and capture-freeness `Formula.FreeFor` -/

section Substitution

variable {sig : Signature}

/-- Unguarded syntactic term substitution $\varphi[t_1 \leftarrow t_2]$: replaces free occurrences
of `t₁` by `t₂`, stopping under a universal quantifier `∀ x` whenever `t₁ = .var x`. -/
def sub (φ : Formula sig) (t₁ t₂ : Term sig) : Formula sig :=
  match φ with
  | .top => .top
  | .atom P ts => .atom P fun i ↦ (ts i).sub t₁ t₂
  | .conj φ ψ => .conj (φ.sub t₁ t₂) (ψ.sub t₁ t₂)
  | .diam φ => .diam (φ.sub t₁ t₂)
  | .all x φ => if t₁ = .var x then .all x φ else .all x (φ.sub t₁ t₂)

theorem sub_def (φ : Formula sig) (t₁ t₂ : Term sig) :
    φ.sub t₁ t₂ =
      match φ with
      | .top => .top
      | .atom P ts => .atom P fun i ↦ (ts i).sub t₁ t₂
      | .conj φ₁ φ₂ => .conj (φ₁.sub t₁ t₂) (φ₂.sub t₁ t₂)
      | .diam φ₁ => .diam (φ₁.sub t₁ t₂)
      | .all x φ₁ => if t₁ = .var x then .all x φ₁ else .all x (φ₁.sub t₁ t₂) := by
  cases φ <;> rfl

@[simp, grind =] theorem sub_top (t₁ t₂ : Term sig) : (top : Formula sig).sub t₁ t₂ = top := rfl
@[simp, grind =]
theorem sub_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) (t₁ t₂ : Term sig) :
    (atom P ts).sub t₁ t₂ = atom P fun i ↦ (ts i).sub t₁ t₂ := rfl
@[simp, grind =]
theorem sub_conj (φ ψ : Formula sig) (t₁ t₂ : Term sig) :
    (conj φ ψ).sub t₁ t₂ = conj (φ.sub t₁ t₂) (ψ.sub t₁ t₂) := rfl
@[simp, grind =]
theorem sub_diam (φ : Formula sig) (t₁ t₂ : Term sig) :
    (diam φ).sub t₁ t₂ = diam (φ.sub t₁ t₂) := rfl

/-- Unfolding formula for `sub` on a universal quantification. -/
theorem sub_all (x : VarName) (φ : Formula sig) (t₁ t₂ : Term sig) :
    (all x φ).sub t₁ t₂ = if t₁ = .var x then all x φ else all x (φ.sub t₁ t₂) := rfl

@[simp, grind =]
theorem sub_all_same (x : VarName) (φ : Formula sig) (t : Term sig) :
    (all x φ).sub (.var x) t = all x φ := by simp [sub_all]

@[simp, grind =]
theorem sub_all_var_of_ne {x y : VarName} (h : x ≠ y) (φ : Formula sig) (t : Term sig) :
    (all y φ).sub (.var x) t = all y (φ.sub (.var x) t) := by simp [sub_all, h]

@[simp, grind =]
theorem sub_all_const (y : VarName) (φ : Formula sig) (c : sig.Consts) (t : Term sig) :
    (all y φ).sub (.const c) t = all y (φ.sub (.const c) t) := by simp [sub_all]

/-- Capture-freeness predicate (`freefor` in the source): `φ.FreeFor x t` holds when substituting
`t` for free occurrences of `x` in `φ` does not cause any variable in `t` to be captured by a
universal binder in `φ`. -/
def FreeFor : Formula sig → VarName → Term sig → Prop
  | .top, _, _ => True
  | .atom _ _, _, _ => True
  | .conj φ ψ, x, t => φ.FreeFor x t ∧ ψ.FreeFor x t
  | .diam φ, x, t => φ.FreeFor x t
  | .all y φ, x, t => x ∉ (Formula.all y φ).fv ∨ (φ.FreeFor x t ∧ y ∉ t.fv)

theorem freeFor_def (φ : Formula sig) (x : VarName) (t : Term sig) :
    φ.FreeFor x t =
      match φ with
      | .top => True | .atom _ _ => True
      | .conj φ₁ φ₂ => φ₁.FreeFor x t ∧ φ₂.FreeFor x t
      | .diam φ₁ => φ₁.FreeFor x t
      | .all y φ₁ => x ∉ (Formula.all y φ₁).fv ∨ (φ₁.FreeFor x t ∧ y ∉ t.fv) := by
  cases φ <;> rfl

@[simp, grind =]
theorem freeFor_top (x : VarName) (t : Term sig) : (top : Formula sig).FreeFor x t ↔ True := Iff.rfl
@[simp, grind =]
theorem freeFor_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig)
    (x : VarName) (t : Term sig) : (atom P ts).FreeFor x t ↔ True := Iff.rfl
@[simp, grind =]
theorem freeFor_conj (φ ψ : Formula sig) (x : VarName) (t : Term sig) :
    (conj φ ψ).FreeFor x t ↔ φ.FreeFor x t ∧ ψ.FreeFor x t := Iff.rfl
@[simp, grind =]
theorem freeFor_diam (φ : Formula sig) (x : VarName) (t : Term sig) :
    (diam φ).FreeFor x t ↔ φ.FreeFor x t := Iff.rfl
@[simp, grind =]
theorem freeFor_all (y : VarName) (φ : Formula sig) (x : VarName) (t : Term sig) :
    (all y φ).FreeFor x t ↔ x ∉ (all y φ).fv ∨ (φ.FreeFor x t ∧ y ∉ t.fv) := Iff.rfl

/-- Any term `t` is free for `x` in `∀ x, φ` because `x` is bound at the outermost quantifier. -/
@[grind .]
theorem freeFor_all_same (x : VarName) (φ : Formula sig) (t : Term sig) :
    (all x φ).FreeFor x t :=
  Or.inl (Finset.notMem_erase x φ.fv)

/-- Decidable instance for the capture-freeness relation `φ.FreeFor x t`. -/
instance instDecidableFreeFor (φ : Formula sig) (x : VarName) (t : Term sig) :
    Decidable (φ.FreeFor x t) :=
  match φ with
  | .top | .atom _ _ => isTrue trivial
  | .conj φ ψ =>
    let _ := instDecidableFreeFor φ x t; let _ := instDecidableFreeFor ψ x t
    inferInstanceAs (Decidable (φ.FreeFor x t ∧ ψ.FreeFor x t))
  | .diam φ => instDecidableFreeFor φ x t
  | .all y φ =>
    let _ := instDecidableFreeFor φ x t
    inferInstanceAs (Decidable (x ∉ (all y φ).fv ∨ (φ.FreeFor x t ∧ y ∉ t.fv)))

/-! ### Essential properties of `Formula.sub` and `Formula.FreeFor` -/

@[simp, grind =]
theorem sub_same_term (φ : Formula sig) (t : Term sig) : φ.sub t t = φ := by
  induction φ with
  | all _ _ ih => rw [sub_all]; split_ifs <;> simp [ih]
  | _ => simp [*]

/-- Substituting a variable `x` for itself in `φ` yields `φ`. -/
theorem sub_var_self (φ : Formula sig) (x : VarName) : φ.sub (.var x) (.var x) = φ :=
  sub_same_term φ (.var x)

/-- Every variable `x` is free for itself in any formula `φ`. -/
@[simp, grind .]
theorem freeFor_var_self (φ : Formula sig) (x : VarName) : φ.FreeFor x (.var x) := by
  induction φ with
  | top | atom _ _ => trivial
  | conj _ _ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | diam _ ih => exact ih
  | all y φ ih =>
    by_cases hxy : x = y
    · subst hxy; exact freeFor_all_same x φ (.var x)
    · exact Or.inr ⟨ih, by simp [Ne.symm hxy]⟩

/-- Substituting any term `t` for a variable `x ∉ φ.fv` leaves `φ` unchanged. -/
theorem sub_eq_self_of_not_mem_fv {φ : Formula sig} {x : VarName}
    (hx : x ∉ φ.fv) (t : Term sig) : φ.sub (.var x) t = φ := by
  induction φ with
  | top => rfl
  | atom P ts =>
    simp only [fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hx
    simp only [sub_atom, atom.injEq, heq_eq_eq, true_and]
    funext i; exact Term.sub_eq_self_of_not_mem_fv (hx i) t
  | conj _ _ ihφ ihψ =>
    simp only [fv_conj, Finset.mem_union, not_or] at hx
    simp [ihφ hx.1, ihψ hx.2]
  | diam _ ih => exact congrArg diam (ih hx)
  | all y φ ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · exact by simp [hxy, ih fun h ↦ hx (Finset.mem_erase.mpr ⟨hxy, h⟩)]

/-- Substituting any term `t` for a constant `c ∉ φ.consts` leaves `φ` unchanged. -/
theorem sub_const_eq_self_of_not_mem_consts {φ : Formula sig} {c : sig.Consts}
    (hc : c ∉ φ.consts) (t : Term sig) : φ.sub (.const c) t = φ := by
  induction φ with
  | top => rfl
  | atom P ts =>
    simp only [consts_atom, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hc
    simp only [sub_atom, atom.injEq, heq_eq_eq, true_and]
    funext i; exact Term.sub_const_eq_self_of_not_mem_consts (hc i) t
  | conj _ _ ihφ ihψ =>
    simp only [consts_conj, Finset.mem_union, not_or] at hc
    simp [ihφ hc.1, ihψ hc.2]
  | diam _ ih => exact congrArg diam (ih hc)
  | all _ _ ih => simp [ih hc]

/-- When `x ∉ φ.fv`, any term `t` is vacuously free for `x` in `φ`. -/
theorem freeFor_of_not_mem_fv {φ : Formula sig} {x : VarName} (hx : x ∉ φ.fv) (t : Term sig) :
    φ.FreeFor x t := by
  induction φ with
  | top | atom _ _ => trivial
  | conj _ _ ihφ ihψ =>
    simp only [fv_conj, Finset.mem_union, not_or] at hx
    exact ⟨ihφ hx.1, ihψ hx.2⟩
  | diam _ ih => exact ih hx
  | all _ _ _ => exact Or.inl hx

/-- If `t.fv` is disjoint from `φ.boundVars`, then `t` is free for every variable `x` in `φ`. -/
theorem freeFor_of_disjoint_fv_boundVars {φ : Formula sig} {t : Term sig}
    (h : Disjoint t.fv φ.boundVars) (x : VarName) : φ.FreeFor x t := by
  induction φ with
  | top | atom _ _ => trivial
  | conj _ _ ihφ ihψ =>
    rw [boundVars_conj, Finset.disjoint_union_right] at h
    exact ⟨ihφ h.1, ihψ h.2⟩
  | diam _ ih => exact ih h
  | all _ _ ih =>
    rw [boundVars_all, Finset.disjoint_insert_right] at h
    exact Or.inr ⟨ih h.2, h.1⟩

/-- Every constant term `.const c` is free for any variable `x` in any formula `φ`. -/
@[simp, grind .]
theorem freeFor_const (φ : Formula sig) (x : VarName) (c : sig.Consts) :
    φ.FreeFor x (.const c) :=
  freeFor_of_disjoint_fv_boundVars (by simp) x

/-- Any variable `z ∉ φ.boundVars` is free for every variable `x` in `φ`. -/
theorem freeFor_var_of_not_mem_boundVars {φ : Formula sig} {z : VarName}
    (hz : z ∉ φ.boundVars) (x : VarName) : φ.FreeFor x (.var z) :=
  freeFor_of_disjoint_fv_boundVars (by simpa using hz) x

/-- Free variables of `φ[x ← t]` are contained in `(φ.fv \ {x}) ∪ t.fv`. -/
theorem fv_sub_var_subset (φ : Formula sig) (x : VarName) (t : Term sig) :
    (φ.sub (.var x) t).fv ⊆ φ.fv.erase x ∪ t.fv := by
  induction φ with
  | top => simp
  | atom P ts =>
    intro v hv
    simp only [sub_atom, fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hi⟩
    rcases Finset.mem_union.mp (Term.fv_sub_var_subset (ts i) x t hi) with hi' | hi'
    · rcases Finset.mem_erase.mp hi' with ⟨hvx, hvi⟩
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hvx, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩⟩)
    · exact Finset.mem_union_right _ hi'
  | conj _ _ ihφ ihψ =>
    intro v hv
    rcases Finset.mem_union.mp hv with hv' | hv'
    · exact (Finset.mem_union.mp (ihφ hv')).elim (fun h ↦ Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h,
          Finset.mem_union_left _ (Finset.mem_of_mem_erase h)⟩)) (Finset.mem_union_right _)
    · exact (Finset.mem_union.mp (ihψ hv')).elim (fun h ↦ Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h,
          Finset.mem_union_right _ (Finset.mem_of_mem_erase h)⟩)) (Finset.mem_union_right _)
  | diam _ ih => exact ih
  | all y φ ih =>
    by_cases hxy : x = y
    · subst hxy; simp only [sub_all_same, fv_all]
      intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hvx, hvφ⟩
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hvx, Finset.mem_erase.mpr ⟨hvx, hvφ⟩⟩)
    · simp only [sub_all_var_of_ne hxy, fv_all]
      intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hvy, hvsub⟩
      rcases Finset.mem_union.mp (ih hvsub) with h | h
      · rcases Finset.mem_erase.mp h with ⟨hvx, hvφ⟩
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hvx, Finset.mem_erase.mpr ⟨hvy, hvφ⟩⟩)
      · exact Finset.mem_union_right _ h

/-- Every free variable of `φ` distinct from `x` remains free in `φ[x ← t]`. -/
theorem erase_fv_subset_fv_sub_var (φ : Formula sig) (x : VarName) (t : Term sig) :
    φ.fv.erase x ⊆ (φ.sub (.var x) t).fv := by
  induction φ with
  | top => simp
  | atom P ts =>
    intro v hv
    rcases Finset.mem_erase.mp hv with ⟨hvx, hv⟩
    simp only [fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hvi⟩
    simp only [sub_atom, fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, Term.erase_fv_subset_fv_sub_var (ts i) x t (Finset.mem_erase.mpr ⟨hvx, hvi⟩)⟩
  | conj _ _ ihφ ihψ =>
    intro v hv
    rcases Finset.mem_erase.mp hv with ⟨hvx, hv⟩
    rcases Finset.mem_union.mp hv with hvφ | hvψ
    · exact Finset.mem_union_left _ (ihφ (Finset.mem_erase.mpr ⟨hvx, hvφ⟩))
    · exact Finset.mem_union_right _ (ihψ (Finset.mem_erase.mpr ⟨hvx, hvψ⟩))
  | diam _ ih => exact ih
  | all y _ ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [sub_all_var_of_ne hxy, fv_all]
      intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hvx, hv⟩
      rcases Finset.mem_erase.mp hv with ⟨hvy, hvφ⟩
      exact Finset.mem_erase.mpr ⟨hvy, ih (Finset.mem_erase.mpr ⟨hvx, hvφ⟩)⟩

/-- When `t` is free for `x` in `φ` and `x ∈ φ.fv`, the free variables of `φ[x ← t]` are exactly
`(φ.fv \ {x}) ∪ t.fv`. -/
theorem fv_sub_var_eq_of_mem_fv {φ : Formula sig} {x : VarName} {t : Term sig}
    (hf : φ.FreeFor x t) (hx : x ∈ φ.fv) :
    (φ.sub (.var x) t).fv = φ.fv.erase x ∪ t.fv := by
  apply Finset.Subset.antisymm (fv_sub_var_subset φ x t)
  rw [Finset.union_subset_iff]
  refine ⟨erase_fv_subset_fv_sub_var φ x t, ?_⟩
  induction φ with
  | top => simp at hx
  | atom P ts =>
    simp only [fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hxi⟩
    rw [Term.mem_fv_iff] at hxi
    intro v hv
    simp only [sub_atom, fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, by simpa [hxi] using hv⟩
  | conj _ _ ihφ ihψ =>
    rcases Finset.mem_union.mp hx with hxφ | hxψ
    · exact (ihφ hf.1 hxφ).trans Finset.subset_union_left
    · exact (ihψ hf.2 hxψ).trans Finset.subset_union_right
  | diam _ ih => exact ih hf hx
  | all y _ ih =>
    rcases hf with hcontra | ⟨hfφ, hyt⟩
    · exact (hcontra hx).elim
    · rcases Finset.mem_erase.mp hx with ⟨hxy, hxφ⟩
      simp only [sub_all_var_of_ne hxy, fv_all]
      intro v hv
      exact Finset.mem_erase.mpr ⟨fun h ↦ hyt (h ▸ hv), ih hfφ hxφ hv⟩

/-- Criterion for a variable `y` not to appear free in `φ[x ← t]`: if `x = y` implies `y ∉ t.fv`,
`y ≠ x` implies `y ∉ φ.fv`, and `y ∉ t.fv`, then `y ∉ (φ[x ← t]).fv`. -/
theorem not_mem_fv_sub_var_of_not_mem_fv {φ : Formula sig} {x y : VarName} {t : Term sig}
    (hy : x = y → y ∉ t.fv) (hyφ : y ≠ x → y ∉ φ.fv) (hyt : y ∉ t.fv) :
    y ∉ (φ.sub (.var x) t).fv := by
  intro hmem
  rcases Finset.mem_union.mp (fv_sub_var_subset φ x t hmem) with hy' | hy'
  · exact hyφ (Finset.ne_of_mem_erase hy') (Finset.mem_of_mem_erase hy')
  · by_cases hxy : x = y
    · exact hy hxy hy'
    · exact hyt hy'

/-- Replacing `x` by a distinct variable `z ≠ x` eliminates `x` from the free variables of `φ`. -/
theorem not_mem_fv_sub_var_of_ne {φ : Formula sig} {x z : VarName} (hne : z ≠ x) :
    x ∉ (φ.sub (.var x) (.var z)).fv :=
  not_mem_fv_sub_var_of_not_mem_fv (fun _ ↦ by simp [hne.symm]) (fun h ↦ (h rfl).elim)
    (by simp [hne.symm])

/-- Term substitution leaves the set of quantifier-bound variables unchanged. -/
@[simp, grind =]
theorem boundVars_sub (φ : Formula sig) (t₁ t₂ : Term sig) :
    (φ.sub t₁ t₂).boundVars = φ.boundVars := by
  induction φ with
  | all _ _ ih => rw [sub_all]; split_ifs <;> simp [ih]
  | _ => simp [*]

/-- Term substitution preserves modal depth. -/
@[simp, grind =]
theorem modalDepth_sub (φ : Formula sig) (t₁ t₂ : Term sig) :
    (φ.sub t₁ t₂).modalDepth = φ.modalDepth := by
  induction φ with
  | all _ _ ih => rw [sub_all]; split_ifs <;> simp [ih]
  | _ => simp [*]

/-- Term substitution preserves logical connective complexity. -/
@[simp, grind =]
theorem complexity_sub (φ : Formula sig) (t₁ t₂ : Term sig) :
    (φ.sub t₁ t₂).complexity = φ.complexity := by
  induction φ with
  | all _ _ ih => rw [sub_all]; split_ifs <;> simp [ih]
  | _ => simp [*]

/-- Constants occurring in `φ[t₁ ← t₂]` belong to `φ.consts ∪ t₂.consts`. -/
theorem consts_sub_subset (φ : Formula sig) (t₁ t₂ : Term sig) :
    (φ.sub t₁ t₂).consts ⊆ φ.consts ∪ t₂.consts := by
  induction φ with
  | top => simp
  | atom _ ts =>
    intro c hc
    simp only [sub_atom, consts_atom, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨i, hci⟩
    rcases Finset.mem_union.mp (Term.consts_sub_subset (ts i) t₁ t₂ hci) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
    · exact Finset.mem_union_right _ h
  | conj _ _ ihφ ihψ =>
    intro c hc
    rcases Finset.mem_union.mp hc with hcφ | hcψ
    · exact (Finset.mem_union.mp (ihφ hcφ)).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)) (Finset.mem_union_right _)
    · exact (Finset.mem_union.mp (ihψ hcψ)).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h)) (Finset.mem_union_right _)
  | diam _ ih => exact ih
  | all _ _ ih =>
    rw [sub_all]; split_ifs
    · exact Finset.subset_union_left
    · exact ih

@[simp, grind =]
theorem consts_sub_var_var (φ : Formula sig) (x z : VarName) :
    (φ.sub (.var x) (.var z)).consts = φ.consts := by
  induction φ with
  | all _ _ ih => rw [sub_all]; split_ifs <;> simp [ih]
  | _ => simp [*]

/-- Variable-for-variable substitution introduces no new constant symbols. -/
theorem not_mem_consts_sub_var_var {φ : Formula sig} {c : sig.Consts}
    (hc : c ∉ φ.consts) (x z : VarName) : c ∉ (φ.sub (.var x) (.var z)).consts := by
  simpa using hc

/-- If `z ∉ φ.allVars`, then `x` is free for `z` in `φ[x ← z]`. -/
theorem freeFor_rev_of_not_mem_allVars {φ : Formula sig} {z : VarName}
    (hz : z ∉ φ.allVars) (x : VarName) : (φ.sub (.var x) (.var z)).FreeFor z (.var x) := by
  induction φ with
  | top | atom _ _ => trivial
  | conj _ _ ihφ ihψ =>
    simp only [allVars_conj, Finset.mem_union, not_or] at hz
    exact ⟨ihφ hz.1, ihψ hz.2⟩
  | diam _ ih => exact ih hz
  | all y φ ih =>
    simp only [allVars_all, Finset.mem_insert, not_or] at hz
    rcases hz with ⟨_, hzφ⟩
    by_cases hxy : x = y
    · subst hxy; rw [sub_all_same]
      exact freeFor_of_not_mem_fv
        (fun hzfv ↦ hzφ (fv_subset_allVars φ (Finset.mem_of_mem_erase hzfv))) (.var x)
    · rw [sub_all_var_of_ne hxy]
      exact Or.inr ⟨ih hzφ, by simp [Ne.symm hxy]⟩

/-- Round-trip cancellation: if `z ∉ φ.allVars`, replacing `x` by `z` and then `z` by `x`
recovers `φ`. -/
theorem sub_var_cancel_of_not_mem_allVars {φ : Formula sig} {z : VarName}
    (hz : z ∉ φ.allVars) (x : VarName) : (φ.sub (.var x) (.var z)).sub (.var z) (.var x) = φ := by
  induction φ with
  | top => rfl
  | atom P ts =>
    simp only [allVars_atom, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hz
    simp only [sub_atom, atom.injEq, heq_eq_eq, true_and]
    funext i; exact Term.sub_var_cancel_of_not_mem_fv (hz i) x
  | conj _ _ ihφ ihψ =>
    simp only [allVars_conj, Finset.mem_union, not_or] at hz
    simp [ihφ hz.1, ihψ hz.2]
  | diam _ ih => exact congrArg diam (ih hz)
  | all y φ ih =>
    simp only [allVars_all, Finset.mem_insert, not_or] at hz
    rcases hz with ⟨hzy, hzφ⟩
    by_cases hxy : x = y
    · subst hxy; rw [sub_all_same]
      exact sub_eq_self_of_not_mem_fv
        (fun hzfv ↦ hzφ (fv_subset_allVars φ (Finset.mem_of_mem_erase hzfv))) (.var x)
    · simp [hxy, hzy, ih hzφ]

end Substitution

/-! ### Simultaneous variable substitution `Formula.substVars` -/

section SimultaneousSubstitution

variable {sig : Signature}

/-- Simultaneous substitution of terms for free variables in a formula, updating the substitution
map to fix bound variables under universal quantifiers. -/
def substVars (σ : VarName → Term sig) : Formula sig → Formula sig
  | .top => .top
  | .atom P ts => .atom P fun i ↦ (ts i).substVars σ
  | .conj φ ψ => .conj (φ.substVars σ) (ψ.substVars σ)
  | .diam φ => .diam (φ.substVars σ)
  | .all x φ => .all x (φ.substVars (Function.update σ x (.var x)))

theorem substVars_def (σ : VarName → Term sig) (φ : Formula sig) :
    φ.substVars σ =
      match φ with
      | .top => .top
      | .atom P ts => .atom P fun i ↦ (ts i).substVars σ
      | .conj φ₁ φ₂ => .conj (φ₁.substVars σ) (φ₂.substVars σ)
      | .diam φ₁ => .diam (φ₁.substVars σ)
      | .all x φ₁ => .all x (φ₁.substVars (Function.update σ x (.var x))) := by
  cases φ <;> rfl

@[simp, grind =]
theorem substVars_top (σ : VarName → Term sig) : (top : Formula sig).substVars σ = top := rfl
@[simp, grind =]
theorem substVars_atom (σ : VarName → Term sig) (P : sig.Preds)
    (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).substVars σ = atom P fun i ↦ (ts i).substVars σ := rfl
@[simp, grind =]
theorem substVars_conj (σ : VarName → Term sig) (φ ψ : Formula sig) :
    (conj φ ψ).substVars σ = conj (φ.substVars σ) (ψ.substVars σ) := rfl
@[simp, grind =]
theorem substVars_diam (σ : VarName → Term sig) (φ : Formula sig) :
    (diam φ).substVars σ = diam (φ.substVars σ) := rfl
@[simp, grind =]
theorem substVars_all (σ : VarName → Term sig) (x : VarName) (φ : Formula sig) :
    (all x φ).substVars σ = all x (φ.substVars (Function.update σ x (.var x))) := rfl

/-- Simultaneous substitution with `Term.var` is the identity on formulas. -/
@[simp, grind =]
theorem substVars_var (φ : Formula sig) : φ.substVars Term.var = φ := by
  induction φ with
  | top => rfl
  | atom _ _ => simp
  | conj _ _ ihφ ihψ => simp [ihφ, ihψ]
  | diam _ ih => simp [ih]
  | all _ _ ih => simp [Function.update_eq_self, ih]

/-- Simultaneous variable substitution depends only on the values of `σ` on `φ.fv`. -/
theorem substVars_congr_fv {φ : Formula sig} {σ₁ σ₂ : VarName → Term sig}
    (h : ∀ x ∈ φ.fv, σ₁ x = σ₂ x) : φ.substVars σ₁ = φ.substVars σ₂ := by
  induction φ generalizing σ₁ σ₂ with
  | top => rfl
  | atom P ts =>
    simp only [substVars_atom, atom.injEq, heq_eq_eq, true_and]
    exact funext fun i ↦ Term.substVars_congr_fv fun x hx ↦
      h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  | conj _ _ ihφ ihψ =>
    simp [ihφ fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihψ fun x hx ↦ h x (Finset.mem_union_right _ hx)]
  | diam _ ih => exact congrArg diam (ih h)
  | all y _ ih =>
    simp only [substVars_all, all.injEq, true_and]
    refine ih fun v hv ↦ ?_
    by_cases hvy : v = y
    · subst hvy; simp
    · simpa [Function.update_of_ne hvy] using h v (Finset.mem_erase.mpr ⟨hvy, hv⟩)

/-- Simultaneous variable substitution preserves quantifier-bound variables. -/
@[simp, grind =]
theorem boundVars_substVars (φ : Formula sig) (σ : VarName → Term sig) :
    (φ.substVars σ).boundVars = φ.boundVars := by
  induction φ generalizing σ <;> simp [*]

/-- Simultaneous variable substitution preserves modal depth. -/
@[simp, grind =]
theorem modalDepth_substVars (φ : Formula sig) (σ : VarName → Term sig) :
    (φ.substVars σ).modalDepth = φ.modalDepth := by
  induction φ generalizing σ <;> simp [*]

/-- Simultaneous variable substitution preserves connective complexity. -/
@[simp, grind =]
theorem complexity_substVars (φ : Formula sig) (σ : VarName → Term sig) :
    (φ.substVars σ).complexity = φ.complexity := by
  induction φ generalizing σ <;> simp [*]

/-- Free variables of `φ.substVars σ` are contained in `⋃_{x ∈ φ.fv} (σ x).fv`. -/
theorem fv_substVars_subset (φ : Formula sig) (σ : VarName → Term sig) :
    (φ.substVars σ).fv ⊆ φ.fv.biUnion fun x ↦ (σ x).fv := by
  induction φ generalizing σ with
  | top => simp
  | atom _ ts =>
    intro v hv
    simp only [substVars_atom, fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hvi⟩
    rcases Finset.mem_biUnion.mp (Term.fv_substVars_subset (ts i) σ hvi) with ⟨x, hxi, hvx⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩, hvx⟩
  | conj _ _ ihφ ihψ =>
    intro v hv
    rcases Finset.mem_union.mp hv with hvφ | hvψ
    · rcases Finset.mem_biUnion.mp (ihφ σ hvφ) with ⟨x, hx, hvx⟩
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ hx, hvx⟩
    · rcases Finset.mem_biUnion.mp (ihψ σ hvψ) with ⟨x, hx, hvx⟩
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ hx, hvx⟩
  | diam _ ih => exact ih σ
  | all y _ ih =>
    intro v hv
    rcases Finset.mem_erase.mp hv with ⟨hvy, hvsub⟩
    rcases Finset.mem_biUnion.mp (ih (Function.update σ y (.var y)) hvsub) with ⟨u, huφ, hvu⟩
    have huy : u ≠ y := fun h ↦ by subst h; simp [hvy] at hvu
    rw [Function.update_of_ne huy] at hvu
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huy, huφ⟩, hvu⟩

/-- Constants of `φ.substVars σ` are contained in `φ.consts ∪ ⋃_{x ∈ φ.fv} (σ x).consts`. -/
theorem consts_substVars_subset (φ : Formula sig) (σ : VarName → Term sig) :
    (φ.substVars σ).consts ⊆ φ.consts ∪ φ.fv.biUnion fun x ↦ (σ x).consts := by
  induction φ generalizing σ with
  | top => simp
  | atom _ ts =>
    intro c hc
    simp only [substVars_atom, consts_atom, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨i, hci⟩
    rcases Finset.mem_union.mp (Term.consts_substVars_subset (ts i) σ hci) with hc' | hc'
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc'⟩)
    · rcases Finset.mem_biUnion.mp hc' with ⟨x, hxi, hcx⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩, hcx⟩)
  | conj _ _ ihφ ihψ =>
    intro c hc
    rcases Finset.mem_union.mp hc with hcφ | hcψ
    · rcases Finset.mem_union.mp (ihφ σ hcφ) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · rcases Finset.mem_biUnion.mp h with ⟨x, hx, hcx⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ hx, hcx⟩)
    · rcases Finset.mem_union.mp (ihψ σ hcψ) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · rcases Finset.mem_biUnion.mp h with ⟨x, hx, hcx⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ hx, hcx⟩)
  | diam _ ih => exact ih σ
  | all y _ ih =>
    intro c hc
    rcases Finset.mem_union.mp (ih (Function.update σ y (.var y)) hc) with h | h
    · exact Finset.mem_union_left _ h
    · rcases Finset.mem_biUnion.mp h with ⟨u, huφ, hcu⟩
      have huy : u ≠ y := fun h' ↦ by subst h'; simp at hcu
      rw [Function.update_of_ne huy] at hcu
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huy, huφ⟩, hcu⟩)

/-- Substituting `d` for `x` after `Function.update σ x (.var x)` coincides with
`Function.update σ x d` whenever `x` does not occur free in `σ v` for any `v ∈ φ.fv` with
`v ≠ x`. -/
theorem sub_substVars_update_var {φ : Formula sig} {σ : VarName → Term sig} {x : VarName}
    (d : Term sig) (hσ : ∀ v ∈ φ.fv, v ≠ x → x ∉ (σ v).fv) :
    (φ.substVars (Function.update σ x (.var x))).sub (.var x) d =
      φ.substVars (Function.update σ x d) := by
  induction φ generalizing σ with
  | top => rfl
  | atom _ _ =>
    simp only [substVars_atom, sub_atom, atom.injEq, heq_eq_eq, true_and]
    exact funext fun i ↦ Term.sub_substVars_update_var d fun v hv hvx ↦
      hσ v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩) hvx
  | conj _ _ ihφ ihψ =>
    simp [ihφ fun v hv hvx ↦ hσ v (Finset.mem_union_left _ hv) hvx,
      ihψ fun v hv hvx ↦ hσ v (Finset.mem_union_right _ hv) hvx]
  | diam _ ih => simp [ih hσ]
  | all y _ ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [substVars_all, sub_all_var_of_ne hxy,
        Function.update_comm hxy (.var x) (.var y) σ,
        Function.update_comm hxy d (.var y) σ, all.injEq, true_and]
      refine ih fun v hv hvx ↦ ?_
      by_cases hvy : v = y
      · subst hvy; simp [hxy]
      · simpa [Function.update_of_ne hvy] using hσ v (Finset.mem_erase.mpr ⟨hvy, hv⟩) hvx

end SimultaneousSubstitution

/-! ### Finite set of subformulas `Formula.subformulas` -/

section Subformulas

variable {sig : Signature}

/-- Finite set of syntactic subformulas of `φ` (including `φ` itself). -/
def subformulas : Formula sig → Finset (Formula sig)
  | .top => {.top}
  | .atom P ts => {.atom P ts}
  | .conj φ ψ => insert (.conj φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .diam φ => insert (.diam φ) φ.subformulas
  | .all x φ => insert (.all x φ) φ.subformulas

theorem subformulas_def (φ : Formula sig) :
    φ.subformulas =
      match φ with
      | .top => {.top} | .atom P ts => {.atom P ts}
      | .conj φ₁ φ₂ => insert (.conj φ₁ φ₂) (φ₁.subformulas ∪ φ₂.subformulas)
      | .diam φ₁ => insert (.diam φ₁) φ₁.subformulas
      | .all x φ₁ => insert (.all x φ₁) φ₁.subformulas := by
  cases φ <;> rfl

@[simp, grind =] theorem subformulas_top : (top : Formula sig).subformulas = {top} := rfl
@[simp, grind =]
theorem subformulas_atom (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).subformulas = {atom P ts} := rfl
@[simp, grind =]
theorem subformulas_conj (φ ψ : Formula sig) :
    (conj φ ψ).subformulas = insert (conj φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp, grind =]
theorem subformulas_diam (φ : Formula sig) :
    (diam φ).subformulas = insert (diam φ) φ.subformulas := rfl
@[simp, grind =]
theorem subformulas_all (x : VarName) (φ : Formula sig) :
    (all x φ).subformulas = insert (all x φ) φ.subformulas := rfl

/-- Every formula belongs to its own subformula set. -/
@[simp, grind .]
theorem self_mem_subformulas (φ : Formula sig) : φ ∈ φ.subformulas := by cases φ <;> simp

/-- The left conjunct `φ` is a subformula of `φ ∧ ψ`. -/
@[grind .]
theorem conj_left_mem_subformulas (φ ψ : Formula sig) : φ ∈ (conj φ ψ).subformulas :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subformulas φ))

/-- The right conjunct `ψ` is a subformula of `φ ∧ ψ`. -/
@[grind .]
theorem conj_right_mem_subformulas (φ ψ : Formula sig) : ψ ∈ (conj φ ψ).subformulas :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subformulas ψ))

/-- The body `φ` is a subformula of `◇φ`. -/
@[grind .]
theorem mem_subformulas_diam (φ : Formula sig) : φ ∈ (diam φ).subformulas :=
  Finset.mem_insert_of_mem (self_mem_subformulas φ)

/-- The body `φ` is a subformula of `∀ x, φ`. -/
@[grind .]
theorem mem_subformulas_all (x : VarName) (φ : Formula sig) : φ ∈ (all x φ).subformulas :=
  Finset.mem_insert_of_mem (self_mem_subformulas φ)

private lemma mem_subformulas_rec (P : Formula sig → Prop) {φ ψ : Formula sig} (hrefl : P ψ)
    (hconjL : ∀ φ₁ φ₂, P φ₁ → P (conj φ₁ φ₂)) (hconjR : ∀ φ₁ φ₂, P φ₂ → P (conj φ₁ φ₂))
    (hdiam : ∀ φ₁, P φ₁ → P (diam φ₁)) (hall : ∀ x φ₁, P φ₁ → P (all x φ₁))
    (h : ψ ∈ φ.subformulas) : P φ := by
  induction φ with
  | top | atom _ _ =>
    simp only [subformulas_top, subformulas_atom, Finset.mem_singleton] at h
    exact h ▸ hrefl
  | conj φ₁ φ₂ ih₁ ih₂ =>
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact hrefl
    · exact (Finset.mem_union.mp h').elim (fun hl ↦ hconjL φ₁ φ₂ (ih₁ hl))
        (fun hr ↦ hconjR φ₁ φ₂ (ih₂ hr))
  | diam φ₁ ih =>
    exact (Finset.mem_insert.mp h).elim (fun h₀ ↦ h₀ ▸ hrefl) (fun h' ↦ hdiam φ₁ (ih h'))
  | all x φ₁ ih =>
    exact (Finset.mem_insert.mp h).elim (fun h₀ ↦ h₀ ▸ hrefl) (fun h' ↦ hall x φ₁ (ih h'))

/-- Subformula membership is transitive. -/
theorem subformulas_trans {φ ψ χ : Formula sig}
    (h₁ : ψ ∈ φ.subformulas) (h₂ : χ ∈ ψ.subformulas) : χ ∈ φ.subformulas :=
  mem_subformulas_rec (fun θ ↦ χ ∈ θ.subformulas) h₂
    (fun _ _ ih ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ ih))
    (fun _ _ ih ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ ih))
    (fun _ ih ↦ Finset.mem_insert_of_mem ih)
    (fun _ _ ih ↦ Finset.mem_insert_of_mem ih) h₁

/-- Bound variables of any subformula `ψ ∈ φ.subformulas` are contained in `φ.boundVars`. -/
theorem boundVars_subset_of_mem_subformulas {φ ψ : Formula sig} (h : ψ ∈ φ.subformulas) :
    ψ.boundVars ⊆ φ.boundVars :=
  mem_subformulas_rec (fun θ ↦ ψ.boundVars ⊆ θ.boundVars) Finset.Subset.rfl
    (fun _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ ih ↦ ih)
    (fun x φ₁ ih ↦ ih.trans (Finset.subset_insert x φ₁.boundVars)) h

/-- All variables of any subformula `ψ ∈ φ.subformulas` are contained in `φ.allVars`. -/
theorem allVars_subset_of_mem_subformulas {φ ψ : Formula sig} (h : ψ ∈ φ.subformulas) :
    ψ.allVars ⊆ φ.allVars :=
  mem_subformulas_rec (fun θ ↦ ψ.allVars ⊆ θ.allVars) Finset.Subset.rfl
    (fun _ _ ih ↦ by rw [allVars_conj]; exact ih.trans Finset.subset_union_left)
    (fun _ _ ih ↦ by rw [allVars_conj]; exact ih.trans Finset.subset_union_right)
    (fun _ ih ↦ ih)
    (fun x φ₁ ih ↦ by rw [allVars_all]; exact ih.trans (Finset.subset_insert x φ₁.allVars)) h

/-- Constants of any subformula `ψ ∈ φ.subformulas` are contained in `φ.consts`. -/
theorem consts_subset_of_mem_subformulas {φ ψ : Formula sig} (h : ψ ∈ φ.subformulas) :
    ψ.consts ⊆ φ.consts :=
  mem_subformulas_rec (fun θ ↦ ψ.consts ⊆ θ.consts) Finset.Subset.rfl
    (fun _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ ih ↦ ih) (fun _ _ ih ↦ ih) h

/-- Modal depth of any subformula `ψ ∈ φ.subformulas` is at most `φ.modalDepth`. -/
theorem modalDepth_le_of_mem_subformulas {φ ψ : Formula sig} (h : ψ ∈ φ.subformulas) :
    ψ.modalDepth ≤ φ.modalDepth :=
  mem_subformulas_rec (fun θ ↦ ψ.modalDepth ≤ θ.modalDepth) (Nat.le_refl _)
    (fun _ _ ih ↦ le_max_of_le_left ih)
    (fun _ _ ih ↦ le_max_of_le_right ih)
    (fun _ ih ↦ Nat.le_succ_of_le ih) (fun _ _ ih ↦ ih) h

end Subformulas

end Formula

/-! ### Concrete binder-capture benchmark examples -/

/-- Relational signature with no constants and a single binary relation symbol `S`. -/
@[reducible]
def binaryPredSig : Signature where
  Consts := Empty
  Preds := Unit
  arity _ := 2

/-- Unguarded substitution $(\forall y\, S(x, y))[x \leftarrow y]$ with `x ≠ y` captures the free
variable `y` under the binder `∀ y`, yielding $\forall y\, S(y, y)$. -/
theorem binaryPred_capture_sub {x y : VarName} (hne : x ≠ y) :
    ((Formula.all y (.atom () ![.var x, .var y]) : Formula binaryPredSig)).sub (.var x) (.var y) =
      .all y (.atom () ![.var y, .var y]) := by
  simp only [Formula.sub_all_var_of_ne hne, Formula.sub_atom, Formula.all.injEq,
    Formula.atom.injEq, heq_eq_eq, true_and]
  funext ⟨k, hk⟩; rcases k with _ | _ | k <;> [simp; simp [Term.sub_def]; omega]

/-- For `x ≠ y`, the term `y` is not free for `x` in $\forall y\, S(x, y)$, witnessing binder
capture. -/
theorem binaryPred_not_freeFor_capture {x y : VarName} (hne : x ≠ y) :
    ¬ ((Formula.all y (.atom () ![.var x, .var y]) : Formula binaryPredSig)).FreeFor
      x (.var y) := by
  rw [Formula.freeFor_all]
  rintro (hnotfv | ⟨_, hnoty⟩)
  · exact hnotfv
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp⟩⟩)
  · exact hnoty (by simp)

/-- After renaming the bound variable to a fresh `z ≠ y`, the term `y` becomes free for `x` in
$\forall z\, S(x, z)$. -/
theorem binaryPred_freeFor_renamed {z y : VarName} (hzy : z ≠ y) (x : VarName) :
    ((Formula.all z (.atom () ![.var x, .var z]) : Formula binaryPredSig)).FreeFor x (.var y) :=
  Formula.freeFor_var_of_not_mem_boundVars (by simp [Ne.symm hzy]) x

/-- When the renamed binder `z` also avoids `x` (`z ≠ x`), substituting `y` for `x` in
$\forall z\, S(x, z)$ yields the capture-free formula $\forall z\, S(y, z)$. -/
theorem binaryPred_renamed_sub {x z : VarName} (hzx : z ≠ x) (y : VarName) :
    ((Formula.all z (.atom () ![.var x, .var z]) : Formula binaryPredSig)).sub (.var x) (.var y) =
      .all z (.atom () ![.var y, .var z]) := by
  simp only [Formula.sub_all_var_of_ne hzx.symm, Formula.sub_atom, Formula.all.injEq,
    Formula.atom.injEq, heq_eq_eq, true_and]
  funext ⟨k, hk⟩
  rcases k with _ | _ | k <;> [simp; simp [Term.sub_of_ne (fun h ↦ hzx (Term.var.inj h))]; omega]

end Papers.arxiv_2206_03358
