module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.ModelTheory.Syntax

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# Syntax of the Base System and Inductive Definitions

This file formalizes the first-order syntax of the base system `ℬ`, inductive definition sets,
sequents, and the concrete unary inductive predicates `TeF` and `FsT`.

## Main declarations

- `Papers.«arxiv-2203.05791».InductiveSignature`: a first-order signature partitioned into function
  symbols, ordinary predicate symbols, and inductive predicate symbols, with canonical conversion
  `InductiveSignature.toLanguage` to `FirstOrder.Language`.
- `Papers.«arxiv-2203.05791».BaseFormula`: atomic formulas of the base system `ℬ` (equations and
  predicate applications), with canonical injection `BaseFormula.toFOFormula` into
  `FirstOrder.Language.Formula`.
- `Papers.«arxiv-2203.05791».ProductionFor`, `Papers.«arxiv-2203.05791».IndDefSet`: Martin-Löf
  style productions and finite inductive definition sets.
- `Papers.«arxiv-2203.05791».Sequent`: pairs `Γ ⊢ Δ` of finite sets of formulas.
- `Papers.«arxiv-2203.05791».counterexSig`, `Papers.«arxiv-2203.05791».counterexIndDefs`: the
  unary-predicate signature `{s, e, n; TeF, FsT}` and its inductive definition set.

## Source correspondence

- `syntax.tex` (`sec:syntax`, `ex:TeF_def`), `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-- A first-order signature with function symbols, ordinary predicate symbols, and inductive
predicate symbols. -/
structure InductiveSignature where
  /-- Function symbols of each arity `n`. -/
  Functions : ℕ → Type
  /-- Ordinary predicate symbols of each arity `n`. -/
  OrdPred : ℕ → Type
  /-- Inductive predicate symbols of each arity `n`. -/
  IndPred : ℕ → Type

namespace InductiveSignature

/-- The underlying `FirstOrder.Language` whose relation symbols are the disjoint union of ordinary
and inductive predicate symbols. -/
@[expose]
def toLanguage (S : InductiveSignature) : FirstOrder.Language.{0, 0} where
  Functions := S.Functions
  Relations n := S.OrdPred n ⊕ S.IndPred n

/-- A signature restricts all predicate symbols to unary predicates when every predicate of arity
different from `1` is empty. -/
def IsUnaryPredicates (S : InductiveSignature) : Prop :=
  ∀ n, n ≠ 1 → IsEmpty (S.OrdPred n) ∧ IsEmpty (S.IndPred n)

theorem isUnaryPredicates_def (S : InductiveSignature) :
    S.IsUnaryPredicates ↔ ∀ n, n ≠ 1 → IsEmpty (S.OrdPred n) ∧ IsEmpty (S.IndPred n) := by
  rfl

/-- A signature has finitely many predicate symbols when both the total type of ordinary predicate
symbols and the total type of inductive predicate symbols are finite (matching `syntax.tex`, which
also ensures finitely many total productions in any `IndDefSet S`). -/
def HasFinitePredicates (S : InductiveSignature) : Prop :=
  Finite (Σ n, S.OrdPred n) ∧ Finite (Σ n, S.IndPred n)

theorem hasFinitePredicates_def (S : InductiveSignature) :
    S.HasFinitePredicates ↔ Finite (Σ n, S.OrdPred n) ∧ Finite (Σ n, S.IndPred n) := by
  rfl

end InductiveSignature

/-- The set of free variables occurring in a first-order term. -/
def termVars {L : FirstOrder.Language} {α : Type*} : L.Term α → Set α
  | .var a => {a}
  | .func _ ts => ⋃ i, termVars (ts i)

@[simp]
theorem termVars_var {L : FirstOrder.Language} {α : Type*} (a : α) :
    termVars (L := L) (.var a) = {a} := by
  rfl

@[simp]
theorem termVars_func {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    termVars (.func f ts) = ⋃ i, termVars (ts i) := by
  rfl

theorem termVars_finite {L : FirstOrder.Language} {α : Type*} (t : L.Term α) :
    (termVars t).Finite := by
  induction t with
  | var a => exact Set.finite_singleton a
  | func _ _ ih => exact Set.finite_iUnion ih

theorem term_subst_id {L : FirstOrder.Language} {α : Type*} (t : L.Term α) :
    t.subst Language.Term.var = t := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

theorem term_subst_comp {L : FirstOrder.Language} {α β γ : Type*}
    (t : L.Term α) (θ₁ : α → L.Term β) (θ₂ : β → L.Term γ) :
    (t.subst θ₁).subst θ₂ = t.subst (fun a ↦ (θ₁ a).subst θ₂) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

theorem term_subst_congr {L : FirstOrder.Language} {α β : Type*}
    {t : L.Term α} {θ₁ θ₂ : α → L.Term β}
    (h : ∀ a ∈ termVars t, θ₁ a = θ₂ a) :
    t.subst θ₁ = t.subst θ₂ := by
  induction t with
  | var a => exact h a (Set.mem_singleton a)
  | func f ts ih =>
    simp only [Language.Term.subst]
    congr 1
    funext i
    exact ih i fun a ha ↦ h a (Set.mem_iUnion.mpr ⟨i, ha⟩)

theorem term_subst_relabel {L : FirstOrder.Language} {α β γ : Type*}
    (t : L.Term α) (g : α → β) (θ : β → L.Term γ) :
    (t.relabel g).subst θ = t.subst (θ ∘ g) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

theorem term_relabel_subst {L : FirstOrder.Language} {α β γ : Type*}
    (t : L.Term α) (θ : α → L.Term β) (g : β → γ) :
    (t.subst θ).relabel g = t.subst (fun a ↦ (θ a).relabel g) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Simultaneous substitution `[x := t, y := u]` on `ℕ`-indexed variables. -/
def swapSubst {L : FirstOrder.Language} (x y : ℕ) (t u : L.Term ℕ) : ℕ → L.Term ℕ :=
  fun z ↦ if z = x then t else if z = y then u else .var z

@[simp]
theorem swapSubst_apply {L : FirstOrder.Language} (x y : ℕ) (t u : L.Term ℕ) (z : ℕ) :
    swapSubst x y t u z = if z = x then t else if z = y then u else .var z := by
  rfl

/-- Atomic formulas of the base system `ℬ`: equations `t₁ = t₂`, ordinary predicate applications
`Q(t₁, ..., tₙ)`, and inductive predicate applications `P(t₁, ..., tₙ)`. -/
inductive BaseFormula (S : InductiveSignature) (α : Type*) : Type _
  | eq (t₁ t₂ : S.toLanguage.Term α)
  | ordPred {n : ℕ} (Q : S.OrdPred n) (ts : Fin n → S.toLanguage.Term α)
  | indPred {n : ℕ} (P : S.IndPred n) (ts : Fin n → S.toLanguage.Term α)

namespace BaseFormula

variable {S : InductiveSignature} {α β γ : Type*}

/-- Simultaneous substitution of terms for variables in a base formula. -/
def subst (θ : α → S.toLanguage.Term β) : BaseFormula S α → BaseFormula S β
  | .eq t₁ t₂ => .eq (t₁.subst θ) (t₂.subst θ)
  | .ordPred Q ts => .ordPred Q fun i ↦ (ts i).subst θ
  | .indPred P ts => .indPred P fun i ↦ (ts i).subst θ

@[simp]
theorem subst_eq (θ : α → S.toLanguage.Term β) (t₁ t₂ : S.toLanguage.Term α) :
    (BaseFormula.eq t₁ t₂).subst θ = .eq (t₁.subst θ) (t₂.subst θ) := by
  rfl

@[simp]
theorem subst_ordPred (θ : α → S.toLanguage.Term β) {n : ℕ}
    (Q : S.OrdPred n) (ts : Fin n → S.toLanguage.Term α) :
    (BaseFormula.ordPred Q ts).subst θ = .ordPred Q fun i ↦ (ts i).subst θ := by
  rfl

@[simp]
theorem subst_indPred (θ : α → S.toLanguage.Term β) {n : ℕ}
    (P : S.IndPred n) (ts : Fin n → S.toLanguage.Term α) :
    (BaseFormula.indPred P ts).subst θ = .indPred P fun i ↦ (ts i).subst θ := by
  rfl

theorem subst_id (φ : BaseFormula S α) : φ.subst Language.Term.var = φ := by
  cases φ with
  | eq t₁ t₂ => simp [term_subst_id]
  | ordPred Q ts => simp [term_subst_id]
  | indPred P ts => simp [term_subst_id]

theorem subst_comp (φ : BaseFormula S α) (θ₁ : α → S.toLanguage.Term β)
    (θ₂ : β → S.toLanguage.Term γ) :
    (φ.subst θ₁).subst θ₂ = φ.subst (fun a ↦ (θ₁ a).subst θ₂) := by
  cases φ with
  | eq t₁ t₂ => simp [term_subst_comp]
  | ordPred Q ts => simp [term_subst_comp]
  | indPred P ts => simp [term_subst_comp]

/-- The set of free variables occurring in a base formula. -/
def freeVars : BaseFormula S α → Set α
  | .eq t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .ordPred _ ts => ⋃ i, termVars (ts i)
  | .indPred _ ts => ⋃ i, termVars (ts i)

@[simp]
theorem freeVars_eq (t₁ t₂ : S.toLanguage.Term α) :
    (BaseFormula.eq t₁ t₂).freeVars = termVars t₁ ∪ termVars t₂ := by
  rfl

@[simp]
theorem freeVars_ordPred {n : ℕ} (Q : S.OrdPred n) (ts : Fin n → S.toLanguage.Term α) :
    (BaseFormula.ordPred Q ts).freeVars = ⋃ i, termVars (ts i) := by
  rfl

@[simp]
theorem freeVars_indPred {n : ℕ} (P : S.IndPred n) (ts : Fin n → S.toLanguage.Term α) :
    (BaseFormula.indPred P ts).freeVars = ⋃ i, termVars (ts i) := by
  rfl

theorem freeVars_finite (φ : BaseFormula S α) : φ.freeVars.Finite := by
  cases φ with
  | eq t₁ t₂ => exact (termVars_finite t₁).union (termVars_finite t₂)
  | ordPred _ ts => exact Set.finite_iUnion fun i ↦ termVars_finite (ts i)
  | indPred _ ts => exact Set.finite_iUnion fun i ↦ termVars_finite (ts i)

theorem subst_congr {φ : BaseFormula S α} {θ₁ θ₂ : α → S.toLanguage.Term β}
    (h : ∀ a ∈ φ.freeVars, θ₁ a = θ₂ a) :
    φ.subst θ₁ = φ.subst θ₂ := by
  cases φ with
  | eq t₁ t₂ =>
    simp only [subst_eq, eq.injEq]
    exact ⟨term_subst_congr fun a ha ↦ h a (Or.inl ha),
      term_subst_congr fun a ha ↦ h a (Or.inr ha)⟩
  | ordPred Q ts =>
    simp only [subst_ordPred]
    congr 1
    funext i
    exact term_subst_congr fun a ha ↦ h a (Set.mem_iUnion.mpr ⟨i, ha⟩)
  | indPred P ts =>
    simp only [subst_indPred]
    congr 1
    funext i
    exact term_subst_congr fun a ha ↦ h a (Set.mem_iUnion.mpr ⟨i, ha⟩)

/-- Predicate stating that a base formula is an application of an inductive predicate symbol. -/
def isIndPred : BaseFormula S α → Prop
  | .indPred _ _ => True
  | _ => False

@[simp]
theorem isIndPred_eq (t₁ t₂ : S.toLanguage.Term α) : ¬(BaseFormula.eq t₁ t₂).isIndPred := by
  exact not_false

@[simp]
theorem isIndPred_ordPred {n : ℕ} (Q : S.OrdPred n) (ts : Fin n → S.toLanguage.Term α) :
    ¬(BaseFormula.ordPred Q ts).isIndPred := by
  exact not_false

@[simp]
theorem isIndPred_indPred {n : ℕ} (P : S.IndPred n) (ts : Fin n → S.toLanguage.Term α) :
    (BaseFormula.indPred P ts).isIndPred := by
  exact trivial

/-- Canonical embedding of a base formula into `FirstOrder.Language.Formula`. -/
def toFOFormula : BaseFormula S α → S.toLanguage.Formula α
  | .eq t₁ t₂ => Language.Term.equal t₁ t₂
  | .ordPred Q ts => Language.Relations.formula (Sum.inl Q) ts
  | .indPred P ts => Language.Relations.formula (Sum.inr P) ts

@[simp]
theorem toFOFormula_eq (t₁ t₂ : S.toLanguage.Term α) :
    (BaseFormula.eq t₁ t₂).toFOFormula = Language.Term.equal t₁ t₂ := by
  rfl

@[simp]
theorem toFOFormula_ordPred {n : ℕ} (Q : S.OrdPred n) (ts : Fin n → S.toLanguage.Term α) :
    (BaseFormula.ordPred Q ts).toFOFormula = Language.Relations.formula (Sum.inl Q) ts := by
  rfl

@[simp]
theorem toFOFormula_indPred {n : ℕ} (P : S.IndPred n) (ts : Fin n → S.toLanguage.Term α) :
    (BaseFormula.indPred P ts).toFOFormula = Language.Relations.formula (Sum.inr P) ts := by
  rfl

private theorem term_relabel_inl_injective {L : FirstOrder.Language} {α : Type*} :
    Function.Injective (Language.Term.relabel (Sum.inl : α → α ⊕ Fin 0) :
      L.Term α → L.Term (α ⊕ Fin 0)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var a =>
    cases t₂ with
    | var b =>
      simp only [Language.Term.relabel, Language.Term.var.injEq, Sum.inl.injEq] at h
      rw [h]
    | func => simp at h
  | func f ts ih =>
    cases t₂ with
    | var => simp at h
    | func g us =>
      simp only [Language.Term.relabel, Language.Term.func.injEq] at h
      rcases h with ⟨rfl, rfl, hts⟩
      simp only [heq_eq_eq] at hts
      congr 1
      funext i
      exact ih i (congr_fun hts i)

theorem toFOFormula_injective : Function.Injective (toFOFormula (S := S) (α := α)) := by
  intro φ₁ φ₂ h
  cases φ₁ <;> cases φ₂ <;> simp only [toFOFormula, Language.Term.equal, Language.Term.bdEqual,
    Language.Relations.formula, Language.Relations.boundedFormula, reduceCtorEq] at h
  · injection h with _ h₁ h₂
    exact congrArg₂ BaseFormula.eq (term_relabel_inl_injective h₁) (term_relabel_inl_injective h₂)
  · injection h with _ hl hR hts
    subst hl
    cases eq_of_heq hR
    congr 1
    funext i
    exact term_relabel_inl_injective (congr_fun (eq_of_heq hts) i)
  · injection h with _ hl hR _
    subst hl
    cases eq_of_heq hR
  · injection h with _ hl hR _
    subst hl
    cases eq_of_heq hR
  · injection h with _ hl hR hts
    subst hl
    cases eq_of_heq hR
    congr 1
    funext i
    exact term_relabel_inl_injective (congr_fun (eq_of_heq hts) i)

theorem toFOFormula_subst (φ : BaseFormula S α) (θ : α → S.toLanguage.Term β) :
    (φ.subst θ).toFOFormula = φ.toFOFormula.subst θ := by
  cases φ with
  | eq t₁ t₂ =>
    simp only [subst_eq, toFOFormula_eq, Language.Term.equal, Language.Term.bdEqual,
      Language.BoundedFormula.subst, Language.BoundedFormula.mapTermRel]
    congr 1 <;> rw [term_subst_relabel, term_relabel_subst] <;> rfl
  | ordPred Q ts =>
    simp only [subst_ordPred, toFOFormula_ordPred, Language.Relations.formula,
      Language.Relations.boundedFormula, Language.BoundedFormula.subst,
      Language.BoundedFormula.mapTermRel]
    congr 1
    funext i
    rw [term_subst_relabel, term_relabel_subst]
    rfl
  | indPred P ts =>
    simp only [subst_indPred, toFOFormula_indPred, Language.Relations.formula,
      Language.Relations.boundedFormula, Language.BoundedFormula.subst,
      Language.BoundedFormula.mapTermRel]
    congr 1
    funext i
    rw [term_subst_relabel, term_relabel_subst]
    rfl

end BaseFormula

/-- A Martin-Löf style production for an inductive predicate of arity `n`. -/
structure ProductionFor (S : InductiveSignature) (n : ℕ) where
  /-- Number of schematic variables `x₀, ..., x_{k-1}` occurring in the production. -/
  numVars : ℕ
  /-- Ordinary predicate assumptions `Q_1(u_1(x)), ..., Q_h(u_h(x))`. -/
  ordAssumptions : List (Σ m, S.OrdPred m × (Fin m → S.toLanguage.Term (Fin numVars)))
  /-- Inductive predicate assumptions `P_{j_1}(t_1(x)), ..., P_{j_m}(t_m(x))`. -/
  indAssumptions : List (Σ m, S.IndPred m × (Fin m → S.toLanguage.Term (Fin numVars)))
  /-- Term arguments `t(x)` in the conclusion `P_i(t(x))`. -/
  headArgs : Fin n → S.toLanguage.Term (Fin numVars)

namespace ProductionFor

variable {S : InductiveSignature} {n : ℕ}

/-- The list of instantiated ordinary assumptions for a term assignment `u`. -/
def instOrdAssumptions (p : ProductionFor S n)
    (u : Fin p.numVars → S.toLanguage.Term ℕ) : List (BaseFormula S ℕ) :=
  p.ordAssumptions.map fun ⟨_, Q, ts⟩ ↦ .ordPred Q fun j ↦ (ts j).subst u

/-- The list of instantiated inductive assumptions for a term assignment `u`. -/
def instIndAssumptions (p : ProductionFor S n)
    (u : Fin p.numVars → S.toLanguage.Term ℕ) : List (BaseFormula S ℕ) :=
  p.indAssumptions.map fun ⟨_, P, ts⟩ ↦ .indPred P fun j ↦ (ts j).subst u

/-- All instantiated assumptions (ordinary followed by inductive) for a term assignment `u`. -/
def instAssumptions (p : ProductionFor S n)
    (u : Fin p.numVars → S.toLanguage.Term ℕ) : List (BaseFormula S ℕ) :=
  p.instOrdAssumptions u ++ p.instIndAssumptions u

/-- The instantiated head argument tuple `t(u)`. -/
def instHeadArgs (p : ProductionFor S n)
    (u : Fin p.numVars → S.toLanguage.Term ℕ) : Fin n → S.toLanguage.Term ℕ :=
  fun j ↦ (p.headArgs j).subst u

/-- The equality formulas `u_j = t_j(y)` generated by a case distinction. -/
def caseEqualities (p : ProductionFor S n)
    (u : Fin n → S.toLanguage.Term ℕ) (y : Fin p.numVars → ℕ) : List (BaseFormula S ℕ) :=
  List.ofFn fun j : Fin n ↦ .eq (u j) ((p.headArgs j).subst (Language.Term.var ∘ y))

/-- The case-descendant formulas `P_{j_s}(t_s(y))` generated by a case distinction. -/
def caseDescendants (p : ProductionFor S n)
    (y : Fin p.numVars → ℕ) : List (BaseFormula S ℕ) :=
  p.instIndAssumptions (Language.Term.var ∘ y)

theorem instOrdAssumptions_def (p : ProductionFor S n)
    (u : Fin p.numVars → S.toLanguage.Term ℕ) :
    p.instOrdAssumptions u =
      p.ordAssumptions.map fun ⟨_, Q, ts⟩ ↦ .ordPred Q fun j ↦ (ts j).subst u := by
  rfl

theorem instIndAssumptions_def (p : ProductionFor S n)
    (u : Fin p.numVars → S.toLanguage.Term ℕ) :
    p.instIndAssumptions u =
      p.indAssumptions.map fun ⟨_, P, ts⟩ ↦ .indPred P fun j ↦ (ts j).subst u := by
  rfl

@[simp]
theorem instAssumptions_eq (p : ProductionFor S n) (u : Fin p.numVars → S.toLanguage.Term ℕ) :
    p.instAssumptions u = p.instOrdAssumptions u ++ p.instIndAssumptions u := by
  rfl

@[simp]
theorem instHeadArgs_apply (p : ProductionFor S n)
    (u : Fin p.numVars → S.toLanguage.Term ℕ) (j : Fin n) :
    p.instHeadArgs u j = (p.headArgs j).subst u := by
  rfl

theorem caseEqualities_def (p : ProductionFor S n)
    (u : Fin n → S.toLanguage.Term ℕ) (y : Fin p.numVars → ℕ) :
    p.caseEqualities u y =
      List.ofFn fun j : Fin n ↦ .eq (u j) ((p.headArgs j).subst (Language.Term.var ∘ y)) := by
  rfl

@[simp]
theorem caseDescendants_eq (p : ProductionFor S n) (y : Fin p.numVars → ℕ) :
    p.caseDescendants y = p.instIndAssumptions (Language.Term.var ∘ y) := by
  rfl

end ProductionFor

/-- An inductive definition set assigning a finite ordered list of productions to each inductive
predicate symbol. -/
structure IndDefSet (S : InductiveSignature) where
  /-- Productions for each inductive predicate `P`. -/
  prods : ∀ {n : ℕ}, S.IndPred n → List (ProductionFor S n)

/-- A sequent `Γ ⊢ Δ` is a pair of finite sets of formulas. -/
@[ext]
structure Sequent (Φ : Type*) where
  /-- The antecedent finite set `Γ`. -/
  ant : Set Φ
  /-- The succedent finite set `Δ`. -/
  suc : Set Φ
  /-- Finiteness of the antecedent `Γ`. -/
  ant_finite : ant.Finite
  /-- Finiteness of the succedent `Δ`. -/
  suc_finite : suc.Finite

namespace Sequent

variable {Φ Ψ : Type*}

/-- Image of a sequent under a formula map (e.g. substitution or embedding). -/
def map (f : Φ → Ψ) (S : Sequent Φ) : Sequent Ψ where
  ant := f '' S.ant
  suc := f '' S.suc
  ant_finite := S.ant_finite.image f
  suc_finite := S.suc_finite.image f

@[simp]
theorem map_ant (f : Φ → Ψ) (S : Sequent Φ) : (S.map f).ant = f '' S.ant := by
  rfl

@[simp]
theorem map_suc (f : Φ → Ψ) (S : Sequent Φ) : (S.map f).suc = f '' S.suc := by
  rfl

/-- Substitution applied to a base-system sequent `Γ[θ] ⊢ Δ[θ]`. -/
def subst {Sig : InductiveSignature} (θ : ℕ → Sig.toLanguage.Term ℕ)
    (S : Sequent (BaseFormula Sig ℕ)) : Sequent (BaseFormula Sig ℕ) :=
  S.map (BaseFormula.subst θ)

@[simp]
theorem subst_ant {Sig : InductiveSignature} (θ : ℕ → Sig.toLanguage.Term ℕ)
    (S : Sequent (BaseFormula Sig ℕ)) :
    (S.subst θ).ant = BaseFormula.subst θ '' S.ant := by
  rfl

@[simp]
theorem subst_suc {Sig : InductiveSignature} (θ : ℕ → Sig.toLanguage.Term ℕ)
    (S : Sequent (BaseFormula Sig ℕ)) :
    (S.subst θ).suc = BaseFormula.subst θ '' S.suc := by
  rfl

/-- Free variables of a set of base formulas. -/
def setFreeVars {Sig : InductiveSignature} (Γ : Set (BaseFormula Sig ℕ)) : Set ℕ :=
  ⋃ φ ∈ Γ, φ.freeVars

theorem setFreeVars_finite {Sig : InductiveSignature} {Γ : Set (BaseFormula Sig ℕ)}
    (hΓ : Γ.Finite) : (setFreeVars Γ).Finite :=
  hΓ.biUnion fun φ _ ↦ φ.freeVars_finite

/-- Free variables of a base sequent `Γ ⊢ Δ`. -/
def freeVars {Sig : InductiveSignature} (S : Sequent (BaseFormula Sig ℕ)) : Set ℕ :=
  setFreeVars S.ant ∪ setFreeVars S.suc

theorem freeVars_finite {Sig : InductiveSignature} (S : Sequent (BaseFormula Sig ℕ)) :
    S.freeVars.Finite :=
  (setFreeVars_finite S.ant_finite).union (setFreeVars_finite S.suc_finite)

theorem mem_setFreeVars {Sig : InductiveSignature} {Γ : Set (BaseFormula Sig ℕ)} {x : ℕ} :
    x ∈ setFreeVars Γ ↔ ∃ φ ∈ Γ, x ∈ φ.freeVars := by
  simp [setFreeVars]

theorem mem_freeVars {Sig : InductiveSignature} {S : Sequent (BaseFormula Sig ℕ)} {x : ℕ} :
    x ∈ S.freeVars ↔ (∃ φ ∈ S.ant, x ∈ φ.freeVars) ∨ (∃ φ ∈ S.suc, x ∈ φ.freeVars) := by
  simp [freeVars, setFreeVars]

end Sequent

/-! ### The Counterexample Signature `{s, e, n; TeF, FsT}` -/

/-- Constant symbols `s` (start) and `e` (end) of the counterexample signature. -/
inductive CounterexConst : Type
  | s
  | e
  deriving DecidableEq

/-- Function symbols of the counterexample signature: constants `s, e` and unary `n`. -/
abbrev CounterexFunc : ℕ → Type
  | 0 => CounterexConst
  | 1 => Unit
  | _ + 2 => Empty

/-- Unary inductive predicate symbols `TeF` ("to `e` from") and `FsT` ("from `s` to"). -/
inductive CounterexIndPred : Type
  | tef
  | fst
  deriving DecidableEq

/-- Inductive predicate family of the counterexample signature (unary only). -/
abbrev CounterexIndPredFamily : ℕ → Type
  | 1 => CounterexIndPred
  | _ => Empty

/-- The counterexample signature with constants `s, e`, unary function `n`, no ordinary predicates,
and unary inductive predicates `TeF` and `FsT`. -/
abbrev counterexSig : InductiveSignature where
  Functions := CounterexFunc
  OrdPred _ := Empty
  IndPred := CounterexIndPredFamily

theorem counterexSig_isUnaryPredicates : counterexSig.IsUnaryPredicates := by
  intro n hn
  refine ⟨⟨fun e ↦ e.elim⟩, ?_⟩
  cases n with
  | zero => exact ⟨fun e ↦ e.elim⟩
  | succ k =>
    cases k with
    | zero => exact (hn rfl).elim
    | succ _ => exact ⟨fun e ↦ e.elim⟩

theorem counterexSig_hasFinitePredicates : counterexSig.HasFinitePredicates := by
  refine ⟨?_, ?_⟩
  · exact Finite.of_injective (f := fun p : Σ n, counterexSig.OrdPred n ↦ (p.2.elim : Empty))
      (fun p ↦ p.2.elim)
  · refine Finite.of_injective
      (f := fun p : Σ n, counterexSig.IndPred n ↦
        match p with
        | ⟨1, .tef⟩ => (0 : Fin 2)
        | ⟨1, .fst⟩ => (1 : Fin 2)
        | ⟨0, e⟩ => e.elim
        | ⟨_ + 2, e⟩ => e.elim) ?_
    rintro ⟨n₁, p₁⟩ ⟨n₂, p₂⟩ h
    match n₁, p₁, n₂, p₂ with
    | 1, .tef, 1, .tef => rfl
    | 1, .fst, 1, .fst => rfl
    | 1, .tef, 1, .fst => simp at h
    | 1, .fst, 1, .tef => simp at h
    | 0, e, _, _ => exact e.elim
    | _ + 2, e, _, _ => exact e.elim
    | _, _, 0, e => exact e.elim
    | _, _, _ + 2, e => exact e.elim

/-- The constant term `s` in `counterexSig`. -/
@[expose]
def sTerm {α : Type*} : counterexSig.toLanguage.Term α :=
  Language.Term.func (l := 0) CounterexConst.s Fin.elim0

/-- The constant term `e` in `counterexSig`. -/
@[expose]
def eTerm {α : Type*} : counterexSig.toLanguage.Term α :=
  Language.Term.func (l := 0) CounterexConst.e Fin.elim0

/-- Application of the unary function symbol `n` to a term `t`. -/
@[expose]
def nTerm {α : Type*} (t : counterexSig.toLanguage.Term α) : counterexSig.toLanguage.Term α :=
  Language.Term.func (l := 1) () ![t]

/-- `k`-fold application `n^k t` of the unary function symbol `n`. -/
def nPow {α : Type*} : ℕ → counterexSig.toLanguage.Term α → counterexSig.toLanguage.Term α
  | 0, t => t
  | k + 1, t => nTerm (nPow k t)

@[simp]
theorem nPow_zero {α : Type*} (t : counterexSig.toLanguage.Term α) : nPow 0 t = t := by
  rfl

@[simp]
theorem nPow_succ {α : Type*} (k : ℕ) (t : counterexSig.toLanguage.Term α) :
    nPow (k + 1) t = nTerm (nPow k t) := by
  rfl

theorem nPow_add {α : Type*} (k l : ℕ) (t : counterexSig.toLanguage.Term α) :
    nPow (k + l) t = nPow k (nPow l t) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Nat.succ_add, ih]

theorem nPow_succ_right {α : Type*} (k : ℕ) (t : counterexSig.toLanguage.Term α) :
    nPow k (nTerm t) = nTerm (nPow k t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp]
theorem sTerm_subst {α β : Type*} (θ : α → counterexSig.toLanguage.Term β) :
    sTerm.subst θ = sTerm := by
  simp only [sTerm, Language.Term.subst]
  congr 1
  funext i
  exact i.elim0

@[simp]
theorem eTerm_subst {α β : Type*} (θ : α → counterexSig.toLanguage.Term β) :
    eTerm.subst θ = eTerm := by
  simp only [eTerm, Language.Term.subst]
  congr 1
  funext i
  exact i.elim0

@[simp]
theorem nTerm_subst {α β : Type*} (t : counterexSig.toLanguage.Term α)
    (θ : α → counterexSig.toLanguage.Term β) :
    (nTerm t).subst θ = nTerm (t.subst θ) := by
  simp only [nTerm, Language.Term.subst]
  congr 1
  funext i
  fin_cases i
  rfl

@[simp]
theorem nPow_subst {α β : Type*} (k : ℕ) (t : counterexSig.toLanguage.Term α)
    (θ : α → counterexSig.toLanguage.Term β) :
    (nPow k t).subst θ = nPow k (t.subst θ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp]
theorem termVars_sTerm {α : Type*} : termVars (sTerm (α := α)) = ∅ := by
  ext a
  simp [sTerm, termVars]

@[simp]
theorem termVars_eTerm {α : Type*} : termVars (eTerm (α := α)) = ∅ := by
  ext a
  simp [eTerm, termVars]

@[simp]
theorem termVars_nTerm {α : Type*} (t : counterexSig.toLanguage.Term α) :
    termVars (nTerm t) = termVars t := by
  ext a
  simp [nTerm, termVars]

@[simp]
theorem termVars_nPow {α : Type*} (k : ℕ) (t : counterexSig.toLanguage.Term α) :
    termVars (nPow k t) = termVars t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- The base formula `TeF(t)`. -/
def tefFormula {α : Type*} (t : counterexSig.toLanguage.Term α) : BaseFormula counterexSig α :=
  .indPred (n := 1) CounterexIndPred.tef ![t]

/-- The base formula `FsT(t)`. -/
def fstFormula {α : Type*} (t : counterexSig.toLanguage.Term α) : BaseFormula counterexSig α :=
  .indPred (n := 1) CounterexIndPred.fst ![t]

theorem tefFormula_def {α : Type*} (t : counterexSig.toLanguage.Term α) :
    tefFormula t = .indPred (n := 1) CounterexIndPred.tef ![t] := by
  rfl

theorem fstFormula_def {α : Type*} (t : counterexSig.toLanguage.Term α) :
    fstFormula t = .indPred (n := 1) CounterexIndPred.fst ![t] := by
  rfl

@[simp]
theorem tefFormula_subst {α β : Type*} (t : counterexSig.toLanguage.Term α)
    (θ : α → counterexSig.toLanguage.Term β) :
    (tefFormula t).subst θ = tefFormula (t.subst θ) := by
  change BaseFormula.indPred (n := 1) CounterexIndPred.tef (fun i ↦ (![t] i).subst θ) =
    BaseFormula.indPred (n := 1) CounterexIndPred.tef ![t.subst θ]
  congr 1
  funext i
  fin_cases i
  rfl

@[simp]
theorem fstFormula_subst {α β : Type*} (t : counterexSig.toLanguage.Term α)
    (θ : α → counterexSig.toLanguage.Term β) :
    (fstFormula t).subst θ = fstFormula (t.subst θ) := by
  change BaseFormula.indPred (n := 1) CounterexIndPred.fst (fun i ↦ (![t] i).subst θ) =
    BaseFormula.indPred (n := 1) CounterexIndPred.fst ![t.subst θ]
  congr 1
  funext i
  fin_cases i
  rfl

@[simp]
theorem tefFormula_freeVars {α : Type*} (t : counterexSig.toLanguage.Term α) :
    (tefFormula t).freeVars = termVars t := by
  ext a
  simp [tefFormula, BaseFormula.freeVars]

@[simp]
theorem fstFormula_freeVars {α : Type*} (t : counterexSig.toLanguage.Term α) :
    (fstFormula t).freeVars = termVars t := by
  ext a
  simp [fstFormula, BaseFormula.freeVars]

/-- Production `⊢ TeF(e)`. -/
@[expose]
def prodTeFBase : ProductionFor counterexSig 1 where
  numVars := 0
  ordAssumptions := []
  indAssumptions := []
  headArgs := ![eTerm]

/-- Production `TeF(n x) ⊢ TeF(x)`. -/
@[expose]
def prodTeFStep : ProductionFor counterexSig 1 where
  numVars := 1
  ordAssumptions := []
  indAssumptions := [⟨1, CounterexIndPred.tef, ![nTerm (.var 0)]⟩]
  headArgs := ![.var 0]

/-- Production `⊢ FsT(s)`. -/
@[expose]
def prodFsTBase : ProductionFor counterexSig 1 where
  numVars := 0
  ordAssumptions := []
  indAssumptions := []
  headArgs := ![sTerm]

/-- Production `FsT(x) ⊢ FsT(n x)`. -/
@[expose]
def prodFsTStep : ProductionFor counterexSig 1 where
  numVars := 1
  ordAssumptions := []
  indAssumptions := [⟨1, CounterexIndPred.fst, ![.var 0]⟩]
  headArgs := ![nTerm (.var 0)]

/-- The inductive definition set for `TeF` and `FsT`. -/
@[expose]
def counterexIndDefs : IndDefSet counterexSig where
  prods := fun {n} P ↦
    match n, P with
    | 1, CounterexIndPred.tef => [prodTeFBase, prodTeFStep]
    | 1, CounterexIndPred.fst => [prodFsTBase, prodFsTStep]

theorem sTerm_def {α : Type*} :
    sTerm (α := α) = Language.Term.func (l := 0) CounterexConst.s Fin.elim0 := by
  rfl

theorem eTerm_def {α : Type*} :
    eTerm (α := α) = Language.Term.func (l := 0) CounterexConst.e Fin.elim0 := by
  rfl

theorem nTerm_def {α : Type*} (t : counterexSig.toLanguage.Term α) :
    nTerm t = Language.Term.func (l := 1) () ![t] := by
  rfl

theorem prodTeFBase_def :
    prodTeFBase = ⟨0, [], [], ![eTerm]⟩ := by
  rfl

theorem prodTeFStep_def :
    prodTeFStep = ⟨1, [], [⟨1, CounterexIndPred.tef, ![nTerm (.var 0)]⟩], ![.var 0]⟩ := by
  rfl

theorem prodFsTBase_def :
    prodFsTBase = ⟨0, [], [], ![sTerm]⟩ := by
  rfl

theorem prodFsTStep_def :
    prodFsTStep = ⟨1, [], [⟨1, CounterexIndPred.fst, ![.var 0]⟩], ![nTerm (.var 0)]⟩ := by
  rfl

theorem counterexIndDefs_prods_tef :
    counterexIndDefs.prods (n := 1) CounterexIndPred.tef = [prodTeFBase, prodTeFStep] := by
  rfl

theorem counterexIndDefs_prods_fst :
    counterexIndDefs.prods (n := 1) CounterexIndPred.fst = [prodFsTBase, prodFsTStep] := by
  rfl

/-- The target counterexample sequent `TeF(s) ⊢ FsT(e)`. -/
def rootSequent : Sequent (BaseFormula counterexSig ℕ) where
  ant := {tefFormula sTerm}
  suc := {fstFormula eTerm}
  ant_finite := Set.finite_singleton _
  suc_finite := Set.finite_singleton _

@[simp]
theorem rootSequent_ant : rootSequent.ant = {tefFormula sTerm} := by
  rfl

@[simp]
theorem rootSequent_suc : rootSequent.suc = {fstFormula eTerm} := by
  rfl

end Papers.arxiv_2203_05791
