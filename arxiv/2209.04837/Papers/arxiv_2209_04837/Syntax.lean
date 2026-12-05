module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.Operator.Basic
public import CslibFrontier.Logics.SecondOrder.Existential
public import CslibFrontier.Logics.SecondOrder.Horn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card

/-!
# Syntax and Semantics of Second-Order Logic and Second-Order Horn Fragments

This module defines the syntactic and semantic foundations for the formalization of
Feng and Zhao, *The Complexity and Expressive Power of Second-Order Extended Logic*
(`arXiv:2209.04837`):

* Relational-and-constant vocabularies (`IsRelOrConst`), matching Section 2 of the paper.
* Full second-order logic `SOFormula` over a `FirstOrder.Language` with scoped relation variables
  reusing `Cslib.Logic.FO.Operator.RelVar` and `RelEnv`.
* Second-order Horn, revised Horn, and first-order-guarded Horn formulas
  (`SOHorn`, `SOHornStar`, `SOHornR`, `SOHornStarR`), matching Definition 1 (`def:SO-HORN`).
* Basic expressive-power relations (`ExpressibleIn`, `Sublogic`, `EquivLogic`) on finite
  structures and the immediate containment diagram of Section 3.

## Main definitions

* `Papers.arxiv_2209_04837.IsRelOrConst`: languages whose function symbols are all constants.
* `Papers.arxiv_2209_04837.SOFormula`: second-order formulas over `L` with relation context `Γ`.
* `Papers.arxiv_2209_04837.SOQuantifier`, `Papers.arxiv_2209_04837.evalPrefix`:
  second-order quantifier prefixes and their semantics.
* `Papers.arxiv_2209_04837.RelAtom`, `Papers.arxiv_2209_04837.RevisedAtom`,
  `Papers.arxiv_2209_04837.AtomFormula`, `Papers.arxiv_2209_04837.Literal`:
  atomic, universally-quantified revised, and literal building blocks.
* `Papers.arxiv_2209_04837.SOHornFormula`: second-order Horn formulas with syntactic predicates
  `IsHorn`, `IsHornStar`, `IsHornR`, `IsHornStarR`, and `IsExistential`.

## Main results

* `Papers.arxiv_2209_04837.SOHornFormula.realize_toSO`: faithful semantic embedding into
  `SOFormula`.
* `Papers.arxiv_2209_04837.soHorn_subset_soHornStar`,
  `Papers.arxiv_2209_04837.soHorn_subset_soHornR`,
  `Papers.arxiv_2209_04837.soHornStar_subset_soHornStarR`,
  `Papers.arxiv_2209_04837.soHornR_subset_soHornStarR`: the inclusion diagram of Section 3.

## References

* S. Feng and X. Zhao, *The Complexity and Expressive Power of Second-Order Extended Logic*,
  Studies in Logic 5 (2012), 11–34, `arXiv:2209.04837`.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Relational-and-constant vocabularies -/

/-- A first-order language whose function symbols all have arity `0` (constants), matching the
vocabularies of Section 2 (relation symbols and constant symbols). -/
class IsRelOrConst (L : Language.{u, v}) : Prop where
  /-- There are no function symbols of positive arity. -/
  empty_fun : ∀ n : ℕ, IsEmpty (L.Functions (n + 1))

/-- Every relational language has no positive-arity function symbols. -/
instance instIsRelOrConstOfIsRelational (L : Language.{u, v}) [L.IsRelational] :
    IsRelOrConst L where
  empty_fun _ := inferInstance

/-- Every term in a relational-and-constant language is either a variable or a constant. -/
theorem term_cases_of_isRelOrConst {L : Language.{u, v}} [IsRelOrConst L] {α : Type*}
    (t : L.Term α) : (∃ a : α, t = .var a) ∨ (∃ c : L.Constants, t = .func c Fin.elim0) := by
  cases t with
  | var a => exact .inl ⟨a, rfl⟩
  | func f ts =>
    rename_i n
    cases n with
    | zero =>
      refine .inr ⟨f, ?_⟩
      congr 1
      funext i
      exact i.elim0
    | succ m => exact (IsRelOrConst.empty_fun m).elim f

/-! ### Full second-order logic -/

/-- Second-order formulas over a first-order language `L`, with scoped relation variables whose
arities are recorded in `Γ` (head is the innermost bound relation) and free first-order variables
in `α`. -/
inductive SOFormula (L : Language.{u, v}) : List ℕ → Type → Type (max u v + 1)
  | ofFO {Γ α} : L.Formula α → SOFormula L Γ α
  | rel {Γ α k} : Operator.RelVar Γ k → (Fin k → L.Term α) → SOFormula L Γ α
  | neg {Γ α} : SOFormula L Γ α → SOFormula L Γ α
  | conj {Γ α} : SOFormula L Γ α → SOFormula L Γ α → SOFormula L Γ α
  | ex {Γ α} : SOFormula L Γ (Option α) → SOFormula L Γ α
  | exRel {Γ α} (k : ℕ) : SOFormula L (k :: Γ) α → SOFormula L Γ α

namespace SOFormula

variable {L : Language.{u, v}} {Γ : List ℕ} {α β : Type}

/-- Semantics of a second-order formula in an `L`-structure `M`. -/
@[expose]
def Realize {M : Type w} [L.Structure M] :
    {Γ : List ℕ} → {α : Type} → SOFormula L Γ α → Operator.RelEnv Γ M → (α → M) → Prop
  | _, _, .ofFO φ, _, v => φ.Realize v
  | _, _, .rel r args, ρ, v => (fun i => (args i).realize v) ∈ ρ r
  | _, _, .neg φ, ρ, v => ¬ φ.Realize ρ v
  | _, _, .conj φ ψ, ρ, v => φ.Realize ρ v ∧ ψ.Realize ρ v
  | _, _, .ex φ, ρ, v => ∃ x : M, φ.Realize ρ (Option.elim · x v)
  | _, _, .exRel k φ, ρ, v => ∃ R : Set (Fin k → M), φ.Realize (Operator.RelEnv.cons R ρ) v

/-- Derived disjunction. -/
@[expose]
def disj (φ ψ : SOFormula L Γ α) : SOFormula L Γ α :=
  .neg (.conj (.neg φ) (.neg ψ))

/-- Derived implication. -/
@[expose]
def imp (φ ψ : SOFormula L Γ α) : SOFormula L Γ α :=
  .neg (.conj φ (.neg ψ))

/-- Derived universal first-order quantifier. -/
@[expose]
def all (φ : SOFormula L Γ (Option α)) : SOFormula L Γ α :=
  .neg (.ex (.neg φ))

/-- Derived universal second-order quantifier. -/
@[expose]
def allRel (k : ℕ) (φ : SOFormula L (k :: Γ) α) : SOFormula L Γ α :=
  .neg (.exRel k (.neg φ))

/-- Truth constant. -/
@[expose]
def top : SOFormula L Γ α := .ofFO ⊤

/-- Falsity constant. -/
@[expose]
def bot : SOFormula L Γ α := .ofFO ⊥

/-- Conjunction of a list of second-order formulas. -/
@[expose]
def bigConj : List (SOFormula L Γ α) → SOFormula L Γ α
  | [] => top
  | φ :: fs => .conj φ (bigConj fs)

/-- Capture-avoiding relabeling of free first-order variables. -/
@[expose]
def relabel : {Γ : List ℕ} → {α β : Type} → (α → β) → SOFormula L Γ α → SOFormula L Γ β
  | _, _, _, f, .ofFO φ => .ofFO (φ.relabel f)
  | _, _, _, f, .rel r args => .rel r (fun i => (args i).relabel f)
  | _, _, _, f, .neg φ => .neg (φ.relabel f)
  | _, _, _, f, .conj φ ψ => .conj (φ.relabel f) (ψ.relabel f)
  | _, _, _, f, .ex φ => .ex (φ.relabel (Option.map f))
  | _, _, _, f, .exRel k φ => .exRel k (φ.relabel f)

/-- Bind a block of `n` universal first-order variables. -/
@[expose]
def alls : {Γ : List ℕ} → {α : Type} → (n : ℕ) → SOFormula L Γ (α ⊕ Fin n) → SOFormula L Γ α
  | _, _, 0, φ => φ.relabel (Sum.elim id Fin.elim0)
  | _, _, n + 1, φ =>
    all (alls n (φ.relabel (fun s => match s with
      | .inl a => .inl (some a)
      | .inr i => Fin.cases (.inl none) (fun j => .inr j) i)))

/-- Lift an arity-preserving relation-variable map under one additional binder. -/
@[expose]
def liftRelMap {Γ Δ : List ℕ} (m : ℕ)
    (f : ∀ {k}, Operator.RelVar Γ k → Operator.RelVar Δ k) :
    ∀ {k}, Operator.RelVar (m :: Γ) k → Operator.RelVar (m :: Δ) k
  | _, .here => .here
  | _, .there r => .there (f r)

/-- Rename relation variables along an arity-preserving map. -/
@[expose]
def mapRelVar : {Γ Δ : List ℕ} → {α : Type} →
    (∀ {m}, Operator.RelVar Γ m → Operator.RelVar Δ m) → SOFormula L Γ α → SOFormula L Δ α
  | _, _, _, _, .ofFO φ => .ofFO φ
  | _, _, _, f, .rel r args => .rel (f r) args
  | _, _, _, f, .neg φ => .neg (mapRelVar f φ)
  | _, _, _, f, .conj φ ψ => .conj (mapRelVar f φ) (mapRelVar f ψ)
  | _, _, _, f, .ex φ => .ex (mapRelVar f φ)
  | _, _, _, f, .exRel m φ => .exRel m (mapRelVar (liftRelMap m f) φ)

/-- Lift a formula to an extended relation context by weakening every relation variable. -/
@[expose]
def weakenRel (k : ℕ) (φ : SOFormula L Γ α) : SOFormula L (k :: Γ) α :=
  mapRelVar (fun {_} r => .there r) φ

theorem relabel_ofFO (f : α → β) (φ : L.Formula α) :
    (ofFO φ : SOFormula L Γ α).relabel f = .ofFO (φ.relabel f) := rfl

theorem relabel_rel (f : α → β) {k : ℕ} (r : Operator.RelVar Γ k)
    (args : Fin k → L.Term α) :
    (SOFormula.rel r args).relabel f = .rel r (fun i => (args i).relabel f) := rfl

theorem relabel_neg (f : α → β) (φ : SOFormula L Γ α) :
    (SOFormula.neg φ).relabel f = .neg (φ.relabel f) := rfl

theorem relabel_conj (f : α → β) (φ ψ : SOFormula L Γ α) :
    (SOFormula.conj φ ψ).relabel f = .conj (φ.relabel f) (ψ.relabel f) := rfl

theorem relabel_ex (f : α → β) (φ : SOFormula L Γ (Option α)) :
    (SOFormula.ex φ).relabel f = .ex (φ.relabel (Option.map f)) := rfl

theorem relabel_exRel (f : α → β) (k : ℕ) (φ : SOFormula L (k :: Γ) α) :
    (SOFormula.exRel k φ).relabel f = .exRel k (φ.relabel f) := rfl

@[simp]
theorem realize_ofFO {M : Type w} [L.Structure M] (φ : L.Formula α) (ρ : Operator.RelEnv Γ M)
    (v : α → M) : (ofFO φ).Realize ρ v ↔ φ.Realize v :=
  Iff.rfl

@[simp]
theorem realize_rel {M : Type w} [L.Structure M] {k : ℕ} (r : Operator.RelVar Γ k)
    (args : Fin k → L.Term α) (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (rel r args).Realize ρ v ↔ (fun i => (args i).realize v) ∈ ρ r :=
  Iff.rfl

@[simp]
theorem realize_neg {M : Type w} [L.Structure M] (φ : SOFormula L Γ α) (ρ : Operator.RelEnv Γ M)
    (v : α → M) : (neg φ).Realize ρ v ↔ ¬ φ.Realize ρ v :=
  Iff.rfl

@[simp]
theorem realize_conj {M : Type w} [L.Structure M] (φ ψ : SOFormula L Γ α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (conj φ ψ).Realize ρ v ↔ φ.Realize ρ v ∧ ψ.Realize ρ v :=
  Iff.rfl

@[simp]
theorem realize_ex {M : Type w} [L.Structure M] (φ : SOFormula L Γ (Option α))
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (ex φ).Realize ρ v ↔ ∃ x : M, φ.Realize ρ (Option.elim · x v) :=
  Iff.rfl

@[simp]
theorem realize_exRel {M : Type w} [L.Structure M] (k : ℕ) (φ : SOFormula L (k :: Γ) α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (exRel k φ).Realize ρ v ↔ ∃ R : Set (Fin k → M), φ.Realize (Operator.RelEnv.cons R ρ) v :=
  Iff.rfl

@[simp]
theorem realize_disj {M : Type w} [L.Structure M] (φ ψ : SOFormula L Γ α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (disj φ ψ).Realize ρ v ↔ φ.Realize ρ v ∨ ψ.Realize ρ v := by
  simp only [disj, realize_neg, realize_conj]
  tauto

@[simp]
theorem realize_imp {M : Type w} [L.Structure M] (φ ψ : SOFormula L Γ α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (imp φ ψ).Realize ρ v ↔ (φ.Realize ρ v → ψ.Realize ρ v) := by
  simp only [imp, realize_neg, realize_conj]
  tauto

@[simp]
theorem realize_all {M : Type w} [L.Structure M] (φ : SOFormula L Γ (Option α))
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (all φ).Realize ρ v ↔ ∀ x : M, φ.Realize ρ (Option.elim · x v) := by
  simp only [all, realize_neg, realize_ex, not_exists, not_not]

@[simp]
theorem realize_allRel {M : Type w} [L.Structure M] (k : ℕ) (φ : SOFormula L (k :: Γ) α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (allRel k φ).Realize ρ v ↔ ∀ R : Set (Fin k → M), φ.Realize (Operator.RelEnv.cons R ρ) v := by
  simp only [allRel, realize_neg, realize_exRel, not_exists, not_not]

@[simp]
theorem realize_top {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (top (L := L)).Realize ρ v ↔ True := by
  simp [top]

@[simp]
theorem realize_bot {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (bot (L := L)).Realize ρ v ↔ False := by
  simp [bot]

@[simp]
theorem realize_bigConj {M : Type w} [L.Structure M] (fs : List (SOFormula L Γ α))
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (bigConj fs).Realize ρ v ↔ ∀ φ ∈ fs, φ.Realize ρ v := by
  induction fs with
  | nil => simp [bigConj]
  | cons φ fs ih => simp [bigConj, ih]

@[simp]
theorem realize_relabel {M : Type w} [L.Structure M] (φ : SOFormula L Γ α) (f : α → β)
    (ρ : Operator.RelEnv Γ M) (v : β → M) :
    (φ.relabel f).Realize ρ v ↔ φ.Realize ρ (v ∘ f) := by
  induction φ generalizing β with
  | ofFO φ => simp [relabel]
  | rel r args => simp [relabel, Term.realize_relabel]
  | neg φ ih => exact not_congr (ih f ρ v)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ f ρ v) (ihψ f ρ v)
  | ex φ ih =>
    simp only [relabel, realize_ex, ih]
    refine exists_congr fun x => iff_of_eq (congrArg (φ.Realize ρ) ?_)
    funext y
    cases y <;> rfl
  | exRel k φ ih =>
    simp only [relabel, realize_exRel]
    exact exists_congr fun R => ih f (Operator.RelEnv.cons R ρ) v

theorem realize_mapRelVar {M : Type w} [L.Structure M] {Γ Δ : List ℕ}
    (f : ∀ {m}, Operator.RelVar Γ m → Operator.RelVar Δ m) (φ : SOFormula L Γ α)
    (ρ : Operator.RelEnv Δ M) (v : α → M) :
    (mapRelVar f φ).Realize ρ v ↔ φ.Realize (fun r => ρ (f r)) v := by
  induction φ generalizing Δ with
  | ofFO φ => simp only [mapRelVar, realize_ofFO]
  | rel r args => simp only [mapRelVar, realize_rel]
  | neg φ ih => simp only [mapRelVar, realize_neg]; exact not_congr (ih f ρ v)
  | conj φ ψ ihφ ihψ =>
    simp only [mapRelVar, realize_conj]
    exact and_congr (ihφ f ρ v) (ihψ f ρ v)
  | ex φ ih =>
    simp only [mapRelVar, realize_ex]
    exact exists_congr fun x => ih f ρ _
  | exRel m φ ih =>
    simp only [mapRelVar, realize_exRel]
    refine exists_congr fun R => (ih _ (Operator.RelEnv.cons R ρ) v).trans ?_
    refine iff_of_eq (congrArg (fun ρ' => φ.Realize ρ' v) ?_)
    funext k r
    cases r <;> rfl

@[simp]
theorem realize_weakenRel {M : Type w} [L.Structure M] (k : ℕ) (φ : SOFormula L Γ α)
    (R : Set (Fin k → M)) (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (φ.weakenRel k).Realize (Operator.RelEnv.cons R ρ) v ↔ φ.Realize ρ v :=
  realize_mapRelVar (fun {_} r => .there r) φ (Operator.RelEnv.cons R ρ) v

@[simp]
theorem realize_alls {M : Type w} [L.Structure M] (n : ℕ) (φ : SOFormula L Γ (α ⊕ Fin n))
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (alls n φ).Realize ρ v ↔ ∀ u : Fin n → M, φ.Realize ρ (Sum.elim v u) := by
  induction n generalizing α with
  | zero =>
    simp only [alls, realize_relabel]
    constructor
    · intro h u
      convert h using 1
      funext s
      cases s with
      | inl a => rfl
      | inr i => exact i.elim0
    · intro h
      convert h Fin.elim0 using 1
      funext s
      cases s with
      | inl a => rfl
      | inr i => exact i.elim0
  | succ n ih =>
    simp only [alls, realize_all, ih, realize_relabel]
    constructor
    · intro h u
      have hu := h (u 0) (fun j => u j.succ)
      convert hu using 1
      funext s
      cases s with
      | inl a => rfl
      | inr i => exact Fin.cases rfl (fun _ => rfl) i
    · intro h x u
      have hu := h (Fin.cons x u)
      convert hu using 1
      funext s
      cases s with
      | inl a => rfl
      | inr i => exact Fin.cases rfl (fun _ => rfl) i

end SOFormula

/-! ### Second-order quantifier prefixes -/

/-- A second-order quantifier (`∃` or `∀`). -/
inductive SOQuantifier : Type
  | ex
  | all
  deriving DecidableEq

/-- An interpretation of a family of relation variables of arities `arity`. -/
abbrev RelInterp {V : Type} (arity : V → ℕ) (M : Type w) : Type w :=
  ∀ i : V, Set (Fin (arity i) → M)

/-- Evaluate a second-order quantifier prefix `Q₀ R₀ ⋯ Q_{n-1} R_{n-1}` over a predicate on
relation interpretations. -/
@[expose]
def evalPrefix {M : Type w} :
    {n : ℕ} → (Fin n → SOQuantifier) → (arity : Fin n → ℕ) →
      (RelInterp arity M → Prop) → Prop
  | 0, _, _, P => P (fun i => i.elim0)
  | _ + 1, q, ar, P =>
    match q 0 with
    | .ex => ∃ R : Set (Fin (ar 0) → M),
        evalPrefix (fun i => q i.succ) (fun i => ar i.succ) (fun Rs => P (Fin.cons R Rs))
    | .all => ∀ R : Set (Fin (ar 0) → M),
        evalPrefix (fun i => q i.succ) (fun i => ar i.succ) (fun Rs => P (Fin.cons R Rs))

theorem evalPrefix_zero {M : Type w} (q : Fin 0 → SOQuantifier) (ar : Fin 0 → ℕ)
    (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔ P (fun i => i.elim0) := Iff.rfl

theorem evalPrefix_succ {M : Type w} {n : ℕ} (q : Fin (n + 1) → SOQuantifier)
    (ar : Fin (n + 1) → ℕ) (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔
      match q 0 with
      | .ex => ∃ R : Set (Fin (ar 0) → M),
          evalPrefix (fun i => q i.succ) (fun i => ar i.succ) (fun Rs => P (Fin.cons R Rs))
      | .all => ∀ R : Set (Fin (ar 0) → M),
          evalPrefix (fun i => q i.succ) (fun i => ar i.succ) (fun Rs => P (Fin.cons R Rs)) :=
  Iff.rfl

theorem evalPrefix_congr {M : Type w} {n : ℕ} {q : Fin n → SOQuantifier} {ar : Fin n → ℕ}
    {P Q : RelInterp ar M → Prop} (h : ∀ R, P R ↔ Q R) :
    evalPrefix q ar P ↔ evalPrefix q ar Q := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [evalPrefix]
    cases q 0 with
    | ex => exact exists_congr fun R => ih (fun Rs => h (Fin.cons R Rs))
    | all => exact forall_congr' fun R => ih (fun Rs => h (Fin.cons R Rs))

theorem evalPrefix_ex_iff {M : Type w} {n : ℕ} {q : Fin n → SOQuantifier} {ar : Fin n → ℕ}
    (hq : ∀ i, q i = .ex) (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔ ∃ R : RelInterp ar M, P R := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨fun i => i.elim0, h⟩
    · rintro ⟨R, hR⟩
      have hEq : (fun i : Fin 0 => i.elim0) = R := funext fun i => i.elim0
      simpa only [evalPrefix, hEq] using hR
  | succ n ih =>
    simp only [evalPrefix, hq 0]
    constructor
    · rintro ⟨R₀, hR₀⟩
      obtain ⟨Rs, hRs⟩ := (ih (fun i => hq i.succ) _).1 hR₀
      exact ⟨Fin.cons R₀ Rs, hRs⟩
    · rintro ⟨R, hR⟩
      refine ⟨R 0, (ih (fun i => hq i.succ) _).2 ⟨fun i => R i.succ, ?_⟩⟩
      convert hR using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i

theorem evalPrefix_all_iff {M : Type w} {n : ℕ} {q : Fin n → SOQuantifier} {ar : Fin n → ℕ}
    (hq : ∀ i, q i = .all) (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔ ∀ R : RelInterp ar M, P R := by
  induction n with
  | zero =>
    constructor
    · intro h R
      have hEq : R = (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
      simpa only [evalPrefix, hEq] using h
    · intro h
      exact h _
  | succ n ih =>
    simp only [evalPrefix, hq 0]
    constructor
    · intro h R
      have h' := (ih (fun i => hq i.succ) _).1 (h (R 0)) (fun i => R i.succ)
      convert h' using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    · intro h R₀
      exact (ih (fun i => hq i.succ) _).2 fun Rs => h (Fin.cons R₀ Rs)

/-! ### Atoms, revised atoms, and literals -/

/-- A relation-variable atom `R(t₁, …, t_r)` whose arguments are terms of `L`. -/
@[ext]
structure RelAtom (L : Language.{u, v}) {V : Type} (arity : V → ℕ) (α : Type) : Type (max u v) where
  /-- The relation variable. -/
  rel : V
  /-- The term arguments. -/
  args : Fin (arity rel) → L.Term α

namespace RelAtom

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {α β : Type}

/-- Semantics of a relation-variable atom. -/
@[expose]
def Holds {M : Type w} [L.Structure M] (a : RelAtom L arity α)
    (R : RelInterp arity M) (v : α → M) : Prop :=
  (fun j => (a.args j).realize v) ∈ R a.rel

theorem holds_def {M : Type w} [L.Structure M] (a : RelAtom L arity α)
    (R : RelInterp arity M) (v : α → M) :
    a.Holds R v ↔ (fun j => (a.args j).realize v) ∈ R a.rel :=
  Iff.rfl

/-- Relabel the free variables occurring in an atom. -/
@[expose]
def relabel (f : α → β) (a : RelAtom L arity α) : RelAtom L arity β where
  rel := a.rel
  args := fun j => (a.args j).relabel f

@[simp]
theorem holds_relabel {M : Type w} [L.Structure M] (f : α → β) (a : RelAtom L arity α)
    (R : RelInterp arity M) (v : β → M) :
    (a.relabel f).Holds R v ↔ a.Holds R (v ∘ f) := by
  simp only [Holds, relabel, Term.realize_relabel]
  rfl

theorem Holds.mono {M : Type w} [L.Structure M] {a : RelAtom L arity α}
    {R S : RelInterp arity M} (hRS : R ≤ S) {v : α → M} (h : a.Holds R v) : a.Holds S v :=
  hRS a.rel h

end RelAtom

/-- A revised Horn body atom `∀ ȳ, R(t₁, …, t_r)` where `ȳ : Fin bound` are universally
quantified variables. When `bound = 0`, this is an ordinary atomic formula `R(t̄)`. -/
@[ext]
structure RevisedAtom (L : Language.{u, v}) {V : Type} (arity : V → ℕ) (α : Type) :
    Type (max u v) where
  /-- The number of universally quantified local variables. -/
  bound : ℕ
  /-- The relation variable. -/
  rel : V
  /-- The term arguments, using free variables `α` and bound variables `Fin bound`. -/
  args : Fin (arity rel) → L.Term (α ⊕ Fin bound)

namespace RevisedAtom

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {α β : Type}

/-- Semantics of a revised body atom. -/
@[expose]
def Holds {M : Type w} [L.Structure M] (a : RevisedAtom L arity α)
    (R : RelInterp arity M) (v : α → M) : Prop :=
  ∀ u : Fin a.bound → M, (fun j => (a.args j).realize (Sum.elim v u)) ∈ R a.rel

theorem holds_def {M : Type w} [L.Structure M] (a : RevisedAtom L arity α)
    (R : RelInterp arity M) (v : α → M) :
    a.Holds R v ↔ ∀ u : Fin a.bound → M,
      (fun j => (a.args j).realize (Sum.elim v u)) ∈ R a.rel :=
  Iff.rfl

/-- An ordinary atom `R(t̄)` viewed as a revised atom with `bound = 0`. -/
@[expose]
def ofAtom (a : RelAtom L arity α) : RevisedAtom L arity α where
  bound := 0
  rel := a.rel
  args := fun j => (a.args j).relabel Sum.inl

/-- A revised atom is atomic (non-revised) when it has no local universal quantifiers. -/
@[expose]
def IsAtomic (a : RevisedAtom L arity α) : Prop :=
  a.bound = 0

/-- Relabel the free variables occurring in a revised atom. -/
@[expose]
def relabel (f : α → β) (a : RevisedAtom L arity α) : RevisedAtom L arity β where
  bound := a.bound
  rel := a.rel
  args := fun j => (a.args j).relabel (Sum.map f id)

@[simp]
theorem holds_ofAtom {M : Type w} [L.Structure M] (a : RelAtom L arity α)
    (R : RelInterp arity M) (v : α → M) :
    (ofAtom a).Holds R v ↔ a.Holds R v := by
  simp only [Holds, ofAtom, RelAtom.Holds, Term.realize_relabel]
  have hcomp : ∀ u : Fin 0 → M, Sum.elim v u ∘ Sum.inl = v := fun _ => funext fun _ => rfl
  simp only [hcomp]
  exact ⟨fun h => h Fin.elim0, fun h _ => h⟩

@[simp]
theorem holds_relabel {M : Type w} [L.Structure M] (f : α → β) (a : RevisedAtom L arity α)
    (R : RelInterp arity M) (v : β → M) :
    (a.relabel f).Holds R v ↔ a.Holds R (v ∘ f) := by
  simp only [Holds, relabel, Term.realize_relabel]
  refine forall_congr' fun u => iff_of_eq (congrArg (· ∈ R a.rel) ?_)
  funext j
  congr 1
  funext s
  cases s <;> rfl

theorem Holds.mono {M : Type w} [L.Structure M] {a : RevisedAtom L arity α}
    {R S : RelInterp arity M} (hRS : R ≤ S) {v : α → M} (h : a.Holds R v) : a.Holds S v :=
  fun u => hRS a.rel (h u)

end RevisedAtom

/-- An atomic formula of the base language `L` (either equality or a base relation). -/
inductive AtomFormula (L : Language.{u, v}) (α : Type) : Type (max u v)
  | equal (t₁ t₂ : L.Term α) : AtomFormula L α
  | rel {k : ℕ} (r : L.Relations k) (args : Fin k → L.Term α) : AtomFormula L α

namespace AtomFormula

variable {L : Language.{u, v}} {α β : Type}

/-- Semantics of a base atomic formula. -/
@[expose]
def Realize {M : Type w} [L.Structure M] : AtomFormula L α → (α → M) → Prop
  | .equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | .rel r args, v => RelMap r (fun j => (args j).realize v)

theorem realize_equal {M : Type w} [L.Structure M] (t₁ t₂ : L.Term α) (v : α → M) :
    (AtomFormula.equal t₁ t₂).Realize v ↔ t₁.realize v = t₂.realize v := Iff.rfl

theorem realize_rel {M : Type w} [L.Structure M] {k : ℕ} (r : L.Relations k)
    (args : Fin k → L.Term α) (v : α → M) :
    (AtomFormula.rel r args).Realize v ↔ RelMap r (fun j => (args j).realize v) := Iff.rfl

/-- Convert to a Mathlib first-order formula. -/
@[expose]
def toFormula : AtomFormula L α → L.Formula α
  | .equal t₁ t₂ => t₁.equal t₂
  | .rel r args => r.formula args

/-- Relabel free variables. -/
@[expose]
def relabel (f : α → β) : AtomFormula L α → AtomFormula L β
  | .equal t₁ t₂ => .equal (t₁.relabel f) (t₂.relabel f)
  | .rel r args => .rel r (fun j => (args j).relabel f)

theorem relabel_equal (f : α → β) (t₁ t₂ : L.Term α) :
    (AtomFormula.equal t₁ t₂).relabel f = .equal (t₁.relabel f) (t₂.relabel f) := rfl

theorem relabel_rel (f : α → β) {k : ℕ} (r : L.Relations k) (args : Fin k → L.Term α) :
    (AtomFormula.rel r args).relabel f = .rel r (fun j => (args j).relabel f) := rfl

@[simp]
theorem realize_toFormula {M : Type w} [L.Structure M] (a : AtomFormula L α) (v : α → M) :
    a.toFormula.Realize v ↔ a.Realize v := by
  cases a <;> simp [toFormula, Realize]

@[simp]
theorem realize_relabel {M : Type w} [L.Structure M] (f : α → β) (a : AtomFormula L α)
    (v : β → M) : (a.relabel f).Realize v ↔ a.Realize (v ∘ f) := by
  cases a <;> simp [relabel, Realize, Term.realize_relabel]

theorem isQF_toFormula (a : AtomFormula L α) : a.toFormula.IsQF := by
  cases a with
  | equal t₁ t₂ =>
    exact (BoundedFormula.IsAtomic.equal (t₁.relabel Sum.inl) (t₂.relabel Sum.inl)).isQF
  | rel r args =>
    exact (BoundedFormula.IsAtomic.rel r (fun i => (args i).relabel Sum.inl)).isQF

end AtomFormula

/-- A literal over `L`: either an atomic formula (`pos = true`) or a negated atomic formula
(`pos = false`). -/
@[ext]
structure Literal (L : Language.{u, v}) (α : Type) : Type (max u v) where
  /-- Polarity: `true` for positive, `false` for negated. -/
  pos : Bool
  /-- The underlying atomic formula. -/
  atom : AtomFormula L α

namespace Literal

variable {L : Language.{u, v}} {α β : Type}

/-- Semantics of a literal. -/
@[expose]
def Realize {M : Type w} [L.Structure M] (l : Literal L α) (v : α → M) : Prop :=
  if l.pos then l.atom.Realize v else ¬ l.atom.Realize v

theorem realize_def {M : Type w} [L.Structure M] (l : Literal L α) (v : α → M) :
    l.Realize v ↔ if l.pos then l.atom.Realize v else ¬ l.atom.Realize v :=
  Iff.rfl

theorem realize_mk {M : Type w} [L.Structure M] (pos : Bool) (a : AtomFormula L α)
    (v : α → M) :
    (Literal.mk pos a).Realize v ↔ if pos then a.Realize v else ¬ a.Realize v :=
  Iff.rfl

/-- Convert a literal to a first-order formula. -/
@[expose]
def toFormula (l : Literal L α) : L.Formula α :=
  if l.pos then l.atom.toFormula else ∼ l.atom.toFormula

/-- Relabel free variables. -/
@[expose]
def relabel (f : α → β) (l : Literal L α) : Literal L β :=
  ⟨l.pos, l.atom.relabel f⟩

theorem relabel_mk (f : α → β) (pos : Bool) (a : AtomFormula L α) :
    (Literal.mk pos a).relabel f = Literal.mk pos (a.relabel f) := rfl

/-- Positive equality literal `t₁ = t₂`. -/
@[expose]
def eq (t₁ t₂ : L.Term α) : Literal L α := ⟨true, .equal t₁ t₂⟩

/-- Negative equality literal `t₁ ≠ t₂`. -/
@[expose]
def ne (t₁ t₂ : L.Term α) : Literal L α := ⟨false, .equal t₁ t₂⟩

theorem eq_def (t₁ t₂ : L.Term α) :
    (Literal.eq t₁ t₂ : Literal L α) = ⟨true, .equal t₁ t₂⟩ := rfl

theorem ne_def (t₁ t₂ : L.Term α) :
    (Literal.ne t₁ t₂ : Literal L α) = ⟨false, .equal t₁ t₂⟩ := rfl

@[simp]
theorem realize_toFormula {M : Type w} [L.Structure M] (l : Literal L α) (v : α → M) :
    l.toFormula.Realize v ↔ l.Realize v := by
  cases h : l.pos <;> simp [toFormula, Realize, h]

@[simp]
theorem realize_relabel {M : Type w} [L.Structure M] (f : α → β) (l : Literal L α) (v : β → M) :
    (l.relabel f).Realize v ↔ l.Realize (v ∘ f) := by
  cases h : l.pos <;> simp [relabel, Realize, h]

@[simp]
theorem realize_eq {M : Type w} [L.Structure M] (t₁ t₂ : L.Term α) (v : α → M) :
    (Literal.eq t₁ t₂).Realize v ↔ t₁.realize v = t₂.realize v :=
  Iff.rfl

@[simp]
theorem realize_ne {M : Type w} [L.Structure M] (t₁ t₂ : L.Term α) (v : α → M) :
    (Literal.ne t₁ t₂).Realize v ↔ t₁.realize v ≠ t₂.realize v :=
  Iff.rfl

theorem isQF_toFormula (l : Literal L α) : l.toFormula.IsQF := by
  cases h : l.pos
  · simp only [toFormula, h, Bool.false_eq_true, ↓reduceIte]
    exact l.atom.isQF_toFormula.imp .falsum
  · simp only [toFormula, h, ↓reduceIte]
    exact l.atom.isQF_toFormula

end Literal

/-! ### Definition 1: `SO-HORN`, `SO-HORN*`, `SO-HORN^r`, and `SO-HORN^{*r}` -/

/-- A Horn clause with `free` ambient free variables and `width` universally quantified first-order
variables, matching Definition 1 (`def:SO-HORN`):
`∀ x̄, (⋀ αₛ) ∧ (⋀ β_lit) ∧ (⋀ β_fo) → H`. -/
structure HornClause (L : Language.{u, v}) {V : Type} (arity : V → ℕ) (free : ℕ) :
    Type (max u v) where
  /-- Number of universally quantified first-order variables in this clause. -/
  width : ℕ
  /-- Body relation atoms `R_i(x̄)` or revised atoms `∀ ȳ, R_i(ȳ, z̄)`. -/
  body : List (RevisedAtom L arity (Fin free ⊕ Fin width))
  /-- Base-vocabulary literal guards `P(ȳ)` or `¬ P(ȳ)` (including equalities/inequalities). -/
  lits : List (Literal L (Fin free ⊕ Fin width))
  /-- Arbitrary base-vocabulary first-order guards (used in `SO-HORN*` and `SO-HORN^{*r}`). -/
  foGuards : List (L.Formula (Fin free ⊕ Fin width))
  /-- Head atom `R_k(z̄)` (`some`) or falsity `⊥` (`none`). -/
  head : Option (RelAtom L arity (Fin free ⊕ Fin width))

namespace HornClause

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {free : ℕ}

/-- Semantics of a Horn clause under ambient assignment `a : Fin free → M` and relations `R`. -/
@[expose]
def Holds {M : Type w} [L.Structure M] (C : HornClause L arity free)
    (R : RelInterp arity M) (a : Fin free → M) : Prop :=
  ∀ x : Fin C.width → M,
    (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) →
    (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
    (∀ φ ∈ C.foGuards, φ.Realize (Sum.elim a x)) →
    C.head.elim False (fun h => h.Holds R (Sum.elim a x))

theorem holds_def {M : Type w} [L.Structure M] (C : HornClause L arity free)
    (R : RelInterp arity M) (a : Fin free → M) :
    C.Holds R a ↔ ∀ x : Fin C.width → M,
      (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) →
      (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
      (∀ φ ∈ C.foGuards, φ.Realize (Sum.elim a x)) →
      C.head.elim False (fun h => h.Holds R (Sum.elim a x)) :=
  Iff.rfl

/-- All body atoms are ordinary atomic formulas (condition 1 of Definition 1). -/
@[expose]
def IsAtomicBody (C : HornClause L arity free) : Prop :=
  ∀ α ∈ C.body, α.IsAtomic

/-- No non-literal first-order guards occur (condition 2 of Definition 1). -/
@[expose]
def HasOnlyLiteralGuards (C : HornClause L arity free) : Prop :=
  C.foGuards = []

end HornClause

/-- A second-order Horn formula over `L` with `free` free first-order variables (Definition 1).
Syntactic fragments `SO-HORN`, `SO-HORN*`, `SO-HORN^r`, and `SO-HORN^{*r}` are characterized by
`IsHorn`, `IsHornStar`, `IsHornR`, and `IsHornStarR`. -/
structure SOHornFormula (L : Language.{u, v}) (free : ℕ) : Type (max u v) where
  /-- Number of quantified second-order relation variables. -/
  numRel : ℕ
  /-- Arity of each quantified relation variable. -/
  arity : Fin numRel → ℕ
  /-- Quantifier (`∃` or `∀`) for each relation variable. -/
  quant : Fin numRel → SOQuantifier
  /-- Conjunction of universally quantified Horn clauses. -/
  clauses : List (HornClause L arity free)

namespace SOHornFormula

variable {L : Language.{u, v}} {free : ℕ}

/-- Semantics of a second-order Horn formula in an `L`-structure `M` at tuple `a`. -/
@[expose]
def Realize {M : Type w} [L.Structure M] (Φ : SOHornFormula L free) (a : Fin free → M) : Prop :=
  evalPrefix Φ.quant Φ.arity fun R => ∀ C ∈ Φ.clauses, C.Holds R a

theorem realize_def {M : Type w} [L.Structure M] (Φ : SOHornFormula L free) (a : Fin free → M) :
    Φ.Realize a ↔ evalPrefix Φ.quant Φ.arity fun R => ∀ C ∈ Φ.clauses, C.Holds R a :=
  Iff.rfl

/-- Semantics of a closed (`free = 0`) second-order Horn sentence in `M`. -/
@[expose]
def RealizeSentence {M : Type w} [L.Structure M] (Φ : SOHornFormula L 0) : Prop :=
  Φ.Realize (M := M) Fin.elim0

/-- `SO-HORN` (Definition 1, conditions 1, 2, 3). -/
@[expose]
def IsHorn (Φ : SOHornFormula L free) : Prop :=
  ∀ C ∈ Φ.clauses, C.IsAtomicBody ∧ C.HasOnlyLiteralGuards

/-- `SO-HORN*` (Definition 1, conditions 1, 2', 3). -/
@[expose]
def IsHornStar (Φ : SOHornFormula L free) : Prop :=
  ∀ C ∈ Φ.clauses, C.IsAtomicBody

/-- `SO-HORN^r` (Definition 1, conditions 1', 2, 3). -/
@[expose]
def IsHornR (Φ : SOHornFormula L free) : Prop :=
  ∀ C ∈ Φ.clauses, C.HasOnlyLiteralGuards

/-- `SO-HORN^{*r}` (Definition 1, conditions 1', 2', 3). -/
@[expose]
def IsHornStarR (_Φ : SOHornFormula L free) : Prop :=
  True

/-- The existential fragment `(SO∃)-HORN*` / `(SO∃)-HORN^r` / `(SO∃)-HORN^{*r}`. -/
@[expose]
def IsExistential (Φ : SOHornFormula L free) : Prop :=
  ∀ i, Φ.quant i = .ex

theorem IsHorn.isHornStar {Φ : SOHornFormula L free} (h : Φ.IsHorn) : Φ.IsHornStar :=
  fun C hC => (h C hC).1

theorem IsHorn.isHornR {Φ : SOHornFormula L free} (h : Φ.IsHorn) : Φ.IsHornR :=
  fun C hC => (h C hC).2

theorem IsHornStar.isHornStarR {Φ : SOHornFormula L free} (_h : Φ.IsHornStar) : Φ.IsHornStarR :=
  trivial

theorem IsHornR.isHornStarR {Φ : SOHornFormula L free} (_h : Φ.IsHornR) : Φ.IsHornStarR :=
  trivial

/-! ### Embedding `SOHornFormula` into `SOFormula` -/

/-- The relation-variable context built by pushing `ar 0, …, ar (n-1)` onto `acc`
so that index `0` is outermost and index `n - 1` is innermost. -/
private def prefixCtx : {n : ℕ} → (Fin n → ℕ) → List ℕ → List ℕ
  | 0, _, acc => acc
  | _ + 1, ar, acc => prefixCtx (fun i => ar i.succ) (ar 0 :: acc)

private def liftPrefix {k : ℕ} :
    {n : ℕ} → (ar : Fin n → ℕ) → {acc : List ℕ} →
      Operator.RelVar acc k → Operator.RelVar (prefixCtx ar acc) k
  | 0, _, _, r => r
  | _ + 1, ar, _, r => liftPrefix (fun i => ar i.succ) (.there r)

private def relVarPrefix :
    {n : ℕ} → (ar : Fin n → ℕ) → (acc : List ℕ) → (i : Fin n) →
      Operator.RelVar (prefixCtx ar acc) (ar i)
  | 0, _, _, i => i.elim0
  | _ + 1, ar, acc, i =>
    Fin.cases (motive := fun j => Operator.RelVar (prefixCtx ar acc) (ar j))
      (liftPrefix (fun j => ar j.succ) .here)
      (fun k => relVarPrefix (fun j => ar j.succ) (ar 0 :: acc) k)
      i

private def relEnvPrefix {M : Type w} :
    {n : ℕ} → {ar : Fin n → ℕ} → {acc : List ℕ} →
      RelInterp ar M → Operator.RelEnv acc M → Operator.RelEnv (prefixCtx ar acc) M
  | 0, _, _, _, ρ => ρ
  | _ + 1, _, _, R, ρ => relEnvPrefix (fun i => R i.succ) (Operator.RelEnv.cons (R 0) ρ)

private theorem relEnvPrefix_liftPrefix {M : Type w} {k : ℕ} {n : ℕ} (ar : Fin n → ℕ)
    {acc : List ℕ} (R : RelInterp ar M) (ρ : Operator.RelEnv acc M) (r : Operator.RelVar acc k) :
    relEnvPrefix R ρ (liftPrefix ar r) = ρ r := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => exact ih (fun i => ar i.succ) (fun i => R i.succ) (Operator.RelEnv.cons (R 0) ρ) _

private theorem relEnvPrefix_relVarPrefix {M : Type w} {n : ℕ} (ar : Fin n → ℕ) (acc : List ℕ)
    (R : RelInterp ar M) (ρ : Operator.RelEnv acc M) (i : Fin n) :
    relEnvPrefix R ρ (relVarPrefix ar acc i) = R i := by
  induction n generalizing acc with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact relEnvPrefix_liftPrefix (fun j => ar j.succ) (fun j => R j.succ)
        (Operator.RelEnv.cons (R 0) ρ) .here
    · exact ih (fun j => ar j.succ) (ar 0 :: acc) (fun j => R j.succ)
        (Operator.RelEnv.cons (R 0) ρ) k

private def bindPrefix {α : Type} :
    {n : ℕ} → (Fin n → SOQuantifier) → (ar : Fin n → ℕ) → {acc : List ℕ} →
      SOFormula L (prefixCtx ar acc) α → SOFormula L acc α
  | 0, _, _, _, φ => φ
  | _ + 1, q, ar, _, φ =>
    match q 0 with
    | .ex => .exRel (ar 0) (bindPrefix (fun i => q i.succ) (fun i => ar i.succ) φ)
    | .all => .allRel (ar 0) (bindPrefix (fun i => q i.succ) (fun i => ar i.succ) φ)

private theorem realize_bindPrefix {M : Type w} [L.Structure M] {α : Type} {n : ℕ}
    (q : Fin n → SOQuantifier) (ar : Fin n → ℕ) {acc : List ℕ}
    (φ : SOFormula L (prefixCtx ar acc) α) (ρ : Operator.RelEnv acc M) (v : α → M) :
    (bindPrefix q ar φ).Realize ρ v ↔
      evalPrefix q ar (fun R => φ.Realize (relEnvPrefix R ρ) v) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [bindPrefix, evalPrefix]
    cases q 0 with
    | ex =>
      simp only [SOFormula.realize_exRel]
      exact exists_congr fun R₀ => ih (fun i => q i.succ) (fun i => ar i.succ) φ _
    | all =>
      simp only [SOFormula.realize_allRel]
      exact forall_congr' fun R₀ => ih (fun i => q i.succ) (fun i => ar i.succ) φ _

/-- Translate a `RelAtom` to a second-order formula in `prefixCtx ar []`. -/
private def relAtomToSO {n : ℕ} {ar : Fin n → ℕ} {α : Type}
    (a : RelAtom L ar α) : SOFormula L (prefixCtx ar []) α :=
  .rel (relVarPrefix ar [] a.rel) a.args

/-- Translate a `RevisedAtom` to a second-order formula in `prefixCtx ar []`. -/
private def revisedAtomToSO {n : ℕ} {ar : Fin n → ℕ} {α : Type}
    (a : RevisedAtom L ar α) : SOFormula L (prefixCtx ar []) α :=
  SOFormula.alls a.bound (.rel (relVarPrefix ar [] a.rel) a.args)

/-- Translate a `HornClause` to a second-order formula in `prefixCtx ar []`. -/
private def hornClauseToSO {n : ℕ} {ar : Fin n → ℕ}
    (C : HornClause L ar free) : SOFormula L (prefixCtx ar []) (Fin free) :=
  SOFormula.alls C.width
    (SOFormula.imp
      (.conj (SOFormula.bigConj (C.body.map revisedAtomToSO))
        (.conj (SOFormula.bigConj (C.lits.map (fun l => .ofFO l.toFormula)))
          (SOFormula.bigConj (C.foGuards.map .ofFO))))
      (C.head.elim SOFormula.bot relAtomToSO))

/-- Embed an `SOHornFormula` into full second-order logic `SOFormula`. -/
def toSO (Φ : SOHornFormula L free) : SOFormula L [] (Fin free) :=
  bindPrefix Φ.quant Φ.arity (SOFormula.bigConj (Φ.clauses.map hornClauseToSO))

/-- The embedding `toSO` preserves semantics on every `L`-structure. -/
theorem realize_toSO {M : Type w} [L.Structure M] (Φ : SOHornFormula L free) (a : Fin free → M) :
    Φ.toSO.Realize Operator.RelEnv.empty a ↔ Φ.Realize a := by
  unfold toSO Realize
  rw [realize_bindPrefix]
  refine evalPrefix_congr fun R => ?_
  rw [SOFormula.realize_bigConj]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun C _ => ?_
  unfold hornClauseToSO HornClause.Holds
  rw [SOFormula.realize_alls]
  refine forall_congr' fun x => ?_
  simp only [SOFormula.realize_imp, SOFormula.realize_conj, SOFormula.realize_bigConj,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    SOFormula.realize_ofFO, Literal.realize_toFormula]
  have hbody : (∀ α ∈ C.body, (revisedAtomToSO α).Realize (relEnvPrefix R Operator.RelEnv.empty)
      (Sum.elim a x)) ↔ (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) := by
    refine forall₂_congr fun α _ => ?_
    simp only [revisedAtomToSO, SOFormula.realize_alls, SOFormula.realize_rel,
      relEnvPrefix_relVarPrefix, RevisedAtom.Holds]
  have hhead : (C.head.elim SOFormula.bot relAtomToSO).Realize
      (relEnvPrefix R Operator.RelEnv.empty) (Sum.elim a x) ↔
      C.head.elim False (fun h => h.Holds R (Sum.elim a x)) := by
    cases C.head with
    | none => simp
    | some h =>
      simp only [Option.elim_some, relAtomToSO, SOFormula.realize_rel,
        relEnvPrefix_relVarPrefix, RelAtom.Holds]
  rw [hbody, hhead]

/-! ### Expressive power inclusions of Section 3 -/

/-- A class of finite `L`-structures (with `free` distinguished elements) is definable by a
fragment `P` of `SOHornFormula L free`. -/
@[expose]
def DefinableBy (P : SOHornFormula L free → Prop)
    (Q : ∀ (M : Type w) [L.Structure M] [Finite M], (Fin free → M) → Prop) : Prop :=
  ∃ Φ : SOHornFormula L free, P Φ ∧
    ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M), Q M a ↔ Φ.Realize a

/-- `SO-HORN ⊆ SO-HORN*` (Section 3 inclusion diagram). -/
theorem soHorn_subset_soHornStar
    (Q : ∀ (M : Type w) [L.Structure M] [Finite M], (Fin free → M) → Prop)
    (h : DefinableBy (L := L) IsHorn Q) : DefinableBy (L := L) IsHornStar Q :=
  let ⟨Φ, hΦ, hQ⟩ := h; ⟨Φ, hΦ.isHornStar, hQ⟩

/-- `SO-HORN ⊆ SO-HORN^r` (Section 3 inclusion diagram). -/
theorem soHorn_subset_soHornR
    (Q : ∀ (M : Type w) [L.Structure M] [Finite M], (Fin free → M) → Prop)
    (h : DefinableBy (L := L) IsHorn Q) : DefinableBy (L := L) IsHornR Q :=
  let ⟨Φ, hΦ, hQ⟩ := h; ⟨Φ, hΦ.isHornR, hQ⟩

/-- `SO-HORN* ⊆ SO-HORN^{*r}` (Section 3 inclusion diagram). -/
theorem soHornStar_subset_soHornStarR
    (Q : ∀ (M : Type w) [L.Structure M] [Finite M], (Fin free → M) → Prop)
    (h : DefinableBy (L := L) IsHornStar Q) : DefinableBy (L := L) IsHornStarR Q :=
  let ⟨Φ, hΦ, hQ⟩ := h; ⟨Φ, hΦ.isHornStarR, hQ⟩

/-- `SO-HORN^r ⊆ SO-HORN^{*r}` (Section 3 inclusion diagram). -/
theorem soHornR_subset_soHornStarR
    (Q : ∀ (M : Type w) [L.Structure M] [Finite M], (Fin free → M) → Prop)
    (h : DefinableBy (L := L) IsHornR Q) : DefinableBy (L := L) IsHornStarR Q :=
  let ⟨Φ, hΦ, hQ⟩ := h; ⟨Φ, hΦ.isHornStarR, hQ⟩

end SOHornFormula

end Papers.arxiv_2209_04837
