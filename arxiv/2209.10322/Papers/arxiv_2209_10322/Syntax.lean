module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.QBF
public import CslibFrontier.Computability.Complexity.Problems.TQBF.QuantifierFree
public import Mathlib.Data.Fintype.Card

/-!
# Syntax of Attack Trees, Transition Systems, and Concurrent Game Arenas

Core definitions from Sections 3 and 4.1–4.2 of Brihaye, Pinchinat, and Terefenko,
*Adversarial Formal Semantics of Attack Trees and Related Problems* (`arXiv:2209.10322`):

* Classical propositional Boolean formulas (`BoolFormula`) over a set of atomic propositions,
  with a faithful embedding into quantifier-free `Cslib.Logic.PL.QBF`.
* Attack trees (`AttackTree`) built from Boolean-formula leaves and non-empty refinements with
  operators `OR`, `AND`, and `SAND` (`AttackOp`), together with node count (`size`) and leaf
  count (`numLeaves`).
* Transition systems (`TransitionSystem`, Definition `def:trans`) and two-player concurrent game
  arenas (`GameArena`), together with plays, histories, strategies for either player, consistency,
  outcomes, and winning conditions including reachability games.
-/

public section

namespace Papers.arxiv_2209_10322

universe u v v₁ v₂ w

open Cslib.Logic.PL

/-! ### Boolean formulas -/

/-- A classical propositional Boolean formula over atomic propositions `α`. -/
inductive BoolFormula (α : Type u) : Type u
  | var (p : α)
  | top
  | bot
  | not (φ : BoolFormula α)
  | and (φ ψ : BoolFormula α)
  | or (φ ψ : BoolFormula α)
  deriving DecidableEq

namespace BoolFormula

variable {α : Type u}

/-- Boolean evaluation of a propositional formula under a Boolean valuation `σ : α → Bool`. -/
@[expose]
def eval (σ : α → Bool) : BoolFormula α → Bool
  | .var p => σ p
  | .top => true
  | .bot => false
  | .not φ => !φ.eval σ
  | .and φ ψ => φ.eval σ && ψ.eval σ
  | .or φ ψ => φ.eval σ || ψ.eval σ

/-- Evaluation of an atomic variable under `σ`. -/
theorem eval_var (σ : α → Bool) (p : α) : (BoolFormula.var p).eval σ = σ p := rfl

/-- Evaluation of `⊤` under `σ`. -/
theorem eval_top (σ : α → Bool) : (BoolFormula.top : BoolFormula α).eval σ = true := rfl

/-- Evaluation of `⊥` under `σ`. -/
theorem eval_bot (σ : α → Bool) : (BoolFormula.bot : BoolFormula α).eval σ = false := rfl

/-- Evaluation of `¬φ` under `σ`. -/
theorem eval_not (σ : α → Bool) (φ : BoolFormula α) : (BoolFormula.not φ).eval σ = !φ.eval σ := rfl

/-- Evaluation of `φ ∧ ψ` under `σ`. -/
theorem eval_and (σ : α → Bool) (φ ψ : BoolFormula α) :
    (BoolFormula.and φ ψ).eval σ = (φ.eval σ && ψ.eval σ) := rfl

/-- Evaluation of `φ ∨ ψ` under `σ`. -/
theorem eval_or (σ : α → Bool) (φ ψ : BoolFormula α) :
    (BoolFormula.or φ ψ).eval σ = (φ.eval σ || ψ.eval σ) := rfl

/-- Classical satisfaction `v ⊨ φ` of a Boolean formula under a set valuation `v : Set α`. -/
@[expose]
def Satisfies (v : Set α) : BoolFormula α → Prop
  | .var p => p ∈ v
  | .top => True
  | .bot => False
  | .not φ => ¬φ.Satisfies v
  | .and φ ψ => φ.Satisfies v ∧ ψ.Satisfies v
  | .or φ ψ => φ.Satisfies v ∨ ψ.Satisfies v

/-- Satisfaction of an atomic proposition `var p`. -/
theorem satisfies_var (v : Set α) (p : α) : (BoolFormula.var p).Satisfies v ↔ p ∈ v := Iff.rfl

/-- Satisfaction of `⊤`. -/
theorem satisfies_top (v : Set α) : (BoolFormula.top : BoolFormula α).Satisfies v ↔ True := Iff.rfl

/-- Satisfaction of `⊥`. -/
theorem satisfies_bot (v : Set α) : (BoolFormula.bot : BoolFormula α).Satisfies v ↔ False := Iff.rfl

/-- Satisfaction of `¬φ`. -/
theorem satisfies_not (v : Set α) (φ : BoolFormula α) :
    (BoolFormula.not φ).Satisfies v ↔ ¬φ.Satisfies v := Iff.rfl

/-- Satisfaction of `φ ∧ ψ`. -/
theorem satisfies_and (v : Set α) (φ ψ : BoolFormula α) :
    (BoolFormula.and φ ψ).Satisfies v ↔ φ.Satisfies v ∧ ψ.Satisfies v := Iff.rfl

/-- Satisfaction of `φ ∨ ψ`. -/
theorem satisfies_or (v : Set α) (φ ψ : BoolFormula α) :
    (BoolFormula.or φ ψ).Satisfies v ↔ φ.Satisfies v ∨ ψ.Satisfies v := Iff.rfl

/-- Satisfaction on the truth set `{p | σ p = true}` agrees with Boolean evaluation `eval σ`. -/
theorem satisfies_setOf_iff_eval (σ : α → Bool) (φ : BoolFormula α) :
    φ.Satisfies {p | σ p = true} ↔ φ.eval σ = true := by
  induction φ with
  | var p => rfl
  | top => simp [Satisfies, eval]
  | bot => simp [Satisfies, eval]
  | not φ ih => simp [Satisfies, eval, ih]
  | and φ ψ ih₁ ih₂ => simp [Satisfies, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [Satisfies, eval, ih₁, ih₂]

/-- Satisfaction depends only on membership in `v` (congruence lemma). -/
theorem satisfies_congr {v w : Set α} (h : ∀ p, p ∈ v ↔ p ∈ w) (φ : BoolFormula α) :
    φ.Satisfies v ↔ φ.Satisfies w := by
  induction φ with
  | var p => exact h p
  | top | bot => rfl
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Faithful embedding of a propositional Boolean formula into `Cslib.Logic.PL.QBF`. -/
@[expose]
def toQBF : BoolFormula α → QBF α
  | .var p => .var p
  | .top => .top
  | .bot => .bot
  | .not φ => .not φ.toQBF
  | .and φ ψ => .and φ.toQBF ψ.toQBF
  | .or φ ψ => .or φ.toQBF ψ.toQBF

/-- `toQBF` is injective. -/
theorem toQBF_injective : Function.Injective (toQBF (α := α)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> simp_all [toQBF]
  | top => cases ψ <;> simp_all [toQBF]
  | bot => cases ψ <;> simp_all [toQBF]
  | not φ ih =>
    cases ψ with
    | not ψ' => exact congrArg BoolFormula.not (ih (by simpa [toQBF] using h))
    | _ => simp [toQBF] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [toQBF, QBF.and.injEq] at h
      exact congrArg₂ BoolFormula.and (ih₁ h.1) (ih₂ h.2)
    | _ => simp [toQBF] at h
  | or φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | or ψ₁ ψ₂ =>
      simp only [toQBF, QBF.or.injEq] at h
      exact congrArg₂ BoolFormula.or (ih₁ h.1) (ih₂ h.2)
    | _ => simp [toQBF] at h

/-- Every embedded Boolean formula is quantifier-free. -/
@[simp]
theorem quantifierFree_toQBF (φ : BoolFormula α) : φ.toQBF.QuantifierFree := by
  induction φ with
  | var | top | bot => simp [toQBF]
  | not _ ih => simp [toQBF, ih]
  | and _ _ ih₁ ih₂ => simp [toQBF, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [toQBF, ih₁, ih₂]

/-- Evaluation is preserved by `toQBF`. -/
@[simp]
theorem eval_toQBF [DecidableEq α] (σ : α → Bool) (φ : BoolFormula α) :
    φ.toQBF.eval σ = φ.eval σ := by
  induction φ with
  | var | top | bot => rfl
  | not _ ih => simp [toQBF, eval, ih]
  | and _ _ ih₁ ih₂ => simp [toQBF, eval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [toQBF, eval, ih₁, ih₂]

end BoolFormula

/-! ### Attack tree syntax -/

/-- The three refinement operators of dynamic attack trees: `OR`, `AND`, and `SAND`
(sequential `AND`). -/
inductive AttackOp : Type
  | or
  | and
  | sand
  deriving DecidableEq, Repr

instance : Fintype AttackOp where
  elems := {.or, .and, .sand}
  complete := fun x => by cases x <;> simp

/-- An attack tree over propositions `α` (Section 4.1): either a leaf carrying a Boolean formula
`φ`, or an operator refinement `OP(τ₁, …, τₙ)` with `n ≥ 1` subtrees represented as a head subtree
and tail list of subtrees. -/
inductive AttackTree (α : Type u) : Type u
  | leaf (φ : BoolFormula α)
  | node (op : AttackOp) (head : AttackTree α) (tail : List (AttackTree α))

namespace AttackTree

variable {α : Type u}

/-- List of immediate children of a node refinement `head :: tail`. -/
@[expose]
def childrenList (head : AttackTree α) (tail : List (AttackTree α)) : List (AttackTree α) :=
  head :: tail

/-- Convenience constructor for an `OR` refinement `OR(τ₁, …, τₙ)`. -/
@[expose]
def orNode (head : AttackTree α) (tail : List (AttackTree α)) : AttackTree α :=
  .node .or head tail

/-- Convenience constructor for an `AND` refinement `AND(τ₁, …, τₙ)`. -/
@[expose]
def andNode (head : AttackTree α) (tail : List (AttackTree α)) : AttackTree α :=
  .node .and head tail

/-- Convenience constructor for a `SAND` refinement `SAND(τ₁, …, τₙ)`. -/
@[expose]
def sandNode (head : AttackTree α) (tail : List (AttackTree α)) : AttackTree α :=
  .node .sand head tail

/-- Binary `OR` refinement `OR(τ₁, τ₂)`. -/
@[expose]
def or₂ (τ₁ τ₂ : AttackTree α) : AttackTree α := .node .or τ₁ [τ₂]

/-- Binary `AND` refinement `AND(τ₁, τ₂)`. -/
@[expose]
def and₂ (τ₁ τ₂ : AttackTree α) : AttackTree α := .node .and τ₁ [τ₂]

/-- Binary `SAND` refinement `SAND(τ₁, τ₂)`. -/
@[expose]
def sand₂ (τ₁ τ₂ : AttackTree α) : AttackTree α := .node .sand τ₁ [τ₂]

/-- Structural induction principle for `AttackTree`. -/
theorem induction {motive : AttackTree α → Prop}
    (leaf : ∀ φ, motive (.leaf φ))
    (node : ∀ op head tail, motive head → (∀ t ∈ tail, motive t) → motive (.node op head tail)) :
    ∀ τ, motive τ := by
  intro τ
  exact AttackTree.rec (motive_1 := motive) (motive_2 := fun l => ∀ t ∈ l, motive t)
    leaf
    (fun op head tail ihh iht => node op head tail ihh iht)
    (fun _ h => nomatch h)
    (fun hd tl ihh iht t ht => by
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ihh
      · exact iht t ht')
    τ

/-- Decidable equality on attack trees over a decidable proposition alphabet. -/
@[expose]
def decEq [DecidableEq α] : (τ₁ τ₂ : AttackTree α) → Decidable (τ₁ = τ₂)
  | .leaf φ₁, .leaf φ₂ =>
    match (inferInstance : Decidable (φ₁ = φ₂)) with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .leaf _, .node _ _ _ => isFalse (by intro h; cases h)
  | .node _ _ _, .leaf _ => isFalse (by intro h; cases h)
  | .node op₁ h₁ t₁, .node op₂ h₂ t₂ =>
    match instDecidableEqAttackOp op₁ op₂ with
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
    | isTrue hop =>
      match decEq h₁ h₂ with
      | isFalse hh => isFalse (by intro heq; cases heq; exact hh rfl)
      | isTrue hh =>
        match decEqList t₁ t₂ with
        | isFalse ht => isFalse (by intro heq; cases heq; exact ht rfl)
        | isTrue ht => isTrue (by subst hop hh ht; rfl)
where
  /-- Decidable equality helper for lists of attack trees. -/
  decEqList : (l₁ l₂ : List (AttackTree α)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match decEq x y with
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
      | isTrue hx =>
        match decEqList xs ys with
        | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
        | isTrue hxs => isTrue (by subst hx hxs; rfl)

instance [DecidableEq α] : DecidableEq (AttackTree α) := decEq

/-- The size `|τ|` of an attack tree, defined as its number of nodes (Section 4.1). -/
@[expose]
def size : AttackTree α → ℕ
  | .leaf _ => 1
  | .node _ head tail => 1 + size head + sizeList tail
where
  /-- Total size of a list of attack trees. -/
  sizeList : List (AttackTree α) → ℕ
    | [] => 0
    | t :: ts => size t + sizeList ts

/-- `size.sizeList` equals the sum of sizes of the elements. -/
theorem sizeList_eq_sum (ts : List (AttackTree α)) :
    size.sizeList ts = (ts.map size).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [size.sizeList, ih]

/-- Equation lemma for `size` at a leaf. -/
@[simp]
theorem size_leaf (φ : BoolFormula α) : (AttackTree.leaf φ).size = 1 := rfl

/-- Equation lemma for `size` at an internal node. -/
@[simp]
theorem size_node (op : AttackOp) (head : AttackTree α) (tail : List (AttackTree α)) :
    (AttackTree.node op head tail).size = 1 + head.size + (tail.map size).sum := by
  rw [size, sizeList_eq_sum]

/-- Every attack tree has at least one node. -/
theorem one_le_size (τ : AttackTree α) : 1 ≤ τ.size := by
  cases τ <;> simp [size]
  omega

/-- The number of leaves of an attack tree (used in Lemma `Lem:stratlength`). -/
@[expose]
def numLeaves : AttackTree α → ℕ
  | .leaf _ => 1
  | .node _ head tail => numLeaves head + numLeavesList tail
where
  /-- Total leaf count of a list of attack trees. -/
  numLeavesList : List (AttackTree α) → ℕ
    | [] => 0
    | t :: ts => numLeaves t + numLeavesList ts

/-- `numLeaves.numLeavesList` equals the sum of leaf counts of the elements. -/
theorem numLeavesList_eq_sum (ts : List (AttackTree α)) :
    numLeaves.numLeavesList ts = (ts.map numLeaves).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [numLeaves.numLeavesList, ih]

/-- Equation lemma for `numLeaves` at a leaf. -/
@[simp]
theorem numLeaves_leaf (φ : BoolFormula α) : (AttackTree.leaf φ).numLeaves = 1 := rfl

/-- Equation lemma for `numLeaves` at an internal node. -/
@[simp]
theorem numLeaves_node (op : AttackOp) (head : AttackTree α) (tail : List (AttackTree α)) :
    (AttackTree.node op head tail).numLeaves = head.numLeaves + (tail.map numLeaves).sum := by
  rw [numLeaves, numLeavesList_eq_sum]

/-- Every attack tree has at least one leaf. -/
theorem one_le_numLeaves (τ : AttackTree α) : 1 ≤ τ.numLeaves := by
  induction τ using AttackTree.induction with
  | leaf _ => simp
  | node _ _ _ ih _ => simp; omega

/-- The number of leaves never exceeds the total number of nodes. -/
theorem numLeaves_le_size (τ : AttackTree α) : τ.numLeaves ≤ τ.size := by
  induction τ using AttackTree.induction with
  | leaf _ => simp
  | node op head tail ihh iht =>
    simp only [numLeaves_node, size_node]
    have hsum : (tail.map numLeaves).sum ≤ (tail.map size).sum := by
      induction tail with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (iht t (List.mem_cons_self ..))
          (ih fun x hx => iht x (List.mem_cons_of_mem _ hx))
    omega

end AttackTree

/-! ### Transition systems -/

/-- A transition system `S = (S, δ, val)` over atomic propositions `PropVar`
(Definition `def:trans`, Section 4.2). -/
@[ext]
structure TransitionSystem (S : Type u) (PropVar : Type v) where
  /-- The transition relation `δ ⊆ S × S`. -/
  trans : S → S → Prop
  /-- The valuation function `val : S → P(Prop)`. -/
  val : S → Set PropVar

namespace TransitionSystem

variable {S : Type u} {PropVar : Type v}

/-- State `s` satisfies Boolean formula `φ` iff `val(s) ⊨ φ`. -/
@[expose]
def Satisfies (ts : TransitionSystem S PropVar) (s : S) (φ : BoolFormula PropVar) : Prop :=
  φ.Satisfies (ts.val s)

/-- Semantic unfolding of `TransitionSystem.Satisfies`. -/
theorem satisfies_iff (ts : TransitionSystem S PropVar) (s : S) (φ : BoolFormula PropVar) :
    ts.Satisfies s φ ↔ φ.Satisfies (ts.val s) := Iff.rfl

/-- The size `|S|` of a finite transition system is its number of states (Section 4.2). -/
@[expose]
def size (_ts : TransitionSystem S PropVar) [Fintype S] : ℕ :=
  Fintype.card S

end TransitionSystem

/-! ### Step chains (shared characterization of paths and histories) -/

/-- A finite non-empty sequence `s₀ :: … :: sₙ` such that `R sᵢ s_{i+1}` for every `0 ≤ i < n`. -/
@[expose]
def IsStepChain {S : Type u} (R : S → S → Prop) : List S → Prop
  | [] => False
  | [_] => True
  | s₀ :: s₁ :: rest => R s₀ s₁ ∧ IsStepChain R (s₁ :: rest)

namespace IsStepChain

variable {S : Type u} {R : S → S → Prop}

/-- A step chain is non-empty. -/
theorem ne_nil {π : List S} (h : IsStepChain R π) : π ≠ [] := by
  cases π with
  | nil => exact h.elim
  | cons _ _ => exact List.cons_ne_nil _ _

/-- A singleton sequence is always a step chain. -/
@[simp]
theorem singleton (s : S) : IsStepChain R [s] := trivial

/-- Index characterization of `IsStepChain`: non-empty and adjacent elements satisfy `R`. -/
theorem iff_forall_getElem {π : List S} :
    IsStepChain R π ↔
      π ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < π.length), R π[i] π[i + 1] := by
  induction π with
  | nil => simp [IsStepChain]
  | cons a rest ih =>
    cases rest with
    | nil => simp [IsStepChain]
    | cons b tail =>
      simp only [IsStepChain, ih]
      constructor
      · rintro ⟨hab, _, hall⟩
        refine ⟨List.cons_ne_nil _ _, fun i hi => ?_⟩
        cases i with
        | zero => exact hab
        | succ j => exact hall j (by simpa using hi)
      · rintro ⟨_, hall⟩
        exact ⟨hall 0 (by simp), List.cons_ne_nil _ _, fun j hj => hall (j + 1) (by simpa using hj)⟩

/-- Any non-empty prefix of a step chain is a step chain. -/
theorem of_prefix {π₁ π₂ : List S} (h : IsStepChain R π₂) (hpref : π₁ <+: π₂) (hne : π₁ ≠ []) :
    IsStepChain R π₁ := by
  rw [iff_forall_getElem] at h ⊢
  refine ⟨hne, fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ := hpref
  have hi₂ : i + 1 < (π₁ ++ t).length := by simp; omega
  have hstep := h.2 i hi₂
  rwa [List.getElem_append_left (by omega), List.getElem_append_left hi] at hstep

/-- Any non-empty suffix of a step chain is a step chain. -/
theorem of_suffix {π₁ π₂ : List S} (h : IsStepChain R π₂) (hsuf : π₁ <:+ π₂) (hne : π₁ ≠ []) :
    IsStepChain R π₁ := by
  rw [iff_forall_getElem] at h ⊢
  refine ⟨hne, fun i hi => ?_⟩
  obtain ⟨p, rfl⟩ := hsuf
  have hi₂ : (p.length + i) + 1 < (p ++ π₁).length := by simp; omega
  have hstep := h.2 (p.length + i) hi₂
  have h1 : (p ++ π₁)[p.length + i]'(by simp; omega) = π₁[i]'(by omega) := by
    rw [List.getElem_append_right (by omega)]
    simp
  have h2 : (p ++ π₁)[p.length + i + 1]'hi₂ = π₁[i + 1]'hi := by
    rw [List.getElem_append_right (by omega)]
    have : p.length + i + 1 - p.length = i + 1 := by omega
    simp [this]
  rwa [h1, h2] at hstep

/-- Any non-empty contiguous subslice `(π.drop i).take k` of a step chain is a step chain. -/
theorem of_take_drop {π : List S} (h : IsStepChain R π) {i k : ℕ}
    (hne : (π.drop i).take k ≠ []) : IsStepChain R ((π.drop i).take k) :=
  of_prefix (of_suffix h (List.drop_suffix i π) (by
    intro hnil; rw [hnil, List.take_nil] at hne; exact hne rfl))
    (List.take_prefix k _) hne

/-- Extending a step chain at the end along a valid transition yields a step chain. -/
theorem append_singleton {π : List S} {s : S} (h : IsStepChain R π)
    (hstep : R (π.getLast h.ne_nil) s) : IsStepChain R (π ++ [s]) := by
  induction π with
  | nil => exact h.ne_nil rfl |>.elim
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hstep, trivial⟩
    | cons b tail =>
      exact ⟨h.1, ih h.2 (by simpa using hstep)⟩

end IsStepChain

/-! ### Two-player concurrent game arenas -/

/-- The two players in a concurrent attack-tree game arena: Player 1 (Attacker) and
Player 2 (Defender). -/
inductive Player : Type
  | attacker
  | defender
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.attacker, .defender}
  complete := fun j => by cases j <;> simp

/-- A two-player concurrent game arena `G = (Pos, Act₁ × Act₂, δ, val)` over atomic propositions
`PropVar` (Section 3, Definition 3.1). -/
@[ext]
structure GameArena (Pos : Type u) (Act₁ : Type v₁) (Act₂ : Type v₂) (PropVar : Type w) where
  /-- The concurrent transition function `δ : Pos × Act₁ × Act₂ → Pos`. -/
  trans : Pos → Act₁ → Act₂ → Pos
  /-- The valuation function `val : Pos → P(Prop)`. -/
  val : Pos → Set PropVar

namespace GameArena

variable {Pos : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂} {PropVar : Type w}

/-- The action type of player `j` in arena `G`. -/
@[expose]
def PlayerAct (_G : GameArena Pos Act₁ Act₂ PropVar) : Player → Type (max v₁ v₂)
  | .attacker => ULift.{v₂} Act₁
  | .defender => ULift.{v₁} Act₂

/-- Position `v` satisfies Boolean formula `φ` iff `val(v) ⊨ φ`. -/
@[expose]
def Satisfies (G : GameArena Pos Act₁ Act₂ PropVar) (v : Pos) (φ : BoolFormula PropVar) : Prop :=
  φ.Satisfies (G.val v)

/-- One-step successors `Post(v) = {v' ∈ Pos | ∃ a ∈ Act, δ(v, a) = v'}` (Section 3). -/
@[expose]
def post (G : GameArena Pos Act₁ Act₂ PropVar) (v : Pos) : Set Pos :=
  {u | ∃ a₁ a₂, G.trans v a₁ a₂ = u}

/-- When both players have at least one action, every position has a successor (`Post(v) ≠ ∅`). -/
theorem post_nonempty (G : GameArena Pos Act₁ Act₂ PropVar) [Nonempty Act₁] [Nonempty Act₂]
    (v : Pos) : (G.post v).Nonempty := by
  obtain ⟨a₁⟩ := ‹Nonempty Act₁›
  obtain ⟨a₂⟩ := ‹Nonempty Act₂›
  exact ⟨G.trans v a₁ a₂, a₁, a₂, rfl⟩

/-- The transition system `S_G` associated with a game arena `G` by forgetting players
(Section 4.2). -/
@[expose]
def toTransitionSystem (G : GameArena Pos Act₁ Act₂ PropVar) :
    TransitionSystem Pos PropVar where
  trans u v := ∃ a₁ a₂, G.trans u a₁ a₂ = v
  val := G.val

/-- Transition relation of `G.toTransitionSystem`. -/
theorem toTransitionSystem_trans (G : GameArena Pos Act₁ Act₂ PropVar) (u v : Pos) :
    G.toTransitionSystem.trans u v ↔ ∃ a₁ a₂, G.trans u a₁ a₂ = v := Iff.rfl

/-- Propositional valuation of `G.toTransitionSystem`. -/
theorem toTransitionSystem_val (G : GameArena Pos Act₁ Act₂ PropVar) (v : Pos) :
    G.toTransitionSystem.val v = G.val v := rfl

/-- Satisfaction in `G` coincides with satisfaction in `G.toTransitionSystem`. -/
theorem satisfies_iff_toTransitionSystem (G : GameArena Pos Act₁ Act₂ PropVar)
    (v : Pos) (φ : BoolFormula PropVar) :
    G.Satisfies v φ ↔ G.toTransitionSystem.Satisfies v φ :=
  Iff.rfl

/-- An infinite sequence `ρ : ℕ → Pos` is a play in `G` (`ρ ∈ Plays(G)`) iff each consecutive
pair is linked by some joint action `(a₁, a₂)`. -/
@[expose]
def IsPlay (G : GameArena Pos Act₁ Act₂ PropVar) (ρ : ℕ → Pos) : Prop :=
  ∀ i : ℕ, ∃ a₁ a₂, G.trans (ρ i) a₁ a₂ = ρ (i + 1)

/-- The set `Plays(G)` of all plays of `G`. -/
@[expose]
def plays (G : GameArena Pos Act₁ Act₂ PropVar) : Set (ℕ → Pos) :=
  {ρ | G.IsPlay ρ}

/-- The set `Plays(G, v)` of all plays starting from position `v`. -/
@[expose]
def playsFrom (G : GameArena Pos Act₁ Act₂ PropVar) (v : Pos) : Set (ℕ → Pos) :=
  {ρ | G.IsPlay ρ ∧ ρ 0 = v}

/-- The non-empty prefix of length `k + 1` of an infinite play `ρ`. -/
@[expose]
def playPrefix (ρ : ℕ → Pos) (k : ℕ) : List Pos :=
  (List.range (k + 1)).map ρ

/-- The prefix `ρ[0 .. k]` splits as `ρ 0` followed by `ρ 1, …, ρ k`. -/
theorem playPrefix_eq_cons (ρ : ℕ → Pos) (k : ℕ) :
    playPrefix ρ k = ρ 0 :: (List.range k).map (fun i => ρ (i + 1)) := by
  simp only [playPrefix, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- Length of `playPrefix ρ k` is `k + 1`. -/
@[simp]
theorem length_playPrefix (ρ : ℕ → Pos) (k : ℕ) : (playPrefix ρ k).length = k + 1 := by
  simp [playPrefix]

/-- `playPrefix ρ k` is non-empty. -/
theorem playPrefix_ne_nil (ρ : ℕ → Pos) (k : ℕ) : playPrefix ρ k ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this

/-- Element access in `playPrefix ρ k`. -/
@[simp]
theorem getElem_playPrefix (ρ : ℕ → Pos) (k i : ℕ) (hi : i < (playPrefix ρ k).length) :
    (playPrefix ρ k)[i] = ρ i := by
  simp [playPrefix]

/-- `playPrefix ρ 0` is `[ρ 0]`. -/
@[simp]
theorem playPrefix_zero (ρ : ℕ → Pos) : playPrefix ρ 0 = [ρ 0] := rfl

/-- `playPrefix ρ (k + 1)` appends `ρ (k + 1)` to `playPrefix ρ k`. -/
theorem playPrefix_succ (ρ : ℕ → Pos) (k : ℕ) :
    playPrefix ρ (k + 1) = playPrefix ρ k ++ [ρ (k + 1)] := by
  simp [playPrefix, List.range_succ]

/-- The last element of `playPrefix ρ k` is `ρ k`. -/
@[simp]
theorem getLast_playPrefix (ρ : ℕ → Pos) (k : ℕ) :
    (playPrefix ρ k).getLast (playPrefix_ne_nil ρ k) = ρ k := by
  rw [List.getLast_eq_getElem]
  simp [playPrefix]

/-- `playPrefix ρ k` is a prefix of `playPrefix ρ m` whenever `k ≤ m`. -/
theorem playPrefix_isPrefix_of_le (ρ : ℕ → Pos) {k m : ℕ} (hkm : k ≤ m) :
    playPrefix ρ k <+: playPrefix ρ m := by
  induction hkm with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    rw [playPrefix_succ]
    exact ih.trans (List.prefix_append _ _)

/-- A finite sequence `h` is a history of `G` (`h ∈ Hist(G)`) iff it is a non-empty prefix of
some play of `G` (Section 3). -/
@[expose]
def IsHistory (G : GameArena Pos Act₁ Act₂ PropVar) (h : List Pos) : Prop :=
  ∃ ρ : ℕ → Pos, G.IsPlay ρ ∧ ∃ k : ℕ, h = playPrefix ρ k

/-- Every history is non-empty. -/
theorem IsHistory.ne_nil {G : GameArena Pos Act₁ Act₂ PropVar} {h : List Pos}
    (hh : G.IsHistory h) : h ≠ [] := by
  obtain ⟨ρ, -, k, rfl⟩ := hh
  exact playPrefix_ne_nil ρ k

/-- The set `Hist(G)` of all histories of `G`. -/
@[expose]
def histories (G : GameArena Pos Act₁ Act₂ PropVar) : Set (List Pos) :=
  {h | G.IsHistory h}

/-- The set `Hist(G, v)` of all histories of `G` starting from position `v`. -/
@[expose]
def historiesFrom (G : GameArena Pos Act₁ Act₂ PropVar) (v : Pos) : Set (List Pos) :=
  {h | G.IsHistory h ∧ ∃ rest, h = v :: rest}

/-- Every history is a step chain of `G.toTransitionSystem.trans`. -/
theorem IsHistory.isStepChain {G : GameArena Pos Act₁ Act₂ PropVar} {h : List Pos}
    (hh : G.IsHistory h) : IsStepChain G.toTransitionSystem.trans h := by
  obtain ⟨ρ, hρ, k, rfl⟩ := hh
  rw [IsStepChain.iff_forall_getElem]
  refine ⟨playPrefix_ne_nil ρ k, fun i hi => ?_⟩
  simp only [getElem_playPrefix]
  exact hρ i

/-- Conversely, when both action sets are non-empty, every step chain in `G.toTransitionSystem`
extends to an infinite play and is therefore a history of `G`. -/
theorem isHistory_iff_isStepChain (G : GameArena Pos Act₁ Act₂ PropVar)
    [Nonempty Act₁] [Nonempty Act₂] {h : List Pos} :
    G.IsHistory h ↔ IsStepChain G.toTransitionSystem.trans h := by
  refine ⟨IsHistory.isStepChain, fun hc => ?_⟩
  obtain ⟨a₁₀⟩ := ‹Nonempty Act₁›
  obtain ⟨a₂₀⟩ := ‹Nonempty Act₂›
  have hne := hc.ne_nil
  let lastV : Pos := h.getLast hne
  let tailPlay : ℕ → Pos := fun n => Nat.rec lastV (fun _ u => G.trans u a₁₀ a₂₀) n
  let ρ : ℕ → Pos := fun i =>
    if hi : i < h.length then h[i] else tailPlay (i - (h.length - 1))
  have hplay : G.IsPlay ρ := by
    intro i
    by_cases hi1 : i + 1 < h.length
    · have hi0 : i < h.length := by omega
      simp only [ρ, hi0, hi1, ↓reduceDIte]
      exact (IsStepChain.iff_forall_getElem.mp hc).2 i hi1
    · by_cases hi0 : i < h.length
      · have heq : i = h.length - 1 := by omega
        have hlast : h[i]'hi0 = lastV := by
          simp only [lastV, List.getLast_eq_getElem]
          congr 1
        have hsub : i + 1 - (h.length - 1) = 1 := by omega
        refine ⟨a₁₀, a₂₀, ?_⟩
        simp only [ρ, hi0, hi1, ↓reduceDIte, hlast, hsub, tailPlay]
        rfl
      · have hsub : i + 1 - (h.length - 1) = (i - (h.length - 1)) + 1 := by omega
        refine ⟨a₁₀, a₂₀, ?_⟩
        simp only [ρ, hi0, hi1, ↓reduceDIte, hsub, tailPlay]
  refine ⟨ρ, hplay, h.length - 1, ?_⟩
  apply List.ext_getElem
  · have hpos : 0 < h.length := List.length_pos_iff.mpr hne
    rw [length_playPrefix]
    omega
  · intro i hi₁ hi₂
    simp only [getElem_playPrefix, ρ, hi₁, ↓reduceDIte]

/-- Any non-empty prefix of a history is a history. -/
theorem IsHistory.of_prefix {G : GameArena Pos Act₁ Act₂ PropVar} {h₁ h₂ : List Pos}
    (hh : G.IsHistory h₂) (hpref : h₁ <+: h₂) (hne : h₁ ≠ []) : G.IsHistory h₁ := by
  obtain ⟨ρ, hρ, k, rfl⟩ := hh
  have hlen : h₁.length ≤ k + 1 := by
    have := hpref.length_le
    simpa using this
  have hpos : 0 < h₁.length := List.length_pos_iff.mpr hne
  refine ⟨ρ, hρ, h₁.length - 1, ?_⟩
  apply List.ext_getElem
  · rw [length_playPrefix]; omega
  · intro i hi₁ hi₂
    obtain ⟨t, ht⟩ := hpref
    have hopt := congrArg (fun l => l[i]?) ht
    rw [List.getElem?_append_left hi₁, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem (by rw [length_playPrefix]; omega)] at hopt
    have hidx : h₁[i]'hi₁ = (playPrefix ρ k)[i]'(by rw [length_playPrefix]; omega) :=
      Option.some.inj hopt
    simpa [getElem_playPrefix] using hidx

/-- The last position `last(h)` of a history `h`. -/
@[expose]
def lastPos (h : List Pos) (hne : h ≠ []) : Pos := h.getLast hne

/-- Subtype of valid histories of `G`. -/
abbrev History (G : GameArena Pos Act₁ Act₂ PropVar) := {h : List Pos // G.IsHistory h}

/-- A strategy for Attacker (Player 1): `μ : Hist(G) → Act₁`. -/
abbrev Strategy₁ (G : GameArena Pos Act₁ Act₂ PropVar) := G.History → Act₁

/-- A strategy for Defender (Player 2): `μ : Hist(G) → Act₂`. -/
abbrev Strategy₂ (G : GameArena Pos Act₁ Act₂ PropVar) := G.History → Act₂

/-- A strategy for player `j ∈ {Attacker, Defender}`: `μ : Hist(G) → Act_j`. -/
abbrev Strategy (G : GameArena Pos Act₁ Act₂ PropVar) (j : Player) :=
  G.History → G.PlayerAct j

/-- A history `h = v₀ … vₘ` is consistent with an Attacker strategy `μ` iff for every
`0 ≤ i < m`, there exists `a₂ ∈ Act₂` with `δ(vᵢ, (μ(v₀…vᵢ), a₂)) = v_{i+1}`. -/
@[expose]
def IsConsistentHistory₁ (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₁)
    (h : List Pos) : Prop :=
  ∃ hh : G.IsHistory h, ∀ (i : ℕ) (hi : i + 1 < h.length),
    ∃ a₂ : Act₂,
      G.trans (h[i]'(by omega))
        (μ ⟨h.take (i + 1), hh.of_prefix (List.take_prefix _ _) (by simp [hh.ne_nil])⟩)
        a₂ = h[i + 1]'hi

/-- A history `h = v₀ … vₘ` is consistent with a Defender strategy `μ` iff for every
`0 ≤ i < m`, there exists `a₁ ∈ Act₁` with `δ(vᵢ, (a₁, μ(v₀…vᵢ))) = v_{i+1}`. -/
@[expose]
def IsConsistentHistory₂ (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₂)
    (h : List Pos) : Prop :=
  ∃ hh : G.IsHistory h, ∀ (i : ℕ) (hi : i + 1 < h.length),
    ∃ a₁ : Act₁,
      G.trans (h[i]'(by omega))
        a₁
        (μ ⟨h.take (i + 1), hh.of_prefix (List.take_prefix _ _) (by simp [hh.ne_nil])⟩) =
        h[i + 1]'hi

/-- A history is consistent with a strategy `μ` of player `j`. -/
@[expose]
def IsConsistentHistory (G : GameArena Pos Act₁ Act₂ PropVar) :
    ∀ {j : Player}, G.Strategy j → List Pos → Prop
  | .attacker, μ, h => G.IsConsistentHistory₁ (fun x => (μ x).down) h
  | .defender, μ, h => G.IsConsistentHistory₂ (fun x => (μ x).down) h

/-- A play `ρ` is consistent with an Attacker strategy `μ` (`ρ ∈ Outcomes(μ)`) iff every
non-empty prefix `playPrefix ρ k` is a history consistent with `μ` (Section 3). -/
@[expose]
def outcomes₁ (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₁) : Set (ℕ → Pos) :=
  {ρ | G.IsPlay ρ ∧ ∀ k : ℕ, G.IsConsistentHistory₁ μ (playPrefix ρ k)}

/-- A play `ρ` is consistent with a Defender strategy `μ`. -/
@[expose]
def outcomes₂ (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₂) : Set (ℕ → Pos) :=
  {ρ | G.IsPlay ρ ∧ ∀ k : ℕ, G.IsConsistentHistory₂ μ (playPrefix ρ k)}

/-- Outcomes `Outcomes(μ)` of a strategy `μ` for player `j`. -/
@[expose]
def outcomes (G : GameArena Pos Act₁ Act₂ PropVar) :
    ∀ {j : Player}, G.Strategy j → Set (ℕ → Pos)
  | .attacker, μ => G.outcomes₁ (fun x => (μ x).down)
  | .defender, μ => G.outcomes₂ (fun x => (μ x).down)

/-- Stepwise characterization of `ρ ∈ Outcomes(μ)` for an Attacker strategy `μ`. -/
theorem mem_outcomes₁_iff (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₁)
    {ρ : ℕ → Pos} :
    ρ ∈ G.outcomes₁ μ ↔
      ∃ hρ : G.IsPlay ρ, ∀ i : ℕ, ∃ a₂ : Act₂,
        G.trans (ρ i) (μ ⟨playPrefix ρ i, ⟨ρ, hρ, i, rfl⟩⟩) a₂ = ρ (i + 1) := by
  constructor
  · rintro ⟨hρ, hcons⟩
    refine ⟨hρ, fun i => ?_⟩
    obtain ⟨_, hstep⟩ := hcons (i + 1)
    obtain ⟨a₂, ha₂⟩ := hstep i (by simp)
    have htake : (playPrefix ρ (i + 1)).take (i + 1) = playPrefix ρ i := by
      rw [playPrefix_succ, List.take_left' (by simp)]
    refine ⟨a₂, ?_⟩
    simpa only [getElem_playPrefix, htake] using ha₂
  · rintro ⟨hρ, hstep⟩
    refine ⟨hρ, fun k => ⟨⟨ρ, hρ, k, rfl⟩, fun i hi => ?_⟩⟩
    have hik : i + 1 ≤ k + 1 := by simp at hi; omega
    have htake : (playPrefix ρ k).take (i + 1) = playPrefix ρ i := by
      apply List.ext_getElem
      · simp; omega
      · intro r hr₁ hr₂
        simp [playPrefix]
    obtain ⟨a₂, ha₂⟩ := hstep i
    refine ⟨a₂, ?_⟩
    simpa only [getElem_playPrefix, htake] using ha₂

/-- Stepwise characterization of `ρ ∈ Outcomes(μ)` for a Defender strategy `μ`. -/
theorem mem_outcomes₂_iff (G : GameArena Pos Act₁ Act₂ PropVar) (μ : G.Strategy₂)
    {ρ : ℕ → Pos} :
    ρ ∈ G.outcomes₂ μ ↔
      ∃ hρ : G.IsPlay ρ, ∀ i : ℕ, ∃ a₁ : Act₁,
        G.trans (ρ i) a₁ (μ ⟨playPrefix ρ i, ⟨ρ, hρ, i, rfl⟩⟩) = ρ (i + 1) := by
  constructor
  · rintro ⟨hρ, hcons⟩
    refine ⟨hρ, fun i => ?_⟩
    obtain ⟨_, hstep⟩ := hcons (i + 1)
    obtain ⟨a₁, ha₁⟩ := hstep i (by simp)
    have htake : (playPrefix ρ (i + 1)).take (i + 1) = playPrefix ρ i := by
      rw [playPrefix_succ, List.take_left' (by simp)]
    refine ⟨a₁, ?_⟩
    simpa only [getElem_playPrefix, htake] using ha₁
  · rintro ⟨hρ, hstep⟩
    refine ⟨hρ, fun k => ⟨⟨ρ, hρ, k, rfl⟩, fun i hi => ?_⟩⟩
    have htake : (playPrefix ρ k).take (i + 1) = playPrefix ρ i := by
      apply List.ext_getElem
      · simp; simp at hi; omega
      · intro r hr₁ hr₂
        simp [playPrefix]
    obtain ⟨a₁, ha₁⟩ := hstep i
    refine ⟨a₁, ?_⟩
    simpa only [getElem_playPrefix, htake] using ha₁

/-- Any non-empty prefix of a consistent history is consistent with `μ`. -/
theorem IsConsistentHistory₁.of_prefix {G : GameArena Pos Act₁ Act₂ PropVar} {μ : G.Strategy₁}
    {h₁ h₂ : List Pos} (hc : G.IsConsistentHistory₁ μ h₂) (hpref : h₁ <+: h₂) (hne : h₁ ≠ []) :
    G.IsConsistentHistory₁ μ h₁ := by
  obtain ⟨hh₂, hstep⟩ := hc
  refine ⟨hh₂.of_prefix hpref hne, fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ := hpref
  have hi₂ : i + 1 < (h₁ ++ t).length := by simp; omega
  obtain ⟨a₂, ha₂⟩ := hstep i hi₂
  have htake : (h₁ ++ t).take (i + 1) = h₁.take (i + 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨a₂, ?_⟩
  simpa only [List.getElem_append_left (by omega : i < h₁.length),
    List.getElem_append_left hi, htake] using ha₂

/-- Any non-empty prefix of a Defender-consistent history is Defender-consistent. -/
theorem IsConsistentHistory₂.of_prefix {G : GameArena Pos Act₁ Act₂ PropVar} {μ : G.Strategy₂}
    {h₁ h₂ : List Pos} (hc : G.IsConsistentHistory₂ μ h₂) (hpref : h₁ <+: h₂) (hne : h₁ ≠ []) :
    G.IsConsistentHistory₂ μ h₁ := by
  obtain ⟨hh₂, hstep⟩ := hc
  refine ⟨hh₂.of_prefix hpref hne, fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ := hpref
  have hi₂ : i + 1 < (h₁ ++ t).length := by simp; omega
  obtain ⟨a₁, ha₁⟩ := hstep i hi₂
  have htake : (h₁ ++ t).take (i + 1) = h₁.take (i + 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨a₁, ?_⟩
  simpa only [List.getElem_append_left (by omega : i < h₁.length),
    List.getElem_append_left hi, htake] using ha₁

/-- Extending a history consistent with an Attacker strategy `μ` by one legal Defender reply
yields a consistent history. -/
theorem IsConsistentHistory₁.append_trans [Nonempty Act₁] [Nonempty Act₂]
    {G : GameArena Pos Act₁ Act₂ PropVar} {μ : G.Strategy₁} {h : List Pos}
    (hc : G.IsConsistentHistory₁ μ h) (a₂ : Act₂) :
    G.IsConsistentHistory₁ μ (h ++ [G.trans (h.getLast hc.1.ne_nil) (μ ⟨h, hc.1⟩) a₂]) := by
  obtain ⟨hh, hstep⟩ := hc
  set u := G.trans (h.getLast hh.ne_nil) (μ ⟨h, hh⟩) a₂
  have hchain : IsStepChain G.toTransitionSystem.trans (h ++ [u]) :=
    hh.isStepChain.append_singleton ⟨μ ⟨h, hh⟩, a₂, rfl⟩
  have hh' : G.IsHistory (h ++ [u]) := (G.isHistory_iff_isStepChain).mpr hchain
  refine ⟨hh', fun i hi => ?_⟩
  have hlen : (h ++ [u]).length = h.length + 1 := by simp
  by_cases hilt : i + 1 < h.length
  · obtain ⟨a₂', ha₂'⟩ := hstep i hilt
    have htake : (h ++ [u]).take (i + 1) = h.take (i + 1) :=
      List.take_append_of_le_length (by omega)
    refine ⟨a₂', ?_⟩
    simpa only [List.getElem_append_left (by omega : i < h.length),
      List.getElem_append_left hilt, htake] using ha₂'
  · have hi_eq : i = h.length - 1 := by omega
    have hi_lt : i < h.length := by have := List.length_pos_iff.mpr hh.ne_nil; omega
    have htake : (h ++ [u]).take (i + 1) = h := by
      have : i + 1 = h.length := by omega
      rw [this, List.take_left]
    have hlast : (h ++ [u])[i]'(by omega) = h.getLast hh.ne_nil := by
      rw [List.getElem_append_left hi_lt, List.getLast_eq_getElem]
      congr 1
    have hnext : (h ++ [u])[i + 1]'hi = u := by
      have : i + 1 = h.length := by omega
      simp [this]
    refine ⟨a₂, ?_⟩
    rw [hlast, hnext]
    simp only [htake]
    rfl

/-- Every history consistent with an Attacker strategy `μ` extends to an infinite outcome of `μ`. -/
theorem IsConsistentHistory₁.exists_mem_outcomes₁ [Nonempty Act₁] [Nonempty Act₂]
    {G : GameArena Pos Act₁ Act₂ PropVar} {μ : G.Strategy₁} {h : List Pos}
    (hc : G.IsConsistentHistory₁ μ h) :
    ∃ ρ ∈ G.outcomes₁ μ, h = playPrefix ρ (h.length - 1) := by
  obtain ⟨a₂₀⟩ := ‹Nonempty Act₂›
  let step : {w : List Pos // G.IsConsistentHistory₁ μ w} →
      {w : List Pos // G.IsConsistentHistory₁ μ w} := fun ⟨w, hw⟩ =>
    ⟨w ++ [G.trans (w.getLast hw.1.ne_nil) (μ ⟨w, hw.1⟩) a₂₀], hw.append_trans a₂₀⟩
  let seq : ℕ → {w : List Pos // G.IsConsistentHistory₁ μ w} :=
    fun n => Nat.rec ⟨h, hc⟩ (fun _ cur => step cur) n
  have hlen : ∀ n, (seq n).1.length = h.length + n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih => simp [seq, step, ih, Nat.add_assoc]
  have hpref : ∀ n, (seq n).1 <+: (seq (n + 1)).1 := fun n =>
    List.prefix_append _ _
  have hpref_le : ∀ {m n}, m ≤ n → (seq m).1 <+: (seq n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hpref _)
  have hpos : 0 < h.length := List.length_pos_iff.mpr hc.1.ne_nil
  let ρ : ℕ → Pos := fun i => (seq i).1[i]'(by have := hlen i; omega)
  have hget : ∀ (n i : ℕ) (hi : i < (seq n).1.length), (seq n).1[i]'hi = ρ i := by
    intro n i hi
    have hi_i : i < (seq i).1.length := by have := hlen i; omega
    by_cases hni : n ≤ i
    · obtain ⟨t, ht⟩ := hpref_le hni
      have hidx := congrArg (fun l => l[i]?) ht
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi_i] at hidx
      exact Option.some.inj hidx
    · obtain ⟨t, ht⟩ := hpref_le (Nat.le_of_not_ge hni)
      have hidx := congrArg (fun l => l[i]?) ht
      rw [List.getElem?_append_left hi_i, List.getElem?_eq_getElem hi_i,
        List.getElem?_eq_getElem hi] at hidx
      exact Option.some.inj hidx.symm
  have hseq_eq : ∀ n, (seq n).1 = playPrefix ρ (h.length - 1 + n) := by
    intro n
    apply List.ext_getElem
    · have := hlen n
      rw [length_playPrefix]
      omega
    · intro i hi₁ hi₂
      rw [getElem_playPrefix, hget n i hi₁]
  have hplay : G.IsPlay ρ := by
    intro i
    have hi1 : i + 1 < (seq (i + 1)).1.length := by have := hlen (i + 1); omega
    have hch := (seq (i + 1)).2.1.isStepChain
    have hstep := (IsStepChain.iff_forall_getElem.mp hch).2 i hi1
    simpa only [toTransitionSystem, hget (i + 1) i (by omega), hget (i + 1) (i + 1) hi1] using hstep
  have hout : ρ ∈ G.outcomes₁ μ := by
    refine ⟨hplay, fun k => ?_⟩
    have hpr : playPrefix ρ k <+: (seq k).1 := by
      rw [hseq_eq k]
      exact playPrefix_isPrefix_of_le ρ (by omega)
    exact (seq k).2.of_prefix hpr (playPrefix_ne_nil ρ k)
  exact ⟨ρ, hout, by simpa [seq] using hseq_eq 0⟩

/-- Symmetric extension of a history consistent with a Defender strategy `μ` by an Attacker move. -/
theorem IsConsistentHistory₂.append_trans [Nonempty Act₁] [Nonempty Act₂]
    {G : GameArena Pos Act₁ Act₂ PropVar} {μ : G.Strategy₂} {h : List Pos}
    (hc : G.IsConsistentHistory₂ μ h) (a₁ : Act₁) :
    G.IsConsistentHistory₂ μ (h ++ [G.trans (h.getLast hc.1.ne_nil) a₁ (μ ⟨h, hc.1⟩)]) := by
  obtain ⟨hh, hstep⟩ := hc
  set u := G.trans (h.getLast hh.ne_nil) a₁ (μ ⟨h, hh⟩)
  have hchain : IsStepChain G.toTransitionSystem.trans (h ++ [u]) :=
    hh.isStepChain.append_singleton ⟨a₁, μ ⟨h, hh⟩, rfl⟩
  have hh' : G.IsHistory (h ++ [u]) := (G.isHistory_iff_isStepChain).mpr hchain
  refine ⟨hh', fun i hi => ?_⟩
  have hlen : (h ++ [u]).length = h.length + 1 := by simp
  by_cases hilt : i + 1 < h.length
  · obtain ⟨a₁', ha₁'⟩ := hstep i hilt
    have htake : (h ++ [u]).take (i + 1) = h.take (i + 1) :=
      List.take_append_of_le_length (by omega)
    refine ⟨a₁', ?_⟩
    simpa only [List.getElem_append_left (by omega : i < h.length),
      List.getElem_append_left hilt, htake] using ha₁'
  · have hi_eq : i = h.length - 1 := by omega
    have hi_lt : i < h.length := by have := List.length_pos_iff.mpr hh.ne_nil; omega
    have htake : (h ++ [u]).take (i + 1) = h := by
      have : i + 1 = h.length := by omega
      rw [this, List.take_left]
    have hlast : (h ++ [u])[i]'(by omega) = h.getLast hh.ne_nil := by
      rw [List.getElem_append_left hi_lt, List.getLast_eq_getElem]
      congr 1
    have hnext : (h ++ [u])[i + 1]'hi = u := by
      have : i + 1 = h.length := by omega
      simp [this]
    refine ⟨a₁, ?_⟩
    rw [hlast, hnext]
    simp only [htake]
    rfl

/-- Every history consistent with a Defender strategy `μ` extends to an infinite outcome of `μ`. -/
theorem IsConsistentHistory₂.exists_mem_outcomes₂ [Nonempty Act₁] [Nonempty Act₂]
    {G : GameArena Pos Act₁ Act₂ PropVar} {μ : G.Strategy₂} {h : List Pos}
    (hc : G.IsConsistentHistory₂ μ h) :
    ∃ ρ ∈ G.outcomes₂ μ, h = playPrefix ρ (h.length - 1) := by
  obtain ⟨a₁₀⟩ := ‹Nonempty Act₁›
  let step : {w : List Pos // G.IsConsistentHistory₂ μ w} →
      {w : List Pos // G.IsConsistentHistory₂ μ w} := fun ⟨w, hw⟩ =>
    ⟨w ++ [G.trans (w.getLast hw.1.ne_nil) a₁₀ (μ ⟨w, hw.1⟩)], hw.append_trans a₁₀⟩
  let seq : ℕ → {w : List Pos // G.IsConsistentHistory₂ μ w} :=
    fun n => Nat.rec ⟨h, hc⟩ (fun _ cur => step cur) n
  have hlen : ∀ n, (seq n).1.length = h.length + n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih => simp [seq, step, ih, Nat.add_assoc]
  have hpref : ∀ n, (seq n).1 <+: (seq (n + 1)).1 := fun n =>
    List.prefix_append _ _
  have hpref_le : ∀ {m n}, m ≤ n → (seq m).1 <+: (seq n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hpref _)
  have hpos : 0 < h.length := List.length_pos_iff.mpr hc.1.ne_nil
  let ρ : ℕ → Pos := fun i => (seq i).1[i]'(by have := hlen i; omega)
  have hget : ∀ (n i : ℕ) (hi : i < (seq n).1.length), (seq n).1[i]'hi = ρ i := by
    intro n i hi
    have hi_i : i < (seq i).1.length := by have := hlen i; omega
    by_cases hni : n ≤ i
    · obtain ⟨t, ht⟩ := hpref_le hni
      have hidx := congrArg (fun l => l[i]?) ht
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi_i] at hidx
      exact Option.some.inj hidx
    · obtain ⟨t, ht⟩ := hpref_le (Nat.le_of_not_ge hni)
      have hidx := congrArg (fun l => l[i]?) ht
      rw [List.getElem?_append_left hi_i, List.getElem?_eq_getElem hi_i,
        List.getElem?_eq_getElem hi] at hidx
      exact Option.some.inj hidx.symm
  have hseq_eq : ∀ n, (seq n).1 = playPrefix ρ (h.length - 1 + n) := by
    intro n
    apply List.ext_getElem
    · have := hlen n
      rw [length_playPrefix]
      omega
    · intro i hi₁ hi₂
      rw [getElem_playPrefix, hget n i hi₁]
  have hplay : G.IsPlay ρ := by
    intro i
    have hi1 : i + 1 < (seq (i + 1)).1.length := by have := hlen (i + 1); omega
    have hch := (seq (i + 1)).2.1.isStepChain
    have hstep := (IsStepChain.iff_forall_getElem.mp hch).2 i hi1
    simpa only [toTransitionSystem, hget (i + 1) i (by omega), hget (i + 1) (i + 1) hi1] using hstep
  have hout : ρ ∈ G.outcomes₂ μ := by
    refine ⟨hplay, fun k => ?_⟩
    have hpr : playPrefix ρ k <+: (seq k).1 := by
      rw [hseq_eq k]
      exact playPrefix_isPrefix_of_le ρ (by omega)
    exact (seq k).2.of_prefix hpr (playPrefix_ne_nil ρ k)
  exact ⟨ρ, hout, by simpa [seq] using hseq_eq 0⟩

/-- A strategy `μ` for Attacker is winning from position `v` for winning condition `Γ₁` iff
`Outcomes(μ) ∩ Plays(G, v) ⊆ Γ₁` (Section 3). -/
@[expose]
def IsWinningStrategy (G : GameArena Pos Act₁ Act₂ PropVar) (Γ₁ : Set (ℕ → Pos))
    (v : Pos) (μ : G.Strategy₁) : Prop :=
  G.outcomes₁ μ ∩ G.playsFrom v ⊆ Γ₁

/-- The reachability winning condition `Γ₁ = {ρ ∈ Plays(G) | ∃ i, ρ i ∈ W₁}` for target set
`W₁ ⊆ Pos` (Section 3). -/
@[expose]
def reachabilityWin (G : GameArena Pos Act₁ Act₂ PropVar) (W₁ : Set Pos) : Set (ℕ → Pos) :=
  {ρ | G.IsPlay ρ ∧ ∃ i : ℕ, ρ i ∈ W₁}

/-- The target set `{v ∈ Pos | v ⊨ φ}` induced by a Boolean formula `φ` (Section 3). -/
@[expose]
def formulaTarget (G : GameArena Pos Act₁ Act₂ PropVar) (φ : BoolFormula PropVar) : Set Pos :=
  {v | G.Satisfies v φ}

end GameArena

end Papers.arxiv_2209_10322
