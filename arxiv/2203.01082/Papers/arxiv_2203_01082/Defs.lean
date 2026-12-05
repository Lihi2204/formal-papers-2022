module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, Nikita Slezkin, "CNF Encodings of Parity", arXiv:2203.01082,
   https://arxiv.org/abs/2203.01082. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Core Definitions for CNF Encodings of Parity

Core definitions and basic API for `arXiv:2203.01082` (*CNF Encodings of Parity*,
Section 2: `parity_cnf_encodings.tex`, lines 185--480), built directly on the canonical
`Cslib` / `CslibFrontier` carriers `Cslib.BooleanFunction`, `Cslib.BitString`,
`Cslib.Logic.PL.CNF`, and `Cslib.Circuits.Boolean.AltFormula`.

## Main definitions

* `Papers.arxiv_2203_01082.Encodes`: a CNF `φ : CNF (Fin n ⊕ Fin s)` encodes a
  Boolean function `f : BooleanFunction n` (`eq:enc`, `parity_cnf_encodings.tex:225-227`).
* `Papers.arxiv_2203_01082.Sigma3Formula`: depth-3 `OR ∘ AND ∘ OR` formula without clause
  sharing, matching `AltFormula n 3` (`parity_cnf_encodings.tex:326-328, 431-435`).
* `Papers.arxiv_2203_01082.Sigma3Circuit`: depth-3 `OR ∘ AND ∘ OR` circuit with explicit
  shared bottom-layer OR gates (`parity_cnf_encodings.tex:324-325, 431-435`).
* `Papers.arxiv_2203_01082.restrictAux` and `Papers.arxiv_2203_01082.expandAux`: restriction
  of a CNF encoding by a fixed auxiliary assignment and its `2 ^ s`-way expansion
  (`eq:expansion`, `parity_cnf_encodings.tex:347-349`).
-/

public section

namespace Papers.arxiv_2203_01082

open Finset Cslib Cslib.Logic.PL

/-- A CNF formula `φ` over `n` deterministic (input) variables `Fin n` and `s` non-deterministic
(auxiliary / guess) variables `Fin s` *encodes* a Boolean function `f : BooleanFunction n` if for
every `x : BitString n`, `f x = true` iff there exists `y : BitString s` satisfying `φ` at
`Sum.elim x y` (`eq:enc`, `parity_cnf_encodings.tex:221-228`). -/
def Encodes {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, φ.eval (Sum.elim x y) = true

/-- Semantic characterization of `Encodes`. -/
theorem encodes_iff {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n} :
    Encodes φ f ↔
      ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, φ.eval (Sum.elim x y) = true :=
  Iff.rfl

/-- If `φ` encodes `f` and `f x = true`, there exists an auxiliary assignment satisfying `φ`. -/
theorem Encodes.exists_aux {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) {x : BitString n} (hx : f x = true) :
    ∃ y : BitString s, φ.eval (Sum.elim x y) = true :=
  (h x).1 hx

/-- If `φ` encodes `f` and `φ.eval (Sum.elim x y) = true`, then `f x = true`. -/
theorem Encodes.eval_true {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) {x : BitString n} {y : BitString s}
    (hφ : φ.eval (Sum.elim x y) = true) : f x = true :=
  (h x).2 ⟨y, hφ⟩

/-- If `φ` encodes `f` and `f x = false`, then every auxiliary assignment falsifies `φ`. -/
theorem Encodes.eval_false {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) {x : BitString n} (hx : f x = false) (y : BitString s) :
    φ.eval (Sum.elim x y) = false := by
  by_contra hne
  have ht : φ.eval (Sum.elim x y) = true := Bool.eq_true_of_not_eq_false hne
  exact Bool.false_ne_true (hx.symm.trans (h.eval_true ht))

/-- If `f` takes the value `false` on some input, any CNF encoding `f` has at least one clause. -/
theorem Encodes.one_le_length_of_exists_false {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    {f : BooleanFunction n} (h : Encodes φ f) (hfalse : ∃ x, f x = false) :
    1 ≤ φ.length := by
  obtain ⟨x, hx⟩ := hfalse
  by_contra hlt
  have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
  have ht : φ.eval (Sum.elim x (fun _ => false)) = true := by rw [hnil, CNF.eval_nil]
  exact Bool.false_ne_true (hx.symm.trans (h.eval_true ht))

/-- If `f` is non-constant, any `k`-CNF encoding `f` must have `1 ≤ k`. -/
theorem Encodes.one_le_width_of_nonconst {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    {f : BooleanFunction n} (h : Encodes φ f) (hk : ∀ c ∈ φ, c.length ≤ k)
    (htrue : ∃ x, f x = true) (hfalse : ∃ x, f x = false) : 1 ≤ k := by
  by_contra hk0
  have hk_eq : k = 0 := by omega
  subst hk_eq
  obtain ⟨x₁, hx₁⟩ := htrue
  obtain ⟨y₁, hy₁⟩ := h.exists_aux hx₁
  have hlen : 1 ≤ φ.length := h.one_le_length_of_exists_false hfalse
  obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos (by omega : 0 < φ.length)
  have hcnil : c = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hk c hc))
  have hct : c.eval (Sum.elim x₁ y₁) = true := (CNF.eval_eq_true_iff _ φ).1 hy₁ c hc
  rw [hcnil, Clause.eval_nil] at hct
  exact Bool.false_ne_true hct

/-! ### Restricting and expanding auxiliary variables -/

/-- Check whether a clause `c` over `Fin n ⊕ Fin s` is already satisfied by an auxiliary
assignment `y : BitString s`. -/
def clauseSatByAux {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) (y : BitString s) : Bool :=
  c.any fun l =>
    match l.1 with
    | Sum.inl _ => false
    | Sum.inr j => y j == l.2

/-- Remove all auxiliary-variable literals from a clause `c` over `Fin n ⊕ Fin s`. -/
def clauseStripAux {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) : Clause (Fin n) :=
  c.filterMap fun l =>
    match l.1 with
    | Sum.inl i => some (i, l.2)
    | Sum.inr _ => none

/-- `clauseSatByAux c y = true` iff some auxiliary literal of `c` holds under `y`. -/
theorem clauseSatByAux_eq_true_iff {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) (y : BitString s) :
    clauseSatByAux c y = true ↔ ∃ j b, (Sum.inr j, b) ∈ c ∧ y j = b := by
  simp only [clauseSatByAux, List.any_eq_true]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hsat⟩
    cases v with
    | inl i => simp at hsat
    | inr j => exact ⟨j, b, hmem, beq_iff_eq.1 hsat⟩
  · rintro ⟨j, b, hmem, hy⟩
    exact ⟨(Sum.inr j, b), hmem, beq_iff_eq.2 hy⟩

/-- Membership in `clauseStripAux c`. -/
theorem mem_clauseStripAux {n s : ℕ} {c : Clause (Fin n ⊕ Fin s)} {l : Literal (Fin n)} :
    l ∈ clauseStripAux c ↔ (Sum.inl l.1, l.2) ∈ c := by
  obtain ⟨i, b⟩ := l
  simp only [clauseStripAux, List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, b'⟩, hmem, hsome⟩
    cases v with
    | inl i' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      exact hmem
    | inr j => simp at hsome
  · intro hmem
    exact ⟨(Sum.inl i, b), hmem, rfl⟩

/-- Stripping auxiliary literals does not increase clause length. -/
theorem length_clauseStripAux_le {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) :
    (clauseStripAux c).length ≤ c.length :=
  List.length_filterMap_le _ _

/-- Evaluation of a clause over `Fin n ⊕ Fin s` decomposes into auxiliary satisfaction and the
stripped deterministic clause. -/
theorem clause_eval_sum_elim_iff {n s : ℕ} (c : Clause (Fin n ⊕ Fin s))
    (x : BitString n) (y : BitString s) :
    c.eval (Sum.elim x y) = true ↔
      clauseSatByAux c y = true ∨ (clauseStripAux c).eval x = true := by
  rw [Clause.eval_eq_true_iff, clauseSatByAux_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hev⟩
    cases v with
    | inl i => exact Or.inr ⟨(i, b), mem_clauseStripAux.2 hmem, hev⟩
    | inr j => exact Or.inl ⟨j, b, hmem, hev⟩
  · rintro (⟨j, b, hmem, hy⟩ | ⟨⟨i, b⟩, hmem, hx⟩)
    · exact ⟨(Sum.inr j, b), hmem, hy⟩
    · exact ⟨(Sum.inl i, b), mem_clauseStripAux.1 hmem, hx⟩

/-- Restrict a CNF `φ` over `Fin n ⊕ Fin s` by fixing auxiliary variables to `y : BitString s`:
drop clauses already satisfied by `y`, and strip auxiliary literals from the remaining clauses. -/
def restrictAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (y : BitString s) : CNF (Fin n) :=
  (φ.filter fun c => !clauseSatByAux c y).map clauseStripAux

/-- Evaluating `restrictAux φ y` at `x` agrees with evaluating `φ` at `Sum.elim x y`. -/
theorem eval_restrictAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s))
    (x : BitString n) (y : BitString s) :
    (restrictAux φ y).eval x = φ.eval (Sum.elim x y) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [restrictAux, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h c hc
    rw [clause_eval_sum_elim_iff]
    by_cases hsat : clauseSatByAux c y = true
    · exact Or.inl hsat
    · exact Or.inr (h (clauseStripAux c) ⟨c, ⟨hc, Bool.eq_false_iff.2 hsat⟩, rfl⟩)
  · rintro h c' ⟨c, ⟨hc, hunsat⟩, rfl⟩
    rcases (clause_eval_sum_elim_iff c x y).1 (h c hc) with hsat | hstrip
    · exact absurd (hunsat.symm.trans hsat) Bool.false_ne_true
    · exact hstrip

/-- Restricting auxiliary variables does not increase the number of clauses. -/
theorem length_restrictAux_le {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (y : BitString s) :
    (restrictAux φ y).length ≤ φ.length := by
  rw [restrictAux, List.length_map]
  exact List.length_filter_le _ _

/-- Every clause of `restrictAux φ y` has the form `clauseStripAux c` for some `c ∈ φ`. -/
theorem exists_stripAux_of_mem_restrictAux {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {y : BitString s}
    {c' : Clause (Fin n)} (hc' : c' ∈ restrictAux φ y) :
    ∃ c ∈ φ, c' = clauseStripAux c := by
  simp only [restrictAux, List.mem_map, List.mem_filter] at hc'
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := hc'
  exact ⟨c, hc, rfl⟩

/-- Restricting auxiliary variables preserves clause width bounds. -/
theorem width_restrictAux_le {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hk : ∀ c ∈ φ, c.length ≤ k) (y : BitString s) :
    ∀ c ∈ restrictAux φ y, c.length ≤ k := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := exists_stripAux_of_mem_restrictAux hc'
  exact (length_clauseStripAux_le c).trans (hk c hc)

/-! ### Depth-3 formulas and circuits (`Σ₃(t, r)`) -/

/-- A `Σ₃`-formula (`OR ∘ AND ∘ OR`, no gate sharing) over `n` variables is a list of CNFs,
definitionally matching `Cslib.Circuits.Boolean.AltFormula n 3`
(`parity_cnf_encodings.tex:326-328, 431-435`). -/
abbrev Sigma3Formula (n : ℕ) : Type := List (CNF (Fin n))

namespace Sigma3Formula

/-- Evaluate a `Σ₃`-formula as the disjunction of its CNFs. -/
def eval {n : ℕ} (F : Sigma3Formula n) (x : BitString n) : Bool :=
  F.any fun φ => φ.eval x

/-- Number of AND gates on the second layer of a `Σ₃`-formula. -/
def andCount {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  F.length

/-- Number of OR gates on the third layer of a `Σ₃`-formula (without sharing). -/
def orCount {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  (F.map List.length).sum

/-- Size of a `Σ₃`-formula: total number of gates excluding the top output OR gate
(`parity_cnf_encodings.tex:431-435`). -/
def size {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  F.andCount + F.orCount

/-- `andCount` equals the number of CNFs in the formula. -/
theorem andCount_eq_length {n : ℕ} (F : Sigma3Formula n) : F.andCount = F.length := by rfl

/-- `orCount` equals the sum of clause counts across the CNFs in the formula. -/
theorem orCount_eq_sum {n : ℕ} (F : Sigma3Formula n) : F.orCount = (F.map List.length).sum := by rfl

/-- `size` equals `andCount + orCount`. -/
theorem size_eq_add {n : ℕ} (F : Sigma3Formula n) : F.size = F.andCount + F.orCount := by rfl

/-- Semantic characterization of `Sigma3Formula.eval`. -/
theorem eval_eq_true_iff {n : ℕ} (F : Sigma3Formula n) (x : BitString n) :
    F.eval x = true ↔ ∃ φ ∈ F, φ.eval x = true :=
  List.any_eq_true

/-- Agreement with `Cslib.Circuits.Boolean.AltFormula.eval .or`. -/
theorem eval_eq_altFormula_eval {n : ℕ} (F : Sigma3Formula n) (x : BitString n) :
    F.eval x = Cslib.Circuits.Boolean.AltFormula.eval (d := 3) .or F x := by
  rfl

/-- Agreement with `Cslib.Circuits.Boolean.AltFormula.size` (which counts the output gate). -/
theorem size_add_one_eq_altFormula_size {n : ℕ} (F : Sigma3Formula n) :
    F.size + 1 = Cslib.Circuits.Boolean.AltFormula.size (d := 3) F := by
  have hcl (c : Clause (Fin n)) :
      Cslib.Circuits.Boolean.AltFormula.size (d := 1) c = 1 := by
    have h0 : (c.map (Cslib.Circuits.Boolean.AltFormula.size (d := 0))).sum = 0 :=
      List.sum_eq_zero fun k hk => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hk
        rfl
    change 1 + (c.map (Cslib.Circuits.Boolean.AltFormula.size (d := 0))).sum = 1
    rw [h0]
  have hcnf (φ : CNF (Fin n)) :
      Cslib.Circuits.Boolean.AltFormula.size (d := 2) φ = 1 + φ.length := by
    change 1 + (φ.map (Cslib.Circuits.Boolean.AltFormula.size (d := 1))).sum = 1 + φ.length
    have h1 : φ.map (Cslib.Circuits.Boolean.AltFormula.size (d := 1)) =
        List.replicate φ.length 1 := by
      induction φ with
      | nil => rfl
      | cons c φ ih => simp [hcl c, ih, List.replicate_succ]
    rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
  have hsum : (F.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum =
      F.length + (F.map List.length).sum := by
    induction F with
    | nil => rfl
    | cons φ F ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hcnf φ, ih]
      omega
  change F.andCount + F.orCount + 1 =
    1 + (F.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum
  rw [hsum, andCount, orCount]
  omega

/-- Number of distinct bottom-layer clauses (as sets of literals) across a `Σ₃`-formula. -/
def distinctClauseCount {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  #(F.flatten.map List.toFinset).toFinset

/-- `distinctClauseCount` equals the cardinality of the deduplicated clause set. -/
theorem distinctClauseCount_eq_card {n : ℕ} (F : Sigma3Formula n) :
    F.distinctClauseCount = #(F.flatten.map List.toFinset).toFinset := by rfl

/-- The number of distinct bottom clauses is at most `orCount`. -/
theorem distinctClauseCount_le_orCount {n : ℕ} (F : Sigma3Formula n) :
    F.distinctClauseCount ≤ F.orCount := by
  calc F.distinctClauseCount
      ≤ (F.flatten.map List.toFinset).length := List.toFinset_card_le _
    _ = F.flatten.length := List.length_map _
    _ = F.orCount := List.length_flatten

end Sigma3Formula

/-- A `Σ₃`-circuit (`OR ∘ AND ∘ OR` allowing shared bottom-layer clauses) over `n` variables:
`numClauses` bottom-layer OR gates of literals, `numAnds` middle-layer AND gates each selecting a
subset of bottom OR gates, and one implicit top output OR gate
(`parity_cnf_encodings.tex:324-325, 431-435`). -/
structure Sigma3Circuit (n : ℕ) where
  /-- Number of bottom-layer OR gates (clauses). -/
  numClauses : ℕ
  /-- The bottom-layer OR gates (clauses). -/
  clauses : Fin numClauses → Clause (Fin n)
  /-- Number of middle-layer AND gates. -/
  numAnds : ℕ
  /-- For each middle-layer AND gate, the set of bottom clauses feeding into it. -/
  andGates : Fin numAnds → Finset (Fin numClauses)

namespace Sigma3Circuit

/-- Evaluate a `Σ₃`-circuit on `x : BitString n`. -/
def eval {n : ℕ} (C : Sigma3Circuit n) (x : BitString n) : Bool :=
  decide (∃ j : Fin C.numAnds, ∀ i ∈ C.andGates j, (C.clauses i).eval x = true)

/-- Size of a `Σ₃`-circuit: total number of gates excluding the top output OR gate
(`parity_cnf_encodings.tex:431-435`). -/
def size {n : ℕ} (C : Sigma3Circuit n) : ℕ :=
  C.numAnds + C.numClauses

/-- `Sigma3Circuit.size` equals `numAnds + numClauses`. -/
theorem size_eq_add {n : ℕ} (C : Sigma3Circuit n) : C.size = C.numAnds + C.numClauses := by rfl

/-- Semantic characterization of `Sigma3Circuit.eval`. -/
theorem eval_eq_true_iff {n : ℕ} (C : Sigma3Circuit n) (x : BitString n) :
    C.eval x = true ↔ ∃ j : Fin C.numAnds, ∀ i ∈ C.andGates j, (C.clauses i).eval x = true := by
  simp [eval]

/-- Expand a `Σ₃`-circuit into a `Σ₃`-formula by duplicating shared clauses across AND gates. -/
noncomputable def toFormula {n : ℕ} (C : Sigma3Circuit n) : Sigma3Formula n :=
  (List.finRange C.numAnds).map fun j => (C.andGates j).toList.map C.clauses

/-- `toFormula` computes the same Boolean function as `C`. -/
theorem eval_toFormula {n : ℕ} (C : Sigma3Circuit n) (x : BitString n) :
    C.toFormula.eval x = C.eval x := by
  rw [Bool.eq_iff_iff, Sigma3Formula.eval_eq_true_iff, eval_eq_true_iff]
  simp only [toFormula, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨φ, ⟨j, rfl⟩, hφ⟩
    refine ⟨j, fun i hi => ?_⟩
    exact (CNF.eval_eq_true_iff x _).1 hφ (C.clauses i) (List.mem_map.2 ⟨i, mem_toList.2 hi, rfl⟩)
  · rintro ⟨j, hj⟩
    refine ⟨(C.andGates j).toList.map C.clauses, ⟨j, rfl⟩, ?_⟩
    rw [CNF.eval_map_eq_true_iff]
    intro i hi
    exact hj i (mem_toList.1 hi)

/-- `toFormula` preserves the number of middle-layer AND gates. -/
theorem andCount_toFormula {n : ℕ} (C : Sigma3Circuit n) :
    C.toFormula.andCount = C.numAnds := by
  simp [Sigma3Formula.andCount, toFormula]

/-- Helper: if every element of `l` maps to at most `B`, then `(l.map f).sum ≤ l.length * B`. -/
private theorem list_sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [Nat.succ_mul]
    omega

/-- `toFormula` has at most `C.numAnds * C.numClauses` bottom OR gates. -/
theorem orCount_toFormula_le {n : ℕ} (C : Sigma3Circuit n) :
    C.toFormula.orCount ≤ C.numAnds * C.numClauses := by
  have hle : ∀ j : Fin C.numAnds, ((C.andGates j).toList.map C.clauses).length ≤ C.numClauses := by
    intro j
    rw [List.length_map, length_toList]
    exact (card_le_univ _).trans_eq (Fintype.card_fin C.numClauses)
  rw [Sigma3Formula.orCount, toFormula, List.map_map]
  have hbound := list_sum_map_le_mul (List.finRange C.numAnds)
    (List.length ∘ fun j => (C.andGates j).toList.map C.clauses) C.numClauses (fun j _ => hle j)
  simpa only [List.length_finRange] using hbound

/-- Every distinct clause in `C.toFormula` comes from one of `C.clauses`. -/
theorem distinctClauseCount_toFormula_le {n : ℕ} (C : Sigma3Circuit n) :
    C.toFormula.distinctClauseCount ≤ C.numClauses := by
  have hsub : (C.toFormula.flatten.map List.toFinset).toFinset ⊆
      (univ : Finset (Fin C.numClauses)).image fun i => (C.clauses i).toFinset := by
    intro S hS
    simp only [List.mem_toFinset, List.mem_map, List.mem_flatten, toFormula] at hS
    obtain ⟨c, ⟨φ, ⟨j, -, rfl⟩, hc⟩, rfl⟩ := hS
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact mem_image.2 ⟨i, mem_univ i, rfl⟩
  exact (card_le_card hsub).trans ((card_image_le).trans_eq (Fintype.card_fin C.numClauses))

end Sigma3Circuit

/-! ### Expansion of a CNF encoding -/

/-- Expand a CNF encoding `φ` over `Fin n ⊕ Fin s` into a `Σ₃`-formula with `2 ^ s` CNFs
(`eq:expansion`, `parity_cnf_encodings.tex:347-349`). -/
noncomputable def expandAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) : Sigma3Formula n :=
  (univ : Finset (BitString s)).toList.map (restrictAux φ)

/-- `expandAux φ` has exactly `2 ^ s` middle-layer AND gates. -/
theorem andCount_expandAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) :
    (expandAux φ).andCount = 2 ^ s := by
  rw [Sigma3Formula.andCount, expandAux, List.length_map, length_toList, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Every CNF in `expandAux φ` equals `restrictAux φ y` for some auxiliary assignment `y`. -/
theorem exists_restrictAux_of_mem_expandAux {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    {ψ : CNF (Fin n)} (hψ : ψ ∈ expandAux φ) :
    ∃ y : BitString s, ψ = restrictAux φ y := by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hψ
  exact ⟨y, rfl⟩

/-- `expandAux φ` has at most `φ.length * 2 ^ s` bottom-layer OR gates. -/
theorem orCount_expandAux_le {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) :
    (expandAux φ).orCount ≤ φ.length * 2 ^ s := by
  rw [Sigma3Formula.orCount, expandAux, List.map_map]
  have hbound := Sigma3Circuit.list_sum_map_le_mul (univ : Finset (BitString s)).toList
    (List.length ∘ restrictAux φ) φ.length (fun y _ => length_restrictAux_le φ y)
  have hlen : (univ : Finset (BitString s)).toList.length = 2 ^ s := by
    rw [length_toList, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hlen, Nat.mul_comm] at hbound
  exact hbound

/-- `expandAux φ` evaluates to `true` at `x` iff `φ` is satisfied for some auxiliary assignment. -/
theorem eval_expandAux_eq_true_iff {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (x : BitString n) :
    (expandAux φ).eval x = true ↔ ∃ y : BitString s, φ.eval (Sum.elim x y) = true := by
  simp [expandAux, Sigma3Formula.eval_eq_true_iff, eval_restrictAux]

/-- If `φ` encodes `f`, then `expandAux φ` computes `f`. -/
theorem eval_expandAux_of_encodes {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) (x : BitString n) : (expandAux φ).eval x = f x := by
  rw [Bool.eq_iff_iff, eval_expandAux_eq_true_iff, ← h x]

/-- The number of distinct clauses across `expandAux φ` is at most `φ.length`. -/
theorem distinctClauseCount_expandAux_le {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) :
    (expandAux φ).distinctClauseCount ≤ φ.length := by
  have hsub : ((expandAux φ).flatten.map List.toFinset).toFinset ⊆
      (φ.map fun c => (clauseStripAux c).toFinset).toFinset := by
    intro S hS
    simp only [List.mem_toFinset, List.mem_map, List.mem_flatten, expandAux] at hS ⊢
    obtain ⟨c', ⟨ψ, ⟨y, -, rfl⟩, hc'⟩, rfl⟩ := hS
    obtain ⟨c, hc, rfl⟩ := exists_stripAux_of_mem_restrictAux hc'
    exact ⟨c, hc, rfl⟩
  calc (expandAux φ).distinctClauseCount
      ≤ #(φ.map fun c => (clauseStripAux c).toFinset).toFinset := card_le_card hsub
    _ ≤ (φ.map fun c => (clauseStripAux c).toFinset).length := List.toFinset_card_le _
    _ = φ.length := List.length_map _

end Papers.arxiv_2203_01082
