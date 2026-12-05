module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "One-sorted Program Algebras", arXiv:2205.03311, https://arxiv.org/abs/2205.03311. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03311.Defs
public import Papers.arxiv_2205_03311.KozenCompleteness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Two-Sorted KAT Equational Theory and Kozen–Smith Relational Completeness

This file formalizes the two-sorted syntax and equational theory of Kleene algebras with tests
(Section 2, `sec:KAT`) and proves the Kozen–Smith (1997) relational completeness theorem
`KAT = frKAT = rKAT` unconditionally under standard Lean axioms, reducing KAT equations over
guarded strings to matrix regular expressions and applying Kozen's completeness theorem
(`kaEval_eq_of_matches'_eq`).

## Main definitions

- `TestTerm`, `KATTerm`: two-sorted KAT test and program terms (Section 2, `sec:KAT`).
- `KATValuation`, `KATHolds`, `KATTheory`, `RKATTheory`, `FullRKATTheory`: KAT valuations and
  the equational theories of KAT, general relational KAT, and full relational KAT.

## Main results

- `kat_eq_iff_fullRelKAT_eq`: a KAT equation holds in all KATs (at universe `u`) iff it holds
  in all full relational KATs `RelKA.fullKAT S` (at universe `u`).
- `kat_eq_iff_rkat_eq`: Kozen–Smith (1997), `KAT = rKAT` (cited in Sections 2 and 6).
-/

public section

namespace Papers.arxiv_2205_03311

open scoped Computability Matrix

local infix:50 " ≤ₘ " => MatLE

universe u

/-! ### Two-sorted KAT syntax and equational theories (Section 2) -/

/-- Test terms in the two-sorted language of KAT (Section 2, `sec:KAT`, lines 102–106). -/
inductive TestTerm : Type
  /-- Test variable `b_n`. -/
  | var (n : ℕ)
  /-- Constant `0`. -/
  | zero
  /-- Constant `1`. -/
  | one
  /-- Test complement `b̄`. -/
  | neg (b : TestTerm)
  /-- Test conjunction `b · c`. -/
  | mul (b c : TestTerm)
  /-- Test disjunction `b + c`. -/
  | add (b c : TestTerm)
  deriving DecidableEq, Repr

/-- Program terms in the two-sorted language of KAT (Section 2, `sec:KAT`, lines 102–106). -/
inductive KATTerm : Type
  /-- Program variable `p_n`. -/
  | progVar (n : ℕ)
  /-- Coercion of a test term into a program term. -/
  | test (b : TestTerm)
  /-- Program choice `p + q`. -/
  | add (p q : KATTerm)
  /-- Sequential composition `p · q`. -/
  | mul (p q : KATTerm)
  /-- Iteration `p∗`. -/
  | star (p : KATTerm)
  deriving DecidableEq, Repr

/-- A `ℬ`-valuation into a KAT `ℬ` (Section 2, lines 107–112). -/
structure KATValuation {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) where
  /-- Assignment of program variables `p_n ↦ K`. -/
  progVal : ℕ → K
  /-- Assignment of test variables `b_n ↦ B`. -/
  testVal : ℕ → K
  /-- Every test variable evaluates inside `ℬ.tests`. -/
  testVal_mem : ∀ n : ℕ, testVal n ∈ ℬ.tests

/-- Evaluation of a KAT test term under a `ℬ`-valuation. -/
def TestTerm.eval {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ) :
    TestTerm → K
  | .var n => v.testVal n
  | .zero => 0
  | .one => 1
  | .neg b => ℬ.neg (b.eval ℬ v)
  | .mul b c => b.eval ℬ v * c.eval ℬ v
  | .add b c => b.eval ℬ v + c.eval ℬ v

@[simp] theorem TestTerm.eval_var {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (n : ℕ) : (TestTerm.var n).eval ℬ v = v.testVal n := by rfl

@[simp] theorem TestTerm.eval_zero {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) : TestTerm.zero.eval ℬ v = 0 := by rfl

@[simp] theorem TestTerm.eval_one {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) : TestTerm.one.eval ℬ v = 1 := by rfl

@[simp] theorem TestTerm.eval_neg {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (b : TestTerm) : (b.neg).eval ℬ v = ℬ.neg (b.eval ℬ v) := by rfl

@[simp] theorem TestTerm.eval_mul {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (b c : TestTerm) :
    (b.mul c).eval ℬ v = b.eval ℬ v * c.eval ℬ v := by rfl

@[simp] theorem TestTerm.eval_add {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (b c : TestTerm) :
    (b.add c).eval ℬ v = b.eval ℬ v + c.eval ℬ v := by rfl

/-- Every test term evaluates into `ℬ.tests`. -/
theorem TestTerm.eval_mem {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ)
    (b : TestTerm) : b.eval ℬ v ∈ ℬ.tests := by
  induction b with
  | var n => exact v.testVal_mem n
  | zero => exact ℬ.zero_mem
  | one => exact ℬ.one_mem
  | neg b ih => exact ℬ.neg_mem ih
  | mul b c ihb ihc => exact ℬ.mul_mem ihb ihc
  | add b c ihb ihc => exact ℬ.add_mem ihb ihc

/-- Evaluation of a KAT program term under a `ℬ`-valuation. -/
def KATTerm.eval {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ) :
    KATTerm → K
  | .progVar n => v.progVal n
  | .test b => b.eval ℬ v
  | .add p q => p.eval ℬ v + q.eval ℬ v
  | .mul p q => p.eval ℬ v * q.eval ℬ v
  | .star p => (p.eval ℬ v)∗

@[simp] theorem KATTerm.eval_progVar {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (n : ℕ) : (KATTerm.progVar n).eval ℬ v = v.progVal n := by rfl

@[simp] theorem KATTerm.eval_test {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (b : TestTerm) : (KATTerm.test b).eval ℬ v = b.eval ℬ v := by rfl

@[simp] theorem KATTerm.eval_add {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (p q : KATTerm) :
    (p.add q).eval ℬ v = p.eval ℬ v + q.eval ℬ v := by rfl

@[simp] theorem KATTerm.eval_mul {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (p q : KATTerm) :
    (p.mul q).eval ℬ v = p.eval ℬ v * q.eval ℬ v := by rfl

@[simp] theorem KATTerm.eval_star {K : Type u} [KleeneAlgebra K] (ℬ : KAT K)
    (v : KATValuation ℬ) (p : KATTerm) : (p.star).eval ℬ v = (p.eval ℬ v)∗ := by rfl

/-- Validity of a KAT equation `p ≈ q` in a single KAT `ℬ` (all `ℬ`-valuations). -/
def KATHolds {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (p q : KATTerm) : Prop :=
  ∀ v : KATValuation ℬ, p.eval ℬ v = q.eval ℬ v

/-- Characterization of `KATHolds`. -/
theorem katHolds_iff {K : Type u} [KleeneAlgebra K] {ℬ : KAT K} {p q : KATTerm} :
    KATHolds ℬ p q ↔ ∀ v : KATValuation ℬ, p.eval ℬ v = q.eval ℬ v := by rfl

/-- The equational theory `KAT` at universe `u`: equations holding in every KAT. -/
def KATTheory (p q : KATTerm) : Prop :=
  ∀ (K : Type u) [KleeneAlgebra K] (ℬ : KAT K), KATHolds ℬ p q

/-- Characterization of `KATTheory`. -/
theorem katTheory_iff {p q : KATTerm} :
    KATTheory.{u} p q ↔ ∀ (K : Type u) [KleeneAlgebra K] (ℬ : KAT K), KATHolds ℬ p q := by rfl

/-- The equational theory `rKAT` at universe `u`: equations holding in every relational KAT. -/
def RKATTheory (p q : KATTerm) : Prop :=
  ∀ (S : Type u) (R : RelKAT S), KATHolds R.kat p q

/-- Characterization of `RKATTheory`. -/
theorem rkatTheory_iff {p q : KATTerm} :
    RKATTheory.{u} p q ↔ ∀ (S : Type u) (R : RelKAT S), KATHolds R.kat p q := by rfl

/-- The equational theory of full relational KATs `RelKA.fullKAT S` at universe `u`. -/
def FullRKATTheory (p q : KATTerm) : Prop :=
  ∀ (S : Type u), KATHolds (RelKA.fullKAT S) p q

/-- Characterization of `FullRKATTheory`. -/
theorem fullRKATTheory_iff {p q : KATTerm} :
    FullRKATTheory.{u} p q ↔ ∀ (S : Type u), KATHolds (RelKA.fullKAT S) p q := by rfl

/-- Strict upper bound on test variable indices occurring in a `TestTerm`. -/
def TestTerm.testBound : TestTerm → ℕ
  | .var n => n + 1
  | .zero => 0
  | .one => 0
  | .neg b => b.testBound
  | .mul b c => max b.testBound c.testBound
  | .add b c => max b.testBound c.testBound

/-- Strict upper bound on test variable indices occurring in a `KATTerm`. -/
def KATTerm.testBound : KATTerm → ℕ
  | .progVar _ => 0
  | .test b => b.testBound
  | .add p q => max p.testBound q.testBound
  | .mul p q => max p.testBound q.testBound
  | .star p => p.testBound

/-- Strict upper bound on program variable indices occurring in a `KATTerm`. -/
def KATTerm.progBound : KATTerm → ℕ
  | .progVar n => n + 1
  | .test _ => 0
  | .add p q => max p.progBound q.progBound
  | .mul p q => max p.progBound q.progBound
  | .star p => p.progBound

/-! ### Atoms and Boolean normal form in any KAT -/

private abbrev Atom (k : ℕ) := Fin k → Bool

private def evalAtom {k : ℕ} (α : Atom k) : TestTerm → Bool
  | .var n => if h : n < k then α ⟨n, h⟩ else false
  | .zero => false
  | .one => true
  | .neg b => !(evalAtom α b)
  | .mul b c => evalAtom α b && evalAtom α c
  | .add b c => evalAtom α b || evalAtom α c

private def atomElem {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ) :
    {k : ℕ} → Atom k → K
  | 0, _ => 1
  | k + 1, α =>
    atomElem ℬ v (fun i : Fin k ↦ α i.castSucc) *
      (if α (Fin.last k) then v.testVal k else ℬ.neg (v.testVal k))

private theorem atomElem_mem {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ) :
    ∀ {k : ℕ} (α : Atom k), atomElem ℬ v α ∈ ℬ.tests
  | 0, _ => ℬ.one_mem
  | k + 1, α => by
    refine ℬ.mul_mem (atomElem_mem ℬ v _) ?_
    split_ifs
    · exact v.testVal_mem k
    · exact ℬ.neg_mem (v.testVal_mem k)

private theorem sum_atomElem {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ) :
    ∀ k : ℕ, (∑ α : Atom k, atomElem ℬ v α) = 1
  | 0 => by
    have huniv : (Finset.univ : Finset (Atom 0)) = {Fin.elim0} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
    rfl
  | k + 1 => by
    let e : Atom (k + 1) ≃ Atom k × Bool :=
      { toFun := fun α ↦ (fun i : Fin k ↦ α i.castSucc, α (Fin.last k))
        invFun := fun p i ↦ Fin.lastCases p.2 (fun j ↦ p.1 j) i
        left_inv := fun α ↦ by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨β, b⟩ ↦ by
          ext
          · simp
          · simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ β : Atom k,
        (∑ b : Bool, atomElem ℬ v (e.symm (β, b))) = atomElem ℬ v β := by
      intro β
      simp only [Fintype.sum_bool, atomElem, e, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
        Fin.lastCases_last, ↓reduceIte, Bool.false_eq_true]
      rw [← mul_add, ℬ.add_neg (v.testVal_mem k), mul_one]
    simp only [hstep]
    exact sum_atomElem ℬ v k

private theorem atomElem_mul_of_ne {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ) :
    ∀ {k : ℕ} {α β : Atom k}, α ≠ β → atomElem ℬ v α * atomElem ℬ v β = 0
  | 0, α, β, hne => by
    exfalso
    apply hne
    funext i
    exact Fin.elim0 i
  | k + 1, α, β, hne => by
    let α' : Atom k := fun i ↦ α i.castSucc
    let β' : Atom k := fun i ↦ β i.castSucc
    let a := if α (Fin.last k) then v.testVal k else ℬ.neg (v.testVal k)
    let b := if β (Fin.last k) then v.testVal k else ℬ.neg (v.testVal k)
    have ha : a ∈ ℬ.tests := by
      dsimp only [a]; split_ifs
      · exact v.testVal_mem k
      · exact ℬ.neg_mem (v.testVal_mem k)
    have hb : b ∈ ℬ.tests := by
      dsimp only [b]; split_ifs
      · exact v.testVal_mem k
      · exact ℬ.neg_mem (v.testVal_mem k)
    have hrearr : atomElem ℬ v α * atomElem ℬ v β =
        (atomElem ℬ v α' * atomElem ℬ v β') * (a * b) := by
      change (atomElem ℬ v α' * a) * (atomElem ℬ v β' * b) = _
      rw [mul_assoc, ← mul_assoc a, ℬ.mul_comm ha (atomElem_mem ℬ v β'), mul_assoc, ← mul_assoc]
    rw [hrearr]
    by_cases hlast : α (Fin.last k) = β (Fin.last k)
    · have hne' : α' ≠ β' := by
        intro heq
        apply hne
        funext i
        refine Fin.lastCases hlast (fun j ↦ ?_) i
        exact congrFun heq j
      rw [atomElem_mul_of_ne ℬ v hne', zero_mul]
    · have hab : a * b = 0 := by
        dsimp only [a, b]
        cases hα : α (Fin.last k) <;> cases hβ : β (Fin.last k)
        · exact (hlast (hα.trans hβ.symm)).elim
        · simp [ℬ.neg_mul (v.testVal_mem k)]
        · simp [ℬ.mul_neg (v.testVal_mem k)]
        · exact (hlast (hα.trans hβ.symm)).elim
      rw [hab, mul_zero]

private theorem atomElem_mul_self {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ)
    {k : ℕ} (α : Atom k) : atomElem ℬ v α * atomElem ℬ v α = atomElem ℬ v α :=
  ℬ.mul_self (atomElem_mem ℬ v α)

private theorem atomElem_mul_var {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ) :
    ∀ {k : ℕ} (α : Atom k) {n : ℕ} (hn : n < k),
      atomElem ℬ v α * v.testVal n = if α ⟨n, hn⟩ then atomElem ℬ v α else 0
  | 0, _, _, hn => (Nat.not_lt_zero _ hn).elim
  | k + 1, α, n, hn => by
    let α' : Atom k := fun i ↦ α i.castSucc
    let a := if α (Fin.last k) then v.testVal k else ℬ.neg (v.testVal k)
    have ha : a ∈ ℬ.tests := by
      dsimp only [a]; split_ifs
      · exact v.testVal_mem k
      · exact ℬ.neg_mem (v.testVal_mem k)
    by_cases hnk : n = k
    · subst hnk
      have hlast : (⟨n, hn⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hlast]
      change atomElem ℬ v α' * a * v.testVal n = _
      rw [mul_assoc]
      dsimp only [a]
      cases hα : α (Fin.last n)
      · simp [ℬ.neg_mul (v.testVal_mem n)]
      · simp [atomElem, α', hα, ℬ.mul_self (v.testVal_mem n)]
    · have hn' : n < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hn) hnk
      have hcast : (⟨n, hn⟩ : Fin (k + 1)) = (⟨n, hn'⟩ : Fin k).castSucc := rfl
      rw [hcast]
      change atomElem ℬ v α' * a * v.testVal n = _
      rw [mul_assoc, ℬ.mul_comm ha (v.testVal_mem n), ← mul_assoc,
        atomElem_mul_var ℬ v α' hn']
      by_cases hα : α (⟨n, hn'⟩ : Fin k).castSucc = true
      · have hα' : α' ⟨n, hn'⟩ = true := hα
        simp only [hα, hα', ↓reduceIte]
        rfl
      · have hα' : α' ⟨n, hn'⟩ ≠ true := hα
        have hαn : α ⟨n, hn⟩ ≠ true := by rwa [hcast]
        simp [hα', hαn]

private theorem atomElem_mul_test {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ)
    {k : ℕ} (α : Atom k) (b : TestTerm) (hb : b.testBound ≤ k) :
    atomElem ℬ v α * b.eval ℬ v = if evalAtom α b then atomElem ℬ v α else 0 := by
  induction b with
  | var n =>
    have hn : n < k := Nat.lt_of_succ_le hb
    simp only [TestTerm.eval, evalAtom, hn, ↓reduceDIte]
    exact atomElem_mul_var ℬ v α hn
  | zero =>
    simp [TestTerm.eval, evalAtom]
  | one =>
    simp [TestTerm.eval, evalAtom]
  | neg b ih =>
    have hb' : b.testBound ≤ k := hb
    have h1 := ih hb'
    have hsum : atomElem ℬ v α * (ℬ.neg (b.eval ℬ v) + b.eval ℬ v) = atomElem ℬ v α := by
      rw [ℬ.neg_add (b.eval_mem ℬ v), mul_one]
    have hprod : (atomElem ℬ v α * ℬ.neg (b.eval ℬ v)) * (atomElem ℬ v α * b.eval ℬ v) = 0 := by
      calc (atomElem ℬ v α * ℬ.neg (b.eval ℬ v)) * (atomElem ℬ v α * b.eval ℬ v)
          = atomElem ℬ v α * (ℬ.neg (b.eval ℬ v) * atomElem ℬ v α) * b.eval ℬ v := by
              simp only [mul_assoc]
        _ = atomElem ℬ v α * (atomElem ℬ v α * ℬ.neg (b.eval ℬ v)) * b.eval ℬ v := by
              rw [ℬ.mul_comm (ℬ.neg_mem (b.eval_mem ℬ v)) (atomElem_mem ℬ v α)]
        _ = (atomElem ℬ v α * atomElem ℬ v α) * (ℬ.neg (b.eval ℬ v) * b.eval ℬ v) := by
              simp only [mul_assoc]
        _ = 0 := by rw [ℬ.neg_mul (b.eval_mem ℬ v), mul_zero]
    simp only [TestTerm.eval, evalAtom]
    by_cases he : evalAtom α b = true
    · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [h1, mul_assoc, ℬ.mul_comm (ℬ.neg_mem (b.eval_mem ℬ v)) (atomElem_mem ℬ v α),
        ← mul_assoc, atomElem_mul_self, ℬ.mul_comm (atomElem_mem ℬ v α)
          (ℬ.neg_mem (b.eval_mem ℬ v))] at hprod
      rw [ℬ.mul_comm (atomElem_mem ℬ v α) (ℬ.neg_mem (b.eval_mem ℬ v))]
      simpa using hprod
    · have hef : evalAtom α b = false := Bool.eq_false_iff.2 he
      simp only [hef, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [mul_add, h1, add_zero] at hsum
      exact hsum
  | mul b c ihb ihc =>
    have hb' : b.testBound ≤ k := le_trans (le_max_left _ _) hb
    have hc' : c.testBound ≤ k := le_trans (le_max_right _ _) hb
    simp only [TestTerm.eval, evalAtom]
    rw [← mul_assoc, ihb hb']
    by_cases h1 : evalAtom α b = true
    · simp [h1, ihc hc']
    · have h1f : evalAtom α b = false := Bool.eq_false_iff.2 h1
      simp [h1f]
  | add b c ihb ihc =>
    have hb' : b.testBound ≤ k := le_trans (le_max_left _ _) hb
    have hc' : c.testBound ≤ k := le_trans (le_max_right _ _) hb
    simp only [TestTerm.eval, evalAtom]
    rw [mul_add, ihb hb', ihc hc']
    by_cases h1 : evalAtom α b = true <;> by_cases h2 : evalAtom α c = true
    · simp [h1, h2]
    · have h2f : evalAtom α c = false := Bool.eq_false_iff.2 h2
      simp [h1, h2f]
    · have h1f : evalAtom α b = false := Bool.eq_false_iff.2 h1
      simp [h1f, h2]
    · have h1f : evalAtom α b = false := Bool.eq_false_iff.2 h1
      have h2f : evalAtom α c = false := Bool.eq_false_iff.2 h2
      simp [h1f, h2f]

/-! ### Guarded strings and their relational KAT embedding -/

private structure GuardedString (k m : ℕ) where
  first : Atom k
  steps : List (Fin m × Atom k)
  deriving DecidableEq

private def GuardedString.last {k m : ℕ} (g : GuardedString k m) : Atom k :=
  match g.steps.getLast? with
  | none => g.first
  | some (_, β) => β

private def GuardedString.concat {k m : ℕ} (g₁ g₂ : GuardedString k m) : GuardedString k m :=
  ⟨g₁.first, g₁.steps ++ g₂.steps⟩

private theorem GuardedString.last_concat {k m : ℕ} {g₁ g₂ : GuardedString k m}
    (h : g₁.last = g₂.first) : (g₁.concat g₂).last = g₂.last := by
  simp only [concat, last]
  cases h2 : g₂.steps with
  | nil =>
    simp only [List.append_nil, List.getLast?_nil]
    simpa [last, h2] using h
  | cons x xs =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs)]
    cases hget : (x :: xs).getLast? with
    | none => exact (List.cons_ne_nil x xs (List.getLast?_eq_none_iff.1 hget)).elim
    | some y => rfl

private theorem GuardedString.concat_assoc {k m : ℕ} (g₁ g₂ g₃ : GuardedString k m) :
    (g₁.concat g₂).concat g₃ = g₁.concat (g₂.concat g₃) := by
  simp [concat, List.append_assoc]

private def GuardedString.word {k m : ℕ} (g : GuardedString k m) :
    List (Atom k × Fin m × Atom k) :=
  let rec go (cur : Atom k) : List (Fin m × Atom k) → List (Atom k × Fin m × Atom k)
    | [] => []
    | (p, β) :: rest => (cur, p, β) :: go β rest
  go g.first g.steps

private theorem GuardedString.word_concat {k m : ℕ} {g₁ g₂ : GuardedString k m}
    (h : g₁.last = g₂.first) : (g₁.concat g₂).word = g₁.word ++ g₂.word := by
  rcases g₁ with ⟨α₁, s₁⟩
  rcases g₂ with ⟨α₂, s₂⟩
  change GuardedString.word.go α₁ (s₁ ++ s₂) =
    GuardedString.word.go α₁ s₁ ++ GuardedString.word.go α₂ s₂
  have hlast : (GuardedString.mk α₁ s₁).last = α₂ := h
  clear h
  induction s₁ generalizing α₁ with
  | nil =>
    simp only [last, List.getLast?_nil] at hlast
    subst hlast
    rfl
  | cons x xs ih =>
    rcases x with ⟨p, β⟩
    simp only [List.cons_append, GuardedString.word.go]
    congr 1
    apply ih
    cases xs with
    | nil =>
      simpa [last] using hlast
    | cons y ys =>
      simp only [last] at hlast ⊢
      have hget : ((p, β) :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      rw [hget] at hlast
      cases hq : (y :: ys).getLast? with
      | none => exact (List.cons_ne_nil y ys (List.getLast?_eq_none_iff.1 hq)).elim
      | some z => simpa [hq] using hlast

private theorem GuardedString.word_inj {k m : ℕ} {g₁ g₂ : GuardedString k m}
    (hfirst : g₁.first = g₂.first) (hword : g₁.word = g₂.word) : g₁ = g₂ := by
  rcases g₁ with ⟨α₁, s₁⟩
  rcases g₂ with ⟨α₂, s₂⟩
  dsimp only at hfirst
  subst hfirst
  congr 1
  change GuardedString.word.go α₁ s₁ = GuardedString.word.go α₁ s₂ at hword
  induction s₁ generalizing α₁ s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons x xs =>
      rcases x with ⟨p, β⟩
      simp [GuardedString.word.go] at hword
  | cons x xs ih =>
    rcases x with ⟨p, β⟩
    cases s₂ with
    | nil => simp [GuardedString.word.go] at hword
    | cons y ys =>
      rcases y with ⟨q, γ⟩
      simp only [GuardedString.word.go, List.cons.injEq, Prod.mk.injEq] at hword
      rcases hword with ⟨⟨_, rfl, rfl⟩, htail⟩
      congr 1
      exact ih β ys htail

private inductive GSStar {k m : ℕ} (L : Set (GuardedString k m)) : GuardedString k m → Prop
  | refl (α : Atom k) : GSStar L ⟨α, []⟩
  | head {g₁ g₂ : GuardedString k m} :
      g₁ ∈ L → GSStar L g₂ → g₁.last = g₂.first → GSStar L (g₁.concat g₂)

private def gsEval (k m : ℕ) : KATTerm → Set (GuardedString k m)
  | .test b => {g | g.steps = [] ∧ evalAtom g.first b = true}
  | .progVar n =>
    if h : n < m then {g | ∃ β : Atom k, g.steps = [(⟨n, h⟩, β)]} else ∅
  | .add p q => gsEval k m p ∪ gsEval k m q
  | .mul p q =>
    {g | ∃ g₁ ∈ gsEval k m p, ∃ g₂ ∈ gsEval k m q, g₁.last = g₂.first ∧ g = g₁.concat g₂}
  | .star p => {g | GSStar (gsEval k m p) g}

private def gsToRel {k m : ℕ} (L : Set (GuardedString k m)) :
    RelKA (ULift.{u} (GuardedString k m)) :=
  ⟨{(u, v) | ∃ w ∈ L, u.down.last = w.first ∧ v.down = u.down.concat w}⟩

private theorem gsToRel_injective {k m : ℕ} {L₁ L₂ : Set (GuardedString k m)}
    (h : gsToRel.{u} L₁ = gsToRel.{u} L₂) : L₁ = L₂ := by
  ext w
  let e : GuardedString k m := ⟨w.first, []⟩
  have hmem : (ULift.up e, ULift.up w) ∈ (gsToRel.{u} L₁).rel ↔
      (ULift.up e, ULift.up w) ∈ (gsToRel.{u} L₂).rel := by rw [h]
  simp only [gsToRel, Set.mem_ofPred_eq] at hmem
  have hew : w = e.concat w := by rcases w with ⟨a, s⟩; rfl
  constructor
  · intro hw
    have h1 : ∃ x ∈ L₁, e.last = x.first ∧ w = e.concat x := ⟨w, hw, rfl, hew⟩
    rcases hmem.1 h1 with ⟨x, hx, hfx, heq⟩
    have hxw : x = w := by
      rcases x with ⟨ax, sx⟩
      rcases w with ⟨aw, sw⟩
      simp only [e, GuardedString.last, List.getLast?_nil] at hfx
      simp only [e, GuardedString.concat, List.nil_append, GuardedString.mk.injEq] at heq
      rw [hfx, heq.2]
    rwa [← hxw]
  · intro hw
    have h2 : ∃ x ∈ L₂, e.last = x.first ∧ w = e.concat x := ⟨w, hw, rfl, hew⟩
    rcases hmem.2 h2 with ⟨x, hx, hfx, heq⟩
    have hxw : x = w := by
      rcases x with ⟨ax, sx⟩
      rcases w with ⟨aw, sw⟩
      simp only [e, GuardedString.last, List.getLast?_nil] at hfx
      simp only [e, GuardedString.concat, List.nil_append, GuardedString.mk.injEq] at heq
      rw [hfx, heq.2]
    rwa [← hxw]

private theorem gsToRel_union {k m : ℕ} (L₁ L₂ : Set (GuardedString k m)) :
    gsToRel.{u} (L₁ ∪ L₂) = gsToRel.{u} L₁ + gsToRel.{u} L₂ := by
  ext ⟨u, v⟩
  simp only [gsToRel, RelKA.add_rel, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw | hw, h1, h2⟩
    · exact Or.inl ⟨w, hw, h1, h2⟩
    · exact Or.inr ⟨w, hw, h1, h2⟩
  · rintro (⟨w, hw, h1, h2⟩ | ⟨w, hw, h1, h2⟩)
    · exact ⟨w, Or.inl hw, h1, h2⟩
    · exact ⟨w, Or.inr hw, h1, h2⟩

private theorem gsToRel_mul {k m : ℕ} (L₁ L₂ : Set (GuardedString k m)) :
    gsToRel.{u} {g | ∃ g₁ ∈ L₁, ∃ g₂ ∈ L₂, g₁.last = g₂.first ∧ g = g₁.concat g₂} =
      gsToRel.{u} L₁ * gsToRel.{u} L₂ := by
  ext ⟨u, v⟩
  simp only [gsToRel, RelKA.mul_rel, SetRel.mem_comp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨g₁, hg₁, g₂, hg₂, h12, rfl⟩, hu1, hv⟩
    have hu1' : u.down.last = g₁.first := hu1
    refine ⟨ULift.up (u.down.concat g₁), ⟨g₁, hg₁, hu1', rfl⟩,
      ⟨g₂, hg₂, (GuardedString.last_concat (g₁ := u.down) (g₂ := g₁) hu1').trans h12, ?_⟩⟩
    rw [hv, GuardedString.concat_assoc]
  · rintro ⟨z, ⟨g₁, hg₁, hu1, hz⟩, ⟨g₂, hg₂, hz2, hv⟩⟩
    have h12 : g₁.last = g₂.first := by
      rw [← GuardedString.last_concat hu1, ← hz, hz2]
    refine ⟨g₁.concat g₂, ⟨g₁, hg₁, g₂, hg₂, h12, rfl⟩, hu1, ?_⟩
    rw [hv, hz, GuardedString.concat_assoc]

private theorem gsToRel_star {k m : ℕ} (L : Set (GuardedString k m)) :
    gsToRel.{u} {g | GSStar L g} = (gsToRel.{u} L)∗ := by
  ext ⟨u, v⟩
  simp only [gsToRel, RelKA.kstar_rel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, huw, hv⟩
    induction hw generalizing u v with
    | refl α =>
      have hvv : u = v := by
        cases u with | up u' => cases v with | up v' =>
          congr 1; simp only [GuardedString.concat, List.append_nil] at hv; exact hv.symm
      subst hvv
      exact Relation.ReflTransGen.refl
    | @head g₁ g₂ hg₁ hg₂ h12 ih =>
      have huw' : u.down.last = g₁.first := huw
      have hstep : (u, ULift.up (u.down.concat g₁)) ∈ (gsToRel.{u} L).rel :=
        ⟨g₁, hg₁, huw', rfl⟩
      have htail := ih (u := ULift.up (u.down.concat g₁)) (v := v)
        ((GuardedString.last_concat (g₁ := u.down) (g₂ := g₁) huw').trans h12)
        (by rw [hv, GuardedString.concat_assoc])
      exact Relation.ReflTransGen.head hstep htail
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨⟨v.down.last, []⟩, GSStar.refl _, rfl, by
        simp [GuardedString.concat]⟩
    | @head x y hxy _ ih =>
      rcases hxy with ⟨g₁, hg₁, hx1, hy⟩
      rcases ih with ⟨g₂, hg₂, hy2, hv⟩
      have h12 : g₁.last = g₂.first := by
        rw [← GuardedString.last_concat hx1, ← hy, hy2]
      refine ⟨g₁.concat g₂, GSStar.head hg₁ hg₂ h12, hx1, ?_⟩
      rw [hv, hy, GuardedString.concat_assoc]

private def gsRelVal (k m : ℕ) : KATValuation (RelKA.fullKAT (ULift.{u} (GuardedString k m))) where
  progVal n := gsToRel.{u} (gsEval k m (.progVar n))
  testVal n := gsToRel.{u} (gsEval k m (.test (.var n)))
  testVal_mem n := by
    rw [RelKA.mem_fullKAT_tests]
    rintro ⟨u, v⟩ ⟨w, ⟨hw, _⟩, _, hv⟩
    cases u with | up u' => cases v with | up v' =>
      change ULift.up u' = ULift.up v'
      congr 1
      simp only [GuardedString.concat, hw, List.append_nil] at hv
      exact hv.symm

private theorem eval_test_gsRelVal (k m : ℕ) (b : TestTerm) :
    b.eval (RelKA.fullKAT (ULift.{u} (GuardedString k m))) (gsRelVal.{u} k m) =
      gsToRel.{u} (gsEval k m (.test b)) := by
  induction b with
  | var n => rfl
  | zero =>
    ext ⟨u, v⟩
    simp [TestTerm.eval, gsToRel, gsEval, evalAtom]
  | one =>
    ext ⟨u, v⟩
    simp only [TestTerm.eval, RelKA.one_rel, SetRel.mem_id, gsToRel, gsEval, evalAtom,
      Set.mem_ofPred_eq, and_true]
    constructor
    · rintro rfl
      exact ⟨⟨u.down.last, []⟩, rfl, rfl, by simp [GuardedString.concat]⟩
    · rintro ⟨w, hw, _, hv⟩
      cases u with | up u' => cases v with | up v' =>
        congr 1
        simp only [GuardedString.concat, hw, List.append_nil] at hv
        exact hv.symm
  | neg b ih =>
    rw [TestTerm.eval_neg, ih, RelKA.fullKAT_neg]
    ext ⟨u, v⟩
    simp only [RelKA.mem_negRel, gsToRel, gsEval, evalAtom, Set.mem_ofPred_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨rfl, hnot⟩
      refine ⟨⟨u.down.last, []⟩, ⟨rfl, ?_⟩, rfl, by simp [GuardedString.concat]⟩
      cases hb : evalAtom u.down.last b
      · rfl
      · exfalso
        exact hnot ⟨⟨u.down.last, []⟩, ⟨rfl, hb⟩, rfl, by simp [GuardedString.concat]⟩
    · rintro ⟨w, ⟨hw, hfb⟩, hlu, hv⟩
      have huv : u = v := by
        cases u with | up u' => cases v with | up v' =>
          congr 1; simp only [GuardedString.concat, hw, List.append_nil] at hv; exact hv.symm
      subst huv
      refine ⟨rfl, ?_⟩
      rintro ⟨w', ⟨_, htb⟩, hlu', _⟩
      rw [← hlu'] at htb
      rw [← hlu] at hfb
      exact Bool.noConfusion (hfb.symm.trans htb)
  | mul b c ihb ihc =>
    rw [TestTerm.eval, ihb, ihc, ← gsToRel_mul]
    congr 1
    ext g
    simp only [gsEval, evalAtom, Bool.and_eq_true, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g₁, ⟨hs₁, hb⟩, g₂, ⟨hs₂, hc⟩, h12, rfl⟩
      refine ⟨by simp [GuardedString.concat, hs₁, hs₂], ?_⟩
      have hfg : (g₁.concat g₂).first = g₁.first := rfl
      have hf12 : g₁.first = g₂.first := by
        simpa [GuardedString.last, hs₁] using h12
      rw [hfg]
      exact ⟨hb, hf12 ▸ hc⟩
    · rintro ⟨hs, hb, hc⟩
      exact ⟨g, ⟨hs, hb⟩, g, ⟨hs, hc⟩, by simp [GuardedString.last, hs], by
        rcases g with ⟨a, s⟩
        dsimp only at hs
        subst hs
        rfl⟩
  | add b c ihb ihc =>
    rw [TestTerm.eval, ihb, ihc, ← gsToRel_union]
    congr 1
    ext g
    simp only [gsEval, evalAtom, Bool.or_eq_true, Set.mem_union, Set.mem_ofPred_eq]
    tauto

private theorem eval_gsRelVal (k m : ℕ) (e : KATTerm) :
    e.eval (RelKA.fullKAT (ULift.{u} (GuardedString k m))) (gsRelVal.{u} k m) =
      gsToRel.{u} (gsEval k m e) := by
  induction e with
  | progVar n => rfl
  | test b => exact eval_test_gsRelVal.{u} k m b
  | add p q ihp ihq => rw [KATTerm.eval, ihp, ihq, ← gsToRel_union]; rfl
  | mul p q ihp ihq => rw [KATTerm.eval, ihp, ihq, ← gsToRel_mul]; rfl
  | star p ihp => rw [KATTerm.eval, ihp, ← gsToRel_star]; rfl

/-! ### Matrix Regular Expression Encoding -/

private def regDot {n : ℕ} {Γ : Type*} (u v : Fin n → RegularExpression Γ) :
    RegularExpression Γ :=
  Fin.foldr n (fun i acc ↦ u i * v i + acc) 0

private def regMulVec {l n : ℕ} {Γ : Type*} (A : Matrix (Fin l) (Fin n) (RegularExpression Γ))
    (v : Fin n → RegularExpression Γ) : Fin l → RegularExpression Γ :=
  fun i ↦ regDot (A i) v

private def regVecMul {l n : ℕ} {Γ : Type*} (u : Fin l → RegularExpression Γ)
    (A : Matrix (Fin l) (Fin n) (RegularExpression Γ)) : Fin n → RegularExpression Γ :=
  fun j ↦ regDot u (fun i ↦ A i j)

private noncomputable def regMatMul {ι : Type*} [Fintype ι] {Γ : Type*}
    (A B : Matrix ι ι (RegularExpression Γ)) : Matrix ι ι (RegularExpression Γ) :=
  let e := Fintype.equivFin ι
  fun i j ↦ regDot (fun k ↦ A i (e.symm k)) (fun k ↦ B (e.symm k) j)

private def matStarReg {Γ : Type*} :
    {n : ℕ} → Matrix (Fin n) (Fin n) (RegularExpression Γ) →
      Matrix (Fin n) (Fin n) (RegularExpression Γ)
  | 0, _ => fun i _ ↦ Fin.elim0 i
  | n + 1, M =>
    let a := M 0 0
    let b : Fin n → RegularExpression Γ := fun j ↦ M 0 j.succ
    let c : Fin n → RegularExpression Γ := fun i ↦ M i.succ 0
    let D : Matrix (Fin n) (Fin n) (RegularExpression Γ) := fun i j ↦ M i.succ j.succ
    let Ds := matStarReg D
    let Ds_c := regMulVec Ds c
    let b_Ds := regVecMul b Ds
    let f := (a + regDot b Ds_c).star
    fun i j ↦
      Fin.cases
        (Fin.cases f (fun j' ↦ f * b_Ds j') j)
        (fun i' ↦ Fin.cases (Ds_c i' * f) (fun j' ↦ Ds i' j' + Ds_c i' * f * b_Ds j') j)
        i

private noncomputable def matStarRegFintype {ι : Type*} [Fintype ι] {Γ : Type*}
    (M : Matrix ι ι (RegularExpression Γ)) : Matrix ι ι (RegularExpression Γ) :=
  let e := Fintype.equivFin ι
  Matrix.submatrix (matStarReg (Matrix.submatrix M e.symm e.symm)) e e

private theorem kaEval_regDot {Γ : Type*} {K : Type u} [KleeneAlgebra K] (f : Γ → K) :
    ∀ {n : ℕ} (u v : Fin n → RegularExpression Γ),
      kaEval f (regDot u v) = (fun i ↦ kaEval f (u i)) ⬝ᵥ (fun i ↦ kaEval f (v i))
  | 0, _, _ => by simp [regDot, dotProduct]
  | n + 1, u, v => by
    simp only [regDot, Fin.foldr_succ, kaEval_add, kaEval_mul, dotProduct, Fin.sum_univ_succ]
    congr 1
    exact kaEval_regDot f (fun i ↦ u i.succ) (fun i ↦ v i.succ)

private theorem kaEval_regMatMul {ι : Type*} [Fintype ι] {Γ : Type*} {K : Type u}
    [KleeneAlgebra K] (f : Γ → K) (A B : Matrix ι ι (RegularExpression Γ)) :
    (regMatMul A B).map (kaEval f) = A.map (kaEval f) * B.map (kaEval f) := by
  ext i j
  let e := Fintype.equivFin ι
  rw [Matrix.map_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply, regMatMul, kaEval_regDot, dotProduct]
  exact Equiv.sum_comp e.symm fun k ↦ kaEval f (A i k) * kaEval f (B k j)

private theorem kaEval_matStarReg {Γ : Type*} {K : Type u} [KleeneAlgebra K] (f : Γ → K) :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) (RegularExpression Γ)),
      (matStarReg M).map (kaEval f) = matStar (M.map (kaEval f))
  | 0, _ => by ext i; exact Fin.elim0 i
  | n + 1, M => by
    let D : Matrix (Fin n) (Fin n) (RegularExpression Γ) := fun i j ↦ M i.succ j.succ
    have ih : (matStarReg D).map (kaEval f) = matStar (D.map (kaEval f)) :=
      kaEval_matStarReg f D
    have hDmap : (fun r s : Fin n ↦ M.map (kaEval f) r.succ s.succ) = D.map (kaEval f) := rfl
    have hDsc : ∀ i : Fin n, kaEval f (regMulVec (matStarReg D) (fun r ↦ M r.succ 0) i) =
        (matStar (D.map (kaEval f)) *ᵥ (fun r ↦ kaEval f (M r.succ 0))) i := by
      intro i
      rw [regMulVec, kaEval_regDot]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h := congrFun (congrFun ih i) r
      rw [Matrix.map_apply] at h
      rw [h]
    have hbDs : ∀ j : Fin n, kaEval f (regVecMul (fun r ↦ M 0 r.succ) (matStarReg D) j) =
        ((fun r ↦ kaEval f (M 0 r.succ)) ᵥ* matStar (D.map (kaEval f))) j := by
      intro j
      rw [regVecMul, kaEval_regDot]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h := congrFun (congrFun ih r) j
      rw [Matrix.map_apply] at h
      rw [h]
    have hf : kaEval f ((M 0 0 + regDot (fun r ↦ M 0 r.succ)
        (regMulVec (matStarReg D) (fun r ↦ M r.succ 0))).star) =
        matStar (M.map (kaEval f)) 0 0 := by
      rw [matStar_succ_zero_zero, hDmap, kaEval_star, kaEval_add, kaEval_regDot]
      congr 2
      simp only [dotProduct, Matrix.map_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hDsc r]
    ext i j
    rw [Matrix.map_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact hf
    · rw [matStar_succ_zero_succ, hDmap]
      simp only [matStarReg, Fin.cases_zero, Fin.cases_succ, kaEval_mul]
      exact congrArg₂ (· * ·) hf (hbDs j')
    · rw [matStar_succ_succ_zero, hDmap]
      simp only [matStarReg, Fin.cases_zero, Fin.cases_succ, kaEval_mul]
      exact congrArg₂ (· * ·) (hDsc i') hf
    · rw [matStar_succ_succ_succ, hDmap]
      simp only [matStarReg, Fin.cases_succ, kaEval_add, kaEval_mul]
      have h := congrFun (congrFun ih i') j'
      rw [Matrix.map_apply] at h
      exact congrArg₂ (· + ·) h (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hDsc i') hf) (hbDs j'))

private theorem kaEval_matStarRegFintype {ι : Type*} [Fintype ι] {Γ : Type*}
    {K : Type u} [KleeneAlgebra K] (f : Γ → K) (M : Matrix ι ι (RegularExpression Γ)) :
    (matStarRegFintype M).map (kaEval f) = matStarFintype (M.map (kaEval f)) := by
  ext i j
  rw [Matrix.map_apply, matStarFintype_apply]
  simp only [matStarRegFintype, Matrix.submatrix_apply]
  have h := congrFun (congrFun (kaEval_matStarReg f
    (Matrix.submatrix M (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm))
    (Fintype.equivFin ι i)) (Fintype.equivFin ι j)
  rw [Matrix.map_apply] at h
  have hcomm : (Matrix.submatrix M (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm).map
      (kaEval f) = Matrix.submatrix (M.map (kaEval f))
        (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm := rfl
  rwa [hcomm] at h

private noncomputable def katToRegMat (k m : ℕ) :
    KATTerm → Matrix (Atom k) (Atom k) (RegularExpression (Atom k × Fin m × Atom k))
  | .test b => fun α β ↦ if α = β ∧ evalAtom α b = true then 1 else 0
  | .progVar n =>
    if h : n < m then fun α β ↦ .char (α, ⟨n, h⟩, β) else fun _ _ ↦ 0
  | .add p q => fun α β ↦ katToRegMat k m p α β + katToRegMat k m q α β
  | .mul p q => regMatMul (katToRegMat k m p) (katToRegMat k m q)
  | .star p => matStarRegFintype (katToRegMat k m p)

/-! ### KAT Evaluation Lemma for `katToRegMat` -/

private def katLetter {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ)
    {k m : ℕ} (a : Atom k × Fin m × Atom k) : K :=
  atomElem ℬ v a.1 * v.progVal a.2.1.val * atomElem ℬ v a.2.2

private theorem eval_katToRegMat {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (v : KATValuation ℬ)
    (k m : ℕ) (e : KATTerm) (ht : e.testBound ≤ k) (hp : e.progBound ≤ m) :
    Matrix.diagonal (atomElem ℬ v) * (katToRegMat k m e).map (kaEval (katLetter ℬ v)) =
      (katToRegMat k m e).map (kaEval (katLetter ℬ v)) * Matrix.diagonal (atomElem ℬ v) ∧
      ∀ α β : Atom k,
        atomElem ℬ v α * kaEval (katLetter ℬ v) (katToRegMat k m e α β) * atomElem ℬ v β =
        atomElem ℬ v α * e.eval ℬ v * atomElem ℬ v β := by
  let f : Atom k × Fin m × Atom k → K := katLetter ℬ v
  let D : Matrix (Atom k) (Atom k) K := Matrix.diagonal (atomElem ℬ v)
  have hDD : D * D = D := by
    ext α β
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · exact atomElem_mul_self ℬ v α
    · rfl
  induction e with
  | test b =>
    have hb : b.testBound ≤ k := ht
    refine ⟨?_, ?_⟩
    · ext α β
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
      simp only [katToRegMat]
      by_cases hab : α = β
      · subst hab; by_cases h : evalAtom α b = true <;> simp [h]
      · simp [hab]
    · intro α β
      simp only [katToRegMat, KATTerm.eval]
      by_cases hab : α = β
      · subst hab
        rw [atomElem_mul_test ℬ v α b hb]
        cases evalAtom α b <;> simp [atomElem_mul_self]
      · simp only [hab, false_and, ↓reduceIte, kaEval_zero, mul_zero, zero_mul]
        rw [atomElem_mul_test ℬ v α b hb]
        cases evalAtom α b
        · simp
        · simp [atomElem_mul_of_ne ℬ v hab]
  | progVar n =>
    have hn : n < m := Nat.lt_of_succ_le hp
    refine ⟨?_, ?_⟩
    · ext α β
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
      simp only [katToRegMat, hn, ↓reduceDIte, kaEval_char, katLetter]
      calc atomElem ℬ v α * (atomElem ℬ v α * v.progVal n * atomElem ℬ v β)
          = (atomElem ℬ v α * atomElem ℬ v α) * v.progVal n * atomElem ℬ v β := by
              simp only [mul_assoc]
        _ = atomElem ℬ v α * v.progVal n * (atomElem ℬ v β * atomElem ℬ v β) := by
              rw [atomElem_mul_self, atomElem_mul_self]
        _ = atomElem ℬ v α * v.progVal n * atomElem ℬ v β * atomElem ℬ v β := by
              simp only [mul_assoc]
    · intro α β
      simp only [katToRegMat, hn, ↓reduceDIte, kaEval_char, katLetter, KATTerm.eval]
      rw [← mul_assoc, ← mul_assoc, atomElem_mul_self, mul_assoc, mul_assoc, atomElem_mul_self,
        ← mul_assoc]
  | add p q ihp ihq =>
    rcases ihp (le_trans (le_max_left _ _) ht) (le_trans (le_max_left _ _) hp) with ⟨hDp, hep⟩
    rcases ihq (le_trans (le_max_right _ _) ht) (le_trans (le_max_right _ _) hp) with ⟨hDq, heq⟩
    have hN : (katToRegMat k m (p.add q)).map (kaEval f) =
        (katToRegMat k m p).map (kaEval f) + (katToRegMat k m q).map (kaEval f) := by
      ext α β
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.map_apply, Matrix.map_apply]
      simp only [katToRegMat, kaEval_add]
    refine ⟨?_, ?_⟩
    · change D * (katToRegMat k m (p.add q)).map (kaEval f) =
        (katToRegMat k m (p.add q)).map (kaEval f) * D
      rw [hN, Matrix.mul_add, Matrix.add_mul, hDp, hDq]
    · intro α β
      simp only [katToRegMat, kaEval_add, KATTerm.eval, mul_add, add_mul, hep, heq]
  | mul p q ihp ihq =>
    rcases ihp (le_trans (le_max_left _ _) ht) (le_trans (le_max_left _ _) hp) with ⟨hDp, hep⟩
    rcases ihq (le_trans (le_max_right _ _) ht) (le_trans (le_max_right _ _) hp) with ⟨hDq, heq⟩
    let Np : Matrix (Atom k) (Atom k) K := (katToRegMat k m p).map (kaEval f)
    let Nq : Matrix (Atom k) (Atom k) K := (katToRegMat k m q).map (kaEval f)
    have hN : (katToRegMat k m (p.mul q)).map (kaEval f) = Np * Nq :=
      kaEval_regMatMul f _ _
    refine ⟨?_, ?_⟩
    · change D * (katToRegMat k m (p.mul q)).map (kaEval f) =
        (katToRegMat k m (p.mul q)).map (kaEval f) * D
      rw [hN, ← Matrix.mul_assoc, hDp, Matrix.mul_assoc, hDq, ← Matrix.mul_assoc]
    · intro α β
      have hEntry : kaEval (katLetter ℬ v) (katToRegMat k m (p.mul q) α β) = (Np * Nq) α β := by
        simpa only [Matrix.map_apply] using congrFun (congrFun hN α) β
      rw [hEntry]
      have hlhs : atomElem ℬ v α * (Np * Nq) α β * atomElem ℬ v β = (D * (Np * Nq) * D) α β := by
        simp [D]
      have hrearr : D * (Np * Nq) * D = (D * Np * D) * (D * Nq * D) := by
        calc D * (Np * Nq) * D = (D * D) * (Np * Nq) * D := by rw [hDD]
          _ = D * (D * Np) * (Nq * D) := by simp only [Matrix.mul_assoc]
          _ = D * (Np * D) * (Nq * D) := by rw [hDp]
          _ = D * (Np * (D * D)) * (Nq * D) := by rw [hDD]
          _ = (D * Np * D) * (D * Nq * D) := by simp only [Matrix.mul_assoc]
      rw [hlhs, hrearr, Matrix.mul_apply]
      have hterm : ∀ γ : Atom k, (D * Np * D) α γ * (D * Nq * D) γ β =
          atomElem ℬ v α * p.eval ℬ v * atomElem ℬ v γ * (q.eval ℬ v * atomElem ℬ v β) := by
        intro γ
        simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
        change (atomElem ℬ v α * kaEval (katLetter ℬ v) (katToRegMat k m p α γ) * atomElem ℬ v γ) *
          (atomElem ℬ v γ * kaEval (katLetter ℬ v) (katToRegMat k m q γ β) * atomElem ℬ v β) = _
        rw [hep α γ, heq γ β]
        calc atomElem ℬ v α * p.eval ℬ v * atomElem ℬ v γ *
              (atomElem ℬ v γ * q.eval ℬ v * atomElem ℬ v β)
            = atomElem ℬ v α * p.eval ℬ v * (atomElem ℬ v γ * atomElem ℬ v γ) *
                (q.eval ℬ v * atomElem ℬ v β) := by simp only [mul_assoc]
          _ = atomElem ℬ v α * p.eval ℬ v * atomElem ℬ v γ * (q.eval ℬ v * atomElem ℬ v β) := by
                rw [atomElem_mul_self]
      simp_rw [hterm]
      simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_atomElem, one_mul, mul_assoc,
        KATTerm.eval]
  | star p ihp =>
    rcases ihp ht hp with ⟨hDp, hep⟩
    let Np : Matrix (Atom k) (Atom k) K := (katToRegMat k m p).map (kaEval f)
    have hN : (katToRegMat k m p.star).map (kaEval f) = matStarFintype Np :=
      kaEval_matStarRegFintype f _
    have hDstar : D * matStarFintype Np = matStarFintype Np * D := by
      apply MatLE.antisymm
      · refine mul_matStarFintype_le_of ?_ ?_
        · exact (MatLE.of_eq (Matrix.one_mul D).symm).trans
            (matMul_mono (one_le_matStarFintype Np) MatLE.rfl)
        · exact (MatLE.of_eq (Matrix.mul_assoc _ _ _)).trans
            ((MatLE.of_eq (by rw [← hDp])).trans
              ((MatLE.of_eq (Matrix.mul_assoc _ _ _).symm).trans
                (matMul_mono (matStarFintype_mul_le Np) MatLE.rfl)))
      · refine matStarFintype_mul_le_of ?_ ?_
        · exact (MatLE.of_eq (Matrix.mul_one D).symm).trans
            (matMul_mono MatLE.rfl (one_le_matStarFintype Np))
        · exact (MatLE.of_eq (Matrix.mul_assoc _ _ _).symm).trans
            ((MatLE.of_eq (by rw [hDp])).trans
              ((MatLE.of_eq (Matrix.mul_assoc _ _ _)).trans
                (matMul_mono MatLE.rfl (mul_matStarFintype_le Np))))
    refine ⟨by change D * _ = _ * D; rw [hN]; exact hDstar, ?_⟩
    let Y : Matrix (Atom k) (Atom k) K :=
      fun α β ↦ atomElem ℬ v α * (p.eval ℬ v)∗ * atomElem ℬ v β
    let Z : Matrix (Atom k) (Atom k) K := D * matStarFintype Np * D
    have hZ_eq : ∀ α β, Z α β = atomElem ℬ v α * (matStarFintype Np α β) * atomElem ℬ v β := by
      intro α β; simp [Z, D]
    have hZY : Z ≤ₘ Y := by
      have hZ_eq2 : Z = D * matStarFintype Np := by
        rw [show Z = D * matStarFintype Np * D from rfl, Matrix.mul_assoc, ← hDstar,
          ← Matrix.mul_assoc, hDD]
      rw [hZ_eq2]
      refine mul_matStarFintype_le_of ?_ ?_
      · refine MatLE.mk fun α β ↦ ?_
        by_cases h : α = β
        · subst h
          simp only [D, Y, Matrix.diagonal_apply_eq]
          calc atomElem ℬ v α = atomElem ℬ v α * 1 * atomElem ℬ v α := by
                rw [mul_one, atomElem_mul_self]
            _ ≤ atomElem ℬ v α * (p.eval ℬ v)∗ * atomElem ℬ v α :=
                mul_left_mono (mul_right_mono one_le_kstar)
        · simp [D, Matrix.diagonal_apply_ne (atomElem ℬ v) h]
      · refine MatLE.mk fun α β ↦ ?_
        have hYDp : Y * Np = Y * (D * Np * D) := by
          have hYD : Y * D = Y := by
            ext r s
            rw [Matrix.mul_diagonal]
            simp only [Y, mul_assoc, atomElem_mul_self]
          calc Y * Np = (Y * D) * Np := by rw [hYD]
            _ = Y * (D * Np) := Matrix.mul_assoc _ _ _
            _ = Y * (D * (D * Np)) := by rw [← Matrix.mul_assoc D, hDD]
            _ = Y * (D * (Np * D)) := by rw [hDp]
            _ = Y * (D * Np * D) := by rw [Matrix.mul_assoc]
        rw [hYDp, Matrix.mul_apply]
        have hterm : ∀ γ : Atom k, Y α γ * (D * Np * D) γ β =
            atomElem ℬ v α * (p.eval ℬ v)∗ * atomElem ℬ v γ * (p.eval ℬ v * atomElem ℬ v β) := by
          intro γ
          have hDND : (D * Np * D) γ β = atomElem ℬ v γ * p.eval ℬ v * atomElem ℬ v β := by
            simpa only [D, Np, f, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply] using
              hep γ β
          rw [hDND]
          calc Y α γ * (atomElem ℬ v γ * p.eval ℬ v * atomElem ℬ v β)
              = atomElem ℬ v α * (p.eval ℬ v)∗ * (atomElem ℬ v γ * atomElem ℬ v γ) *
                  (p.eval ℬ v * atomElem ℬ v β) := by simp only [Y, mul_assoc]
            _ = atomElem ℬ v α * (p.eval ℬ v)∗ * atomElem ℬ v γ *
                  (p.eval ℬ v * atomElem ℬ v β) := by rw [atomElem_mul_self]
        simp only [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_atomElem, mul_one]
        calc atomElem ℬ v α * (p.eval ℬ v)∗ * (p.eval ℬ v * atomElem ℬ v β)
            = atomElem ℬ v α * ((p.eval ℬ v)∗ * p.eval ℬ v) * atomElem ℬ v β := by
                simp only [mul_assoc]
          _ ≤ atomElem ℬ v α * (p.eval ℬ v)∗ * atomElem ℬ v β :=
                mul_left_mono (mul_right_mono kstar_mul_le_kstar)
    have hYZ : Y ≤ₘ Z := by
      let sZ : K := ∑ γ : Atom k, ∑ δ : Atom k, Z γ δ
      have h1sZ : 1 ≤ sZ := by
        calc (1 : K) = ∑ γ : Atom k, atomElem ℬ v γ := (sum_atomElem ℬ v k).symm
          _ = ∑ γ : Atom k, D γ γ := by simp [D]
          _ ≤ ∑ γ : Atom k, Z γ γ := by
                refine finset_sum_mono fun γ _ ↦ ?_
                have hDZ : D ≤ₘ Z :=
                  (MatLE.of_eq (by rw [Matrix.mul_one, hDD] : D = D * 1 * D)).trans
                    (matMul_mono (matMul_mono MatLE.rfl (one_le_matStarFintype Np)) MatLE.rfl)
                exact hDZ.elim γ γ
          _ ≤ sZ := finset_sum_mono fun γ _ ↦ le_finset_sum (Finset.mem_univ γ)
      have hpsZ : p.eval ℬ v * sZ ≤ sZ := by
        have hp_sum : p.eval ℬ v = ∑ α : Atom k, ∑ β : Atom k, (D * Np * D) α β := by
          have h1 : ∀ α β, (D * Np * D) α β = atomElem ℬ v α * p.eval ℬ v * atomElem ℬ v β := by
            intro α β
            simpa only [D, Np, f, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply] using
              hep α β
          simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul, sum_atomElem, one_mul, mul_one]
        rw [hp_sum, Finset.sum_mul]
        rw [finset_sum_le_iff]
        intro α _
        rw [Finset.sum_mul, finset_sum_le_iff]
        intro β _
        rw [Finset.mul_sum, finset_sum_le_iff]
        intro γ _
        rw [Finset.mul_sum, finset_sum_le_iff]
        intro δ _
        by_cases hβγ : β = γ
        · subst hβγ
          have hle_entry : (D * Np * D) α β * Z β δ ≤ ((D * Np * D) * Z) α δ := by
            rw [Matrix.mul_apply]
            exact le_finset_sum (f := fun r ↦ (D * Np * D) α r * Z r δ) (Finset.mem_univ β)
          have hNpZ : (D * Np * D) * Z ≤ₘ Z := by
            have hrew : (D * Np * D) * Z = D * (Np * matStarFintype Np) * D := by
              calc (D * Np * D) * (D * matStarFintype Np * D)
                  = D * Np * (D * D) * matStarFintype Np * D := by simp only [Matrix.mul_assoc]
                _ = D * (Np * D) * matStarFintype Np * D := by
                    rw [hDD]; simp only [Matrix.mul_assoc]
                _ = D * (D * Np) * matStarFintype Np * D := by rw [← hDp]
                _ = (D * D) * Np * matStarFintype Np * D := by simp only [Matrix.mul_assoc]
                _ = D * (Np * matStarFintype Np) * D := by rw [hDD]; simp only [Matrix.mul_assoc]
            rw [hrew]
            exact matMul_mono (matMul_mono MatLE.rfl (mul_matStarFintype_le Np)) MatLE.rfl
          exact hle_entry.trans ((hNpZ.elim α δ).trans
            ((le_finset_sum (f := fun δ' ↦ Z α δ') (Finset.mem_univ δ)).trans
              (le_finset_sum (f := fun γ' ↦ ∑ δ' : Atom k, Z γ' δ') (Finset.mem_univ α))))
        · have hzero : (D * Np * D) α β * Z γ δ = 0 := by
            rw [show (D * Np * D) α β = atomElem ℬ v α * Np α β * atomElem ℬ v β by simp [D],
              hZ_eq γ δ]
            calc atomElem ℬ v α * Np α β * atomElem ℬ v β *
                  (atomElem ℬ v γ * matStarFintype Np γ δ * atomElem ℬ v δ)
                = atomElem ℬ v α * Np α β * (atomElem ℬ v β * atomElem ℬ v γ) *
                    (matStarFintype Np γ δ * atomElem ℬ v δ) := by simp only [mul_assoc]
              _ = 0 := by rw [atomElem_mul_of_ne ℬ v hβγ, mul_zero, zero_mul]
          rw [hzero]
          exact zero_le_idem _
      have hstar_le : (p.eval ℬ v)∗ ≤ sZ := kstar_le_of_mul_le_right h1sZ hpsZ
      refine MatLE.mk fun α β ↦ ?_
      calc Y α β = atomElem ℬ v α * (p.eval ℬ v)∗ * atomElem ℬ v β := rfl
        _ ≤ atomElem ℬ v α * sZ * atomElem ℬ v β :=
            mul_left_mono (mul_right_mono hstar_le)
        _ = Z α β := by
            simp only [sZ, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_eq_single α]
            · rw [Finset.sum_eq_single β]
              · rw [hZ_eq α β]
                calc atomElem ℬ v α * (atomElem ℬ v α * matStarFintype Np α β * atomElem ℬ v β) *
                      atomElem ℬ v β
                    = (atomElem ℬ v α * atomElem ℬ v α) * matStarFintype Np α β *
                        (atomElem ℬ v β * atomElem ℬ v β) := by simp only [mul_assoc]
                  _ = atomElem ℬ v α * matStarFintype Np α β * atomElem ℬ v β := by
                        rw [atomElem_mul_self, atomElem_mul_self]
              · intro δ _ hne
                rw [hZ_eq α δ]
                calc atomElem ℬ v α * (atomElem ℬ v α * matStarFintype Np α δ * atomElem ℬ v δ) *
                      atomElem ℬ v β
                    = atomElem ℬ v α * atomElem ℬ v α * matStarFintype Np α δ *
                        (atomElem ℬ v δ * atomElem ℬ v β) := by simp only [mul_assoc]
                  _ = 0 := by rw [atomElem_mul_of_ne ℬ v hne, mul_zero]
              · intro h; exact (h (Finset.mem_univ β)).elim
            · intro γ _ hne
              refine Finset.sum_eq_zero fun δ _ ↦ ?_
              rw [hZ_eq γ δ]
              calc atomElem ℬ v α * (atomElem ℬ v γ * matStarFintype Np γ δ * atomElem ℬ v δ) *
                    atomElem ℬ v β
                  = (atomElem ℬ v α * atomElem ℬ v γ) * matStarFintype Np γ δ *
                      atomElem ℬ v δ * atomElem ℬ v β := by simp only [mul_assoc]
                _ = 0 := by rw [atomElem_mul_of_ne ℬ v hne.symm, zero_mul, zero_mul, zero_mul]
            · intro h; exact (h (Finset.mem_univ α)).elim
    have hYZ_eq : Y = Z := MatLE.antisymm hYZ hZY
    intro α β
    have hEntry : kaEval (katLetter ℬ v) (katToRegMat k m p.star α β) = matStarFintype Np α β := by
      simpa only [Matrix.map_apply] using congrFun (congrFun hN α) β
    rw [hEntry, ← hZ_eq α β, ← hYZ_eq]
    rfl

/-! ### Guarded String Language Lemma for `katToRegMat` -/

private theorem matches'_katToRegMat (k m : ℕ) (e : KATTerm) :
    ∀ α β : Atom k,
      (katToRegMat k m e α β).matches' =
        {w | ∃ g ∈ gsEval k m e, g.first = α ∧ g.last = β ∧ g.word = w} := by
  induction e with
  | test b =>
    intro α β
    ext w
    change w ∈ (katToRegMat k m (.test b) α β).matches' ↔
      ∃ g ∈ gsEval k m (.test b), g.first = α ∧ g.last = β ∧ g.word = w
    simp only [katToRegMat, gsEval]
    by_cases h : α = β ∧ evalAtom α b = true
    · rcases h with ⟨rfl, hb⟩
      simp only [hb, and_self, ↓reduceIte, RegularExpression.matches'_epsilon, Language.mem_one]
      constructor
      · rintro rfl; exact ⟨⟨α, []⟩, ⟨rfl, hb⟩, rfl, rfl, rfl⟩
      · rintro ⟨g, ⟨hs, _⟩, rfl, _, rfl⟩
        rcases g with ⟨a, s⟩
        dsimp only at hs
        subst hs
        rfl
    · simp only [h, ↓reduceIte, RegularExpression.matches'_zero, Language.notMem_zero, false_iff]
      rintro ⟨g, ⟨hs, hb⟩, rfl, hlast, _⟩
      exact h ⟨by simpa [GuardedString.last, hs] using hlast, hb⟩
  | progVar n =>
    intro α β
    ext w
    change w ∈ (katToRegMat k m (.progVar n) α β).matches' ↔
      ∃ g ∈ gsEval k m (.progVar n), g.first = α ∧ g.last = β ∧ g.word = w
    simp only [katToRegMat, gsEval]
    by_cases hn : n < m
    · simp only [hn, ↓reduceDIte, RegularExpression.matches'_char]
      constructor
      · intro hw
        have hweq : w = [(α, ⟨n, hn⟩, β)] := hw
        subst hweq
        exact ⟨⟨α, [(⟨n, hn⟩, β)]⟩, ⟨β, rfl⟩, rfl, rfl, rfl⟩
      · rintro ⟨g, ⟨γ, hs⟩, rfl, hlast, rfl⟩
        rcases g with ⟨a, s⟩
        dsimp only at hs hlast
        subst hs
        simp only [GuardedString.last, List.getLast?_singleton] at hlast
        subst hlast
        rfl
    · simp [hn]
  | add p q ihp ihq =>
    intro α β
    ext w
    change w ∈ (katToRegMat k m (p.add q) α β).matches' ↔
      ∃ g ∈ gsEval k m (p.add q), g.first = α ∧ g.last = β ∧ g.word = w
    simp only [katToRegMat, RegularExpression.matches'_add, ihp, ihq, gsEval, Set.mem_union]
    constructor
    · rintro (⟨g, hg, h1, h2, h3⟩ | ⟨g, hg, h1, h2, h3⟩)
      · exact ⟨g, Or.inl hg, h1, h2, h3⟩
      · exact ⟨g, Or.inr hg, h1, h2, h3⟩
    · rintro ⟨g, hg | hg, h1, h2, h3⟩
      · exact Or.inl ⟨g, hg, h1, h2, h3⟩
      · exact Or.inr ⟨g, hg, h1, h2, h3⟩
  | mul p q ihp ihq =>
    intro α β
    have hmul : (katToRegMat k m (p.mul q)).map RegularExpression.matches' =
        (katToRegMat k m p).map RegularExpression.matches' *
        (katToRegMat k m q).map RegularExpression.matches' := by
      have h := kaEval_regMatMul (fun a : Atom k × Fin m × Atom k ↦ ({[a]} : Language _))
        (katToRegMat k m p) (katToRegMat k m q)
      have hfun : kaEval (fun a : Atom k × Fin m × Atom k ↦ ({[a]} : Language _)) =
          RegularExpression.matches' := funext kaEval_language
      rw [hfun] at h
      exact h
    have hEntry : (katToRegMat k m (p.mul q) α β).matches' =
        ((katToRegMat k m p).map RegularExpression.matches' *
          (katToRegMat k m q).map RegularExpression.matches') α β := by
      simpa only [Matrix.map_apply] using congrFun (congrFun hmul α) β
    rw [hEntry, Matrix.mul_apply]
    ext w
    change w ∈ (∑ γ : Atom k,
        (katToRegMat k m p α γ).matches' * (katToRegMat k m q γ β).matches') ↔
      ∃ g ∈ gsEval k m (p.mul q), g.first = α ∧ g.last = β ∧ g.word = w
    have hmem_sum : w ∈ (∑ γ : Atom k,
        (katToRegMat k m p α γ).matches' * (katToRegMat k m q γ β).matches') ↔
        ∃ γ : Atom k, w ∈ (katToRegMat k m p α γ).matches' * (katToRegMat k m q γ β).matches' := by
      have hsub : ∀ s : Finset (Atom k),
          w ∈ (∑ γ ∈ s, (katToRegMat k m p α γ).matches' * (katToRegMat k m q γ β).matches') ↔
          ∃ γ ∈ s, w ∈ (katToRegMat k m p α γ).matches' * (katToRegMat k m q γ β).matches' := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Language.mem_add, ih]
          simp only [Finset.mem_insert, exists_eq_or_imp]
      simpa using hsub Finset.univ
    rw [hmem_sum]
    simp only [ihp, ihq, gsEval]
    constructor
    · rintro ⟨γ, w₁, ⟨g₁, hg₁, rfl, h1last, rfl⟩, w₂, ⟨g₂, hg₂, h2first, rfl, rfl⟩, rfl⟩
      have h12 : g₁.last = g₂.first := h1last.trans h2first.symm
      exact ⟨g₁.concat g₂, ⟨g₁, hg₁, g₂, hg₂, h12, rfl⟩, rfl,
        GuardedString.last_concat h12, GuardedString.word_concat h12⟩
    · rintro ⟨_, ⟨g₁, hg₁, g₂, hg₂, h12, rfl⟩, rfl, hlast, rfl⟩
      refine ⟨g₁.last, g₁.word, ⟨g₁, hg₁, rfl, rfl, rfl⟩, g₂.word,
        ⟨g₂, hg₂, h12.symm, (GuardedString.last_concat h12).symm.trans hlast, rfl⟩,
        (GuardedString.word_concat h12).symm⟩
  | star p ihp =>
    let M : Matrix (Atom k) (Atom k) (Language (Atom k × Fin m × Atom k)) :=
      (katToRegMat k m p).map RegularExpression.matches'
    let G : Matrix (Atom k) (Atom k) (Language (Atom k × Fin m × Atom k)) :=
      fun α β ↦ {w | ∃ g ∈ gsEval k m p.star, g.first = α ∧ g.last = β ∧ g.word = w}
    have hstar : (katToRegMat k m p.star).map RegularExpression.matches' = matStarFintype M := by
      have h := kaEval_matStarRegFintype (fun a : Atom k × Fin m × Atom k ↦ ({[a]} : Language _))
        (katToRegMat k m p)
      have hfun : kaEval (fun a : Atom k × Fin m × Atom k ↦ ({[a]} : Language _)) =
          RegularExpression.matches' := funext kaEval_language
      rw [hfun] at h
      exact h
    have h1G : (1 : Matrix (Atom k) (Atom k) (Language _)) ≤ₘ G := by
      refine MatLE.mk fun α β w hw ↦ ?_
      by_cases h : α = β
      · subst h
        rw [Matrix.one_apply_eq] at hw
        have hw' : w = [] := hw
        subst hw'
        exact ⟨⟨α, []⟩, GSStar.refl α, rfl, rfl, rfl⟩
      · rw [Matrix.one_apply_ne h] at hw
        exact hw.elim
    have hMG : M * G ≤ₘ G := by
      refine MatLE.mk fun α β w hw ↦ ?_
      have hmem_sum : ∃ γ : Atom k, w ∈ M α γ * G γ β := by
        have hsub : ∀ s : Finset (Atom k),
            w ∈ (∑ γ ∈ s, M α γ * G γ β) → ∃ γ ∈ s, w ∈ M α γ * G γ β := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => intro h; exact h.elim
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Language.mem_add]
            rintro (h | h)
            · exact ⟨a, Finset.mem_insert_self _ _, h⟩
            · rcases ih h with ⟨γ, hγ, hwγ⟩
              exact ⟨γ, Finset.mem_insert_of_mem hγ, hwγ⟩
        rcases hsub Finset.univ hw with ⟨γ, _, hwγ⟩
        exact ⟨γ, hwγ⟩
      rcases hmem_sum with ⟨γ, w₁, hw₁, w₂, hw₂, rfl⟩
      rw [show M α γ = (katToRegMat k m p α γ).matches' from rfl, ihp] at hw₁
      rcases hw₁ with ⟨g₁, hg₁, rfl, h1last, rfl⟩
      rcases hw₂ with ⟨g₂, hg₂, h2first, rfl, rfl⟩
      have h12 : g₁.last = g₂.first := h1last.trans h2first.symm
      exact ⟨g₁.concat g₂, GSStar.head hg₁ hg₂ h12, rfl,
        GuardedString.last_concat h12, GuardedString.word_concat h12⟩
    have hstar_le_G : matStarFintype M ≤ₘ G := by
      simpa only [Matrix.mul_one] using matStarFintype_mul_le_of h1G hMG
    have hG_le_star : G ≤ₘ matStarFintype M := by
      refine MatLE.mk fun α β w hw ↦ ?_
      rcases hw with ⟨g, hg, hfirst, hlast, hword⟩
      subst hfirst; subst hlast; subst hword
      induction hg with
      | refl γ =>
        have h1 := (one_le_matStarFintype M).elim γ γ
        exact h1 (by rw [Matrix.one_apply_eq]; rfl)
      | @head g₁ g₂ hg₁ hg₂ h12 ih =>
        have hstep1 : g₁.word ∈ M g₁.first g₁.last := by
          change g₁.word ∈ (katToRegMat k m p g₁.first g₁.last).matches'
          rw [ihp]
          exact ⟨g₁, hg₁, rfl, rfl, rfl⟩
        have hstep2 : g₂.word ∈ matStarFintype M g₁.last g₂.last := by
          rw [h12]; exact ih
        have hmul_mem : g₁.word ++ g₂.word ∈ (M * matStarFintype M) g₁.first g₂.last := by
          have hle : M g₁.first g₁.last * matStarFintype M g₁.last g₂.last ≤
              (M * matStarFintype M) g₁.first g₂.last := by
            rw [Matrix.mul_apply]
            exact le_finset_sum
              (f := fun γ ↦ M g₁.first γ * matStarFintype M γ g₂.last)
              (Finset.mem_univ g₁.last)
          exact hle (Language.append_mem_mul hstep1 hstep2)
        rw [GuardedString.last_concat h12, GuardedString.word_concat h12]
        exact (mul_matStarFintype_le M).elim g₁.first g₂.last hmul_mem
    intro α β
    have hEntry : (katToRegMat k m p.star α β).matches' = matStarFintype M α β := by
      simpa only [Matrix.map_apply] using congrFun (congrFun hstar α) β
    rw [hEntry]
    exact le_antisymm (hstar_le_G.elim α β) (hG_le_star.elim α β)

/-! ### Kozen–Smith (1997) Relational Completeness Theorem for KAT -/

/-- Kozen–Smith (1997) relational completeness theorem (sharpened to full relational KATs):
a KAT equation holds in all KATs (at universe `u`) iff it holds in all full relational KATs
`RelKA.fullKAT S` (at universe `u`). -/
theorem kat_eq_iff_fullRelKAT_eq (p q : KATTerm) :
    KATTheory.{u} p q ↔ FullRKATTheory.{u} p q := by
  constructor
  · intro h S
    exact h (RelKA S) (RelKA.fullKAT S)
  · intro hfull K _ ℬ v
    let k := max p.testBound q.testBound
    let m := max p.progBound q.progBound
    have hgs_rel := hfull (ULift.{u} (GuardedString k m)) (gsRelVal.{u} k m)
    rw [eval_gsRelVal, eval_gsRelVal] at hgs_rel
    have hgs : gsEval k m p = gsEval k m q := gsToRel_injective hgs_rel
    let f : Atom k × Fin m × Atom k → K := katLetter ℬ v
    have hmat_eq : ∀ α β : Atom k,
        kaEval f (katToRegMat k m p α β) = kaEval f (katToRegMat k m q α β) := by
      intro α β
      apply kaEval_eq_of_matches'_eq f
      rw [matches'_katToRegMat, matches'_katToRegMat, hgs]
    have hp_eval := (eval_katToRegMat ℬ v k m p (le_max_left _ _) (le_max_left _ _)).2
    have hq_eval := (eval_katToRegMat ℬ v k m q (le_max_right _ _) (le_max_right _ _)).2
    calc p.eval ℬ v
        = (∑ α : Atom k, atomElem ℬ v α) * p.eval ℬ v * (∑ β : Atom k, atomElem ℬ v β) := by
            rw [sum_atomElem, one_mul, mul_one]
      _ = ∑ α : Atom k, ∑ β : Atom k, atomElem ℬ v α * p.eval ℬ v * atomElem ℬ v β := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = ∑ α : Atom k, ∑ β : Atom k,
            atomElem ℬ v α * kaEval f (katToRegMat k m p α β) * atomElem ℬ v β := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ (hp_eval α β).symm
      _ = ∑ α : Atom k, ∑ β : Atom k,
            atomElem ℬ v α * kaEval f (katToRegMat k m q α β) * atomElem ℬ v β := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
              rw [hmat_eq α β]
      _ = ∑ α : Atom k, ∑ β : Atom k, atomElem ℬ v α * q.eval ℬ v * atomElem ℬ v β := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hq_eval α β
      _ = (∑ α : Atom k, atomElem ℬ v α) * q.eval ℬ v * (∑ β : Atom k, atomElem ℬ v β) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = q.eval ℬ v := by rw [sum_atomElem, one_mul, mul_one]

/-- Every full relational KAT `RelKA.fullKAT S` embeds as a `RelKAT S` on `SubRelKA.top S`. -/
def RelKAT.ofFull (S : Type u) : RelKAT S where
  ka := SubRelKA.top S
  kat :=
    { tests := {x : (SubRelKA.top S).Elem | x.val ≤ 1}
      neg := fun x ↦ ⟨RelKA.negRel x.val, SubRelKA.mem_top S _⟩
      zero_mem := show (0 : (SubRelKA.top S).Elem).val ≤ 1 from zero_le_idem (1 : RelKA S)
      one_mem := show (1 : (SubRelKA.top S).Elem).val ≤ 1 from le_rfl
      add_mem := fun {x y} hx hy ↦ add_le (α := RelKA S) hx hy
      mul_mem := fun {x y} hx hy ↦
        (mul_le_mul' (α := RelKA S) hx hy).trans (by rw [mul_one])
      neg_mem := fun {x} hx ↦ by
        change RelKA.negRel x.val ≤ 1
        rw [← RelKA.fullKAT_neg S x.val]
        exact RelKA.mem_fullKAT_tests.1 ((RelKA.fullKAT S).neg_mem (RelKA.mem_fullKAT_tests.2 hx))
      le_one := fun hx ↦ hx
      mul_self := fun hx ↦ SubRelKA.Elem.ext
        ((RelKA.fullKAT S).mul_self (RelKA.mem_fullKAT_tests.2 hx))
      neg_add := fun {x} hx ↦ SubRelKA.Elem.ext <| by
        change RelKA.negRel x.val + x.val = 1
        rw [← RelKA.fullKAT_neg S x.val]
        exact (RelKA.fullKAT S).neg_add (RelKA.mem_fullKAT_tests.2 hx)
      neg_mul := fun {x} hx ↦ SubRelKA.Elem.ext <| by
        change RelKA.negRel x.val * x.val = 0
        rw [← RelKA.fullKAT_neg S x.val]
        exact (RelKA.fullKAT S).neg_mul (RelKA.mem_fullKAT_tests.2 hx) }

/-- Kozen–Smith (1997), `KAT = rKAT` (cited in Section 2, line 115, and Section 6, line 366). -/
theorem kat_eq_iff_rkat_eq (p q : KATTerm) : KATTheory.{u} p q ↔ RKATTheory.{u} p q := by
  constructor
  · intro h S R
    exact h R.ka.Elem R.kat
  · intro hrkat
    rw [kat_eq_iff_fullRelKAT_eq]
    intro S v
    let v' : KATValuation (RelKAT.ofFull S).kat :=
      { progVal := fun n ↦ ⟨v.progVal n, SubRelKA.mem_top S _⟩
        testVal := fun n ↦ ⟨v.testVal n, SubRelKA.mem_top S _⟩
        testVal_mem := fun n ↦ RelKA.mem_fullKAT_tests.1 (v.testVal_mem n) }
    have htest : ∀ b : TestTerm,
        (b.eval (RelKAT.ofFull S).kat v').val = b.eval (RelKA.fullKAT S) v := by
      intro b
      induction b with
      | var _ => rfl
      | zero => rfl
      | one => rfl
      | neg b ih =>
        rw [TestTerm.eval_neg, TestTerm.eval_neg, RelKA.fullKAT_neg]
        exact congrArg RelKA.negRel ih
      | mul b c ihb ihc => exact congrArg₂ (· * ·) ihb ihc
      | add b c ihb ihc => exact congrArg₂ (· + ·) ihb ihc
    have hterm : ∀ e : KATTerm,
        (e.eval (RelKAT.ofFull S).kat v').val = e.eval (RelKA.fullKAT S) v := by
      intro e
      induction e with
      | progVar _ => rfl
      | test b => exact htest b
      | add p q ihp ihq => exact congrArg₂ (· + ·) ihp ihq
      | mul p q ihp ihq => exact congrArg₂ (· * ·) ihp ihq
      | star p ihp => exact congrArg KStar.kstar ihp
    rw [← hterm p, ← hterm q]
    exact congrArg SubRelKA.Elem.val (hrkat S (RelKAT.ofFull S) v')

end Papers.arxiv_2205_03311
