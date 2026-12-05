module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10610.LogicS

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Guarded Strings and Boolean Atoms for $\mathsf{S}$

This module develops bounded Boolean test atoms and guarded-string semantics for programs of the
Kozen-Tiuryn logic $\mathsf{S}$:

- Variable bounds `STest.VarsLt` and `SProg.VarsLt`.
- Boolean atoms `At kB`, atom programs `atomProg`, and atom elements `atomQuot` in `SProgQuot`
  with partition of unity (`sum_atomQuot`), idempotence (`atomQuot_mul_self`), orthogonality
  (`atomQuot_mul_ne`), and test expansion (`mk_ofTest_eq_sum`).
- Guarded strings `GString kB kP`, coalesced product `gsCoalesce`, Kleene star/plus (`gsStar`,
  `gsPlus`), and the guarded-string semantics `gsProg` of programs.

## Main definitions

- `Papers.arxiv_2209_10610.At`, `atomProg`, `atomQuot`
- `Papers.arxiv_2209_10610.GString`, `GSLang`, `gsCoalesce`, `gsStar`, `gsPlus`, `gsProg`

## Main results

- `Papers.arxiv_2209_10610.sum_atomQuot`, `atomQuot_mul_ne`, `mk_ofTest_eq_sum`
- `Papers.arxiv_2209_10610.gsProg_star`, `mem_gsProg_atomProg`
-/

public section

namespace Papers.arxiv_2209_10610

open scoped Computability

/-! ### Variable bounds and Boolean atoms -/

/-- A Boolean atom over `kB` test variables `b_0, ..., b_{kB-1}`. -/
abbrev At (kB : ℕ) : Type := Fin kB → Bool

/-- Test variable bound: all test variables in `b` are strictly less than `kB`. -/
@[expose] def STest.VarsLt (kB : ℕ) : STest → Prop
  | .var n => n < kB
  | .zero => True
  | .imp b c => b.VarsLt kB ∧ c.VarsLt kB

/-- Program variable bound: all test variables `< kB` and all program variables `< kP`. -/
@[expose] def SProg.VarsLt (kB kP : ℕ) : SProg → Prop
  | .var n => n < kP
  | .ofTest b => b.VarsLt kB
  | .choice p q => p.VarsLt kB kP ∧ q.VarsLt kB kP
  | .seq p q => p.VarsLt kB kP ∧ q.VarsLt kB kP
  | .plus p => p.VarsLt kB kP

/-- Truth test `1` satisfies every variable bound. -/
theorem STest.varsLt_one (kB : ℕ) : STest.one.VarsLt kB := by
  exact ⟨trivial, trivial⟩

/-- Negation preserves variable bounds. -/
theorem STest.varsLt_neg {kB : ℕ} {b : STest} (hb : b.VarsLt kB) : b.neg.VarsLt kB := by
  exact ⟨hb, trivial⟩

/-- Kleene star preserves variable bounds. -/
theorem SProg.varsLt_star {kB kP : ℕ} {p : SProg} (hp : p.VarsLt kB kP) :
    p.star.VarsLt kB kP := by
  exact ⟨STest.varsLt_one kB, hp⟩

/-- Boolean evaluation of a test `b` at an atom `α : At kB`. -/
@[expose] def evalAt {kB : ℕ} : STest → At kB → Bool
  | .var n, α => if h : n < kB then α ⟨n, h⟩ else false
  | .zero, _ => false
  | .imp b c, α => (!(evalAt b α)) || evalAt c α

/-- Evaluation of a test variable at an atom. -/
theorem evalAt_var {kB : ℕ} (n : ℕ) (α : At kB) :
    evalAt (.var n) α = if h : n < kB then α ⟨n, h⟩ else false := by rfl

/-- Evaluation of falsum at an atom. -/
theorem evalAt_zero {kB : ℕ} (α : At kB) : evalAt .zero α = false := by rfl

/-- Evaluation of test implication at an atom. -/
theorem evalAt_imp {kB : ℕ} (b c : STest) (α : At kB) :
    evalAt (.imp b c) α = ((!(evalAt b α)) || evalAt c α) := by rfl

/-- Evaluation of `1` at any atom is `true`. -/
@[simp] theorem evalAt_one {kB : ℕ} (α : At kB) : evalAt STest.one α = true := by
  change evalAt (.imp .zero .zero) α = true
  rfl

/-- Evaluation of `b̄` at any atom is boolean negation. -/
@[simp] theorem evalAt_neg {kB : ℕ} (b : STest) (α : At kB) :
    evalAt b.neg α = !(evalAt b α) := by
  change evalAt (.imp b .zero) α = !(evalAt b α)
  simp [evalAt]

/-- Signed test literal `b_n` (for `true`) or `b̄_n` (for `false`). -/
def testLit (n : ℕ) (v : Bool) : STest :=
  if v then STest.var n else (STest.var n).neg

/-- Variable bound for a signed test literal. -/
theorem testLit_varsLt {kB n : ℕ} (hn : n < kB) (v : Bool) :
    (testLit n v).VarsLt kB := by
  cases v
  · exact STest.varsLt_neg hn
  · exact hn

/-- Recursive construction of the conjunction program for an atom `α : At m`. -/
def atomProg : ∀ {m : ℕ}, At m → SProg
  | 0, _ => .ofTest .one
  | m + 1, α =>
    .seq (atomProg (fun i : Fin m ↦ α i.castSucc)) (.ofTest (testLit m (α (Fin.last m))))

/-- Every atom program over `m ≤ kB` satisfies `VarsLt kB kP`. -/
theorem atomProg_varsLt {m kB kP : ℕ} (hm : m ≤ kB) (α : At m) :
    (atomProg α).VarsLt kB kP := by
  induction m with
  | zero => exact STest.varsLt_one kB
  | succ m ih =>
    exact ⟨ih (Nat.le_of_succ_le hm) _, testLit_varsLt hm _⟩

/-- Atom element `â` in `SProgQuot`. -/
def atomQuot {kB : ℕ} (α : At kB) : SProgQuot :=
  SProgQuot.mk (atomProg α)

/-- Unfolding `atomQuot` at `0`. -/
theorem atomQuot_zero (α : At 0) : atomQuot α = 1 := by
  rw [atomQuot, atomProg, SProgQuot.mk_one]

/-- Unfolding `atomQuot` at `m + 1`. -/
theorem atomQuot_succ {m : ℕ} (α : At (m + 1)) :
    atomQuot α = atomQuot (fun i : Fin m ↦ α i.castSucc) *
      SProgQuot.mk (.ofTest (testLit m (α (Fin.last m)))) := by
  rw [atomQuot, atomProg, SProgQuot.mk_seq, atomQuot]

/-- Every atom quotient is bounded above by `1`. -/
theorem atomQuot_le_one {kB : ℕ} (α : At kB) : atomQuot α ≤ 1 := by
  induction kB with
  | zero => rw [atomQuot_zero]
  | succ m ih =>
    rw [atomQuot_succ]
    calc atomQuot (fun i : Fin m ↦ α i.castSucc) *
          SProgQuot.mk (.ofTest (testLit m (α (Fin.last m))))
        ≤ 1 * 1 := mul_le_mul' (ih _) (SProgQuot.test_le_one _)
      _ = 1 := one_mul 1

/-- Every atom commutes with every test in `SProgQuot`. -/
theorem atomQuot_mul_comm_test {kB : ℕ} (α : At kB) (b : STest) :
    atomQuot α * SProgQuot.mk (.ofTest b) = SProgQuot.mk (.ofTest b) * atomQuot α := by
  induction kB with
  | zero => rw [atomQuot_zero, one_mul, mul_one]
  | succ m ih =>
    rw [atomQuot_succ, mul_assoc, SProgQuot.test_mul_comm, ← mul_assoc, ih, mul_assoc]

/-- Atoms are idempotent: `â * â = â`. -/
theorem atomQuot_mul_self {kB : ℕ} (α : At kB) : atomQuot α * atomQuot α = atomQuot α := by
  induction kB with
  | zero => rw [atomQuot_zero, one_mul]
  | succ m ih =>
    set α' : At m := fun i ↦ α i.castSucc
    set t : STest := testLit m (α (Fin.last m))
    rw [atomQuot_succ]
    calc (atomQuot α' * SProgQuot.mk (.ofTest t)) * (atomQuot α' * SProgQuot.mk (.ofTest t))
        = atomQuot α' * (SProgQuot.mk (.ofTest t) * atomQuot α') * SProgQuot.mk (.ofTest t) := by
          simp only [mul_assoc]
      _ = atomQuot α' * (atomQuot α' * SProgQuot.mk (.ofTest t)) * SProgQuot.mk (.ofTest t) := by
          rw [← atomQuot_mul_comm_test]
      _ = (atomQuot α' * atomQuot α') * (SProgQuot.mk (.ofTest t) * SProgQuot.mk (.ofTest t)) := by
          simp only [mul_assoc]
      _ = atomQuot α' * SProgQuot.mk (.ofTest t) := by
          rw [ih, SProgQuot.test_mul_idem]

/-- Distinct atoms are orthogonal: `α ≠ β → â * β̂ = 0`. -/
theorem atomQuot_mul_ne {kB : ℕ} {α β : At kB} (h : α ≠ β) :
    atomQuot α * atomQuot β = 0 := by
  induction kB with
  | zero =>
    exfalso
    apply h
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    set α' : At m := fun i ↦ α i.castSucc
    set β' : At m := fun i ↦ β i.castSucc
    set ta : STest := testLit m (α (Fin.last m))
    set tb : STest := testLit m (β (Fin.last m))
    rw [atomQuot_succ α, atomQuot_succ β]
    have hrearr :
        (atomQuot α' * SProgQuot.mk (.ofTest ta)) * (atomQuot β' * SProgQuot.mk (.ofTest tb)) =
        (atomQuot α' * atomQuot β') * (SProgQuot.mk (.ofTest ta) * SProgQuot.mk (.ofTest tb)) := by
      calc (atomQuot α' * SProgQuot.mk (.ofTest ta)) * (atomQuot β' * SProgQuot.mk (.ofTest tb))
          = atomQuot α' * (SProgQuot.mk (.ofTest ta) * atomQuot β') *
              SProgQuot.mk (.ofTest tb) := by simp only [mul_assoc]
        _ = atomQuot α' * (atomQuot β' * SProgQuot.mk (.ofTest ta)) *
              SProgQuot.mk (.ofTest tb) := by rw [← atomQuot_mul_comm_test]
        _ = (atomQuot α' * atomQuot β') *
              (SProgQuot.mk (.ofTest ta) * SProgQuot.mk (.ofTest tb)) := by simp only [mul_assoc]
    rw [hrearr]
    by_cases hlast : α (Fin.last m) = β (Fin.last m)
    · have hne' : α' ≠ β' := by
        intro heq
        apply h
        funext i
        refine Fin.lastCases hlast (fun j ↦ ?_) i
        exact congrFun heq j
      rw [ih hne', zero_mul]
    · have hprod : SProgQuot.mk (.ofTest ta) * SProgQuot.mk (.ofTest tb) = 0 := by
        cases ha : α (Fin.last m) <;> cases hb : β (Fin.last m)
        · exact (hlast (ha.trans hb.symm)).elim
        · have hta : ta = (STest.var m).neg := by simp [ta, testLit, ha]
          have htb : tb = STest.var m := by simp [tb, testLit, hb]
          rw [hta, htb, SProgQuot.test_mul_comm]
          exact SProgQuot.test_mul_neg (.var m)
        · have hta : ta = STest.var m := by simp [ta, testLit, ha]
          have htb : tb = (STest.var m).neg := by simp [tb, testLit, hb]
          rw [hta, htb]
          exact SProgQuot.test_mul_neg (.var m)
        · exact (hlast (ha.trans hb.symm)).elim
      rw [hprod, mul_zero]

/-- Partition of unity: the sum of all atoms in `At kB` equals `1`. -/
theorem sum_atomQuot (kB : ℕ) : (∑ α : At kB, atomQuot α) = 1 := by
  induction kB with
  | zero =>
    have huniq : (Finset.univ : Finset (At 0)) = {fun i ↦ Fin.elim0 i} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton, atomQuot_zero]
  | succ m ih =>
    let e : At (m + 1) ≃ At m × Bool :=
      { toFun := fun α ↦ (fun i ↦ α i.castSucc, α (Fin.last m))
        invFun := fun p i ↦ Fin.lastCases p.2 (fun j ↦ p.1 j) i
        left_inv := fun α ↦ by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨f, b⟩ ↦ by
          ext i
          · simp
          · simp }
    calc (∑ α : At (m + 1), atomQuot α)
        = ∑ p : At m × Bool, atomQuot (e.symm p) :=
          Fintype.sum_equiv e _ (fun p ↦ atomQuot (e.symm p)) fun α ↦ by
            rw [e.symm_apply_apply]
      _ = ∑ f : At m, ∑ b : Bool, atomQuot (e.symm (f, b)) := by
          rw [Fintype.sum_prod_type]
      _ = ∑ f : At m, (atomQuot f * SProgQuot.mk (.ofTest (STest.var m)) +
            atomQuot f * SProgQuot.mk (.ofTest (STest.var m).neg)) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Fintype.sum_bool, atomQuot_succ, atomQuot_succ]
          have h1 : (fun i : Fin m ↦ e.symm (f, true) i.castSucc) = f := by
            funext i; simp [e]
          have h2 : e.symm (f, true) (Fin.last m) = true := by simp [e]
          have h3 : (fun i : Fin m ↦ e.symm (f, false) i.castSucc) = f := by
            funext i; simp [e]
          have h4 : e.symm (f, false) (Fin.last m) = false := by simp [e]
          rw [h1, h2, h3, h4]
          simp only [testLit, ↓reduceIte, Bool.false_eq_true]
      _ = ∑ f : At m, atomQuot f := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← mul_add, SProgQuot.test_add_neg, mul_one]
      _ = 1 := ih

/-- Action of an atom on a test variable `b_i` (`i < kB`). -/
theorem atomQuot_mul_testVar {kB : ℕ} (α : At kB) (i : Fin kB) :
    atomQuot α * SProgQuot.mk (.ofTest (.var i.val)) = if α i then atomQuot α else 0 := by
  induction kB with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    set α' : At m := fun j ↦ α j.castSucc
    set t : STest := testLit m (α (Fin.last m))
    refine Fin.lastCases ?_ ?_ i
    · rw [atomQuot_succ]
      simp only [Fin.val_last]
      cases hlast : α (Fin.last m)
      · simp only [testLit, Bool.false_eq_true, ↓reduceIte]
        rw [mul_assoc, SProgQuot.test_mul_comm, SProgQuot.test_mul_neg, mul_zero]
      · simp only [testLit, ↓reduceIte]
        rw [mul_assoc, SProgQuot.test_mul_idem]
    · intro j
      rw [atomQuot_succ]
      simp only [Fin.val_castSucc]
      rw [mul_assoc, SProgQuot.test_mul_comm, ← mul_assoc, ih α' j]
      cases hα : α' j
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
        have h' : α j.castSucc = false := hα
        simp [h']
      · simp only [↓reduceIte]
        have h' : α j.castSucc = true := hα
        simp [h', α']

/-- Action of an atom on any test `b` with `b.VarsLt kB`. -/
theorem atomQuot_mul_test {kB : ℕ} (α : At kB) {b : STest} (hb : b.VarsLt kB) :
    atomQuot α * SProgQuot.mk (.ofTest b) = if evalAt b α then atomQuot α else 0 := by
  induction b with
  | var n =>
    have hn : n < kB := hb
    simpa only [evalAt, hn, ↓reduceDIte] using atomQuot_mul_testVar α ⟨n, hn⟩
  | zero =>
    simp only [SProgQuot.mk_zero, mul_zero, evalAt, Bool.false_eq_true, ↓reduceIte]
  | imp b c ihb ihc =>
    have hnb : atomQuot α * SProgQuot.mk (.ofTest b.neg) =
        if !(evalAt b α) then atomQuot α else 0 := by
      have hb' := ihb hb.1
      cases hev : evalAt b α
      · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hb'
        have hsum : atomQuot α * SProgQuot.mk (.ofTest b) +
            atomQuot α * SProgQuot.mk (.ofTest b.neg) = atomQuot α := by
          rw [← mul_add, SProgQuot.test_add_neg, mul_one]
        rw [hb', zero_add] at hsum
        simpa only [Bool.not_false, ↓reduceIte] using hsum
      · simp only [hev, ↓reduceIte] at hb'
        have hmul0 : atomQuot α * SProgQuot.mk (.ofTest b.neg) = 0 := by
          rw [← hb', mul_assoc, SProgQuot.test_mul_neg, mul_zero]
        simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hmul0
    rw [SProgQuot.test_imp_eq, mul_add, hnb, ihc hb.2]
    cases h1 : evalAt b α <;> cases h2 : evalAt c α <;> simp [evalAt, h1, h2]

/-- Boolean expansion of a test as a sum of satisfying atoms in `SProgQuot`. -/
theorem mk_ofTest_eq_sum {kB : ℕ} {b : STest} (hb : b.VarsLt kB) :
    SProgQuot.mk (.ofTest b) =
      ∑ α : At kB, if evalAt b α then atomQuot α else 0 := by
  calc SProgQuot.mk (.ofTest b)
      = 1 * SProgQuot.mk (.ofTest b) := (one_mul _).symm
    _ = (∑ α : At kB, atomQuot α) * SProgQuot.mk (.ofTest b) := by rw [sum_atomQuot]
    _ = ∑ α : At kB, (atomQuot α * SProgQuot.mk (.ofTest b)) := Finset.sum_mul _ _ _
    _ = ∑ α : At kB, if evalAt b α then atomQuot α else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ atomQuot_mul_test α hb

/-! ### Guarded strings and guarded-string languages -/

/-- A guarded string over `kB` test variables and `kP` program variables: an initial atom `head`
followed by a finite list of `(program_var, next_atom)` steps. -/
@[ext]
structure GString (kB kP : ℕ) : Type where
  /-- Initial atom `α_0`. -/
  head : At kB
  /-- Sequence of steps `(a_1, α_1), ..., (a_n, α_n)`. -/
  steps : List (Fin kP × At kB)
  deriving DecidableEq

namespace GString

/-- The final atom of a guarded string. -/
@[expose] def last {kB kP : ℕ} (w : GString kB kP) : At kB :=
  match w.steps.getLast? with
  | none => w.head
  | some (_, β) => β

/-- Final atom of a length-0 guarded string. -/
@[simp] theorem last_nil {kB kP : ℕ} (α : At kB) :
    (GString.mk (kP := kP) α []).last = α := by
  simp [last]

/-- Final atom of a non-empty guarded string drops the leading step. -/
@[simp] theorem last_cons {kB kP : ℕ} (α : At kB) (a : Fin kP) (β : At kB)
    (rest : List (Fin kP × At kB)) :
    (GString.mk α ((a, β) :: rest)).last = (GString.mk β rest).last := by
  cases rest with
  | nil => simp [last]
  | cons p ps =>
    have hne : p :: ps ≠ [] := List.cons_ne_nil p ps
    simp only [last, List.getLast?_cons_cons, List.getLast?_eq_getLast_of_ne_nil hne]

/-- Final atom of a guarded string with non-empty step list. -/
theorem last_of_ne_nil {kB kP : ℕ} (α : At kB) {s : List (Fin kP × At kB)} (hs : s ≠ []) :
    (GString.mk α s).last = (s.getLast hs).2 := by
  simp only [last, List.getLast?_eq_getLast_of_ne_nil hs]

/-- Concatenation of two guarded strings (coalescing when `w₁.last = w₂.head`). -/
@[expose] def concat {kB kP : ℕ} (w₁ w₂ : GString kB kP) : GString kB kP :=
  ⟨w₁.head, w₁.steps ++ w₂.steps⟩

/-- Head of a concatenated guarded string. -/
@[simp] theorem head_concat {kB kP : ℕ} (w₁ w₂ : GString kB kP) :
    (w₁.concat w₂).head = w₁.head := by rfl

/-- Steps of a concatenated guarded string. -/
@[simp] theorem steps_concat {kB kP : ℕ} (w₁ w₂ : GString kB kP) :
    (w₁.concat w₂).steps = w₁.steps ++ w₂.steps := by rfl

/-- Final atom of a coalesced product `w₁ ⋄ w₂` (when `w₁.last = w₂.head`). -/
theorem last_concat {kB kP : ℕ} {w₁ w₂ : GString kB kP} (h : w₁.last = w₂.head) :
    (w₁.concat w₂).last = w₂.last := by
  rcases w₁ with ⟨α, s₁⟩
  induction s₁ generalizing α with
  | nil =>
    simp only [last_nil] at h
    subst h
    rfl
  | cons p ps ih =>
    rcases p with ⟨a, β⟩
    simp only [last_cons] at h
    change (GString.mk α ((a, β) :: (ps ++ w₂.steps))).last = w₂.last
    rw [last_cons]
    exact ih β h

/-- Associativity of guarded string concatenation. -/
theorem concat_assoc {kB kP : ℕ} (w₁ w₂ w₃ : GString kB kP) :
    (w₁.concat w₂).concat w₃ = w₁.concat (w₂.concat w₃) :=
  GString.ext rfl (List.append_assoc _ _ _)

end GString

/-- A guarded-string language over `kB` test variables and `kP` program variables. -/
abbrev GSLang (kB kP : ℕ) : Type := Set (GString kB kP)

/-- Identity guarded-string language `{ ⟨α, []⟩ | α : At kB }`. -/
@[expose] def gsOne {kB kP : ℕ} : GSLang kB kP := { w | w.steps = [] }

/-- Guarded-string language of a test `b`. -/
@[expose] def gsTest {kB kP : ℕ} (b : STest) : GSLang kB kP :=
  { w | w.steps = [] ∧ evalAt b w.head = true }

/-- Guarded-string language of a program variable `a : Fin kP`. -/
@[expose] def gsVar {kB kP : ℕ} (a : Fin kP) : GSLang kB kP :=
  { w | ∃ β : At kB, w.steps = [(a, β)] }

/-- Coalesced product `L₁ ⋄ L₂` of guarded-string languages. -/
@[expose] def gsCoalesce {kB kP : ℕ} (L₁ L₂ : GSLang kB kP) : GSLang kB kP :=
  { w | ∃ w₁ ∈ L₁, ∃ w₂ ∈ L₂, w₁.last = w₂.head ∧ w = w₁.concat w₂ }

/-- Iterated coalesced powers `L^n` (`L^0 = gsOne`, `L^(n+1) = L ⋄ L^n`). -/
@[expose] def gsPow {kB kP : ℕ} (L : GSLang kB kP) : ℕ → GSLang kB kP
  | 0 => gsOne
  | n + 1 => gsCoalesce L (gsPow L n)

/-- Kleene star `L∗ = ⋃ n, L^n` on guarded-string languages. -/
@[expose] def gsStar {kB kP : ℕ} (L : GSLang kB kP) : GSLang kB kP :=
  ⋃ n : ℕ, gsPow L n

/-- Kleene plus `L⁺ = ⋃ n, L^(n+1)` on guarded-string languages. -/
@[expose] def gsPlus {kB kP : ℕ} (L : GSLang kB kP) : GSLang kB kP :=
  ⋃ n : ℕ, gsPow L (n + 1)

/-- Guarded-string interpretation `GS(p)` of a program `p : SProg`. -/
@[expose] def gsProg (kB kP : ℕ) : SProg → GSLang kB kP
  | .var n => if h : n < kP then gsVar ⟨n, h⟩ else ∅
  | .ofTest b => gsTest b
  | .choice p q => gsProg kB kP p ∪ gsProg kB kP q
  | .seq p q => gsCoalesce (gsProg kB kP p) (gsProg kB kP q)
  | .plus p => gsPlus (gsProg kB kP p)

/-- Membership characterization for `gsOne`. -/
theorem mem_gsOne {kB kP : ℕ} {w : GString kB kP} : w ∈ gsOne ↔ w.steps = [] := by rfl

/-- Membership characterization for `gsTest`. -/
theorem mem_gsTest {kB kP : ℕ} {b : STest} {w : GString kB kP} :
    w ∈ gsTest b ↔ w.steps = [] ∧ evalAt b w.head = true := by rfl

/-- Membership characterization for `gsVar`. -/
theorem mem_gsVar {kB kP : ℕ} {a : Fin kP} {w : GString kB kP} :
    w ∈ gsVar a ↔ ∃ β : At kB, w.steps = [(a, β)] := by rfl

/-- Zero coalesced power is `gsOne`. -/
theorem gsPow_zero {kB kP : ℕ} (L : GSLang kB kP) : gsPow L 0 = gsOne := by rfl

/-- Successor coalesced power unfolds via `gsCoalesce`. -/
theorem gsPow_succ {kB kP : ℕ} (L : GSLang kB kP) (n : ℕ) :
    gsPow L (n + 1) = gsCoalesce L (gsPow L n) := by rfl

/-- Guarded-string language of a program variable. -/
theorem gsProg_var (kB kP n : ℕ) :
    gsProg kB kP (.var n) = if h : n < kP then gsVar ⟨n, h⟩ else ∅ := by rfl

/-- Guarded-string language of an embedded test. -/
theorem gsProg_ofTest (kB kP : ℕ) (b : STest) : gsProg kB kP (.ofTest b) = gsTest b := by rfl

/-- Guarded-string language of a choice program. -/
theorem gsProg_choice (kB kP : ℕ) (p q : SProg) :
    gsProg kB kP (.choice p q) = gsProg kB kP p ∪ gsProg kB kP q := by rfl

/-- Guarded-string language of a sequential composition program. -/
theorem gsProg_seq (kB kP : ℕ) (p q : SProg) :
    gsProg kB kP (.seq p q) = gsCoalesce (gsProg kB kP p) (gsProg kB kP q) := by rfl

/-- Guarded-string language of a nonempty iteration program. -/
theorem gsProg_plus (kB kP : ℕ) (p : SProg) :
    gsProg kB kP (.plus p) = gsPlus (gsProg kB kP p) := by rfl

/-- Guarded-string language of falsum `0` is empty. -/
theorem gsProg_zero (kB kP : ℕ) : gsProg kB kP (.ofTest .zero) = ∅ := by
  ext w
  simp [gsProg, gsTest, evalAt]

/-- Guarded-string language of truth `1` is `gsOne`. -/
theorem gsProg_one (kB kP : ℕ) : gsProg kB kP (.ofTest .one) = gsOne := by
  ext w
  simp [gsProg, gsTest, gsOne]

/-- Associativity of coalesced product on guarded-string languages. -/
theorem gsCoalesce_assoc {kB kP : ℕ} (L₁ L₂ L₃ : GSLang kB kP) :
    gsCoalesce (gsCoalesce L₁ L₂) L₃ = gsCoalesce L₁ (gsCoalesce L₂ L₃) := by
  ext w
  constructor
  · rintro ⟨w₁₂, ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩, w₃, hw₃, h23, rfl⟩
    rw [GString.last_concat h12] at h23
    exact ⟨w₁, hw₁, w₂.concat w₃, ⟨w₂, hw₂, w₃, hw₃, h23, rfl⟩, h12, GString.concat_assoc _ _ _⟩
  · rintro ⟨w₁, hw₁, w₂₃, ⟨w₂, hw₂, w₃, hw₃, h23, rfl⟩, h12, rfl⟩
    rw [GString.head_concat] at h12
    refine ⟨w₁.concat w₂, ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩, w₃, hw₃, ?_,
      (GString.concat_assoc _ _ _).symm⟩
    rw [GString.last_concat h12]
    exact h23

/-- Left identity `gsOne ⋄ L = L`. -/
theorem gsOne_coalesce {kB kP : ℕ} (L : GSLang kB kP) :
    gsCoalesce gsOne L = L := by
  ext w
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩
    rcases w₁ with ⟨α, s₁⟩
    change s₁ = [] at hw₁
    subst hw₁
    simp only [GString.last_nil] at h12
    have heq : GString.concat ⟨α, []⟩ w₂ = w₂ := GString.ext h12 (List.nil_append _)
    rw [heq]
    exact hw₂
  · intro hw
    exact ⟨⟨w.head, []⟩, rfl, w, hw, rfl, GString.ext rfl (List.nil_append _).symm⟩

/-- Right identity `L ⋄ gsOne = L`. -/
theorem gsCoalesce_one {kB kP : ℕ} (L : GSLang kB kP) :
    gsCoalesce L gsOne = L := by
  ext w
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, _, rfl⟩
    rcases w₂ with ⟨β, s₂⟩
    change s₂ = [] at hw₂
    subst hw₂
    have heq : GString.concat w₁ ⟨β, []⟩ = w₁ := GString.ext rfl (List.append_nil _)
    rw [heq]
    exact hw₁
  · intro hw
    exact ⟨w, hw, ⟨w.last, []⟩, rfl, rfl, GString.ext rfl (List.append_nil _).symm⟩

/-- First coalesced power `L^1 = L`. -/
theorem gsPow_one {kB kP : ℕ} (L : GSLang kB kP) : gsPow L 1 = L := by
  rw [gsPow_succ, gsPow_zero, gsCoalesce_one]

/-- Coalesced product of powers adds exponents: `L^m ⋄ L^n = L^(m+n)`. -/
theorem gsPow_coalesce {kB kP : ℕ} (L : GSLang kB kP) (m n : ℕ) :
    gsCoalesce (gsPow L m) (gsPow L n) = gsPow L (m + n) := by
  induction m with
  | zero =>
    simpa only [gsPow, Nat.zero_add] using gsOne_coalesce (gsPow L n)
  | succ m ih =>
    rw [Nat.succ_add, gsPow, gsPow, gsCoalesce_assoc, ih]

/-- `L ⊆ L⁺`. -/
theorem subset_gsPlus {kB kP : ℕ} (L : GSLang kB kP) : L ⊆ gsPlus L := by
  intro w hw
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  rw [gsPow, gsPow, gsCoalesce_one]
  exact hw

/-- `L⁺ = L ⋄ L∗`. -/
theorem gsPlus_eq_coalesce_star {kB kP : ℕ} (L : GSLang kB kP) :
    gsPlus L = gsCoalesce L (gsStar L) := by
  ext w
  constructor
  · intro hw
    rcases Set.mem_iUnion.mp hw with ⟨n, hn⟩
    rcases hn with ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩
    exact ⟨w₁, hw₁, w₂, Set.mem_iUnion.mpr ⟨n, hw₂⟩, h12, rfl⟩
  · rintro ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩
    rcases Set.mem_iUnion.mp hw₂ with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, ⟨w₁, hw₁, w₂, hn, h12, rfl⟩⟩

/-- `L⁺ ⋄ L⁺ ⊆ L⁺`. -/
theorem gsPlus_coalesce_subset {kB kP : ℕ} (L : GSLang kB kP) :
    gsCoalesce (gsPlus L) (gsPlus L) ⊆ gsPlus L := by
  rintro w ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩
  rcases Set.mem_iUnion.mp hw₁ with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hw₂ with ⟨n, hn⟩
  refine Set.mem_iUnion.mpr ⟨m + n + 1, ?_⟩
  have hmem : w₁.concat w₂ ∈ gsCoalesce (gsPow L (m + 1)) (gsPow L (n + 1)) :=
    ⟨w₁, hm, w₂, hn, h12, rfl⟩
  rw [gsPow_coalesce] at hmem
  have hexp : m + 1 + (n + 1) = m + n + 1 + 1 := by omega
  rwa [hexp] at hmem

/-- Guarded-string language of `p.star` is `gsStar (gsProg p)`. -/
theorem gsProg_star (kB kP : ℕ) (p : SProg) :
    gsProg kB kP p.star = gsStar (gsProg kB kP p) := by
  change gsProg kB kP (.choice (.ofTest .one) (.plus p)) = gsStar (gsProg kB kP p)
  ext w
  simp only [gsProg, Set.mem_union, gsTest, evalAt_one, and_true, gsStar, gsPlus,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro (hw | ⟨n, hn⟩)
    · exact ⟨0, hw⟩
    · exact ⟨n + 1, hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr ⟨n, hn⟩

/-- Guarded-string language of an atom program `atomProg α` is the singleton `{ ⟨α, []⟩ }`. -/
theorem mem_gsProg_atomProg {kB kP : ℕ} (α : At kB) (w : GString kB kP) :
    w ∈ gsProg kB kP (atomProg α) ↔ w = ⟨α, []⟩ := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ kB) (f : At m) (w : GString kB kP),
      w ∈ gsProg kB kP (atomProg f) ↔
        w.steps = [] ∧ ∀ i : Fin m, w.head ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ = f i := by
    intro m
    induction m with
    | zero =>
      intro _ f w
      simp only [atomProg, gsProg, gsTest, evalAt_one, and_true, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h, fun i ↦ Fin.elim0 i⟩, fun h ↦ h.1⟩
    | succ m ih =>
      intro hm f w
      have hmlt : m < kB := hm
      simp only [atomProg, gsProg]
      constructor
      · rintro ⟨w₁, hw₁, w₂, hw₂, h12, rfl⟩
        rw [ih (Nat.le_of_succ_le hm)] at hw₁
        rcases hw₁ with ⟨hs₁, hagree⟩
        rcases hw₂ with ⟨hs₂, hlit⟩
        have hhead : w₁.head = w₂.head := by
          rcases w₁ with ⟨α₁, s₁⟩
          simp only at hs₁
          subst hs₁
          simpa only [GString.last_nil] using h12
        refine ⟨by simp [hs₁, hs₂], fun i ↦ ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simp only [GString.head_concat, hhead, Fin.val_last]
          cases hf : f (Fin.last m)
          · simp only [testLit, hf, Bool.false_eq_true, ↓reduceIte, evalAt_neg, evalAt, hmlt,
              ↓reduceDIte, Bool.not_eq_true'] at hlit
            exact hlit
          · simp only [testLit, hf, ↓reduceIte, evalAt, hmlt, ↓reduceDIte] at hlit
            exact hlit
        · intro j
          exact hagree j
      · rintro ⟨hsteps, hagree⟩
        refine ⟨w, ?_, w, ?_, ?_, ?_⟩
        · rw [ih (Nat.le_of_succ_le hm)]
          exact ⟨hsteps, fun j ↦ hagree j.castSucc⟩
        · refine ⟨hsteps, ?_⟩
          have hlast := hagree (Fin.last m)
          simp only [Fin.val_last] at hlast
          cases hf : f (Fin.last m)
          · simp [testLit, hf, evalAt, hmlt, hlast]
          · simp [testLit, hf, evalAt, hmlt, hlast]
        · rcases w with ⟨αw, sw⟩
          simp only at hsteps
          subst hsteps
          rfl
        · exact GString.ext rfl (by simp [hsteps])
  rw [hgen kB le_rfl α w]
  constructor
  · rintro ⟨hsteps, hagree⟩
    exact GString.ext (funext fun i ↦ hagree i) hsteps
  · rintro rfl
    exact ⟨rfl, fun _ ↦ rfl⟩

end Papers.arxiv_2209_10610
