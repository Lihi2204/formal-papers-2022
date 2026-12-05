module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2205_02168.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Propositional Proof Systems and Multilinear Polynomial API

This module defines the propositional proof systems studied in Göös et al.
(`arXiv:2205.02168`):
- Multilinear polynomials `MLPoly V R = Finset V →₀ R` modulo `x_v^2 - x_v = 0` and their bridge
  to `MvPolynomial V R`.
- `ε`-approximate Nullstellensatz (`EpsNSRefutation`), unary Nullstellensatz (`UnaryNSRefutation`),
  real and unary Sherali–Adams (`SARefutation`, `UnarySARefutation`, `NormalUnarySARefutation`).
- Reversible Resolution (`RevResDeriv`, `RevRes`, `RevResT`) and MaxSAT Resolution (`MaxRes`,
  `MaxResW`), together with proof-system complexity measures `P(F) = min (⌈log₂ size⌉ + deg/width)`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-! ## Multilinear polynomials -/

/-- Multilinear polynomials over variables `V` with coefficients in `R`, represented as finitely
supported functions from monomials `S : Finset V` to `R`. -/
public abbrev MLPoly (V R : Type*) [Zero R] := Finset V →₀ R

/-- Evaluate a multilinear polynomial on a Boolean assignment `x : V → Bool`. -/
@[expose] public def evalML {V R : Type*} [CommSemiring R] (p : MLPoly V R) (x : V → Bool) : R :=
  p.sum fun S c => c * (if ∀ v ∈ S, x v = true then 1 else 0)

public theorem evalML_eq_sum {V R : Type*} [CommSemiring R] (p : MLPoly V R) (x : V → Bool) :
    evalML p x = p.sum fun S c => c * (if ∀ v ∈ S, x v = true then 1 else 0) := rfl

/-- Degree of a multilinear polynomial. -/
@[expose] public def degML {V R : Type*} [Zero R] (p : MLPoly V R) : ℕ :=
  p.support.sup Finset.card

public theorem degML_eq_sup {V R : Type*} [Zero R] (p : MLPoly V R) :
    degML p = p.support.sup Finset.card := rfl

/-- Unary (`ℓ₁`) size of an integer multilinear polynomial. -/
@[expose] public def unaryNormML {V : Type*} (p : MLPoly V ℤ) : ℕ :=
  ∑ S ∈ p.support, (p S).natAbs

public theorem unaryNormML_eq_sum {V : Type*} (p : MLPoly V ℤ) :
    unaryNormML p = ∑ S ∈ p.support, (p S).natAbs := rfl

/-- Multilinear product modulo `x_v^2 - x_v = 0` (`x_S · x_T = x_{S ∪ T}`). -/
@[expose] public noncomputable def mulML {V R : Type*} [DecidableEq V] [CommSemiring R]
    (p q : MLPoly V R) : MLPoly V R :=
  p.sum fun S a => q.sum fun T b => Finsupp.single (S ∪ T) (a * b)

public theorem mulML_eq_sum {V R : Type*} [DecidableEq V] [CommSemiring R]
    (p q : MLPoly V R) :
    mulML p q = p.sum fun S a => q.sum fun T b => Finsupp.single (S ∪ T) (a * b) := rfl

/-- Multilinear polynomial of a single literal `l`: `x_v` for `(v, true)`, `1 - x_v` for
`(v, false)`. -/
@[expose] public noncomputable def litML {V R : Type*} [CommRing R]
    (l : Literal V) : MLPoly V R :=
  if l.2 then Finsupp.single {l.1} 1 else Finsupp.single ∅ 1 - Finsupp.single {l.1} 1

public theorem litML_eq_ite {V R : Type*} [CommRing R] (l : Literal V) :
    litML (R := R) l =
      if l.2 then Finsupp.single {l.1} 1 else Finsupp.single ∅ 1 - Finsupp.single {l.1} 1 := rfl

/-- Multilinear polynomial of a conjunction (term) of literals. -/
@[expose] public noncomputable def termML {V R : Type*} [DecidableEq V] [CommRing R] :
    List (Literal V) → MLPoly V R
  | [] => Finsupp.single ∅ 1
  | l :: ls => mulML (litML l) (termML ls)

public theorem termML_nil {V R : Type*} [DecidableEq V] [CommRing R] :
    termML (R := R) ([] : List (Literal V)) = Finsupp.single ∅ 1 := rfl

public theorem termML_cons {V R : Type*} [DecidableEq V] [CommRing R]
    (l : Literal V) (ls : List (Literal V)) :
    termML (R := R) (l :: ls) = mulML (litML l) (termML ls) := rfl

/-- Multilinear polynomial encoding the negation `C̄` of a clause `C` (`evalML = 1` iff `C` is
falsified). -/
@[expose] public noncomputable def clauseNegML {V R : Type*} [DecidableEq V] [CommRing R]
    (c : Clause V) : MLPoly V R :=
  termML (c.map Std.Sat.Literal.negate)

public theorem clauseNegML_eq_termML {V R : Type*} [DecidableEq V] [CommRing R] (c : Clause V) :
    clauseNegML (R := R) c = termML (c.map Std.Sat.Literal.negate) := rfl

public theorem evalML_zero {V R : Type*} [CommSemiring R] (x : V → Bool) :
    evalML (0 : MLPoly V R) x = 0 := by
  simp [evalML]

public theorem evalML_single {V R : Type*} [CommSemiring R]
    (S : Finset V) (c : R) (x : V → Bool) :
    evalML (Finsupp.single S c) x = c * (if ∀ v ∈ S, x v = true then 1 else 0) := by
  classical
  simp [evalML, Finsupp.sum_single_index]

public theorem evalML_add {V R : Type*} [CommSemiring R]
    (p q : MLPoly V R) (x : V → Bool) :
    evalML (p + q) x = evalML p x + evalML q x := by
  unfold evalML
  rw [Finsupp.sum_add_index']
  · intro S; simp
  · intro S a b; ring

public theorem evalML_sub {V R : Type*} [CommRing R]
    (p q : MLPoly V R) (x : V → Bool) :
    evalML (p - q) x = evalML p x - evalML q x := by
  have h : evalML (p - q + q) x = evalML (p - q) x + evalML q x := evalML_add (p - q) q x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

public theorem evalML_sum {V R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MLPoly V R) (x : V → Bool) :
    evalML (∑ i ∈ s, f i) x = ∑ i ∈ s, evalML (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalML_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalML_add, ih, Finset.sum_insert ha]

public theorem evalML_finsupp_sum {V R ι M : Type*} [CommSemiring R] [Zero M]
    (p : ι →₀ M) (f : ι → M → MLPoly V R) (x : V → Bool) :
    evalML (p.sum f) x = p.sum (fun i m => evalML (f i m) x) := by
  simp only [Finsupp.sum, evalML_sum]

public theorem evalML_mulML {V R : Type*} [DecidableEq V] [CommSemiring R]
    (p q : MLPoly V R) (x : V → Bool) :
    evalML (mulML p q) x = evalML p x * evalML q x := by
  classical
  unfold mulML
  rw [evalML_finsupp_sum]
  conv_rhs => unfold evalML
  simp only [Finsupp.sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [evalML_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [evalML_single]
  by_cases hS : ∀ v ∈ S, x v = true
  · by_cases hT : ∀ v ∈ T, x v = true
    · have hST : ∀ v ∈ S ∪ T, x v = true := by
        intro v hv
        rcases Finset.mem_union.mp hv with h | h
        · exact hS v h
        · exact hT v h
      rw [ite_eq_left_iff.mpr (fun h => (h hST).elim),
        ite_eq_left_iff.mpr (fun h => (h hS).elim),
        ite_eq_left_iff.mpr (fun h => (h hT).elim)]
      ring
    · have hST : ¬ ∀ v ∈ S ∪ T, x v = true := fun h =>
        hT (fun v hv => h v (Finset.mem_union_right S hv))
      rw [ite_eq_right_iff.mpr (fun h => (hST h).elim),
        ite_eq_left_iff.mpr (fun h => (h hS).elim),
        ite_eq_right_iff.mpr (fun h => (hT h).elim)]
      ring
  · have hST : ¬ ∀ v ∈ S ∪ T, x v = true := fun h =>
      hS (fun v hv => h v (Finset.mem_union_left T hv))
    rw [ite_eq_right_iff.mpr (fun h => (hST h).elim),
      ite_eq_right_iff.mpr (fun h => (hS h).elim)]
    ring

public theorem evalML_litML {V R : Type*} [CommRing R]
    (l : Literal V) (x : V → Bool) :
    evalML (litML (R := R) l) x = if Literal.eval x l then 1 else 0 := by
  unfold litML
  cases hb : l.2 with
  | true =>
    simp only [↓reduceIte, evalML_single, Finset.mem_singleton, forall_eq, one_mul]
    cases hx : x l.1 <;> simp [Literal.eval, hb, hx]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, evalML_sub, evalML_single, Finset.notMem_empty,
      false_implies, implies_true, Finset.mem_singleton, forall_eq, one_mul]
    cases hx : x l.1 <;> simp [Literal.eval, hb, hx]

public theorem evalML_termML {V R : Type*} [DecidableEq V] [CommRing R]
    (t : List (Literal V)) (x : V → Bool) :
    evalML (termML (R := R) t) x = if ∀ l ∈ t, Literal.eval x l = true then 1 else 0 := by
  induction t with
  | nil => simp [termML, evalML_single]
  | cons l ls ih =>
    simp only [termML, evalML_mulML, evalML_litML, ih, List.mem_cons, forall_eq_or_imp]
    by_cases hl : Literal.eval x l = true
    · simp only [hl, true_and, ↓reduceIte, one_mul]
    · have hlf : Literal.eval x l = false := Bool.eq_false_iff.mpr hl
      simp [hlf]

public theorem evalML_clauseNegML {V R : Type*} [DecidableEq V] [CommRing R]
    (c : Clause V) (x : V → Bool) :
    evalML (clauseNegML (R := R) c) x = if c.eval x then 0 else 1 := by
  unfold clauseNegML
  rw [evalML_termML]
  have hiff : (∀ l ∈ c.map Std.Sat.Literal.negate, Literal.eval x l = true) ↔
      c.eval x = false := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Literal.eval_negate, Bool.not_eq_true']
    constructor
    · intro h
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      rw [Clause.eval_eq_true_iff] at htrue
      rcases htrue with ⟨l, hl, hxl⟩
      have hfl := h l hl
      rw [← Bool.not_eq_true] at hfl
      exact hfl ((Literal.eval_eq_true_iff x l).mpr hxl)
    · intro h l hl
      by_contra hne
      simp only [Bool.not_eq_false] at hne
      have htrue : c.eval x = true :=
        (Clause.eval_eq_true_iff x c).mpr ⟨l, hl, (Literal.eval_eq_true_iff x l).mp hne⟩
      rw [h] at htrue
      exact Bool.false_ne_true htrue
  by_cases hc : c.eval x = true
  · have hnf : ¬ (c.eval x = false) := by simp [hc]
    have hnot : ¬ (∀ l ∈ c.map Std.Sat.Literal.negate, Literal.eval x l = true) := mt hiff.mp hnf
    rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim),
      ite_eq_left_iff.mpr (fun h => (h hc).elim)]
  · simp only [Bool.not_eq_true] at hc
    have hyes : ∀ l ∈ c.map Std.Sat.Literal.negate, Literal.eval x l = true := hiff.mpr hc
    rw [ite_eq_left_iff.mpr (fun h => (h hyes).elim),
      ite_eq_right_iff.mpr (fun h => (Bool.false_ne_true (hc.symm.trans h)).elim)]

public theorem degML_le_iff {V R : Type*} [Zero R] {p : MLPoly V R} {d : ℕ} :
    degML p ≤ d ↔ ∀ S ∈ p.support, S.card ≤ d := by
  simp [degML, Finset.sup_le_iff]

public theorem degML_mulML_le {V R : Type*} [DecidableEq V] [CommSemiring R]
    (p q : MLPoly V R) :
    degML (mulML p q) ≤ degML p + degML q := by
  classical
  rw [degML_le_iff]
  intro U hU
  unfold mulML at hU
  rw [Finsupp.mem_support_iff] at hU
  by_contra hgt
  push Not at hgt
  apply hU
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  dsimp only
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun T hT => ?_
  dsimp only
  rw [Finsupp.single_apply]
  split_ifs with heq
  · exfalso
    have h1 : S.card ≤ degML p := degML_le_iff.mp le_rfl S hS
    have h2 : T.card ≤ degML q := degML_le_iff.mp le_rfl T hT
    have h3 : U.card ≤ S.card + T.card := by
      rw [← heq]
      exact Finset.card_union_le S T
    omega
  · rfl

public theorem degML_litML_le {V R : Type*} [CommRing R] (l : Literal V) :
    degML (litML l : MLPoly V R) ≤ 1 := by
  classical
  rw [degML_le_iff]
  intro S hS
  unfold litML at hS
  split_ifs at hS
  · have h := Finsupp.support_single_subset hS
    simp only [Finset.mem_singleton] at h
    subst h
    simp
  · rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hS
    by_cases h1 : S = ∅
    · subst h1; simp
    · by_cases h2 : S = {l.1}
      · subst h2; simp
      · exfalso
        apply hS
        simp [Ne.symm h1, Ne.symm h2]

public theorem degML_termML_le {V R : Type*} [DecidableEq V] [CommRing R]
    (t : List (Literal V)) :
    degML (termML t : MLPoly V R) ≤ t.length := by
  induction t with
  | nil =>
    rw [degML_le_iff]
    intro S hS
    have h := Finsupp.support_single_subset hS
    simp only [Finset.mem_singleton] at h
    subst h
    simp
  | cons l ls ih =>
    calc degML (mulML (litML l : MLPoly V R) (termML ls))
        ≤ degML (litML l : MLPoly V R) + degML (termML ls : MLPoly V R) := degML_mulML_le _ _
      _ ≤ 1 + ls.length := Nat.add_le_add (degML_litML_le l) ih
      _ = (l :: ls).length := by simp [Nat.add_comm]

public theorem degML_clauseNegML_le {V R : Type*} [DecidableEq V] [CommRing R] (c : Clause V) :
    degML (clauseNegML c : MLPoly V R) ≤ c.length := by
  simpa [clauseNegML] using degML_termML_le (R := R) (c.map Std.Sat.Literal.negate)

/-- Two multilinear polynomials over a commutative ring are equal iff they agree on all Boolean
inputs `{0, 1}^V`. -/
public theorem eq_of_evalML_eq {V R : Type*} [CommRing R]
    {p q : MLPoly V R} (h : ∀ x : V → Bool, evalML p x = evalML q x) :
    p = q := by
  classical
  suffices ∀ r : MLPoly V R, (∀ x : V → Bool, evalML r x = 0) → r = 0 by
    have h0 : p - q = 0 := this (p - q) (fun x => by rw [evalML_sub, h x, sub_self])
    exact sub_eq_zero.mp h0
  intro r hr
  by_contra hne
  have hsupp : r.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  rcases Finset.exists_min_image r.support Finset.card hsupp with ⟨S₀, hS₀, hmin⟩
  let x₀ : V → Bool := fun v => decide (v ∈ S₀)
  have heval := hr x₀
  unfold evalML at heval
  rw [Finsupp.sum] at heval
  have hsum : (∑ S ∈ r.support, r S * (if ∀ v ∈ S, x₀ v = true then 1 else 0)) = r S₀ := by
    rw [Finset.sum_eq_single S₀]
    · simp [x₀]
    · intro S hS hSne
      have hnot : ¬ ∀ v ∈ S, x₀ v = true := by
        intro hall
        have hsub : S ⊆ S₀ := fun v hv => of_decide_eq_true (hall v hv)
        have hcard : S₀.card ≤ S.card := hmin S hS
        exact hSne (Finset.eq_of_subset_of_card_le hsub hcard)
      simp [hnot]
    · intro hnot
      exact absurd hS₀ hnot
  rw [hsum] at heval
  exact (Finsupp.mem_support_iff.mp hS₀) heval

/-- Convert a multilinear polynomial to an `MvPolynomial`. -/
@[expose] public noncomputable def toMvPoly {V R : Type*} [CommSemiring R] (p : MLPoly V R) :
    MvPolynomial V R :=
  p.sum fun S c => MvPolynomial.C c * ∏ v ∈ S, MvPolynomial.X v

public theorem toMvPoly_eq_sum {V R : Type*} [CommSemiring R] (p : MLPoly V R) :
    toMvPoly p = p.sum fun S c => MvPolynomial.C c * ∏ v ∈ S, MvPolynomial.X v := rfl

public theorem eval_toMvPoly_bitPoint {V R : Type*} [CommRing R]
    (p : MLPoly V R) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (toMvPoly p) = evalML p x := by
  classical
  unfold toMvPoly evalML
  simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  by_cases hS : ∀ v ∈ S, x v = true
  · rw [ite_eq_left_iff.mpr (fun h => (h hS).elim)]
    refine Finset.prod_eq_one fun v hv => ?_
    simp [bitPoint, bitVal, hS v hv]
  · rw [ite_eq_right_iff.mpr (fun h => (hS h).elim)]
    push Not at hS
    rcases hS with ⟨v, hv, hxv⟩
    refine Finset.prod_eq_zero hv ?_
    simp [bitPoint, bitVal, hxv]

/-- Multilinear reduction of any `MvPolynomial` modulo `x_v^2 - x_v = 0`. -/
@[expose] public noncomputable def multilinearReduce {V R : Type*} [CommSemiring R]
    (p : MvPolynomial V R) : MLPoly V R :=
  p.support.sum fun m => Finsupp.single m.support (p.coeff m)

public theorem multilinearReduce_eq_sum {V R : Type*} [CommSemiring R]
    (p : MvPolynomial V R) :
    multilinearReduce p = p.support.sum fun m => Finsupp.single m.support (p.coeff m) := rfl

private theorem finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → (β →₀ M)) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

public theorem evalML_multilinearReduce {V R : Type*} [CommRing R]
    (p : MvPolynomial V R) (x : V → Bool) :
    evalML (multilinearReduce p) x = MvPolynomial.eval (bitPoint x) p := by
  classical
  unfold multilinearReduce
  rw [evalML_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [evalML_single]
  congr 1
  by_cases hm : ∀ v ∈ m.support, x v = true
  · rw [ite_eq_left_iff.mpr (fun h => (h hm).elim)]
    symm
    refine Finset.prod_eq_one fun v hv => ?_
    simp [bitPoint, bitVal, hm v hv]
  · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim)]
    push Not at hm
    rcases hm with ⟨v, hv, hxv⟩
    have hpos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    symm
    refine Finset.prod_eq_zero hv ?_
    simp [bitPoint, bitVal, hxv, zero_pow hpos]

public theorem degML_multilinearReduce_le {V R : Type*} [CommSemiring R]
    (p : MvPolynomial V R) :
    degML (multilinearReduce p) ≤ p.totalDegree := by
  classical
  rw [degML_le_iff]
  intro S hS
  unfold multilinearReduce at hS
  rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hS
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  rw [Finsupp.single_apply] at hne
  split_ifs at hne with hms
  · rw [← hms]
    calc m.support.card
        = ∑ _ ∈ m.support, 1 := by simp
      _ ≤ ∑ v ∈ m.support, m v :=
          Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  · exact absurd rfl hne

/-! ## `ε`-Approximate Nullstellensatz, Unary NS, Real SA, and Unary SA -/

/-- An `ε`-approximate Nullstellensatz refutation of a CNF formula `φ` over `ℝ`. -/
public structure EpsNSRefutation {V : Type*} (φ : CNF V) (ε : ℝ) where
  /-- Multiplier polynomials `p_i ∈ ℝ[x]`. -/
  poly : Fin φ.length → MvPolynomial V ℝ
  /-- Approximate refutation condition on all Boolean inputs `{0, 1}^V`. -/
  approx : ∀ x : V → Bool,
    |(∑ i : Fin φ.length, MvPolynomial.eval (bitPoint x) (poly i * (φ.get i).toBoolPoly ℝ)) - 1|
      ≤ ε

/-- Degree bound for an `ε`-NS refutation. -/
@[expose] public def EpsNSRefutation.HasDegree {V : Type*} {φ : CNF V} {ε : ℝ}
    (π : EpsNSRefutation φ ε) (d : ℕ) : Prop :=
  ∀ i : Fin φ.length,
    π.poly i ≠ 0 → (π.poly i).totalDegree + (φ.get i).length ≤ d

/-- A unary Nullstellensatz (`uNS`) refutation of `φ` (multilinearized over `ℤ`). -/
public structure UnaryNSRefutation {V : Type*} [DecidableEq V] (φ : CNF V) where
  /-- Multilinear integer multiplier polynomials `p_i`. -/
  poly : Fin φ.length → MLPoly V ℤ
  /-- Exact identity `∑ p_i · C̄_i = 1` modulo `x_v^2 - x_v`. -/
  refutes : (∑ i : Fin φ.length, mulML (poly i) (clauseNegML (φ.get i))) = Finsupp.single ∅ 1

/-- Degree of a unary NS refutation. -/
@[expose] public def UnaryNSRefutation.degree {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnaryNSRefutation φ) : ℕ :=
  Finset.univ.sup fun i =>
    if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length

public theorem UnaryNSRefutation.degree_eq_sup {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnaryNSRefutation φ) :
    π.degree = Finset.univ.sup fun i =>
      if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length := rfl

/-- Size of a unary NS refutation: `1` (distinguished constant) plus the unary norm of each
expanded term `p_i · C̄_i`. -/
@[expose] public noncomputable def UnaryNSRefutation.size {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnaryNSRefutation φ) : ℕ :=
  1 + ∑ i : Fin φ.length, unaryNormML (mulML (π.poly i) (clauseNegML (φ.get i)))

public theorem UnaryNSRefutation.size_eq_add_sum {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnaryNSRefutation φ) :
    π.size = 1 + ∑ i : Fin φ.length, unaryNormML (mulML (π.poly i) (clauseNegML (φ.get i))) := rfl

/-- Complexity `uNS(F) = min (⌈log₂ size⌉ + degree)`. -/
@[expose] public noncomputable def uNSComplexity {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf { c : ℕ | ∃ π : UnaryNSRefutation φ, Nat.clog 2 π.size + π.degree ≤ c }

/-- A real conical junta: nonnegative linear combination of conjunctions of literals. -/
public structure ConicalJunta (V : Type*) where
  /-- Weighted conjunctions `(α_j, t_j)`. -/
  terms : List (ℝ × List (Literal V))
  /-- All coefficients are nonnegative. -/
  nonneg : ∀ p ∈ terms, 0 ≤ p.1

/-- Evaluate a real conical junta on a Boolean assignment `x : V → Bool`. -/
@[expose] public def ConicalJunta.eval {V : Type*} (J : ConicalJunta V) (x : V → Bool) : ℝ :=
  (J.terms.map fun p => p.1 * (if ∀ l ∈ p.2, Literal.eval x l = true then 1 else 0)).sum

public theorem ConicalJunta.eval_eq_sum {V : Type*} (J : ConicalJunta V) (x : V → Bool) :
    J.eval x =
      (J.terms.map fun p => p.1 * (if ∀ l ∈ p.2, Literal.eval x l = true then 1 else 0)).sum := rfl

public theorem ConicalJunta.eval_nonneg {V : Type*} (J : ConicalJunta V) (x : V → Bool) :
    0 ≤ J.eval x := by
  unfold ConicalJunta.eval
  refine List.sum_nonneg ?_
  intro r hr
  rw [List.mem_map] at hr
  rcases hr with ⟨p, hp, rfl⟩
  have h0 := J.nonneg p hp
  split_ifs <;> linarith

/-- Degree of a real conical junta. -/
@[expose] public def ConicalJunta.degree {V : Type*} (J : ConicalJunta V) : ℕ :=
  J.terms.foldr (fun p acc => max p.2.length acc) 0

public theorem ConicalJunta.degree_eq_foldr {V : Type*} (J : ConicalJunta V) :
    J.degree = J.terms.foldr (fun p acc => max p.2.length acc) 0 := rfl

/-- A real Sherali–Adams (`SA`) refutation `∑ p_i C̄_i = 1 + J` over `ℝ`. -/
public structure SARefutation {V : Type*} (φ : CNF V) where
  /-- Multiplier polynomials `p_i ∈ ℝ[x]`. -/
  poly : Fin φ.length → MvPolynomial V ℝ
  /-- Conical junta `J` on the right-hand side. -/
  junta : ConicalJunta V
  /-- Refutation identity on all Boolean inputs `{0, 1}^V`. -/
  refutes : ∀ x : V → Bool,
    (∑ i : Fin φ.length, MvPolynomial.eval (bitPoint x) (poly i * (φ.get i).toBoolPoly ℝ)) =
      1 + junta.eval x

/-- Degree bound for a real Sherali–Adams refutation. -/
@[expose] public def SARefutation.HasDegree {V : Type*} {φ : CNF V}
    (π : SARefutation φ) (d : ℕ) : Prop :=
  (∀ i : Fin φ.length, π.poly i ≠ 0 → (π.poly i).totalDegree + (φ.get i).length ≤ d) ∧
  π.junta.degree ≤ d

/-- Maximum coefficient magnitude appearing in a real SA refutation. -/
@[expose] public def SARefutation.HasCoeffBound {V : Type*} {φ : CNF V}
    (π : SARefutation φ) (B : ℝ) : Prop :=
  (∀ i : Fin φ.length, ∀ m, |(π.poly i).coeff m| ≤ B) ∧
  (∀ p ∈ π.junta.terms, |p.1| ≤ B)

/-- An integral conical junta for unary Sherali–Adams (`uSA`). -/
public structure IntConicalJunta (V : Type*) where
  /-- Positively weighted conjunctions `(λ_j, t_j)`. -/
  terms : List (ℕ × List (Literal V))

/-- Multilinear polynomial of an integral conical junta. -/
@[expose] public noncomputable def IntConicalJunta.toMLPoly {V : Type*} [DecidableEq V]
    (J : IntConicalJunta V) : MLPoly V ℤ :=
  (J.terms.map fun p => (p.1 : ℤ) • termML p.2).sum

public theorem IntConicalJunta.toMLPoly_eq_sum {V : Type*} [DecidableEq V]
    (J : IntConicalJunta V) :
    J.toMLPoly = (J.terms.map fun p => (p.1 : ℤ) • termML p.2).sum := rfl

/-- Degree of an integral conical junta. -/
@[expose] public def IntConicalJunta.degree {V : Type*} (J : IntConicalJunta V) : ℕ :=
  J.terms.foldr (fun p acc => max p.2.length acc) 0

public theorem IntConicalJunta.degree_eq_foldr {V : Type*} (J : IntConicalJunta V) :
    J.degree = J.terms.foldr (fun p acc => max p.2.length acc) 0 := rfl

/-- A unary Sherali–Adams (`uSA`) refutation of `φ` (multilinearized over `ℤ`). -/
public structure UnarySARefutation {V : Type*} [DecidableEq V] (φ : CNF V) where
  /-- Multilinear integer multiplier polynomials `p_i`. -/
  poly : Fin φ.length → MLPoly V ℤ
  /-- Integral conical junta `J` on the right-hand side. -/
  junta : IntConicalJunta V
  /-- Exact identity `∑ p_i · C̄_i = 1 + J` modulo `x_v^2 - x_v`. -/
  refutes :
    (∑ i : Fin φ.length, mulML (poly i) (clauseNegML (φ.get i))) =
      Finsupp.single ∅ 1 + junta.toMLPoly

/-- Degree of a unary SA refutation. -/
@[expose] public def UnarySARefutation.degree {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnarySARefutation φ) : ℕ :=
  max
    (Finset.univ.sup fun i =>
      if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length)
    π.junta.degree

public theorem UnarySARefutation.degree_eq_max {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnarySARefutation φ) :
    π.degree = max
      (Finset.univ.sup fun i =>
        if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length)
      π.junta.degree := rfl

/-- Size of a unary SA refutation: `1` plus unary expanded norm of all terms in `p_i · C̄_i` and
`J`. -/
@[expose] public noncomputable def UnarySARefutation.size {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnarySARefutation φ) : ℕ :=
  1 +
    (∑ i : Fin φ.length,
      ∑ S ∈ (π.poly i).support,
        (π.poly i S).natAbs * unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))) +
    (π.junta.terms.map fun p => p.1 * unaryNormML (termML p.2)).sum

public theorem UnarySARefutation.size_eq_add {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnarySARefutation φ) :
    π.size = 1 +
      (∑ i : Fin φ.length,
        ∑ S ∈ (π.poly i).support,
          (π.poly i S).natAbs *
            unaryNormML (mulML (Finsupp.single S 1) (clauseNegML (φ.get i)))) +
      (π.junta.terms.map fun p => p.1 * unaryNormML (termML p.2)).sum := rfl

/-- Normal-form unary SA refutation `∑ J_i C̄_i = 1 + J_0` with integral conical juntas `J_i`. -/
public structure NormalUnarySARefutation {V : Type*} [DecidableEq V] (φ : CNF V) where
  /-- Conical juntas multiplying each clause `C̄_i`. -/
  lhsJunta : Fin φ.length → IntConicalJunta V
  /-- Conical junta `J_0` on the right-hand side. -/
  rhsJunta : IntConicalJunta V
  /-- Exact identity `∑ J_i · C̄_i = 1 + J_0` modulo `x_v^2 - x_v`. -/
  refutes :
    (∑ i : Fin φ.length, mulML (lhsJunta i).toMLPoly (clauseNegML (φ.get i))) =
      Finsupp.single ∅ 1 + rhsJunta.toMLPoly

/-- Degree of a normal-form unary SA refutation. -/
@[expose] public def NormalUnarySARefutation.degree {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : NormalUnarySARefutation φ) : ℕ :=
  max
    (Finset.univ.sup fun i =>
      if (π.lhsJunta i).terms = [] then 0 else (π.lhsJunta i).degree + (φ.get i).length)
    π.rhsJunta.degree

public theorem NormalUnarySARefutation.degree_eq_max {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : NormalUnarySARefutation φ) :
    π.degree = max
      (Finset.univ.sup fun i =>
        if (π.lhsJunta i).terms = [] then 0 else (π.lhsJunta i).degree + (φ.get i).length)
      π.rhsJunta.degree := rfl

/-- Size of a normal-form unary SA refutation. -/
@[expose] public noncomputable def NormalUnarySARefutation.size {V : Type*} [DecidableEq V]
    {φ : CNF V} (π : NormalUnarySARefutation φ) : ℕ :=
  1 +
    (∑ i : Fin φ.length,
      ((π.lhsJunta i).terms.map fun p =>
        p.1 * unaryNormML (mulML (termML p.2) (clauseNegML (φ.get i)))).sum) +
    (π.rhsJunta.terms.map fun p => p.1 * unaryNormML (termML p.2)).sum

public theorem NormalUnarySARefutation.size_eq_add {V : Type*} [DecidableEq V]
    {φ : CNF V} (π : NormalUnarySARefutation φ) :
    π.size = 1 +
      (∑ i : Fin φ.length,
        ((π.lhsJunta i).terms.map fun p =>
          p.1 * unaryNormML (mulML (termML p.2) (clauseNegML (φ.get i)))).sum) +
      (π.rhsJunta.terms.map fun p => p.1 * unaryNormML (termML p.2)).sum := rfl

/-- Complexity `uSA(F) = min (⌈log₂ size⌉ + degree)`. -/
@[expose] public noncomputable def uSAComplexity {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf { c : ℕ | ∃ π : UnarySARefutation φ, Nat.clog 2 π.size + π.degree ≤ c }

/-! ## Reversible Resolution (`RevRes`, `RevResT`) and MaxSAT Resolution (`MaxRes`, `MaxResW`) -/

/-- A clause represented as a finite set of literals, for multiset-based proof systems. -/
public abbrev RevClause (V : Type*) := Finset (Literal V)

/-- Evaluate a `RevClause` under a Boolean assignment. -/
@[expose] public def evalRevClause {V : Type*} (σ : V → Bool) (C : RevClause V) : Bool :=
  decide (∃ l ∈ C, σ l.1 = l.2)

public theorem evalRevClause_eq_decide {V : Type*} (σ : V → Bool) (C : RevClause V) :
    evalRevClause σ C = decide (∃ l ∈ C, σ l.1 = l.2) := rfl

public theorem evalRevClause_eq_true_iff {V : Type*} (σ : V → Bool) (C : RevClause V) :
    evalRevClause σ C = true ↔ ∃ l ∈ C, σ l.1 = l.2 := by
  simp [evalRevClause]

public theorem evalRevClause_insert {V : Type*} [DecidableEq V] (σ : V → Bool)
    (l : Literal V) (C : RevClause V) :
    evalRevClause σ (insert l C) = (decide (σ l.1 = l.2) || evalRevClause σ C) := by
  apply Bool.eq_iff_iff.mpr
  simp [evalRevClause_eq_true_iff]

public theorem evalRevClause_toFinset {V : Type*} [DecidableEq V]
    (σ : V → Bool) (c : Clause V) :
    evalRevClause σ c.toFinset = c.eval σ := by
  apply Bool.eq_iff_iff.mpr
  rw [evalRevClause_eq_true_iff, Clause.eval_eq_true_iff]
  simp

/-- Single Reversible Resolution step on multisets of clauses: either reversible weakening
`C ⊢ C ∨ v, C ∨ ¬v` or reversible resolution `C ∨ v, C ∨ ¬v ⊢ C`. -/
public inductive RevResStep (V : Type*) [DecidableEq V] :
    Multiset (RevClause V) → Multiset (RevClause V) → Prop
  | weaken (rest : Multiset (RevClause V)) (C : RevClause V) (v : V)
      (hp : (v, true) ∉ C) (hn : (v, false) ∉ C) :
      RevResStep V (C ::ₘ rest) (insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest)
  | resolve (rest : Multiset (RevClause V)) (C : RevClause V) (v : V)
      (hp : (v, true) ∉ C) (hn : (v, false) ∉ C) :
      RevResStep V (insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest) (C ::ₘ rest)

public theorem RevResStep.symm {V : Type*} [DecidableEq V] {M N : Multiset (RevClause V)}
    (h : RevResStep V M N) : RevResStep V N M := by
  cases h with
  | weaken rest C v hp hn => exact RevResStep.resolve rest C v hp hn
  | resolve rest C v hp hn => exact RevResStep.weaken rest C v hp hn

public theorem RevResStep.add_right {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : RevResStep V M N) (K : Multiset (RevClause V)) :
    RevResStep V (M + K) (N + K) := by
  cases h with
  | weaken rest C v hp hn =>
    simpa [Multiset.cons_add] using RevResStep.weaken (rest + K) C v hp hn
  | resolve rest C v hp hn =>
    simpa [Multiset.cons_add] using RevResStep.resolve (rest + K) C v hp hn

/-- A Reversible Resolution derivation: a nonempty list of configurations where adjacent
configurations differ by one `RevResStep`. -/
public structure RevResDeriv (V : Type*) [DecidableEq V] where
  /-- Sequence of clause multisets `𝒞₁, ..., 𝒞_t`. -/
  configs : List (Multiset (RevClause V))
  /-- Nonempty sequence. -/
  nonempty : configs ≠ []
  /-- Each transition is a valid reversible step. -/
  valid : configs.IsChain (RevResStep V)

/-- Initial configuration `𝒞₁` of a `RevRes` derivation. -/
@[expose] public def RevResDeriv.start {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    Multiset (RevClause V) :=
  π.configs.head π.nonempty

public theorem RevResDeriv.start_eq_head {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.start = π.configs.head π.nonempty := rfl

/-- Final configuration `𝒞_t` of a `RevRes` derivation. -/
@[expose] public def RevResDeriv.finish {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    Multiset (RevClause V) :=
  π.configs.getLast π.nonempty

public theorem RevResDeriv.finish_eq_getLast {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.finish = π.configs.getLast π.nonempty := rfl

/-- Configuration-sum size `∑_{i=1}^t |𝒞_i|` of a `RevRes` derivation (`main.tex:1248`). -/
@[expose] public def RevResDeriv.size {V : Type*} [DecidableEq V] (π : RevResDeriv V) : ℕ :=
  (π.configs.map Multiset.card).sum

public theorem RevResDeriv.size_eq_sum {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.size = (π.configs.map Multiset.card).sum := rfl

/-- Number of rule applications `t - 1` of a `RevRes` derivation. -/
@[expose] public def RevResDeriv.steps {V : Type*} [DecidableEq V] (π : RevResDeriv V) : ℕ :=
  π.configs.length - 1

public theorem RevResDeriv.steps_eq_sub {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.steps = π.configs.length - 1 := rfl

/-- Width of a `RevRes` derivation: maximum cardinality of any clause in any configuration. -/
@[expose] public def RevResDeriv.width {V : Type*} [DecidableEq V] (π : RevResDeriv V) : ℕ :=
  π.configs.foldr (fun M acc => max (M.toFinset.sup Finset.card) acc) 0

/-- A `RevRes` refutation of `φ`: starts from a multiset of clauses from `φ` and contains `∅`
in its final configuration. -/
@[expose] public def RevResDeriv.IsRefutation {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) (φ : CNF V) : Prop :=
  (∀ C ∈ π.start, ∃ c ∈ φ, c.toFinset = C) ∧ (∅ : RevClause V) ∈ π.finish

/-- A `RevResT` refutation of `φ`: a `RevRes` refutation whose final configuration consists of
one distinguished copy of `∅` together with terminal clauses that are each weakenings of clauses
in `φ` (`main.tex:1247, 1370`). -/
@[expose] public def RevResDeriv.IsRefutationT {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) (φ : CNF V) : Prop :=
  (∀ C ∈ π.start, ∃ c ∈ φ, c.toFinset = C) ∧
  ∃ rest : Multiset (RevClause V), π.finish = (∅ : RevClause V) ::ₘ rest ∧
    ∀ C ∈ rest, ∃ c ∈ φ, c.toFinset ⊆ C

/-- Complexity `RevRes(F) = min (⌈log₂ size⌉ + width)`. -/
@[expose] public noncomputable def revResComplexity {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf { c : ℕ | ∃ π : RevResDeriv V, π.IsRefutation φ ∧ Nat.clog 2 π.size + π.width ≤ c }

/-- Complexity `RevResT(F) = min (⌈log₂ size⌉ + width)`. -/
@[expose] public noncomputable def revResTComplexity {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf { c : ℕ | ∃ π : RevResDeriv V, π.IsRefutationT φ ∧ Nat.clog 2 π.size + π.width ≤ c }

/-- Auxiliary clause list produced by the MaxSAT resolution rule (`main.tex:1268-1273`). -/
@[expose] public def maxResSideClauses {V : Type*} [DecidableEq V]
    (base : RevClause V) : List (Literal V) → Multiset (RevClause V)
  | [] => 0
  | l :: ls =>
    insert l.negate base ::ₘ maxResSideClauses (insert l base) ls

public theorem maxResSideClauses_nil {V : Type*} [DecidableEq V] (base : RevClause V) :
    maxResSideClauses base [] = 0 := rfl

public theorem maxResSideClauses_cons {V : Type*} [DecidableEq V] (base : RevClause V)
    (l : Literal V) (ls : List (Literal V)) :
    maxResSideClauses base (l :: ls) =
      insert l.negate base ::ₘ maxResSideClauses (insert l base) ls := rfl

/-- Single MaxSAT resolution step (optionally allowing reversible weakening when `allowWeak`),
on standard variable-disjoint non-tautological clause parts `A, B` (`main.tex:1267-1283`). -/
public inductive MaxResStep (V : Type*) [DecidableEq V] (allowWeak : Bool) :
    Multiset (RevClause V) → Multiset (RevClause V) → Prop
  | resolve (rest : Multiset (RevClause V)) (v : V) (A B : List (Literal V))
      (hA : ∀ l ∈ A, l.1 ≠ v) (hB : ∀ l ∈ B, l.1 ≠ v)
      (hAnd : (A.map Prod.fst).Nodup) (hBnd : (B.map Prod.fst).Nodup)
      (hAB : ∀ a ∈ A, ∀ b ∈ B, a.1 ≠ b.1) :
      MaxResStep V allowWeak
        (insert (v, true) A.toFinset ::ₘ insert (v, false) B.toFinset ::ₘ rest)
        ((A.toFinset ∪ B.toFinset) ::ₘ
          maxResSideClauses (insert (v, true) A.toFinset) B +
          maxResSideClauses (insert (v, false) B.toFinset) A + rest)
  | weaken (rest : Multiset (RevClause V)) (C : RevClause V) (v : V)
      (hp : (v, true) ∉ C) (hn : (v, false) ∉ C) (hallow : allowWeak = true) :
      MaxResStep V allowWeak
        (C ::ₘ rest) (insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest)

/-- A `MaxRes` (`allowWeak = false`) or `MaxResW` (`allowWeak = true`) refutation of `φ`. -/
public structure MaxResRefutation {V : Type*} [DecidableEq V] (φ : CNF V) (allowWeak : Bool) where
  /-- Sequence of clause multisets. -/
  configs : List (Multiset (RevClause V))
  /-- Nonempty sequence. -/
  nonempty : configs ≠ []
  /-- Starts with the exact multiset of clauses of `φ`. -/
  init : configs.head nonempty = (φ.map List.toFinset : Multiset (RevClause V))
  /-- Ends with a configuration containing the empty clause. -/
  goal : (∅ : RevClause V) ∈ configs.getLast nonempty
  /-- Adjacent configurations follow `MaxResStep`. -/
  valid : configs.IsChain (MaxResStep V allowWeak)

/-! ## Resolution and `F`-NS complexities -/

/-- Maximum width of a clause list. -/
@[expose] public def maxClauseWidth {V : Type*} [DecidableEq V] (ls : List (Clause V)) : ℕ :=
  ls.foldr (fun c acc => max c.width acc) 0

public theorem maxClauseWidth_eq_foldr {V : Type*} [DecidableEq V] (ls : List (Clause V)) :
    maxClauseWidth ls = ls.foldr (fun c acc => max c.width acc) 0 := rfl

public theorem maxClauseWidth_nil {V : Type*} [DecidableEq V] :
    maxClauseWidth ([] : List (Clause V)) = 0 := rfl

public theorem maxClauseWidth_cons {V : Type*} [DecidableEq V]
    (c : Clause V) (ls : List (Clause V)) :
    maxClauseWidth (c :: ls) = max c.width (maxClauseWidth ls) := rfl

/-- Complexity `Res(F) = min (⌈log₂ size⌉ + width)`. -/
@[expose] public noncomputable def resComplexity {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf { c : ℕ | ∃ ls : List (Clause V),
    φ.IsProof ls ∧ [] ∈ ls ∧ Nat.clog 2 ls.length + maxClauseWidth ls ≤ c }

/-- Complexity `F-NS(F) = min (⌈log₂ size⌉ + degree)` over a field `K`. -/
@[expose] public noncomputable def fieldNSComplexity (K : Type*) [Field K] {V : Type*} [Fintype V]
    (φ : CNF V) : ℕ :=
  sInf { c : ℕ | ∃ P : Fin (φ.toBoolPolys K ++ Algebraic.boolAxioms V K).length → MvPolynomial V K,
    NS.IsProof (φ.toBoolPolys K ++ Algebraic.boolAxioms V K) P 1 ∧
    Nat.clog 2 (NS.size (φ.toBoolPolys K ++ Algebraic.boolAxioms V K) P) +
      NS.degree (φ.toBoolPolys K ++ Algebraic.boolAxioms V K) P ≤ c }

end

end Papers.arxiv_2205_02168
