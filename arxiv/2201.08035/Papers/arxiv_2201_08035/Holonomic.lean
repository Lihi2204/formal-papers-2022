module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial,
   $C$-finite, holonomic, and $C^2$-finite sequences", arXiv:2201.08035 (v2),
   https://arxiv.org/abs/2201.08035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Holonomic Sequences and D-Finite Generating Series

This module formalizes the foundational theory of holonomic (P-recursive) sequences, guessing
matrices and degree bounds, and D-finite ordinary generating functions from Subsection 2.3 (Items
1–4) of Krityakierne and Thanatipanonda (`arXiv:2201.08035v2`), proved in Lean with standard
axioms. Closure properties and worked examples live in `HolonomicClosure.lean` and
`WorkedExamples.lean`.

## Main declarations

* `Papers.arxiv_2201_08035.IsHolonomicRecurrence`,
  `Papers.arxiv_2201_08035.IsHolonomicOfOrderDeg`,
  `Papers.arxiv_2201_08035.IsHolonomicOfOrder`,
  `Papers.arxiv_2201_08035.IsHolonomicSeq`: holonomic (P-recursive) recurrences with nonzero
  leading polynomial coefficient and bounded order and degree.
* `Papers.arxiv_2201_08035.IsStrictHolonomicRecurrence`,
  `Papers.arxiv_2201_08035.IsStrictHolonomicOfOrderDeg`,
  `Papers.arxiv_2201_08035.IsStrictHolonomicSeq`: strict holonomic recurrences whose leading
  polynomial coefficient has no roots in `ℕ`, together with equivalence to `IsHolonomicSeq` and
  `PowerSeries.IsDFinite` via root-threshold shifting.
* `Papers.arxiv_2201_08035.holonomicGuessMatrix`,
  `Papers.arxiv_2201_08035.exists_poly_nullspace_of_deg_bound`: guessing linear system and
  pragmatic polynomial nullspace degree bound `k ≥ r * v`.
* `Papers.arxiv_2201_08035.IsDFiniteInhomogEq`,
  `Papers.arxiv_2201_08035.IsDFiniteHomogEq`: inhomogeneous and homogeneous polynomial-coefficient
  linear differential equations on formal power series with explicit order and degree bounds.
* `Papers.arxiv_2201_08035.IsHolonomicOfOrderDeg.exists_inhomog_ode`,
  `Papers.arxiv_2201_08035.IsHolonomicOfOrderDeg.exists_homog_ode`,
  `Papers.arxiv_2201_08035.IsDFiniteHomogEq.isHolonomicOfOrderDeg`: quantitative correspondence
  between holonomic recurrences and D-finite differential equations.

## Source correspondence

* `ansatz.tex`, Subsection 2.3 (`\subsection{Holonomic}`,
  lines 825–1106 and 1471–1504):
  * Item 1 (lines 828–837, 1126): `IsHolonomicRecurrence`, `IsStrictHolonomicRecurrence`,
    `isStrictHolonomicSeq_iff_isHolonomicSeq`, `isHolonomicSeq_iff_isDFinite`.
  * Item 3 (lines 858–915) & degree-bound remark (lines 1471–1504): `holonomicGuessMatrix`,
    `exists_poly_nullspace_of_deg_bound`.
  * Item 4 (`\label{GenHolo}`, `\label{cor:homogeneous_holonomic}`,
    `\label{thm:generating_holonomic}`, lines 919–1105):
    `IsHolonomicOfOrderDeg.exists_inhomog_ode`, `IsHolonomicOfOrderDeg.exists_homog_ode`,
    `IsDFiniteHomogEq.isHolonomicOfOrderDeg`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2201_08035

/-! ### 1. Holonomic sequence and D-finite differential equation definitions -/

/-- A sequence `a : ℕ → K` satisfies a holonomic (P-recursive) recurrence of order `r` and degree
bound `k` with polynomial coefficients `p : Fin (r + 1) → K[X]` when `p_r ≠ 0`, every `p_i` has
degree at most `k`, and `∑ i, p_i(n) a_{n + i} = 0` for all `n : ℕ`. -/
def IsHolonomicRecurrence {K : Type*} [CommSemiring K] (r k : ℕ) (p : Fin (r + 1) → K[X])
    (a : ℕ → K) : Prop :=
  p (Fin.last r) ≠ 0 ∧ (∀ i, (p i).natDegree ≤ k) ∧
    ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * a (n + i) = 0

/-- Unfolding lemma for `IsHolonomicRecurrence`. -/
theorem isHolonomicRecurrence_def {K : Type*} [CommSemiring K] {r k : ℕ}
    {p : Fin (r + 1) → K[X]} {a : ℕ → K} :
    IsHolonomicRecurrence r k p a ↔
      p (Fin.last r) ≠ 0 ∧ (∀ i, (p i).natDegree ≤ k) ∧
        ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * a (n + i) = 0 :=
  Iff.rfl

/-- A sequence `a : ℕ → K` is holonomic of order at most `r` and degree at most `k` if it
satisfies an `IsHolonomicRecurrence` of some order `r' ≤ r` and degree bound `k`. -/
def IsHolonomicOfOrderDeg {K : Type*} [CommSemiring K] (r k : ℕ) (a : ℕ → K) : Prop :=
  ∃ r' ≤ r, ∃ p : Fin (r' + 1) → K[X], IsHolonomicRecurrence r' k p a

/-- Unfolding lemma for `IsHolonomicOfOrderDeg`. -/
theorem isHolonomicOfOrderDeg_def {K : Type*} [CommSemiring K] {r k : ℕ} {a : ℕ → K} :
    IsHolonomicOfOrderDeg r k a ↔
      ∃ r' ≤ r, ∃ p : Fin (r' + 1) → K[X], IsHolonomicRecurrence r' k p a :=
  Iff.rfl

/-- A sequence `a : ℕ → K` is holonomic of order at most `r` if it satisfies a holonomic
recurrence of order at most `r` and some finite degree bound `k`. -/
def IsHolonomicOfOrder {K : Type*} [CommSemiring K] (r : ℕ) (a : ℕ → K) : Prop :=
  ∃ k : ℕ, IsHolonomicOfOrderDeg r k a

/-- Unfolding lemma for `IsHolonomicOfOrder`. -/
theorem isHolonomicOfOrder_def {K : Type*} [CommSemiring K] {r : ℕ} {a : ℕ → K} :
    IsHolonomicOfOrder r a ↔ ∃ k : ℕ, IsHolonomicOfOrderDeg r k a :=
  Iff.rfl

/-- A sequence `a : ℕ → K` is holonomic if it is holonomic of some finite order and degree. -/
def IsHolonomicSeq {K : Type*} [CommSemiring K] (a : ℕ → K) : Prop :=
  ∃ r k : ℕ, IsHolonomicOfOrderDeg r k a

/-- Unfolding lemma for `IsHolonomicSeq`. -/
theorem isHolonomicSeq_def {K : Type*} [CommSemiring K] {a : ℕ → K} :
    IsHolonomicSeq a ↔ ∃ r k : ℕ, IsHolonomicOfOrderDeg r k a :=
  Iff.rfl

/-- Strict nowhere-vanishing variant of a holonomic recurrence: the leading polynomial `p_r(n)` is
nonzero at every natural number `n : ℕ`, enabling direct recursive evaluation from `a_0, …, a_{r-1}`
at every step. -/
def IsStrictHolonomicRecurrence {K : Type*} [CommSemiring K] (r k : ℕ) (p : Fin (r + 1) → K[X])
    (a : ℕ → K) : Prop :=
  (∀ n : ℕ, (p (Fin.last r)).eval (n : K) ≠ 0) ∧ (∀ i, (p i).natDegree ≤ k) ∧
    ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * a (n + i) = 0

/-- Unfolding lemma for `IsStrictHolonomicRecurrence`. -/
theorem isStrictHolonomicRecurrence_def {K : Type*} [CommSemiring K] {r k : ℕ}
    {p : Fin (r + 1) → K[X]} {a : ℕ → K} :
    IsStrictHolonomicRecurrence r k p a ↔
      (∀ n : ℕ, (p (Fin.last r)).eval (n : K) ≠ 0) ∧ (∀ i, (p i).natDegree ≤ k) ∧
        ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * a (n + i) = 0 :=
  Iff.rfl

/-- A sequence `a : ℕ → K` is strictly holonomic of order at most `r` and degree at most `k` if
it satisfies an `IsStrictHolonomicRecurrence` of some order `r' ≤ r` and degree bound `k`. -/
def IsStrictHolonomicOfOrderDeg {K : Type*} [CommSemiring K] (r k : ℕ) (a : ℕ → K) : Prop :=
  ∃ r' ≤ r, ∃ p : Fin (r' + 1) → K[X], IsStrictHolonomicRecurrence r' k p a

/-- Unfolding lemma for `IsStrictHolonomicOfOrderDeg`. -/
theorem isStrictHolonomicOfOrderDeg_def {K : Type*} [CommSemiring K] {r k : ℕ} {a : ℕ → K} :
    IsStrictHolonomicOfOrderDeg r k a ↔
      ∃ r' ≤ r, ∃ p : Fin (r' + 1) → K[X], IsStrictHolonomicRecurrence r' k p a :=
  Iff.rfl

/-- A sequence `a : ℕ → K` is strictly holonomic if it satisfies a strict holonomic recurrence of
some order and degree. -/
def IsStrictHolonomicSeq {K : Type*} [CommSemiring K] (a : ℕ → K) : Prop :=
  ∃ r k : ℕ, IsStrictHolonomicOfOrderDeg r k a

/-- Unfolding lemma for `IsStrictHolonomicSeq`. -/
theorem isStrictHolonomicSeq_def {K : Type*} [CommSemiring K] {a : ℕ → K} :
    IsStrictHolonomicSeq a ↔ ∃ r k : ℕ, IsStrictHolonomicOfOrderDeg r k a :=
  Iff.rfl

/-- A formal power series `f : K⟦X⟧` satisfies an inhomogeneous polynomial-coefficient linear
differential equation of order `r'` and coefficient degree bound `d` with right-hand side `R`. -/
def IsDFiniteInhomogEq {K : Type*} [CommRing K] (r' d : ℕ) (q : Fin (r' + 1) → K[X]) (R : K[X])
    (f : K⟦X⟧) : Prop :=
  q (Fin.last r') ≠ 0 ∧ (∀ t, (q t).natDegree ≤ d) ∧
    ∑ t : Fin (r' + 1), q t • (PowerSeries.derivative (R := K))^[t] f = (R : K⟦X⟧)

/-- Unfolding lemma for `IsDFiniteInhomogEq`. -/
theorem isDFiniteInhomogEq_def {K : Type*} [CommRing K] {r' d : ℕ} {q : Fin (r' + 1) → K[X]}
    {R : K[X]} {f : K⟦X⟧} :
    IsDFiniteInhomogEq r' d q R f ↔
      q (Fin.last r') ≠ 0 ∧ (∀ t, (q t).natDegree ≤ d) ∧
        ∑ t : Fin (r' + 1), q t • (PowerSeries.derivative (R := K))^[t] f = (R : K⟦X⟧) :=
  Iff.rfl

/-- A formal power series `f : K⟦X⟧` satisfies a homogeneous polynomial-coefficient linear
differential equation of order `r'` and coefficient degree bound `d`. -/
def IsDFiniteHomogEq {K : Type*} [CommRing K] (r' d : ℕ) (q : Fin (r' + 1) → K[X])
    (f : K⟦X⟧) : Prop :=
  q (Fin.last r') ≠ 0 ∧ (∀ t, (q t).natDegree ≤ d) ∧
    ∑ t : Fin (r' + 1), q t • (PowerSeries.derivative (R := K))^[t] f = 0

/-- Unfolding lemma for `IsDFiniteHomogEq`. -/
theorem isDFiniteHomogEq_def {K : Type*} [CommRing K] {r' d : ℕ} {q : Fin (r' + 1) → K[X]}
    {f : K⟦X⟧} :
    IsDFiniteHomogEq r' d q f ↔
      q (Fin.last r') ≠ 0 ∧ (∀ t, (q t).natDegree ≤ d) ∧
        ∑ t : Fin (r' + 1), q t • (PowerSeries.derivative (R := K))^[t] f = 0 :=
  Iff.rfl

/-! ### 2. Root-threshold shifting, recursive uniqueness, and `PowerSeries.IsDFinite` -/

/-- Every strict holonomic recurrence is a holonomic recurrence because `p_r(0) ≠ 0` implies
`p_r ≠ 0`. -/
theorem IsStrictHolonomicRecurrence.isHolonomicRecurrence {K : Type*} [CommSemiring K]
    {r k : ℕ} {p : Fin (r + 1) → K[X]} {a : ℕ → K}
    (h : IsStrictHolonomicRecurrence r k p a) : IsHolonomicRecurrence r k p a :=
  ⟨fun hp0 ↦ h.1 0 (by simp [hp0]), h.2.1, h.2.2⟩

/-- Strict order-and-degree holonomicity implies standard order-and-degree holonomicity. -/
theorem IsStrictHolonomicOfOrderDeg.isHolonomicOfOrderDeg {K : Type*} [CommSemiring K]
    {r k : ℕ} {a : ℕ → K} (h : IsStrictHolonomicOfOrderDeg r k a) :
    IsHolonomicOfOrderDeg r k a := by
  obtain ⟨r', hr', p, hp⟩ := h
  exact ⟨r', hr', p, hp.isHolonomicRecurrence⟩

/-- Strict holonomicity implies standard holonomicity. -/
theorem IsStrictHolonomicSeq.isHolonomicSeq {K : Type*} [CommSemiring K] {a : ℕ → K}
    (h : IsStrictHolonomicSeq a) : IsHolonomicSeq a := by
  obtain ⟨r, k, hrk⟩ := h
  exact ⟨r, k, hrk.isHolonomicOfOrderDeg⟩

/-- Monotonicity of `IsHolonomicOfOrderDeg` in both order and degree bounds. -/
theorem IsHolonomicOfOrderDeg.mono {K : Type*} [CommSemiring K] {r₁ r₂ k₁ k₂ : ℕ} {a : ℕ → K}
    (hr : r₁ ≤ r₂) (hk : k₁ ≤ k₂) (h : IsHolonomicOfOrderDeg r₁ k₁ a) :
    IsHolonomicOfOrderDeg r₂ k₂ a := by
  obtain ⟨r', hr', p, hp0, hdeg, hrec⟩ := h
  exact ⟨r', hr'.trans hr, p, hp0, fun i ↦ (hdeg i).trans hk, hrec⟩

/-- Monotonicity of `IsStrictHolonomicOfOrderDeg` in both order and degree bounds. -/
theorem IsStrictHolonomicOfOrderDeg.mono {K : Type*} [CommSemiring K] {r₁ r₂ k₁ k₂ : ℕ}
    {a : ℕ → K} (hr : r₁ ≤ r₂) (hk : k₁ ≤ k₂) (h : IsStrictHolonomicOfOrderDeg r₁ k₁ a) :
    IsStrictHolonomicOfOrderDeg r₂ k₂ a := by
  obtain ⟨r', hr', p, hp0, hdeg, hrec⟩ := h
  exact ⟨r', hr'.trans hr, p, hp0, fun i ↦ (hdeg i).trans hk, hrec⟩

/-- Monotonicity of `IsHolonomicOfOrder` in the order bound. -/
theorem IsHolonomicOfOrder.mono {K : Type*} [CommSemiring K] {r₁ r₂ : ℕ} {a : ℕ → K}
    (hr : r₁ ≤ r₂) (h : IsHolonomicOfOrder r₁ a) : IsHolonomicOfOrder r₂ a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.mono hr le_rfl⟩

/-- Every sequence satisfying `IsHolonomicOfOrderDeg r k` is holonomic of order at most `r`. -/
theorem IsHolonomicOfOrderDeg.isHolonomicOfOrder {K : Type*} [CommSemiring K] {r k : ℕ}
    {a : ℕ → K} (h : IsHolonomicOfOrderDeg r k a) : IsHolonomicOfOrder r a :=
  ⟨k, h⟩

/-- Every sequence satisfying `IsHolonomicOfOrder r` is holonomic. -/
theorem IsHolonomicOfOrder.isHolonomicSeq {K : Type*} [CommSemiring K] {r : ℕ} {a : ℕ → K}
    (h : IsHolonomicOfOrder r a) : IsHolonomicSeq a :=
  let ⟨k, hk⟩ := h; ⟨r, k, hk⟩

/-- Any nonzero polynomial over a characteristic-zero integral domain has a natural-number root
threshold `N₀` above which it never vanishes on `ℕ`. -/
theorem exists_nat_root_threshold {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {P : K[X]} (hP : P ≠ 0) : ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval (n : K) ≠ 0 := by
  classical
  let S : Set ℕ := (Nat.cast : ℕ → K) ⁻¹' (P.roots.toFinset : Set K)
  have hfin : S.Finite :=
    (P.roots.toFinset.finite_toSet).preimage (Nat.cast_injective (R := K)).injOn
  refine ⟨hfin.toFinset.sup id + 1, fun n hn hroot ↦ ?_⟩
  have hmem : n ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    change (n : K) ∈ (P.roots.toFinset : Set K)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hroot
  have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Unique forward extension above a root threshold `N₀`: if `p_r(n) ≠ 0` for all `n ≥ N₀` and two
solutions of the polynomial recurrence `∑ i, p_i(n) x_{n + i} = 0` agree on the initial prefix
`m < N₀ + r`, then they are equal everywhere. -/
theorem eq_of_holonomic_eq_prefix_above_threshold {K : Type*} [CommRing K] [IsDomain K]
    {r N₀ : ℕ} {p : Fin (r + 1) → K[X]} {a b : ℕ → K}
    (hN₀ : ∀ n ≥ N₀, (p (Fin.last r)).eval (n : K) ≠ 0)
    (ha : ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * a (n + i) = 0)
    (hb : ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * b (n + i) = 0)
    (hinit : ∀ m < N₀ + r, a m = b m) : a = b := by
  ext m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < N₀ + r
    · exact hinit m hm
    · set n := m - r
      have hn : N₀ ≤ n := by omega
      have hmr : n + r = m := by omega
      have hdiff : ∑ i : Fin (r + 1), (p i).eval (n : K) * (a (n + i) - b (n + i)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ha n, hb n, sub_self]
      rw [Fin.sum_univ_castSucc] at hdiff
      have hlow : ∑ i : Fin r,
          (p i.castSucc).eval (n : K) * (a (n + i.castSucc) - b (n + i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Fin.val_castSucc, ih (n + i) (by omega), sub_self, mul_zero]
      rw [hlow, zero_add, Fin.val_last, hmr] at hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (hN₀ n hn))

/-- A strict holonomic recurrence uniquely determines its solution from the `r` initial values
`a_0, …, a_{r - 1}`. -/
theorem IsStrictHolonomicRecurrence.eq_of_eq_prefix {K : Type*} [CommRing K] [IsDomain K]
    {r k : ℕ} {p : Fin (r + 1) → K[X]} {a b : ℕ → K}
    (ha : IsStrictHolonomicRecurrence r k p a)
    (hb : ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : K) * b (n + i) = 0)
    (hinit : ∀ m < r, a m = b m) : a = b :=
  eq_of_holonomic_eq_prefix_above_threshold (N₀ := 0) (fun n _ ↦ ha.1 n) ha.2.2 hb
    (by simpa using hinit)

/-- Left-padding a holonomic recurrence of order `r` by a root threshold `N₀` where
`∀ n ≥ N₀, p_r(n) ≠ 0` yields a strict holonomic recurrence of order `r + N₀` and the same degree
bound `k`. -/
theorem IsHolonomicRecurrence.exists_strict_shift {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] {r k : ℕ} {p : Fin (r + 1) → K[X]} {a : ℕ → K}
    (h : IsHolonomicRecurrence r k p a) :
    ∃ N₀ : ℕ, (∀ n ≥ N₀, (p (Fin.last r)).eval (n : K) ≠ 0) ∧
      IsStrictHolonomicRecurrence (r + N₀) k
        (fun j : Fin (r + N₀ + 1) ↦
          if hj : (j : ℕ) < N₀ then 0
          else Polynomial.taylor (N₀ : K) (p ⟨(j : ℕ) - N₀, by omega⟩)) a := by
  obtain ⟨hp0, hdeg, hrec⟩ := h
  obtain ⟨N₀, hN₀⟩ := exists_nat_root_threshold hp0
  refine ⟨N₀, hN₀, ?_, ?_, ?_⟩
  · intro n
    have hlt : ¬ (r + N₀ < N₀) := by omega
    simp only [Fin.val_last, hlt, ↓reduceDIte]
    have hidx : (⟨r + N₀ - N₀, by omega⟩ : Fin (r + 1)) = Fin.last r := by
      ext; simp
    rw [hidx, Polynomial.taylor_eval, ← Nat.cast_add]
    exact hN₀ (n + N₀) (by omega)
  · intro j
    dsimp only
    split_ifs with hj
    · simp
    · rw [Polynomial.natDegree_taylor]
      exact hdeg _
  · intro n
    let F : Fin (N₀ + (r + 1)) → K := fun j ↦
      (if hj : (j : ℕ) < N₀ then (0 : K[X])
        else Polynomial.taylor (N₀ : K) (p ⟨(j : ℕ) - N₀, by omega⟩)).eval (n : K) * a (n + j)
    have hcast : ∑ j : Fin (r + N₀ + 1),
        (if hj : (j : ℕ) < N₀ then (0 : K[X])
          else Polynomial.taylor (N₀ : K) (p ⟨(j : ℕ) - N₀, by omega⟩)).eval (n : K) *
            a (n + j) = ∑ j : Fin (N₀ + (r + 1)), F j := by
      refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun j _ ↦ ?_
      simp [F]
    rw [hcast, Fin.sum_univ_add]
    have hleft : ∑ i : Fin N₀, F (Fin.castAdd (r + 1) i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [F, i.isLt]
    have hright : ∑ i : Fin (r + 1), F (Fin.natAdd N₀ i) =
        ∑ i : Fin (r + 1), (p i).eval ((n + N₀ : ℕ) : K) * a (n + N₀ + i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : ¬ (N₀ + (i : ℕ) < N₀) := by omega
      simp only [F, Fin.val_natAdd, hlt, ↓reduceDIte]
      have hsub : (⟨N₀ + (i : ℕ) - N₀, by omega⟩ : Fin (r + 1)) = i := by
        ext; simp
      rw [hsub, Polynomial.taylor_eval, ← Nat.cast_add,
        show n + (N₀ + (i : ℕ)) = n + N₀ + i by omega]
    rw [hleft, zero_add, hright]
    exact hrec (n + N₀)

/-- Over a characteristic-zero integral domain, any `IsHolonomicOfOrderDeg r k a` sequence admits a
root-shifted `IsStrictHolonomicOfOrderDeg (r + N₀) k a` recurrence. -/
theorem IsHolonomicOfOrderDeg.exists_isStrictHolonomicOfOrderDeg {K : Type*} [CommRing K]
    [IsDomain K] [CharZero K] {r k : ℕ} {a : ℕ → K} (h : IsHolonomicOfOrderDeg r k a) :
    ∃ N₀ : ℕ, IsStrictHolonomicOfOrderDeg (r + N₀) k a := by
  obtain ⟨r', hr', p, hp⟩ := h
  obtain ⟨N₀, -, hstrict⟩ := hp.exists_strict_shift
  exact ⟨N₀, r' + N₀, by omega, _, hstrict⟩

/-- Over a characteristic-zero integral domain, strict holonomicity and holonomicity coincide. -/
@[simp, grind =]
theorem isStrictHolonomicSeq_iff_isHolonomicSeq {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {a : ℕ → K} : IsStrictHolonomicSeq a ↔ IsHolonomicSeq a := by
  refine ⟨IsStrictHolonomicSeq.isHolonomicSeq, fun ⟨r, k, h⟩ ↦ ?_⟩
  obtain ⟨N₀, hstrict⟩ := h.exists_isStrictHolonomicOfOrderDeg
  exact ⟨r + N₀, k, hstrict⟩

/-- Over any field `K`, a sequence `a : ℕ → K` is holonomic if and only if its ordinary generating
function `PowerSeries.mk a` is D-finite over `K`. -/
theorem isHolonomicSeq_iff_isDFinite {K : Type*} [Field K] {a : ℕ → K} :
    IsHolonomicSeq a ↔ PowerSeries.IsDFinite K (PowerSeries.mk a) := by
  rw [PowerSeries.isDFinite_iff_pRecursive]
  constructor
  · rintro ⟨r, k, r', -, p, hp0, -, hrec⟩
    refine ⟨r', p, hp0, fun n ↦ ?_⟩
    simpa [PowerSeries.coeff_mk, smul_eq_mul] using hrec n
  · rintro ⟨r, p, hp0, hrec⟩
    refine ⟨r, Finset.univ.sup fun i ↦ (p i).natDegree, r, le_rfl, p, hp0,
      fun i ↦ Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ i), fun n ↦ ?_⟩
    simpa [PowerSeries.coeff_mk, smul_eq_mul] using hrec n

/-! ### 3. Guessing linear system and polynomial nullspace degree bound -/

/-- Reconstructs a tuple of `r + 1` polynomials of degree at most `k` from its `(r + 1) × (k + 1)`
scalar coefficient table `c`. -/
noncomputable def polyFromCoeffs {K : Type*} [CommSemiring K] {r k : ℕ}
    (c : Fin (r + 1) × Fin (k + 1) → K) (i : Fin (r + 1)) : K[X] :=
  ∑ j : Fin (k + 1), Polynomial.C (c (i, j)) * Polynomial.X ^ (j : ℕ)

/-- Every polynomial reconstructed via `polyFromCoeffs` has degree at most `k`. -/
theorem natDegree_polyFromCoeffs_le {K : Type*} [CommSemiring K] {r k : ℕ}
    (c : Fin (r + 1) × Fin (k + 1) → K) (i : Fin (r + 1)) :
    (polyFromCoeffs c i).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact Polynomial.natDegree_C_mul_X_pow_le (c (i, j)) (j : ℕ) |>.trans (Nat.lt_succ_iff.mp j.isLt)

/-- Evaluation of `polyFromCoeffs c i` at `x : K`. -/
@[simp, grind =]
theorem eval_polyFromCoeffs {K : Type*} [CommSemiring K] {r k : ℕ}
    (c : Fin (r + 1) × Fin (k + 1) → K) (i : Fin (r + 1)) (x : K) :
    (polyFromCoeffs c i).eval x = ∑ j : Fin (k + 1), c (i, j) * x ^ (j : ℕ) := by
  simp [polyFromCoeffs, Polynomial.eval_finsetSum]

/-- Coefficient extraction on `polyFromCoeffs c i` for `j : Fin (k + 1)`. -/
@[simp, grind =]
theorem coeff_polyFromCoeffs {K : Type*} [CommSemiring K] {r k : ℕ}
    (c : Fin (r + 1) × Fin (k + 1) → K) (i : Fin (r + 1)) (j : Fin (k + 1)) :
    (polyFromCoeffs c i).coeff (j : ℕ) = c (i, j) := by
  simp only [polyFromCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj'
  · simp

/-- The `((r + 1) × (k + 1)) × M` linear-system matrix used to fit a holonomic recurrence of order
`r` and degree `k` to `M` consecutive equations on `a_0, …, a_{M - 1 + r}`. -/
def holonomicGuessMatrix {K : Type*} [CommSemiring K] (r k M : ℕ) (a : ℕ → K) :
    Matrix (Fin (r + 1) × Fin (k + 1)) (Fin M) K :=
  fun ij n ↦ ((n : ℕ) : K) ^ (ij.2 : ℕ) * a ((n : ℕ) + ij.1)

/-- Matrix entry unfolding for `holonomicGuessMatrix`. -/
@[simp, grind =]
theorem holonomicGuessMatrix_apply {K : Type*} [CommSemiring K] (r k M : ℕ) (a : ℕ → K)
    (ij : Fin (r + 1) × Fin (k + 1)) (n : Fin M) :
    holonomicGuessMatrix r k M a ij n = ((n : ℕ) : K) ^ (ij.2 : ℕ) * a ((n : ℕ) + ij.1) := by
  rfl

/-- A coefficient vector `c` lies in the left nullspace of `holonomicGuessMatrix r k M a` if and
only if the polynomials `polyFromCoeffs c` annihilate `a` on the first `M` shift windows
`0 ≤ n < M`. -/
theorem vecMul_holonomicGuessMatrix_eq_zero_iff {K : Type*} [CommSemiring K] {r k M : ℕ}
    {a : ℕ → K} {c : Fin (r + 1) × Fin (k + 1) → K} :
    Matrix.vecMul c (holonomicGuessMatrix r k M a) = 0 ↔
      ∀ n : Fin M, ∑ i : Fin (r + 1),
        (polyFromCoeffs c i).eval ((n : ℕ) : K) * a ((n : ℕ) + i) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [Matrix.vecMul, dotProduct, holonomicGuessMatrix_apply, Pi.zero_apply,
    eval_polyFromCoeffs, Finset.sum_mul, Fintype.sum_prod_type, mul_assoc]

/-- Any sequence `a` satisfying `IsHolonomicRecurrence r k p a` furnishes a nonzero solution `c ≠ 0`
of the guessing linear system `Matrix.vecMul c (holonomicGuessMatrix r k M a) = 0` for every sample
count `M`. -/
theorem IsHolonomicRecurrence.exists_nonzero_guess_solution {K : Type*} [CommSemiring K]
    {r k : ℕ} {p : Fin (r + 1) → K[X]} {a : ℕ → K} (h : IsHolonomicRecurrence r k p a) (M : ℕ) :
    ∃ c : Fin (r + 1) × Fin (k + 1) → K, c ≠ 0 ∧ polyFromCoeffs c = p ∧
      Matrix.vecMul c (holonomicGuessMatrix r k M a) = 0 := by
  obtain ⟨hp0, hdeg, hrec⟩ := h
  let c : Fin (r + 1) × Fin (k + 1) → K := fun ij ↦ (p ij.1).coeff ij.2
  have hcp : polyFromCoeffs c = p := by
    ext i m
    simp only [polyFromCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, c]
    by_cases hm : m < k + 1
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj
      · simp
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (by omega : m < k + 1) hm,
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt (by omega))]
  refine ⟨c, fun hc0 ↦ hp0 ?_, hcp, ?_⟩
  · rw [← hcp]
    simp [polyFromCoeffs, hc0]
  · rw [vecMul_holonomicGuessMatrix_eq_zero_iff, hcp]
    exact fun n ↦ hrec n

/-- Pragmatic polynomial nullspace degree bound: for any `(r + 1) × r` polynomial matrix `Mtilde`
over a field `K` whose entries have degree at most `v`, whenever `r * v ≤ k` (equivalently
`r * (k + 1 + v) < (r + 1) * (k + 1)`), there exists a nonzero polynomial row vector
`P : Fin (r + 1) → K[X]` of degree at most `k` satisfying `P ⋅ Mtilde = 0`. -/
theorem exists_poly_nullspace_of_deg_bound {K : Type*} [Field K] {r v k : ℕ}
    (Mtilde : Matrix (Fin (r + 1)) (Fin r) K[X])
    (hdeg : ∀ l j, (Mtilde l j).natDegree ≤ v) (hk : r * v ≤ k) :
    ∃ P : Fin (r + 1) → K[X], P ≠ 0 ∧ (∀ l, (P l).natDegree ≤ k) ∧
      ∀ j : Fin r, ∑ l : Fin (r + 1), P l * Mtilde l j = 0 := by
  let w : Fin (r + 1) × Fin (k + 1) → (Fin r × Fin (k + v + 1) → K) :=
    fun ls jm ↦ (Polynomial.X ^ (ls.2 : ℕ) * Mtilde ls.1 jm.1).coeff jm.2
  have hnotli : ¬ LinearIndependent K w := by
    intro hli
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hcard
    nlinarith
  obtain ⟨b, hb0, ls₀, hbls₀⟩ := Fintype.not_linearIndependent_iff.mp hnotli
  refine ⟨polyFromCoeffs b, fun hP0 ↦ hbls₀ ?_, natDegree_polyFromCoeffs_le b, fun j ↦ ?_⟩
  · simpa [coeff_polyFromCoeffs] using congrArg (fun Q ↦ (Q ls₀.1).coeff ls₀.2) hP0
  · have hQdeg : (∑ l : Fin (r + 1), polyFromCoeffs b l * Mtilde l j).natDegree ≤ k + v := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
      exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_polyFromCoeffs_le b l) (hdeg l j))
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < k + v + 1
    · have hrel := congrFun hb0 (j, ⟨m, hm⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, w,
        Fintype.sum_prod_type] at hrel
      calc (∑ l : Fin (r + 1), polyFromCoeffs b l * Mtilde l j).coeff m
          = ∑ l : Fin (r + 1), ∑ s : Fin (k + 1),
              b (l, s) * (Polynomial.X ^ (s : ℕ) * Mtilde l j).coeff m := by
            simp only [polyFromCoeffs, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
              Polynomial.coeff_C_mul]
        _ = 0 := hrel
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-! ### 4. Generating functions and D-finite differential equations -/

/-- Any polynomial of degree at most `e` over a nontrivial commutative ring expands in the monic
descending-Pochhammer basis `descPochhammer K 0, …, descPochhammer K e`, with top coordinate equal
to `P.coeff e`. -/
private theorem exists_descPochhammer_coords {K : Type*} [CommRing K] [Nontrivial K] :
    ∀ (e : ℕ) {P : K[X]}, P.natDegree ≤ e →
      ∃ α : Fin (e + 1) → K,
        P = ∑ j : Fin (e + 1), Polynomial.C (α j) * descPochhammer K j ∧
          α (Fin.last e) = P.coeff e
  | 0, P, hP => by
    refine ⟨![P.coeff 0], ?_, rfl⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Matrix.cons_val_zero, descPochhammer_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hP
  | e + 1, P, hP => by
    let a := P.coeff (e + 1)
    let P' := P - Polynomial.C a * descPochhammer K (e + 1)
    have hd := TauCeti.descPochhammer_natDegree (R := K) (e + 1)
    have hP' : P'.natDegree ≤ e := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hNlt
      · have h1 := (TauCeti.monic_descPochhammer (R := K) (e + 1)).coeff_natDegree
        rw [hd] at h1
        simp [P', a, h1]
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hNlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hNlt), mul_zero, sub_zero]
    obtain ⟨α', hα', _⟩ := exists_descPochhammer_coords e hP'
    refine ⟨Fin.snoc (α := fun _ ↦ K) α' a, ?_, by simp [a]⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
    rw [← hα']
    simp [P']

/-- If `a : ℕ → K` is holonomic of order at most `r` and degree at most `k`, then its ordinary
generating series `f = ∑ a_n X^n` satisfies an inhomogeneous linear differential equation
`q_0 f + q_1 f' + ⋯ + q_{r'} f^{(r')} = R` with order `r' ≤ k`, polynomial degrees `≤ r + k`,
and right-hand polynomial `R` of degree strictly less than `r` (so `R.natDegree ≤ r - 1` when
`1 ≤ r`, and `R = 0` when `r = 0`). -/
theorem IsHolonomicOfOrderDeg.exists_inhomog_ode {K : Type*} [Field K] {r k : ℕ} {a : ℕ → K}
    (h : IsHolonomicOfOrderDeg r k a) :
    ∃ r' ≤ k, ∃ q : Fin (r' + 1) → K[X], ∃ R : K[X],
      R.degree < (r : WithBot ℕ) ∧ (1 ≤ r → R.natDegree ≤ r - 1) ∧
        IsDFiniteInhomogEq r' (r + k) q R (PowerSeries.mk a) := by
  classical
  obtain ⟨r₀, hr₀, p, hp0, hdeg, hrec⟩ := h
  let f : K⟦X⟧ := PowerSeries.mk a
  let e : ℕ := Finset.univ.sup fun t : Fin (r₀ + 1) ↦ (p t).natDegree
  have he_le_k : e ≤ k := Finset.sup_le fun t _ ↦ hdeg t
  have hle_e : ∀ t : Fin (r₀ + 1), (p t).natDegree ≤ e :=
    fun t ↦ Finset.le_sup (f := fun s : Fin (r₀ + 1) ↦ (p s).natDegree) (Finset.mem_univ t)
  have hcoord : ∀ t : Fin (r₀ + 1), ∃ α : Fin (e + 1) → K,
      Polynomial.taylor (-(t : K)) (p t) =
        ∑ j : Fin (e + 1), Polynomial.C (α j) * descPochhammer K j ∧
      α (Fin.last e) = (Polynomial.taylor (-(t : K)) (p t)).coeff e :=
    fun t ↦ exists_descPochhammer_coords e ((Polynomial.natDegree_taylor _ _).trans_le (hle_e t))
  choose α hα hα_last using hcoord
  let q : Fin (e + 1) → K[X] := fun j ↦
    ∑ t : Fin (r₀ + 1), Polynomial.C (α t j) * Polynomial.X ^ (r₀ - (t : ℕ) + (j : ℕ))
  let LHS : K⟦X⟧ := ∑ j : Fin (e + 1), q j • (PowerSeries.derivative (R := K))^[j] f
  let R : K[X] := ∑ m ∈ Finset.range r₀, Polynomial.C (PowerSeries.coeff m LHS) * Polynomial.X ^ m
  have hR_deg : R.degree < (r : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun m hm ↦ ?_
    have hm_lt : m < r := (Finset.mem_range.mp hm).trans_le hr₀
    exact (Polynomial.degree_C_mul_X_pow_le m _).trans_lt (WithBot.coe_lt_coe.mpr hm_lt)
  have hR_nat : 1 ≤ r → R.natDegree ≤ r - 1 := by
    intro hr1
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hlt_deg : (R.natDegree : WithBot ℕ) < (r : WithBot ℕ) := by
        rwa [← Polynomial.degree_eq_natDegree hR0]
      have hlt : R.natDegree < r := WithBot.coe_lt_coe.mp hlt_deg
      omega
  have hq_deg : ∀ j : Fin (e + 1), (q j).natDegree ≤ r + k := by
    intro j
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦ ?_
    have hj := j.isLt
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hq_ne : q (Fin.last e) ≠ 0 := by
    obtain ⟨t₀, -, ht₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun t : Fin (r₀ + 1) ↦ (p t).natDegree
    obtain ⟨t₁, ht₁, hdeg₁⟩ : ∃ t : Fin (r₀ + 1), p t ≠ 0 ∧ (p t).natDegree = e := by
      by_cases h0 : p t₀ = 0
      · exact ⟨Fin.last r₀, hp0, le_antisymm (hle_e _) (by simp [e, ht₀, h0])⟩
      · exact ⟨t₀, h0, ht₀.symm⟩
    have hc₁ : α t₁ (Fin.last e) ≠ 0 := by
      rw [hα_last t₁, ← hdeg₁, Polynomial.coeff_taylor_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr ht₁
    intro hq0
    have hcoeff := congrArg (fun P : K[X] ↦ P.coeff (r₀ - (t₁ : ℕ) + e)) hq0
    simp only [q, Fin.val_last, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single t₁ (fun t _ ht ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (Fin.ext (by omega)) ht) (by simp)] at hcoeff
    exact hc₁ (by simpa using hcoeff)
  have hLHS_ge : ∀ n : ℕ, PowerSeries.coeff (n + r₀) LHS = 0 := by
    intro n
    simp only [LHS, q, map_sum]
    have hswap : ∑ x : Fin (e + 1), PowerSeries.coeff (n + r₀)
        ((∑ t : Fin (r₀ + 1), Polynomial.C (α t x) * Polynomial.X ^ (r₀ - (t : ℕ) + (x : ℕ))) •
          (PowerSeries.derivative (R := K))^[x] f) =
        ∑ t : Fin (r₀ + 1), ∑ x : Fin (e + 1),
          α t x * (((n + (t : ℕ)).descFactorial x : ℕ) : K) * a (n + t) := by
      trans ∑ x : Fin (e + 1), ∑ t : Fin (r₀ + 1),
          α t x * (((n + (t : ℕ)).descFactorial x : ℕ) : K) * a (n + t)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul, map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have ht := t.isLt
        rw [mul_smul, PowerSeries.polynomial_C_smul, pow_add, mul_smul,
          PowerSeries.polynomial_X_pow_smul, PowerSeries.polynomial_X_pow_smul,
          PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
        simp only [show r₀ - (t : ℕ) ≤ n + r₀ by omega, ↓reduceIte]
        rw [show n + r₀ - (r₀ - (t : ℕ)) = n + t by omega,
          PowerSeries.coeff_X_pow_mul_iterate_derivative, PowerSeries.coeff_mk, mul_assoc]
      · exact Finset.sum_comm
    rw [hswap, ← hrec n]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    have hev := congrArg (Polynomial.eval ((n + (t : ℕ) : ℕ) : K)) (hα t)
    rw [Polynomial.taylor_eval, Polynomial.eval_finsetSum] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial] at hev
    have harg : ((n + (t : ℕ) : ℕ) : K) + -(t : K) = (n : K) := by push_cast; ring
    rw [harg] at hev
    exact hev.symm
  have hLHS_eq : LHS = (R : K⟦X⟧) := by
    ext M
    rw [Polynomial.coeff_coe]
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hM : M < r₀
    · rw [Finset.sum_eq_single M (fun m _ hm ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hm)
        (fun hmem ↦ absurd (Finset.mem_range.mpr hM) hmem)]
      simp
    · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (by have := Finset.mem_range.mp hm; omega : M < r₀) hM]
      have hsub : M - r₀ + r₀ = M := by omega
      rw [← hsub]
      exact hLHS_ge (M - r₀)
  exact ⟨e, he_le_k, q, R, hR_deg, hR_nat, hq_ne, hq_deg, hLHS_eq⟩

/-- Strict order-and-degree holonomic sequences also satisfy the inhomogeneous D-finite differential
equation bound. -/
theorem IsStrictHolonomicOfOrderDeg.exists_inhomog_ode {K : Type*} [Field K] {r k : ℕ}
    {a : ℕ → K} (h : IsStrictHolonomicOfOrderDeg r k a) :
    ∃ r' ≤ k, ∃ q : Fin (r' + 1) → K[X], ∃ R : K[X],
      R.degree < (r : WithBot ℕ) ∧ (1 ≤ r → R.natDegree ≤ r - 1) ∧
        IsDFiniteInhomogEq r' (r + k) q R (PowerSeries.mk a) :=
  h.isHolonomicOfOrderDeg.exists_inhomog_ode

/-- Differentiating a polynomial-coefficient differential operator one time increases its order by
one while preserving both the leading polynomial coefficient and the degree bound `d`. -/
private theorem differentiate_ode_step {K : Type*} [CommRing K] {m d : ℕ}
    {q : Fin (m + 1) → K[X]} (hq0 : q (Fin.last m) ≠ 0) (hqdeg : ∀ t, (q t).natDegree ≤ d)
    (f : K⟦X⟧) :
    ∃ q' : Fin (m + 2) → K[X], q' (Fin.last (m + 1)) ≠ 0 ∧ (∀ t, (q' t).natDegree ≤ d) ∧
      ∑ t : Fin (m + 2), q' t • (PowerSeries.derivative (R := K))^[t] f =
        PowerSeries.derivative (R := K)
          (∑ t : Fin (m + 1), q t • (PowerSeries.derivative (R := K))^[t] f) := by
  let q' : Fin (m + 2) → K[X] :=
    fun j ↦ Polynomial.derivative (Fin.snoc (α := fun _ ↦ K[X]) q 0 j) +
      Fin.cons (α := fun _ ↦ K[X]) 0 q j
  refine ⟨q', ?_, ?_, ?_⟩
  · have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
    simp only [q', Fin.snoc_last, Polynomial.derivative_zero, zero_add]
    rw [hlast, Fin.cons_succ]
    exact hq0
  · intro j
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1 |>.trans ?_)
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simpa using hqdeg i
    · induction j using Fin.cases with
      | zero => simp
      | succ i => simpa using hqdeg i
  · simp_rw [q', add_smul, Finset.sum_add_distrib]
    have hs1 : ∑ x : Fin (m + 2),
        Polynomial.derivative (Fin.snoc (α := fun _ ↦ K[X]) q 0 x) •
          (PowerSeries.derivative (R := K))^[x] f =
        ∑ i : Fin (m + 1), Polynomial.derivative (q i) •
          (PowerSeries.derivative (R := K))^[i] f := by
      rw [Fin.sum_univ_castSucc]
      simp
    have hs2 : ∑ x : Fin (m + 2),
        Fin.cons (α := fun _ ↦ K[X]) 0 q x • (PowerSeries.derivative (R := K))^[x] f =
        ∑ i : Fin (m + 1), q i • (PowerSeries.derivative (R := K))^[i + 1] f := by
      rw [Fin.sum_univ_succ]
      simp
    rw [hs1, hs2, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.iterate_succ_apply', PowerSeries.derivative_polynomial_smul]

/-- Iterating `differentiate_ode_step` `r` times on a differential operator. -/
private theorem differentiate_ode_iter {K : Type*} [CommRing K] :
    ∀ (r m d : ℕ) {q : Fin (m + 1) → K[X]},
      q (Fin.last m) ≠ 0 → (∀ t, (q t).natDegree ≤ d) → ∀ f : K⟦X⟧,
      ∃ q' : Fin (m + r + 1) → K[X],
        q' (Fin.last (m + r)) ≠ 0 ∧ (∀ t, (q' t).natDegree ≤ d) ∧
          ∑ t : Fin (m + r + 1), q' t • (PowerSeries.derivative (R := K))^[t] f =
            (PowerSeries.derivative (R := K))^[r]
              (∑ t : Fin (m + 1), q t • (PowerSeries.derivative (R := K))^[t] f)
  | 0, m, d, q, hq0, hqdeg, f => ⟨q, hq0, hqdeg, rfl⟩
  | r + 1, m, d, q, hq0, hqdeg, f => by
    obtain ⟨q₁, hq₁0, hq₁deg, hq₁eq⟩ := differentiate_ode_iter r m d hq0 hqdeg f
    obtain ⟨q₂, hq₂0, hq₂deg, hq₂eq⟩ := differentiate_ode_step hq₁0 hq₁deg f
    refine ⟨q₂, hq₂0, hq₂deg, ?_⟩
    exact hq₂eq.trans ((congrArg (PowerSeries.derivative (R := K)) hq₁eq).trans
      (Function.iterate_succ_apply' (PowerSeries.derivative (R := K)) r _).symm)

/-- Differentiating an inhomogeneous D-finite differential equation `r` times annihilates any
polynomial right-hand side `R` with `R.degree < r`, yielding a homogeneous D-finite differential
equation of order `r' + r` and unchanged degree bound `d`. -/
theorem IsDFiniteInhomogEq.exists_homog_ode {K : Type*} [CommRing K] {r r' d : ℕ}
    {q : Fin (r' + 1) → K[X]} {R : K[X]} {f : K⟦X⟧}
    (h : IsDFiniteInhomogEq r' d q R f) (hR : R.degree < (r : WithBot ℕ)) :
    ∃ q' : Fin (r' + r + 1) → K[X], IsDFiniteHomogEq (r' + r) d q' f := by
  obtain ⟨hq0, hqdeg, heq⟩ := h
  obtain ⟨q', hq'0, hq'deg, hq'eq⟩ := differentiate_ode_iter r r' d hq0 hqdeg f
  refine ⟨q', hq'0, hq'deg, ?_⟩
  rw [hq'eq, heq]
  by_cases hR0 : R = 0
  · simp [hR0]
  · have hlt_deg : (R.natDegree : WithBot ℕ) < (r : WithBot ℕ) := by
      rwa [← Polynomial.degree_eq_natDegree hR0]
    have hlt : R.natDegree < r := WithBot.coe_lt_coe.mp hlt_deg
    rw [PowerSeries.iterate_derivative_coe, Polynomial.iterate_derivative_eq_zero hlt,
      Polynomial.coe_zero]

/-- If `a : ℕ → K` is holonomic of order at most `r` and degree at most `k`, then its ordinary
generating series `PowerSeries.mk a` satisfies a homogeneous linear differential equation of order
at most `r + k` and polynomial degree at most `r + k`. -/
theorem IsHolonomicOfOrderDeg.exists_homog_ode {K : Type*} [Field K] {r k : ℕ} {a : ℕ → K}
    (h : IsHolonomicOfOrderDeg r k a) :
    ∃ r'' ≤ r + k, ∃ q : Fin (r'' + 1) → K[X],
      IsDFiniteHomogEq r'' (r + k) q (PowerSeries.mk a) := by
  obtain ⟨r', hr'k, q, R, hRdeg, -, hode⟩ := h.exists_inhomog_ode
  obtain ⟨q', hhom⟩ := hode.exists_homog_ode hRdeg
  exact ⟨r' + r, by omega, q', hhom⟩

/-- Helper to drop trailing zero entries from a bounded-degree family `Fin (N + 1) → M` until the
leading entry is nonzero. -/
private theorem exists_last_ne_zero_le {M : Type*} [Zero M]
    {P : ∀ N : ℕ, (Fin (N + 1) → M) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc) :
    ∀ {N : ℕ} {c : Fin (N + 1) → M}, c ≠ 0 → P N c →
      ∃ N' ≤ N, ∃ c' : Fin (N' + 1) → M, c' (Fin.last N') ≠ 0 ∧ P N' c'
  | 0, c, hc, h =>
    ⟨0, le_rfl, c, fun h0 ↦ hc (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]), h⟩
  | N + 1, c, hc, h => by
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · obtain ⟨N', hN', c', hc', hP'⟩ := exists_last_ne_zero_le hP (N := N)
        (c := fun i ↦ c i.castSucc)
        (fun h0 ↦ hc (funext (Fin.lastCases hlast fun j ↦ congrFun h0 j))) (hP N c hlast h)
      exact ⟨N', hN'.trans (Nat.le_succ N), c', hc', hP'⟩
    · exact ⟨N + 1, le_rfl, c, hlast, h⟩

/-- Shift index `k - j + i` associated with a monomial `X^j f^{(i)}` in a homogeneous ODE of order
`r` and degree bound `k`. -/
private def odeRecurrenceShift (r k : ℕ) (x : Fin (r + 1) × Fin (k + 1)) : Fin (r + k + 1) :=
  ⟨k - (x.2 : ℕ) + x.1, by omega⟩

/-- Coefficient recurrence polynomials extracted from a homogeneous ODE of order `r` and degree
bound `k`. -/
private noncomputable def odeRecurrencePoly {K : Type*} [CommRing K] {r : ℕ}
    (q : Fin (r + 1) → K[X]) (k : ℕ) (t : Fin (r + k + 1)) : K[X] :=
  ∑ x : Fin (r + 1) × Fin (k + 1) with odeRecurrenceShift r k x = t,
    Polynomial.C ((q x.1).coeff x.2) * Polynomial.taylor (t : K) (descPochhammer K x.1)

/-- Converse theorem from homogeneous D-finite differential equations to holonomic recurrences: if
`PowerSeries.mk a` satisfies a homogeneous linear differential equation of order `r` and polynomial
degree bound `k`, then `a` is holonomic of order at most `r + k` and degree at most `r`. -/
theorem IsDFiniteHomogEq.isHolonomicOfOrderDeg {K : Type*} [Field K] {r k : ℕ}
    {q : Fin (r + 1) → K[X]} {a : ℕ → K}
    (h : IsDFiniteHomogEq r k q (PowerSeries.mk a)) :
    IsHolonomicOfOrderDeg (r + k) r a := by
  classical
  obtain ⟨hq0, hqdeg, hode⟩ := h
  let p₀ : Fin (r + k + 1) → K[X] := odeRecurrencePoly q k
  have hp₀_deg : ∀ t, (p₀ t).natDegree ≤ r := by
    intro t
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ ↦ ?_
    refine Polynomial.natDegree_C_mul_le _ _ |>.trans ?_
    rw [Polynomial.natDegree_taylor, TauCeti.descPochhammer_natDegree]
    exact Nat.lt_succ_iff.mp x.1.isLt
  have hp₀_ne : p₀ ≠ 0 := by
    let j₀ : Fin (k + 1) := ⟨(q (Fin.last r)).natDegree, Nat.lt_succ_of_le (hqdeg (Fin.last r))⟩
    intro hp0_all
    have hcoeff := congrArg (fun P : K[X] ↦ P.coeff r)
      (congrFun hp0_all (odeRecurrenceShift r k (Fin.last r, j₀)))
    simp only [p₀, odeRecurrencePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Pi.zero_apply, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single (Fin.last r, j₀)] at hcoeff
    · have h1 := Polynomial.coeff_taylor_natDegree
        (r := ((odeRecurrenceShift r k (Fin.last r, j₀) : ℕ) : K)) (f := descPochhammer K r)
      rw [TauCeti.descPochhammer_natDegree, (TauCeti.monic_descPochhammer r).leadingCoeff] at h1
      rw [Fin.val_last, h1, mul_one] at hcoeff
      exact hq0 (Polynomial.leadingCoeff_eq_zero.mp hcoeff)
    · rintro x hx hne
      rw [Finset.mem_filter] at hx
      by_cases hx1 : x.1 = Fin.last r
      · refine absurd (Prod.ext hx1 (Fin.ext (show (x.2 : ℕ) = j₀ from ?_))) hne
        have h2 : k - (x.2 : ℕ) + x.1 = k - (j₀ : ℕ) + r := congrArg Fin.val hx.2
        rw [hx1, Fin.val_last] at h2
        have := x.2.isLt
        have := j₀.isLt
        omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := Polynomial.taylor _ (descPochhammer K x.1)), mul_zero]
        rw [Polynomial.natDegree_taylor, TauCeti.descPochhammer_natDegree]
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt) fun hh ↦ hx1 (Fin.ext hh)
    · simp
  have hp₀_rec : ∀ N : ℕ, ∑ t : Fin (r + k + 1), (p₀ t).eval (N : K) * a (N + t) = 0 := by
    intro N
    have hzero : PowerSeries.coeff (N + k)
        (∑ i : Fin (r + 1), q i • (PowerSeries.derivative (R := K))^[i] (PowerSeries.mk a)) = 0 :=
      by rw [hode, map_zero]
    rw [← hzero, map_sum]
    calc ∑ t : Fin (r + k + 1), (p₀ t).eval (N : K) * a (N + t)
        = ∑ t : Fin (r + k + 1), ∑ x : Fin (r + 1) × Fin (k + 1) with odeRecurrenceShift r k x = t,
            (q x.1).coeff x.2 * (((N + odeRecurrenceShift r k x : ℕ).descFactorial x.1 : ℕ) : K) *
              a (N + odeRecurrenceShift r k x) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [p₀, odeRecurrencePoly]
          rw [Polynomial.eval_finsetSum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxt : odeRecurrenceShift r k x = t := (Finset.mem_filter.mp hx).2
          rw [← hxt, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval,
            ← descPochhammer_eval_eq_descFactorial, Nat.cast_add, add_comm (N : K)]
      _ = ∑ x : Fin (r + 1) × Fin (k + 1),
            (q x.1).coeff x.2 * (((N + odeRecurrenceShift r k x : ℕ).descFactorial x.1 : ℕ) : K) *
              a (N + odeRecurrenceShift r k x) :=
          Finset.sum_fiberwise _ (odeRecurrenceShift r k) _
      _ = ∑ i : Fin (r + 1), PowerSeries.coeff (N + k)
            (q i • (PowerSeries.derivative (R := K))^[i] (PowerSeries.mk a)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (q i)
            (Nat.lt_succ_of_le (hqdeg i)), ← Fin.sum_univ_eq_sum_range, Finset.sum_smul, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := j.isLt
          rw [mul_smul, PowerSeries.polynomial_C_smul, PowerSeries.polynomial_X_pow_smul,
            PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
          simp only [show (j : ℕ) ≤ N + k by omega, ↓reduceIte]
          rw [PowerSeries.coeff_iterate_derivative_eq_descFactorial, PowerSeries.coeff_mk]
          have hsh : N + k - (j : ℕ) + (i : ℕ) = N + odeRecurrenceShift r k (i, j) := by
            simp only [odeRecurrenceShift]; omega
          rw [hsh, mul_assoc]
  obtain ⟨r', hr', p, hp0, hpdeg, hprec⟩ := exists_last_ne_zero_le
    (P := fun M (c : Fin (M + 1) → K[X]) ↦
      (∀ t, (c t).natDegree ≤ r) ∧ ∀ N : ℕ, ∑ t : Fin (M + 1), (c t).eval (N : K) * a (N + t) = 0)
    (fun M c hlast ⟨hd, hr⟩ ↦ ⟨fun i ↦ hd i.castSucc,
      fun N ↦ by simpa [Fin.sum_univ_castSucc, hlast] using hr N⟩)
    hp₀_ne ⟨hp₀_deg, hp₀_rec⟩
  exact ⟨r', hr', p, hp0, hpdeg, hprec⟩

/-- Over a characteristic-zero field, the coefficients of any power series satisfying a homogeneous
D-finite differential equation form a strict holonomic sequence (after shifting past leading
polynomial roots). -/
theorem IsDFiniteHomogEq.isStrictHolonomicSeq {K : Type*} [Field K] [CharZero K] {r k : ℕ}
    {q : Fin (r + 1) → K[X]} {a : ℕ → K}
    (h : IsDFiniteHomogEq r k q (PowerSeries.mk a)) :
    IsStrictHolonomicSeq a :=
  isStrictHolonomicSeq_iff_isHolonomicSeq.mpr
    h.isHolonomicOfOrderDeg.isHolonomicOfOrder.isHolonomicSeq

end Papers.arxiv_2201_08035
