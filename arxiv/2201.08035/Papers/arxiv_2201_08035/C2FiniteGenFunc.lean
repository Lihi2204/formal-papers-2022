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

public import PaperLib.Algebra.LinearRecurrence.Closure
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Rescale

import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# $C^2$-Finite Sequences and $DC$-Finite Generating Functions

This module formalizes the definitions, canonical examples, and forward generating-function
correspondence for $C^2$-finite sequences and $DC$-finite (differentiably composite finite) formal
power series over commutative rings and characteristic-zero fields under standard Lean axioms.
The converse direction from homogeneous $DC$-finite differential-dilation equations to $C^2$-finite
sequences is formalized in `Papers.arxiv_2201_08035.C2FiniteConverse`.

A sequence $(a_n)_{n \ge 0}$ over a commutative ring $K$ is $C^2$-finite of order $r$ if it
satisfies a linear recurrence $\sum_{i=0}^r C_i(n) a_{n+i} = 0$ whose coefficients $C_i$ are
$C$-finite and whose leading coefficient $C_r(n)$ vanishes nowhere on $\mathbb{N}$. When each $C_i$
has exponential-polynomial degree at most $k$ over nonzero roots $S$, the generating series
$f(X) = \sum_{n \ge 0} a_n X^n \in K\llbracket X\rrbracket$ satisfies an inhomogeneous $DC$-finite
equation of order $\le k$, polynomial degree $\le r + k$, and RHS degree $< r$ in the dilated
derivatives $f^{(j)}(\alpha X) := \frac{d^j}{dX^j}(f(\alpha X))$, hence a homogeneous $DC$-finite
equation of order and degree $\le r + k$.

## Main declarations

* `Papers.arxiv_2201_08035.IsC2FiniteRecurrence`, `Papers.arxiv_2201_08035.IsC2FiniteOfOrder`,
  `Papers.arxiv_2201_08035.IsC2FiniteSeq`, `Papers.arxiv_2201_08035.IsWeakC2Recurrence`,
  `Papers.arxiv_2201_08035.IsWeakC2Recurrence.exists_isC2FiniteOfOrder_of_finite_zeros`.
* `Papers.arxiv_2201_08035.fibonomialProdSeq`, `Papers.arxiv_2201_08035.c2PowTwoSeq`,
  `Papers.arxiv_2201_08035.c2FibCoeffSeq`, `Papers.arxiv_2201_08035.twoPowSqSeq`,
  `Papers.arxiv_2201_08035.fibonomialProdSeq_cubic_rec`,
  `Papers.arxiv_2201_08035.isC2FiniteOfOrder_one_twoPowSqSeq`,
  `Papers.arxiv_2201_08035.isC2FiniteSeq_twoPowSqSeq`,
  `Papers.arxiv_2201_08035.isC2FiniteOfOrderDeg_twoPowSqSeq`.
* `Papers.arxiv_2201_08035.IsExpPolyOfDeg`, `Papers.arxiv_2201_08035.IsPureCFiniteOfDeg`,
  `Papers.arxiv_2201_08035.IsC2FiniteOfOrderDeg`,
  `Papers.arxiv_2201_08035.IsC2FiniteOfOrderDegAlgClosed`,
  `Papers.arxiv_2201_08035.dilatedDeriv`, `Papers.arxiv_2201_08035.IsDCFiniteInhomogEq`,
  `Papers.arxiv_2201_08035.IsDCFiniteHomogEq`.
* `Papers.arxiv_2201_08035.exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDeg`,
  `Papers.arxiv_2201_08035.exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDegAlgClosed`,
  `Papers.arxiv_2201_08035.exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDeg`,
  `Papers.arxiv_2201_08035.exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDegAlgClosed`,
  `Papers.arxiv_2201_08035.genFunc_eq_of_binet_rec`,
  `Papers.arxiv_2201_08035.homog_diff_eq_of_binet_rec`,
  `Papers.arxiv_2201_08035.genFunc_eq_of_succ_mul_two_pow_rec`,
  `Papers.arxiv_2201_08035.genFunc_eq_of_add_two_pow_rec`.

## Source correspondence

* Section 1 Figure `\label{fig:paper_structure}` (lines 95–104): `twoPowSqSeq`,
  `isC2FiniteOfOrder_one_twoPowSqSeq`, `isC2FiniteSeq_twoPowSqSeq`,
  `isC2FiniteOfOrderDeg_twoPowSqSeq`.
* Section `\label{sec:C2}`, Item 1 (Ansatz, lines 1633–1641): `IsC2FiniteRecurrence`,
  `IsC2FiniteOfOrder`, `IsC2FiniteSeq`, `isC2FiniteOfOrder_iff_exists_recurrence`,
  `IsC2FiniteRecurrence.eq_of_eq_on_lt`.
* Section `\label{sec:C2}`, Item 2 (Examples 1–3, lines 1642–1673): `fibonomialProdSeq`,
  `isC2FiniteOfOrder_one_fibonomialProdSeq`, `fibonomialProdSeq_cubic_rec`, `c2PowTwoSeq`,
  `isC2FiniteOfOrder_two_c2PowTwoSeq`, `c2FibCoeffSeq`, `isC2FiniteOfOrder_two_c2FibCoeffSeq`.
* Section `\label{sec:C2}`, Item 4 (Definitions & Notation, lines 1713–1760): `IsExpPolyOfDeg`,
  `IsPureCFiniteOfDeg`, `isPureCFiniteOfDeg_iff_exists_isExpPolyOfDeg`, `IsC2FiniteOfOrderDeg`,
  `IsC2FiniteOfOrderDegAlgClosed`, `dilatedDeriv`, `IsDCFiniteInhomogEq`, `IsDCFiniteHomogEq`.
* Theorem `\label{GenC2}` & Equation `\label{diffcom}` (lines 1733–1818):
  `exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDeg`,
  `exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDegAlgClosed`.
* Section `\label{sec:C2}`, Item 4 Worked Examples (lines 1823–1880, 1905–1912):
  `genFunc_eq_of_binet_rec`, `homog_diff_eq_of_binet_rec`, `genFunc_eq_of_succ_mul_two_pow_rec`,
  `genFunc_eq_of_add_two_pow_rec`.
* Corollary following `\label{GenC2}` (lines 1893–1903):
  `exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDeg`,
  `exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDegAlgClosed`.
-/

public section

open Polynomial
open scoped BigOperators PowerSeries

namespace Papers.arxiv_2201_08035

/-! ### Part 1: $C^2$-finite recurrences, order padding, uniqueness, and finite-zero shifts -/

section C2Defs

variable {K : Type*} [CommRing K]

/-- A sequence `a : ℕ → K` satisfies a $C^2$-finite recurrence of exact order `r` with coefficient
family `C : Fin (r + 1) → ℕ → K` if every `C i` is $C$-finite, the leading coefficient
`C (Fin.last r)` vanishes nowhere on `ℕ`, and `∑ i, C i n * a (n + i) = 0` for all `n : ℕ`. -/
def IsC2FiniteRecurrence (r : ℕ) (C : Fin (r + 1) → ℕ → K) (a : ℕ → K) : Prop :=
  (∀ i, LinearRecurrence.IsCFinite (C i)) ∧ (∀ n : ℕ, C (Fin.last r) n ≠ 0) ∧
    ∀ n : ℕ, ∑ i : Fin (r + 1), C i n * a (n + i) = 0

theorem isC2FiniteRecurrence_def (r : ℕ) (C : Fin (r + 1) → ℕ → K) (a : ℕ → K) :
    IsC2FiniteRecurrence r C a ↔ (∀ i, LinearRecurrence.IsCFinite (C i)) ∧
      (∀ n : ℕ, C (Fin.last r) n ≠ 0) ∧ ∀ n : ℕ, ∑ i : Fin (r + 1), C i n * a (n + i) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isC2FiniteRecurrence_iff (r : ℕ) (C : Fin (r + 1) → ℕ → K) (a : ℕ → K) :
    IsC2FiniteRecurrence r C a ↔ (∀ i, LinearRecurrence.IsCFinite (C i)) ∧
      (∀ n : ℕ, C (Fin.last r) n ≠ 0) ∧ ∀ n : ℕ, ∑ i : Fin (r + 1), C i n * a (n + i) = 0 :=
  Iff.rfl

/-- A sequence `a : ℕ → K` is $C^2$-finite of order (at most) `r` if it satisfies a $C^2$-finite
recurrence of some order `r' ≤ r`. By `isC2FiniteOfOrder_iff_exists_recurrence`, this is equivalent
to satisfying a $C^2$-finite recurrence of exact order `r`. -/
def IsC2FiniteOfOrder (r : ℕ) (a : ℕ → K) : Prop :=
  ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K, IsC2FiniteRecurrence r' C a

theorem isC2FiniteOfOrder_def (r : ℕ) (a : ℕ → K) :
    IsC2FiniteOfOrder r a ↔ ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K, IsC2FiniteRecurrence r' C a :=
  Iff.rfl

@[simp, grind =]
theorem isC2FiniteOfOrder_iff (r : ℕ) (a : ℕ → K) :
    IsC2FiniteOfOrder r a ↔ ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K, IsC2FiniteRecurrence r' C a :=
  Iff.rfl

/-- A sequence `a : ℕ → K` is $C^2$-finite if it is $C^2$-finite of some order `r : ℕ`. -/
def IsC2FiniteSeq (a : ℕ → K) : Prop := ∃ r : ℕ, IsC2FiniteOfOrder r a

theorem isC2FiniteSeq_def (a : ℕ → K) : IsC2FiniteSeq a ↔ ∃ r : ℕ, IsC2FiniteOfOrder r a := Iff.rfl

@[simp, grind =]
theorem isC2FiniteSeq_iff (a : ℕ → K) : IsC2FiniteSeq a ↔ ∃ r : ℕ, IsC2FiniteOfOrder r a := Iff.rfl

/-- Monotonicity of `IsC2FiniteOfOrder` in the order bound. -/
theorem IsC2FiniteOfOrder.mono {r₁ r₂ : ℕ} {a : ℕ → K} (h : r₁ ≤ r₂)
    (ha : IsC2FiniteOfOrder r₁ a) : IsC2FiniteOfOrder r₂ a :=
  let ⟨r', hr', C, hC⟩ := ha; ⟨r', hr'.trans h, C, hC⟩

/-- Every sequence satisfying `IsC2FiniteRecurrence r C a` has order `r` and is $C^2$-finite. -/
theorem IsC2FiniteRecurrence.isC2FiniteOfOrder {r : ℕ} {C : Fin (r + 1) → ℕ → K} {a : ℕ → K}
    (h : IsC2FiniteRecurrence r C a) : IsC2FiniteOfOrder r a := ⟨r, le_rfl, C, h⟩

/-- Every sequence of bounded $C^2$-finite order `r` is $C^2$-finite. -/
theorem IsC2FiniteOfOrder.isC2FiniteSeq {r : ℕ} {a : ℕ → K} (h : IsC2FiniteOfOrder r a) :
    IsC2FiniteSeq a := ⟨r, h⟩

private def padC2Coeffs {r' : ℕ} (d : ℕ) (C : Fin (r' + 1) → ℕ → K) :
    Fin (d + (r' + 1)) → ℕ → K :=
  Fin.append (fun _ _ ↦ 0) (fun i n ↦ C i (n + d))

private theorem isC2FiniteRecurrence_pad_add (d : ℕ) {r' : ℕ}
    {C : Fin (r' + 1) → ℕ → K} {a : ℕ → K} (hcf : ∀ i, LinearRecurrence.IsCFinite (C i))
    (hne : ∀ n : ℕ, C (Fin.last r') (n + d) ≠ 0)
    (hrec : ∀ n : ℕ, ∑ i : Fin (r' + 1), C i n * a (n + i) = 0) :
    ∃ C' : Fin (r' + d + 1) → ℕ → K, IsC2FiniteRecurrence (r' + d) C' a := by
  have hdr : d + (r' + 1) = r' + d + 1 := by omega
  let C₀ : Fin (d + (r' + 1)) → ℕ → K := padC2Coeffs d C
  refine ⟨fun j ↦ C₀ (j.cast hdr.symm), fun j ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · change LinearRecurrence.IsCFinite (C₀ (j.cast hdr.symm))
    refine Fin.addCases (m := d) (n := r' + 1) (fun i ↦ ?_) (fun i ↦ ?_) (j.cast hdr.symm)
    · simp only [C₀, padC2Coeffs, Fin.append_left]; exact LinearRecurrence.IsCFinite.zero
    · simp only [C₀, padC2Coeffs, Fin.append_right]; exact (hcf i).shift d
  · change C₀ ((Fin.last (r' + d)).cast hdr.symm) n ≠ 0
    have hlast : (Fin.last (r' + d)).cast hdr.symm = Fin.natAdd d (Fin.last r') := by ext; simp
    rw [hlast]; simp only [C₀, padC2Coeffs, Fin.append_right]; exact hne n
  · have hsum : ∑ j : Fin (r' + d + 1), C₀ (j.cast hdr.symm) n * a (n + j) =
        ∑ j : Fin (d + (r' + 1)), C₀ j n * a (n + j) :=
      Finset.sum_bij (fun j _ ↦ j.cast hdr.symm) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨k.cast hdr, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ by simp)
    rw [hsum, Fin.sum_univ_add,
      Finset.sum_eq_zero (fun i _ ↦ by simp [C₀, padC2Coeffs]), zero_add]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hrec (n + d))
    simp only [C₀, padC2Coeffs, Fin.append_right, Fin.val_natAdd]
    exact congrArg (C i (n + d) * a ·) (by omega)

private theorem isC2FiniteRecurrence_pad {r' r : ℕ} (hr : r' ≤ r)
    {C : Fin (r' + 1) → ℕ → K} {a : ℕ → K} (hC : IsC2FiniteRecurrence r' C a) :
    ∃ C' : Fin (r + 1) → ℕ → K, IsC2FiniteRecurrence r C' a := by
  obtain ⟨d, rfl⟩ : ∃ d, r = r' + d := ⟨r - r', (Nat.add_sub_of_le hr).symm⟩
  exact isC2FiniteRecurrence_pad_add d hC.1 (fun n ↦ hC.2.1 (n + d)) hC.2.2

/-- `IsC2FiniteOfOrder r a` holds iff `a` satisfies a $C^2$-finite recurrence of exact order `r`. -/
theorem isC2FiniteOfOrder_iff_exists_recurrence (r : ℕ) (a : ℕ → K) :
    IsC2FiniteOfOrder r a ↔ ∃ C : Fin (r + 1) → ℕ → K, IsC2FiniteRecurrence r C a :=
  ⟨fun ⟨_, hr', _, hC⟩ ↦ isC2FiniteRecurrence_pad hr' hC, fun ⟨C, hC⟩ ↦ ⟨r, le_rfl, C, hC⟩⟩

/-- A weak (nontrivial) $C$-finite recurrence of order `r` for `a : ℕ → K` requires each `C i` to
be $C$-finite and the leading coefficient sequence `C (Fin.last r)` to be nonzero as a function on
`ℕ` (rather than nonvanishing at every index `n`). -/
def IsWeakC2Recurrence (r : ℕ) (C : Fin (r + 1) → ℕ → K) (a : ℕ → K) : Prop :=
  (∀ i, LinearRecurrence.IsCFinite (C i)) ∧ C (Fin.last r) ≠ 0 ∧
    ∀ n : ℕ, ∑ i : Fin (r + 1), C i n * a (n + i) = 0

theorem isWeakC2Recurrence_def (r : ℕ) (C : Fin (r + 1) → ℕ → K) (a : ℕ → K) :
    IsWeakC2Recurrence r C a ↔ (∀ i, LinearRecurrence.IsCFinite (C i)) ∧
      C (Fin.last r) ≠ 0 ∧ ∀ n : ℕ, ∑ i : Fin (r + 1), C i n * a (n + i) = 0 := Iff.rfl

@[simp, grind =]
theorem isWeakC2Recurrence_iff (r : ℕ) (C : Fin (r + 1) → ℕ → K) (a : ℕ → K) :
    IsWeakC2Recurrence r C a ↔ (∀ i, LinearRecurrence.IsCFinite (C i)) ∧
      C (Fin.last r) ≠ 0 ∧ ∀ n : ℕ, ∑ i : Fin (r + 1), C i n * a (n + i) = 0 := Iff.rfl

/-- Every genuine $C^2$-finite recurrence is also a weak $C^2$-finite recurrence. -/
theorem IsC2FiniteRecurrence.isWeakC2Recurrence {r : ℕ} {C : Fin (r + 1) → ℕ → K} {a : ℕ → K}
    (h : IsC2FiniteRecurrence r C a) : IsWeakC2Recurrence r C a :=
  ⟨h.1, fun h0 ↦ h.2.1 0 (congrFun h0 0), h.2.2⟩

/-- **Finite-zero shift lemma.** If `a : ℕ → K` satisfies a weak $C^2$-finite recurrence of order
`r` whose leading coefficient `C (Fin.last r)` vanishes at only finitely many natural numbers, then
shifting past the largest zero yields `IsC2FiniteOfOrder (r + N₀) a` for some `N₀ : ℕ`. -/
theorem IsWeakC2Recurrence.exists_isC2FiniteOfOrder_of_finite_zeros {r : ℕ}
    {C : Fin (r + 1) → ℕ → K} {a : ℕ → K} (hw : IsWeakC2Recurrence r C a)
    (hfin : {n : ℕ | C (Fin.last r) n = 0}.Finite) :
    ∃ N₀ : ℕ, IsC2FiniteOfOrder (r + N₀) a := by
  obtain ⟨hcf, _, hrec⟩ := hw
  let N₀ : ℕ := hfin.toFinset.sup id + 1
  have hne : ∀ n : ℕ, C (Fin.last r) (n + N₀) ≠ 0 := fun n hz ↦ by
    have hle : n + N₀ ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hz)
    omega
  exact ⟨N₀, (isC2FiniteOfOrder_iff_exists_recurrence (r + N₀) a).mpr
    (isC2FiniteRecurrence_pad_add N₀ hcf hne hrec)⟩

end C2Defs

section UniqueDetermination

variable {K : Type*} [CommRing K] [NoZeroDivisors K]

/-- Over a commutative domain `K`, a $C^2$-finite recurrence of order `r` uniquely determines a
solution sequence from its first `r` initial values `a 0, …, a (r - 1)`. -/
theorem IsC2FiniteRecurrence.eq_of_eq_on_lt {r : ℕ} {C : Fin (r + 1) → ℕ → K} {a b : ℕ → K}
    (ha : IsC2FiniteRecurrence r C a) (hb : IsC2FiniteRecurrence r C b)
    (hinit : ∀ i < r, a i = b i) : a = b := by
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < r
    · exact hinit m hm
    · set n := m - r; rw [show m = n + r by omega]
      have ha_n := ha.2.2 n; have hb_n := hb.2.2 n
      rw [Fin.sum_univ_castSucc, Fin.val_last] at ha_n hb_n
      have hsum_eq : ∑ i : Fin r, C i.castSucc n * a (n + (i.castSucc : ℕ)) =
          ∑ i : Fin r, C i.castSucc n * b (n + (i.castSucc : ℕ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc, ih _ (by have := i.isLt; omega)]
      have hdiff : C (Fin.last r) n * (a (n + r) - b (n + r)) = 0 := by
        linear_combination ha_n - hb_n - hsum_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (ha.2.1 n))

end UniqueDetermination

/-! ### Part 2: Worked $C^2$-finite sequence examples and Israel–Somos cubic recurrence -/

section Examples32

/-- The Fibonomial product sequence (OEIS A003266), defined recursively over any semiring `R` by
`a 0 = 1` and `a (n + 1) = F_{n + 2} * a n`. -/
def fibonomialProdSeq (R : Type*) [Semiring R] : ℕ → R
  | 0 => 1
  | n + 1 => (Nat.fib (n + 2) : R) * fibonomialProdSeq R n

@[simp, grind =]
theorem fibonomialProdSeq_zero (R : Type*) [Semiring R] : fibonomialProdSeq R 0 = 1 := by rfl

@[simp, grind =]
theorem fibonomialProdSeq_succ (R : Type*) [Semiring R] (n : ℕ) :
    fibonomialProdSeq R (n + 1) = (Nat.fib (n + 2) : R) * fibonomialProdSeq R n := by rfl

/-- Over `ℕ`, every term of `fibonomialProdSeq ℕ` is strictly positive because `F_{n+2} ≥ 1`. -/
theorem fibonomialProdSeq_nat_pos (n : ℕ) : 0 < fibonomialProdSeq ℕ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fibonomialProdSeq_succ, Nat.cast_id]; exact Nat.mul_pos (Nat.fib_pos.mpr (by omega)) ih

/-- Over a characteristic-zero semiring `R`, `fibonomialProdSeq R n` vanishes nowhere on `ℕ`. -/
theorem fibonomialProdSeq_ne_zero (R : Type*) [Semiring R] [CharZero R] (n : ℕ) :
    fibonomialProdSeq R n ≠ 0 := by
  have hcast : fibonomialProdSeq R n = (fibonomialProdSeq ℕ n : R) := by
    induction n with | zero => simp | succ n ih => simp [ih]
  exact hcast ▸ Nat.cast_ne_zero.mpr (fibonomialProdSeq_nat_pos n).ne'

/-- **Israel–Somos cubic nonlinear recurrence for A003266.** Over any commutative ring `R`,
`a_n a_{n+1} a_{n+3} - a_n a_{n+2}^2 - a_{n+2} a_{n+1}^2 = 0` holds for every `n : ℕ`, where
`a = fibonomialProdSeq R`. -/
theorem fibonomialProdSeq_cubic_rec (R : Type*) [CommRing R] (n : ℕ) :
    let a := fibonomialProdSeq R
    a n * a (n + 1) * a (n + 3) - a n * a (n + 2) ^ 2 - a (n + 2) * a (n + 1) ^ 2 = 0 := by
  dsimp only
  have h1 : fibonomialProdSeq R (n + 1) = (Nat.fib (n + 2) : R) * fibonomialProdSeq R n := rfl
  have h2 : fibonomialProdSeq R (n + 2) =
      (Nat.fib (n + 3) : R) * ((Nat.fib (n + 2) : R) * fibonomialProdSeq R n) := rfl
  have h3 : fibonomialProdSeq R (n + 3) = (Nat.fib (n + 4) : R) *
      ((Nat.fib (n + 3) : R) * ((Nat.fib (n + 2) : R) * fibonomialProdSeq R n)) := rfl
  have hfib : (Nat.fib (n + 4) : R) = (Nat.fib (n + 2) : R) + (Nat.fib (n + 3) : R) := by
    rw [show n + 4 = (n + 2) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
  rw [h3, h2, h1, hfib]; ring

private theorem isCFinite_nat_fib (R : Type*) [CommRing R] :
    LinearRecurrence.IsCFinite (fun n : ℕ ↦ (Nat.fib n : R)) :=
  LinearRecurrence.IsSolution.isCFinite (E := ⟨2, ![1, 1]⟩) fun n ↦ by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, add_zero, one_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_one, Nat.fib_add_two, Nat.cast_add]

private theorem isCFinite_pow (R : Type*) [CommRing R] (c : R) :
    LinearRecurrence.IsCFinite (fun n : ℕ ↦ c ^ n) :=
  LinearRecurrence.IsSolution.isCFinite (E := ⟨1, ![c]⟩) fun _ ↦ by simp [pow_succ, mul_comm]

/-- Over any nontrivial commutative ring `R`, `fibonomialProdSeq R` is $C^2$-finite of order `1`,
witnessed by the recurrence `-F_{n+2} a_n + 1 * a_{n+1} = 0`. -/
theorem isC2FiniteOfOrder_one_fibonomialProdSeq (R : Type*) [CommRing R] [Nontrivial R] :
    IsC2FiniteOfOrder 1 (fibonomialProdSeq R) := by
  refine ⟨1, le_rfl, ![-(fun n ↦ (Nat.fib (n + 2) : R)), 1], fun i ↦ ?_, fun _ ↦ one_ne_zero,
      fun n ↦ ?_⟩
  · fin_cases i
    · change LinearRecurrence.IsCFinite (-(fun n ↦ (Nat.fib (n + 2) : R)))
      exact ((isCFinite_nat_fib R).shift 2).neg
    · exact LinearRecurrence.IsCFinite.one
  · rw [Fin.sum_univ_two]
    change -(Nat.fib (n + 2) : R) * fibonomialProdSeq R (n + 0) +
      1 * fibonomialProdSeq R (n + 1) = 0
    rw [add_zero, fibonomialProdSeq_succ]; ring

/-- Sequence defined recursively over any semiring `R` by `a 0 = 1`, `a 1 = 1`, and
`a (n + 2) = a (n + 1) + 2 ^ n * a n`. -/
def c2PowTwoSeq (R : Type*) [Semiring R] : ℕ → R
  | 0 => 1
  | 1 => 1
  | n + 2 => c2PowTwoSeq R (n + 1) + (2 : R) ^ n * c2PowTwoSeq R n

@[simp, grind =]
theorem c2PowTwoSeq_zero (R : Type*) [Semiring R] : c2PowTwoSeq R 0 = 1 := by rfl

@[simp, grind =]
theorem c2PowTwoSeq_one (R : Type*) [Semiring R] : c2PowTwoSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem c2PowTwoSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    c2PowTwoSeq R (n + 2) = c2PowTwoSeq R (n + 1) + (2 : R) ^ n * c2PowTwoSeq R n := by rfl

/-- Over any nontrivial commutative ring `R`, `c2PowTwoSeq R` is $C^2$-finite of order `2`. -/
theorem isC2FiniteOfOrder_two_c2PowTwoSeq (R : Type*) [CommRing R] [Nontrivial R] :
    IsC2FiniteOfOrder 2 (c2PowTwoSeq R) := by
  refine ⟨2, le_rfl, ![-(fun n ↦ (2 : R) ^ n), fun _ ↦ -1, 1], fun i ↦ ?_, fun _ ↦ one_ne_zero,
      fun n ↦ ?_⟩
  · fin_cases i <;> [exact (isCFinite_pow R 2).neg; exact .const (-1); exact .one]
  · rw [Fin.sum_univ_three]
    change -(2 : R) ^ n * c2PowTwoSeq R (n + 0) +
      (-1 : R) * c2PowTwoSeq R (n + 1) + 1 * c2PowTwoSeq R (n + 2) = 0
    rw [add_zero, c2PowTwoSeq_add_two]; ring

/-- Sequence defined recursively over any semiring `R` by `a 0 = 1`, `a 1 = 1`, and
`a (n + 2) = F_{n + 1} * a (n + 1) + F_n * a n`. -/
def c2FibCoeffSeq (R : Type*) [Semiring R] : ℕ → R
  | 0 => 1
  | 1 => 1
  | n + 2 => (Nat.fib (n + 1) : R) * c2FibCoeffSeq R (n + 1) +
      (Nat.fib n : R) * c2FibCoeffSeq R n

@[simp, grind =]
theorem c2FibCoeffSeq_zero (R : Type*) [Semiring R] : c2FibCoeffSeq R 0 = 1 := by rfl

@[simp, grind =]
theorem c2FibCoeffSeq_one (R : Type*) [Semiring R] : c2FibCoeffSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem c2FibCoeffSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    c2FibCoeffSeq R (n + 2) = (Nat.fib (n + 1) : R) * c2FibCoeffSeq R (n + 1) +
      (Nat.fib n : R) * c2FibCoeffSeq R n := by rfl

/-- Over any nontrivial commutative ring `R`, `c2FibCoeffSeq R` is $C^2$-finite of order `2`. -/
theorem isC2FiniteOfOrder_two_c2FibCoeffSeq (R : Type*) [CommRing R] [Nontrivial R] :
    IsC2FiniteOfOrder 2 (c2FibCoeffSeq R) := by
  refine ⟨2, le_rfl, ![-(fun n ↦ (Nat.fib n : R)), -(fun n ↦ (Nat.fib (n + 1) : R)), 1],
      fun i ↦ ?_, fun _ ↦ one_ne_zero, fun n ↦ ?_⟩
  · fin_cases i <;>
      [exact (isCFinite_nat_fib R).neg; exact ((isCFinite_nat_fib R).shift 1).neg; exact .one]
  · rw [Fin.sum_univ_three]
    change -(Nat.fib n : R) * c2FibCoeffSeq R (n + 0) +
      -(Nat.fib (n + 1) : R) * c2FibCoeffSeq R (n + 1) + 1 * c2FibCoeffSeq R (n + 2) = 0
    rw [add_zero, c2FibCoeffSeq_add_two]; ring

/-- The quadratic-exponential sequence $a_n = 2^{n^2}$ over any semiring `R`. -/
def twoPowSqSeq (R : Type*) [Semiring R] (n : ℕ) : R := (2 : R) ^ (n ^ 2)

/-- Definitional unfolding of `twoPowSqSeq`. -/
theorem twoPowSqSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    twoPowSqSeq R n = (2 : R) ^ (n ^ 2) := by rfl

/-- Evaluation of `twoPowSqSeq` at index `n`. -/
@[simp, grind =]
theorem twoPowSqSeq_apply (R : Type*) [Semiring R] (n : ℕ) :
    twoPowSqSeq R n = (2 : R) ^ (n ^ 2) := by rfl

private theorem twoPowSqSeq_succ (R : Type*) [Semiring R] (n : ℕ) :
    twoPowSqSeq R (n + 1) = (2 : R) * (4 : R) ^ n * twoPowSqSeq R n := by
  simp only [twoPowSqSeq_apply]
  have hexp : (n + 1) ^ 2 = 1 + 2 * n + n ^ 2 := by ring
  have h4 : (4 : R) ^ n = (2 : R) ^ (2 * n) := by
    rw [pow_mul, show (2 : R) ^ 2 = 4 by norm_num]
  rw [hexp, pow_add, pow_add, pow_one, h4]

/-- Over any nontrivial commutative ring `K`, `twoPowSqSeq K` is $C^2$-finite of order `1`,
satisfying `-2 * 4^n * a_n + 1 * a_{n+1} = 0`. -/
theorem isC2FiniteOfOrder_one_twoPowSqSeq (K : Type*) [CommRing K] [Nontrivial K] :
    IsC2FiniteOfOrder 1 (twoPowSqSeq K) := by
  refine ⟨1, le_rfl, ![fun n ↦ -(2 : K) * (4 : K) ^ n, 1], fun i ↦ ?_, fun _ ↦ one_ne_zero,
      fun n ↦ ?_⟩
  · fin_cases i
    · change LinearRecurrence.IsCFinite (fun n ↦ -(2 : K) * (4 : K) ^ n)
      simpa only [Pi.smul_def, smul_eq_mul] using (isCFinite_pow K (4 : K)).smul (-(2 : K))
    · exact LinearRecurrence.IsCFinite.one
  · rw [Fin.sum_univ_two]
    change -(2 : K) * (4 : K) ^ n * twoPowSqSeq K (n + 0) + 1 * twoPowSqSeq K (n + 1) = 0
    rw [add_zero, twoPowSqSeq_succ]; ring

/-- Over any nontrivial commutative ring `K`, `twoPowSqSeq K` is $C^2$-finite. -/
theorem isC2FiniteSeq_twoPowSqSeq (K : Type*) [CommRing K] [Nontrivial K] :
    IsC2FiniteSeq (twoPowSqSeq K) :=
  (isC2FiniteOfOrder_one_twoPowSqSeq K).isC2FiniteSeq

end Examples32

/-! ### Part 3: Exponential-polynomial degree, dilated derivatives, and $DC$-finite equations -/

section ExpPolyAndDCDefs

section CommRing

variable {K : Type*} [CommRing K]

/-- A sequence `c : ℕ → K` is an exponential polynomial of degree at most `k` over a finite set `S`
of nonzero bases if `c n = ∑ α ∈ S, (p α).eval (n : K) * α ^ n` for some polynomials `p α : K[X]`
with `(p α).natDegree ≤ k` for every `α ∈ S`. -/
def IsExpPolyOfDeg (k : ℕ) (S : Finset K) (c : ℕ → K) : Prop :=
  (∀ α ∈ S, α ≠ 0) ∧ ∃ p : K → K[X], (∀ α ∈ S, (p α).natDegree ≤ k) ∧
    ∀ n : ℕ, c n = ∑ α ∈ S, (p α).eval (n : K) * α ^ n

theorem isExpPolyOfDeg_def (k : ℕ) (S : Finset K) (c : ℕ → K) :
    IsExpPolyOfDeg k S c ↔ (∀ α ∈ S, α ≠ 0) ∧ ∃ p : K → K[X],
      (∀ α ∈ S, (p α).natDegree ≤ k) ∧ ∀ n : ℕ, c n = ∑ α ∈ S, (p α).eval (n : K) * α ^ n :=
  Iff.rfl

@[simp, grind =]
theorem isExpPolyOfDeg_iff (k : ℕ) (S : Finset K) (c : ℕ → K) :
    IsExpPolyOfDeg k S c ↔ (∀ α ∈ S, α ≠ 0) ∧ ∃ p : K → K[X],
      (∀ α ∈ S, (p α).natDegree ≤ k) ∧ ∀ n : ℕ, c n = ∑ α ∈ S, (p α).eval (n : K) * α ^ n :=
  Iff.rfl

/-- Monotonicity of `IsExpPolyOfDeg` in both the degree bound `k` and the nonzero base set `S`. -/
theorem IsExpPolyOfDeg.mono {k₁ k₂ : ℕ} {S₁ S₂ : Finset K} {c : ℕ → K}
    (hk : k₁ ≤ k₂) (hS : S₁ ⊆ S₂) (hS₂ : ∀ α ∈ S₂, α ≠ 0) (hc : IsExpPolyOfDeg k₁ S₁ c) :
    IsExpPolyOfDeg k₂ S₂ c := by
  classical
  obtain ⟨_, p, hp, hceq⟩ := hc
  refine ⟨hS₂, fun α ↦ if α ∈ S₁ then p α else 0, fun α _ ↦ ?_, fun n ↦ ?_⟩
  · dsimp only; split_ifs with hα <;> [exact (hp α hα).trans hk; simp]
  · rw [hceq n, ← Finset.sum_subset hS (fun α _ hα ↦ by simp [hα])]
    exact Finset.sum_congr rfl fun α hα ↦ by simp [hα]

/-- Every exponential polynomial over `K` is a $C$-finite sequence. -/
theorem IsExpPolyOfDeg.isCFinite {k : ℕ} {S : Finset K} {c : ℕ → K}
    (hc : IsExpPolyOfDeg k S c) : LinearRecurrence.IsCFinite c := by
  obtain ⟨_, p, _, hceq⟩ := hc
  have hmem : c ∈ LinearRecurrence.cFiniteSubalgebra K := by
    rw [show c = ∑ α ∈ S, (fun n : ℕ ↦ (p α).eval (n : K)) * (fun n : ℕ ↦ α ^ n) by
      ext n; simp [hceq n, Finset.sum_apply]]
    exact Subalgebra.sum_mem _ fun α _ ↦ Subalgebra.mul_mem _
      (LinearRecurrence.mem_cFiniteSubalgebra_iff.mpr (.eval_poly (p α)))
      (LinearRecurrence.mem_cFiniteSubalgebra_iff.mpr (isCFinite_pow K α))
  exact LinearRecurrence.mem_cFiniteSubalgebra_iff.mp hmem

/-- A sequence `a : ℕ → K` is $C^2$-finite of order `r` and degree `k` over a finite set `S` of
nonzero characteristic roots if it satisfies a recurrence of some order `r' ≤ r` whose coefficients
`C i` satisfy `IsExpPolyOfDeg k S (C i)` and whose leading coefficient vanishes nowhere on `ℕ`. -/
def IsC2FiniteOfOrderDeg (r k : ℕ) (S : Finset K) (a : ℕ → K) : Prop :=
  ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K, (∀ i, IsExpPolyOfDeg k S (C i)) ∧
    (∀ n : ℕ, C (Fin.last r') n ≠ 0) ∧ ∀ n : ℕ, ∑ i : Fin (r' + 1), C i n * a (n + i) = 0

theorem isC2FiniteOfOrderDeg_def (r k : ℕ) (S : Finset K) (a : ℕ → K) :
    IsC2FiniteOfOrderDeg r k S a ↔ ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K,
      (∀ i, IsExpPolyOfDeg k S (C i)) ∧ (∀ n : ℕ, C (Fin.last r') n ≠ 0) ∧
        ∀ n : ℕ, ∑ i : Fin (r' + 1), C i n * a (n + i) = 0 := Iff.rfl

@[simp, grind =]
theorem isC2FiniteOfOrderDeg_iff (r k : ℕ) (S : Finset K) (a : ℕ → K) :
    IsC2FiniteOfOrderDeg r k S a ↔ ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K,
      (∀ i, IsExpPolyOfDeg k S (C i)) ∧ (∀ n : ℕ, C (Fin.last r') n ≠ 0) ∧
        ∀ n : ℕ, ∑ i : Fin (r' + 1), C i n * a (n + i) = 0 := Iff.rfl

/-- Monotonicity of `IsC2FiniteOfOrderDeg` in the order bound `r`. -/
theorem IsC2FiniteOfOrderDeg.mono_order {r₁ r₂ k : ℕ} {S : Finset K} {a : ℕ → K}
    (hr : r₁ ≤ r₂) (h : IsC2FiniteOfOrderDeg r₁ k S a) : IsC2FiniteOfOrderDeg r₂ k S a :=
  let ⟨r', hr', C, hdeg, hne, hrec⟩ := h; ⟨r', hr'.trans hr, C, hdeg, hne, hrec⟩

/-- Every sequence satisfying `IsC2FiniteOfOrderDeg r k S a` satisfies `IsC2FiniteOfOrder r a`. -/
theorem IsC2FiniteOfOrderDeg.isC2FiniteOfOrder {r k : ℕ} {S : Finset K} {a : ℕ → K}
    (h : IsC2FiniteOfOrderDeg r k S a) : IsC2FiniteOfOrder r a :=
  let ⟨r', hr', C, hdeg, hne, hrec⟩ := h; ⟨r', hr', C, fun i ↦ (hdeg i).isCFinite, hne, hrec⟩

/-- The `j`-th dilated formal derivative `f^{(j)}(α X) := (d/dX)^[j] (f(α X))` of a formal power
series `f : K⟦X⟧` at dilation factor `α : K`. -/
noncomputable def dilatedDeriv (α : K) (j : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  (PowerSeries.derivative (R := K))^[j] (PowerSeries.rescale α f)

theorem dilatedDeriv_def (α : K) (j : ℕ) (f : K⟦X⟧) :
    dilatedDeriv α j f = (PowerSeries.derivative (R := K))^[j] (PowerSeries.rescale α f) := by rfl

@[simp, grind =]
theorem dilatedDeriv_zero (α : K) (f : K⟦X⟧) :
    dilatedDeriv α 0 f = PowerSeries.rescale α f := by rfl

@[simp, grind =]
theorem dilatedDeriv_one (j : ℕ) (f : K⟦X⟧) :
    dilatedDeriv 1 j f = (PowerSeries.derivative (R := K))^[j] f := by simp [dilatedDeriv]

@[simp, grind =]
theorem derivative_dilatedDeriv (α : K) (j : ℕ) (f : K⟦X⟧) :
    d⁄dX (dilatedDeriv α j f) = dilatedDeriv α (j + 1) f :=
  (Function.iterate_succ_apply' (PowerSeries.derivative (R := K)) j
    (PowerSeries.rescale α f)).symm

/-- Iterated formal differentiation shifts the derivative order of `dilatedDeriv`:
`(d/dX)^[m] (dilatedDeriv α j f) = dilatedDeriv α (m + j) f`. -/
theorem iterate_derivative_dilatedDeriv (α : K) (m j : ℕ) (f : K⟦X⟧) :
    (d⁄dX)^[m] (dilatedDeriv α j f) = dilatedDeriv α (m + j) f := by
  simp only [dilatedDeriv, Function.iterate_add_apply]

@[simp, grind =]
theorem coeff_dilatedDeriv (α : K) (j : ℕ) (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (dilatedDeriv α j f) =
      (n + j).descFactorial j * α ^ (n + j) * PowerSeries.coeff (n + j) f := by
  rw [dilatedDeriv, PowerSeries.coeff_iterate_derivative_eq_descFactorial,
    PowerSeries.coeff_rescale, ← mul_assoc]

/-- An inhomogeneous $DC$-finite differential-dilation equation of order `r'` and polynomial
coefficient degree bound `d` over a finite set `S` of nonzero dilations, with right-hand side
polynomial `R : K[X]`. -/
def IsDCFiniteInhomogEq (r' d : ℕ) (S : Finset K) (q : K → Fin (r' + 1) → K[X]) (R : K[X])
    (f : K⟦X⟧) : Prop :=
  (∀ α ∈ S, α ≠ 0) ∧ (∃ α ∈ S, q α (Fin.last r') ≠ 0) ∧ (∀ α ∈ S, ∀ t, (q α t).natDegree ≤ d) ∧
    ∑ α ∈ S, ∑ t : Fin (r' + 1), q α t • dilatedDeriv α t f = (R : K⟦X⟧)

theorem isDCFiniteInhomogEq_def (r' d : ℕ) (S : Finset K) (q : K → Fin (r' + 1) → K[X])
    (R : K[X]) (f : K⟦X⟧) : IsDCFiniteInhomogEq r' d S q R f ↔
      (∀ α ∈ S, α ≠ 0) ∧ (∃ α ∈ S, q α (Fin.last r') ≠ 0) ∧ (∀ α ∈ S, ∀ t, (q α t).natDegree ≤ d) ∧
        ∑ α ∈ S, ∑ t : Fin (r' + 1), q α t • dilatedDeriv α t f = (R : K⟦X⟧) := Iff.rfl

@[simp, grind =]
theorem isDCFiniteInhomogEq_iff (r' d : ℕ) (S : Finset K) (q : K → Fin (r' + 1) → K[X])
    (R : K[X]) (f : K⟦X⟧) : IsDCFiniteInhomogEq r' d S q R f ↔
      (∀ α ∈ S, α ≠ 0) ∧ (∃ α ∈ S, q α (Fin.last r') ≠ 0) ∧ (∀ α ∈ S, ∀ t, (q α t).natDegree ≤ d) ∧
        ∑ α ∈ S, ∑ t : Fin (r' + 1), q α t • dilatedDeriv α t f = (R : K⟦X⟧) := Iff.rfl

/-- A homogeneous $DC$-finite differential-dilation equation of order `r'` and polynomial
coefficient degree bound `d` over a finite set `S` of nonzero dilations. -/
def IsDCFiniteHomogEq (r' d : ℕ) (S : Finset K) (q : K → Fin (r' + 1) → K[X]) (f : K⟦X⟧) : Prop :=
  (∀ α ∈ S, α ≠ 0) ∧ (∃ α ∈ S, q α (Fin.last r') ≠ 0) ∧ (∀ α ∈ S, ∀ t, (q α t).natDegree ≤ d) ∧
    ∑ α ∈ S, ∑ t : Fin (r' + 1), q α t • dilatedDeriv α t f = 0

theorem isDCFiniteHomogEq_def (r' d : ℕ) (S : Finset K) (q : K → Fin (r' + 1) → K[X])
    (f : K⟦X⟧) : IsDCFiniteHomogEq r' d S q f ↔
      (∀ α ∈ S, α ≠ 0) ∧ (∃ α ∈ S, q α (Fin.last r') ≠ 0) ∧ (∀ α ∈ S, ∀ t, (q α t).natDegree ≤ d) ∧
        ∑ α ∈ S, ∑ t : Fin (r' + 1), q α t • dilatedDeriv α t f = 0 := Iff.rfl

@[simp, grind =]
theorem isDCFiniteHomogEq_iff (r' d : ℕ) (S : Finset K) (q : K → Fin (r' + 1) → K[X])
    (f : K⟦X⟧) : IsDCFiniteHomogEq r' d S q f ↔
      (∀ α ∈ S, α ≠ 0) ∧ (∃ α ∈ S, q α (Fin.last r') ≠ 0) ∧ (∀ α ∈ S, ∀ t, (q α t).natDegree ≤ d) ∧
        ∑ α ∈ S, ∑ t : Fin (r' + 1), q α t • dilatedDeriv α t f = 0 := Iff.rfl

end CommRing

section PureCFiniteDefs

variable {K : Type*} [Field K]

/-- Intrinsic $C$-finite degree predicate: `c : ℕ → K` satisfies a nondegenerate linear recurrence
`E` (`E.charPoly.coeff 0 ≠ 0`) whose characteristic roots all have multiplicity at most `k + 1`. -/
def IsPureCFiniteOfDeg (k : ℕ) (c : ℕ → K) : Prop :=
  ∃ E : LinearRecurrence K, E.charPoly.coeff 0 ≠ 0 ∧
    (∀ α ∈ E.charPoly.roots, E.charPoly.rootMultiplicity α ≤ k + 1) ∧ E.IsSolution c

theorem isPureCFiniteOfDeg_def (k : ℕ) (c : ℕ → K) : IsPureCFiniteOfDeg k c ↔
    ∃ E : LinearRecurrence K, E.charPoly.coeff 0 ≠ 0 ∧
      (∀ α ∈ E.charPoly.roots, E.charPoly.rootMultiplicity α ≤ k + 1) ∧ E.IsSolution c := Iff.rfl

@[simp, grind =]
theorem isPureCFiniteOfDeg_iff (k : ℕ) (c : ℕ → K) : IsPureCFiniteOfDeg k c ↔
    ∃ E : LinearRecurrence K, E.charPoly.coeff 0 ≠ 0 ∧
      (∀ α ∈ E.charPoly.roots, E.charPoly.rootMultiplicity α ≤ k + 1) ∧ E.IsSolution c := Iff.rfl

/-- Intrinsic $C^2$-finite order-and-degree predicate over a field, requiring each recurrence
coefficient `C i` to satisfy `IsPureCFiniteOfDeg k (C i)`. -/
def IsC2FiniteOfOrderDegAlgClosed (r k : ℕ) (a : ℕ → K) : Prop :=
  ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K, (∀ i, IsPureCFiniteOfDeg k (C i)) ∧
    (∀ n : ℕ, C (Fin.last r') n ≠ 0) ∧ ∀ n : ℕ, ∑ i : Fin (r' + 1), C i n * a (n + i) = 0

theorem isC2FiniteOfOrderDegAlgClosed_def (r k : ℕ) (a : ℕ → K) :
    IsC2FiniteOfOrderDegAlgClosed r k a ↔ ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K,
      (∀ i, IsPureCFiniteOfDeg k (C i)) ∧ (∀ n : ℕ, C (Fin.last r') n ≠ 0) ∧
        ∀ n : ℕ, ∑ i : Fin (r' + 1), C i n * a (n + i) = 0 := Iff.rfl

@[simp, grind =]
theorem isC2FiniteOfOrderDegAlgClosed_iff (r k : ℕ) (a : ℕ → K) :
    IsC2FiniteOfOrderDegAlgClosed r k a ↔ ∃ r' ≤ r, ∃ C : Fin (r' + 1) → ℕ → K,
      (∀ i, IsPureCFiniteOfDeg k (C i)) ∧ (∀ n : ℕ, C (Fin.last r') n ≠ 0) ∧
        ∀ n : ℕ, ∑ i : Fin (r' + 1), C i n * a (n + i) = 0 := Iff.rfl

end PureCFiniteDefs

section FieldCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, the polynomial coefficients `(p α)_{α ∈ S}` in an
exponential-polynomial representation over nonzero bases `S` are uniquely determined by the
sequence `c`. -/
theorem IsExpPolyOfDeg.poly_unique {S : Finset K} (hS : ∀ α ∈ S, α ≠ 0)
    {p₁ p₂ : K → K[X]} {c : ℕ → K}
    (h₁ : ∀ n : ℕ, c n = ∑ α ∈ S, (p₁ α).eval (n : K) * α ^ n)
    (h₂ : ∀ n : ℕ, c n = ∑ α ∈ S, (p₂ α).eval (n : K) * α ^ n) :
    ∀ α ∈ S, p₁ α = p₂ α :=
  (TauCeti.sum_eval_mul_pow_eq_iff hS).mp fun n ↦ (h₁ n).symm.trans (h₂ n)

/-- Over a characteristic-zero field, every solution of `E` with `E.charPoly.Splits`,
`E.charPoly.coeff 0 ≠ 0`, and root multiplicities at most `k + 1` satisfies
`IsExpPolyOfDeg k E.charPoly.roots.toFinset c`. -/
theorem isExpPolyOfDeg_roots_of_isSolution [DecidableEq K] {E : LinearRecurrence K}
    (hsplit : E.charPoly.Splits) (h0 : E.charPoly.coeff 0 ≠ 0) {k : ℕ}
    (hmult : ∀ α ∈ E.charPoly.roots, E.charPoly.rootMultiplicity α ≤ k + 1)
    {c : ℕ → K} (hc : E.IsSolution c) :
    IsExpPolyOfDeg k E.charPoly.roots.toFinset c := by
  obtain ⟨P, hPdeg, hPeq⟩ := E.exists_eq_sum_eval_mul_pow hsplit h0 hc
  refine ⟨fun α hα hα0 ↦ ?_, P, fun α hα ↦ ?_, hPeq⟩
  · subst hα0
    exact h0 (coeff_zero_eq_eval_zero E.charPoly ▸ (mem_roots'.mp (Multiset.mem_toFinset.mp hα)).2)
  · by_cases hP0 : P α = 0
    · simp [hP0]
    · have hα' : α ∈ E.charPoly.roots := Multiset.mem_toFinset.mp hα
      exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hP0).mpr
        ((hPdeg α hα').trans_le (Nat.cast_le.mpr (hmult α hα'))))

/-- Over an algebraically closed field of characteristic zero, `IsPureCFiniteOfDeg k c` holds if
and only if `c` has an exponential-polynomial expansion `IsExpPolyOfDeg k S c` over some finite set
`S` of nonzero bases (specifically `S = E.charPoly.roots.toFinset` in the forward direction). -/
theorem isPureCFiniteOfDeg_iff_exists_isExpPolyOfDeg [IsAlgClosed K] (k : ℕ) (c : ℕ → K) :
    IsPureCFiniteOfDeg k c ↔ ∃ S : Finset K, IsExpPolyOfDeg k S c := by
  classical
  constructor
  · rintro ⟨E, h0, hmult, hc⟩
    exact ⟨E.charPoly.roots.toFinset,
      isExpPolyOfDeg_roots_of_isSolution (IsAlgClosed.splits E.charPoly) h0 hmult hc⟩
  · rintro ⟨S, hS0, p, hpdeg, hceq⟩
    let Q : K[X] := ∏ α ∈ S, (X - C α) ^ (k + 1)
    have hQmonic : Q.Monic := monic_prod_of_monic S _ fun α _ ↦ (monic_X_sub_C α).pow (k + 1)
    let E := LinearRecurrence.ofMonic Q
    have hchar : E.charPoly = Q := LinearRecurrence.charPoly_ofMonic hQmonic
    refine ⟨E, ?_, ?_, ?_⟩
    · rw [hchar, coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun α hα ↦ by
        rw [eval_pow]; exact pow_ne_zero (k + 1) (by simp [hS0 α hα])
    · intro α hα
      rw [hchar] at hα ⊢
      by_cases hαS : α ∈ S
      · have hfactor : Q = (X - C α) ^ (k + 1) * ∏ β ∈ S.erase α, (X - C β) ^ (k + 1) :=
          (Finset.mul_prod_erase S (fun β ↦ (X - C β) ^ (k + 1)) hαS).symm
        have hrest_ne : (∏ β ∈ S.erase α, (X - C β) ^ (k + 1)).eval α ≠ 0 := by
          rw [eval_prod]
          exact Finset.prod_ne_zero_iff.mpr fun β hβ ↦ by
            rw [eval_pow]
            exact pow_ne_zero (k + 1) (by simp [sub_ne_zero, (Finset.mem_erase.mp hβ).1.symm])
        have hprod_ne : (X - C α) ^ (k + 1) * ∏ β ∈ S.erase α, (X - C β) ^ (k + 1) ≠ 0 :=
          hfactor ▸ hQmonic.ne_zero
        rw [hfactor, rootMultiplicity_mul hprod_ne, rootMultiplicity_X_sub_C_pow,
          rootMultiplicity_eq_zero hrest_ne, add_zero]
      · exfalso
        have heval : Q.eval α = 0 := (mem_roots hQmonic.ne_zero).mp hα
        rw [eval_prod] at heval
        obtain ⟨β, hβ, hβ0⟩ := Finset.prod_eq_zero_iff.mp heval
        simp only [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hβ0
        exact hαS (hβ0.1 ▸ hβ)
    · have hsum : c = ∑ α ∈ S, fun n : ℕ ↦ (p α).eval (n : K) * α ^ n := by
        ext n; simp [hceq n, Finset.sum_apply]
      rw [E.is_sol_iff_mem_solSpace, hsum]
      refine Submodule.sum_mem _ fun α hα ↦ E.isSolution_eval_mul_pow ?_
      have hle : k + 1 ≤ E.charPoly.rootMultiplicity α :=
        (le_rootMultiplicity_iff E.charPoly_monic.ne_zero).mpr
          (hchar.symm ▸ Finset.dvd_prod_of_mem _ hα)
      exact (degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hpdeg α hα)))).trans_le (Nat.cast_le.mpr hle)

/-- Over an algebraically closed field of characteristic zero, `IsC2FiniteOfOrderDegAlgClosed r k a`
holds if and only if `IsC2FiniteOfOrderDeg r k S a` holds for some finite set `S` of nonzero
roots. -/
theorem isC2FiniteOfOrderDegAlgClosed_iff_exists_finset [IsAlgClosed K] (r k : ℕ) (a : ℕ → K) :
    IsC2FiniteOfOrderDegAlgClosed r k a ↔ ∃ S : Finset K, IsC2FiniteOfOrderDeg r k S a := by
  classical
  constructor
  · rintro ⟨r', hr', C, hpure, hne, hrec⟩
    choose Sᵢ hSᵢ using fun i ↦
      (isPureCFiniteOfDeg_iff_exists_isExpPolyOfDeg k (C i)).mp (hpure i)
    let S : Finset K := Finset.univ.biUnion Sᵢ
    have hS0 : ∀ α ∈ S, α ≠ 0 := fun α hα ↦
      let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hα; (hSᵢ i).1 α hi
    exact ⟨S, r', hr', C, fun i ↦
      (hSᵢ i).mono le_rfl (Finset.subset_biUnion_of_mem Sᵢ (Finset.mem_univ i)) hS0, hne, hrec⟩
  · rintro ⟨S, r', hr', C, hdeg, hne, hrec⟩
    exact ⟨r', hr', C, fun i ↦
      (isPureCFiniteOfDeg_iff_exists_isExpPolyOfDeg k (C i)).mpr ⟨S, hdeg i⟩, hne, hrec⟩

end FieldCharZero

/-- Over any characteristic-zero field `K`, `twoPowSqSeq K` satisfies
`IsC2FiniteOfOrderDeg 1 0 {1, 4}`. -/
theorem isC2FiniteOfOrderDeg_twoPowSqSeq (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    IsC2FiniteOfOrderDeg 1 0 ({1, 4} : Finset K) (twoPowSqSeq K) := by
  rw [isC2FiniteOfOrderDeg_iff]
  have h14 : (1 : K) ≠ 4 := by norm_num
  have hS0 : ∀ α ∈ ({1, 4} : Finset K), α ≠ 0 := by
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | h4
    · exact one_ne_zero
    · rw [Finset.mem_singleton.mp h4]; norm_num
  refine ⟨1, le_rfl, ![fun n ↦ -(2 : K) * (4 : K) ^ n, 1], fun i ↦ ?_, fun _ ↦ one_ne_zero,
      fun n ↦ ?_⟩
  · fin_cases i <;> rw [isExpPolyOfDeg_iff]
    · refine ⟨hS0, fun α ↦ if α = 4 then C (-2) else 0, fun α _ ↦ ?_, fun n ↦ ?_⟩
      · dsimp only; split_ifs <;> simp
      · rw [Finset.sum_pair h14]; simp [h14]
    · refine ⟨hS0, fun α ↦ if α = 1 then 1 else 0, fun α _ ↦ ?_, fun n ↦ ?_⟩
      · dsimp only; split_ifs <;> simp
      · rw [Finset.sum_pair h14]; simp [h14.symm]
  · rw [Fin.sum_univ_two]
    change -(2 : K) * (4 : K) ^ n * twoPowSqSeq K (n + 0) + 1 * twoPowSqSeq K (n + 1) = 0
    rw [add_zero, twoPowSqSeq_succ]; ring

end ExpPolyAndDCDefs

/-! ### Part 4: Generating functions of $C^2$-finite sequences ($DC$-finiteness) -/

section GenC2Helpers

variable {K : Type*} [Field K]

private theorem exists_eq_sum_descPochhammer {e : ℕ} (P : K[X]) (hP : P.natDegree ≤ e) :
    ∃ c : Fin (e + 1) → K, c (Fin.last e) = P.coeff e ∧
      P = ∑ j : Fin (e + 1), C (c j) * descPochhammer K j := by
  induction e generalizing P with
  | zero =>
    refine ⟨![P.coeff 0], by simp, ?_⟩
    rw [Fin.sum_univ_one]
    simpa only [Matrix.cons_val_zero, Fin.val_zero, descPochhammer_zero, mul_one] using
      eq_C_of_natDegree_le_zero hP
  | succ e ih =>
    set b := P.coeff (e + 1)
    set P' := P - C b * descPochhammer K (e + 1) with hP'_def
    have hd := TauCeti.descPochhammer_natDegree (R := K) (e + 1)
    have hP' : P'.natDegree ≤ e := natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN'
      · have h1 := (TauCeti.monic_descPochhammer (R := K) (e + 1)).coeff_natDegree
        rw [hd] at h1; rw [hP'_def, coeff_sub, coeff_C_mul, h1, mul_one, sub_self]
      · rw [hP'_def, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hP.trans_lt hN'),
          coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hN'), mul_zero, sub_zero]
    obtain ⟨c', _, hc'eq⟩ := ih P' hP'
    refine ⟨Fin.snoc c' b, by simp, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
    rw [← hc'eq, hP'_def, sub_add_cancel]

private theorem coeff_X_pow_smul_dilatedDeriv (α : K) (j : ℕ) (f : K⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m ((X ^ j : K[X]) • dilatedDeriv α j f) =
      (descPochhammer K j).eval (m : K) * α ^ m * PowerSeries.coeff m f := by
  rw [PowerSeries.polynomial_X_pow_smul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hjm
  · rw [coeff_dilatedDeriv, Nat.sub_add_cancel hjm, descPochhammer_eval_eq_descFactorial]
  · rw [descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hjm), Nat.cast_zero, zero_mul, zero_mul]

private theorem step_derivative_sum_dilatedDeriv {r' d : ℕ} (p : Fin (r' + 1) → K[X])
    (hp : ∀ t, (p t).natDegree ≤ d) (α : K) (f : K⟦X⟧) :
    ∃ p' : Fin (r' + 1 + 1) → K[X], p' (Fin.last (r' + 1)) = p (Fin.last r') ∧
      (∀ t, (p' t).natDegree ≤ d) ∧
      d⁄dX (∑ t : Fin (r' + 1), p t • dilatedDeriv α t f) =
        ∑ t : Fin (r' + 1 + 1), p' t • dilatedDeriv α t f := by
  let p' : Fin (r' + 1 + 1) → K[X] := fun t ↦
    (if h1 : (t : ℕ) < r' + 1 then Polynomial.derivative (p ⟨t, h1⟩) else 0) +
    (if h2 : 0 < (t : ℕ) then p ⟨(t : ℕ) - 1, by omega⟩ else 0)
  refine ⟨p', ?_, fun t ↦ (natDegree_add_le _ _).trans (max_le ?_ ?_), ?_⟩
  · simp only [p', Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_add,
      Nat.add_pos_right _ Nat.one_pos, Nat.add_sub_cancel]; rfl
  · split_ifs with h1
    · exact (Polynomial.natDegree_derivative_le (p ⟨t, h1⟩)).trans
        ((Nat.sub_le _ 1).trans (hp ⟨t, h1⟩))
    · simp
  · split_ifs with h2 <;> [exact hp _; simp]
  · rw [map_sum]
    simp_rw [PowerSeries.derivative_polynomial_smul, derivative_dilatedDeriv,
      Finset.sum_add_distrib]
    have hsum1 : ∑ t : Fin (r' + 1), Polynomial.derivative (p t) • dilatedDeriv α t f =
        ∑ t : Fin (r' + 1 + 1),
          (if h1 : (t : ℕ) < r' + 1 then Polynomial.derivative (p ⟨t, h1⟩) else 0) •
            dilatedDeriv α t f := by
      rw [Fin.sum_univ_castSucc (n := r' + 1)]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, zero_smul, add_zero]
    have hsum2 : ∑ t : Fin (r' + 1), p t • dilatedDeriv α (t + 1) f =
        ∑ t : Fin (r' + 1 + 1),
          (if h2 : 0 < (t : ℕ) then p ⟨(t : ℕ) - 1, by omega⟩ else 0) •
            dilatedDeriv α t f := by
      rw [Fin.sum_univ_succ (n := r' + 1)]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add,
        Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ (add_smul _ _ _).symm

private theorem iterate_derivative_sum_dilatedDeriv (m : ℕ) {r' d : ℕ}
    (p : Fin (r' + 1) → K[X]) (hp : ∀ t, (p t).natDegree ≤ d) (α : K) (f : K⟦X⟧) :
    ∃ p' : Fin (r' + m + 1) → K[X], p' (Fin.last (r' + m)) = p (Fin.last r') ∧
      (∀ t, (p' t).natDegree ≤ d) ∧
      (d⁄dX)^[m] (∑ t : Fin (r' + 1), p t • dilatedDeriv α t f) =
        ∑ t : Fin (r' + m + 1), p' t • dilatedDeriv α t f := by
  induction m with
  | zero => exact ⟨p, rfl, hp, rfl⟩
  | succ m ih =>
    obtain ⟨pm, hpm_last, hpm_deg, hpm_eq⟩ := ih
    rw [Function.iterate_succ_apply', hpm_eq]
    obtain ⟨pm1, hpm1_last, hpm1_deg, hpm1_eq⟩ :=
      step_derivative_sum_dilatedDeriv pm hpm_deg α f
    exact ⟨pm1, hpm1_last.trans hpm_last, hpm1_deg, hpm1_eq⟩

private theorem iterate_derivative_finset_sum {ι : Type*} (m : ℕ) (s : Finset ι) (g : ι → K⟦X⟧) :
    (d⁄dX)^[m] (∑ x ∈ s, g x) = ∑ x ∈ s, (d⁄dX)^[m] (g x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (Function.iterate_succ_apply' _ m (g x)).symm

end GenC2Helpers

section GenC2Theorem

variable {K : Type*} [Field K] [CharZero K]

/-- **Inhomogeneous $DC$-finite differential equation for a $C^2$-finite generating function.**
Over a characteristic-zero field `K`, if `a : ℕ → K` is $C^2$-finite of order `r` and degree `k`
over a finite set `S` of nonzero roots, then `f = PowerSeries.mk a` satisfies an inhomogeneous
$DC$-finite differential-dilation equation of order `r' ≤ k`, polynomial coefficient degree at most
`r + k`, and right-hand side polynomial `R` with `R.degree < r`. -/
theorem exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDeg {r k : ℕ} {S : Finset K} {a : ℕ → K}
    (ha : IsC2FiniteOfOrderDeg r k S a) :
    ∃ r' ≤ k, ∃ q : K → Fin (r' + 1) → K[X], ∃ R : K[X],
      R.degree < (r : WithBot ℕ) ∧ IsDCFiniteInhomogEq r' (r + k) S q R (PowerSeries.mk a) := by
  classical
  obtain ⟨r₀, hr₀, Cseq, hdeg, hne, hrec⟩ := ha
  have hS0 : ∀ α ∈ S, α ≠ 0 := (hdeg 0).1
  choose p hpdeg hCeq using fun i : Fin (r₀ + 1) ↦ (hdeg i).2
  have hlast_exists : ∃ α ∈ S, p (Fin.last r₀) α ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 := hCeq (Fin.last r₀) 0
    rw [Finset.sum_eq_zero fun α hα ↦ by simp [hnone α hα]] at h0
    exact hne 0 h0
  let pairs : Finset (Fin (r₀ + 1) × K) := Finset.univ ×ˢ S
  have hpairs_ne : pairs.Nonempty :=
    let ⟨α₀, hα₀S, _⟩ := hlast_exists
    ⟨(Fin.last r₀, α₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hα₀S⟩⟩
  set e : ℕ := pairs.sup fun x ↦ (p x.1 x.2).natDegree
  have he_le_k : e ≤ k := Finset.sup_le fun x hx ↦ hpdeg x.1 x.2 (Finset.mem_product.mp hx).2
  have hp_le_e : ∀ (i : Fin (r₀ + 1)) (α : K), α ∈ S → (p i α).natDegree ≤ e := by
    intro i α hα
    have hmem : (i, α) ∈ pairs := Finset.mem_product.mpr ⟨Finset.mem_univ i, hα⟩
    exact Finset.le_sup (f := fun x : Fin (r₀ + 1) × K ↦ (p x.1 x.2).natDegree) hmem
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup pairs hpairs_ne
    (fun x ↦ (p x.1 x.2).natDegree)
  obtain ⟨i₁, α₁, hα₁S, hp₁_ne, hp₁_deg⟩ :
      ∃ (i₁ : Fin (r₀ + 1)) (α₁ : K), α₁ ∈ S ∧ p i₁ α₁ ≠ 0 ∧ (p i₁ α₁).natDegree = e := by
    by_cases hx0 : p x₀.1 x₀.2 = 0
    · obtain ⟨α₀, hα₀S, hα₀_ne⟩ := hlast_exists
      have he0 : e = 0 := by
        change (pairs.sup fun x ↦ (p x.1 x.2).natDegree) = 0
        rw [hx₀_eq, hx0, natDegree_zero]
      have hle := hp_le_e (Fin.last r₀) α₀ hα₀S
      exact ⟨Fin.last r₀, α₀, hα₀S, hα₀_ne, by omega⟩
    · exact ⟨x₀.1, x₀.2, (Finset.mem_product.mp hx₀).2, hx0, hx₀_eq.symm⟩
  have htaylor_le : ∀ (i : Fin (r₀ + 1)) (α : K), α ∈ S →
      (taylor (-(i : K)) (p i α)).natDegree ≤ e := fun i α hα ↦
    (natDegree_taylor _ _).trans_le (hp_le_e i α hα)
  let cCoeff : Fin (r₀ + 1) → K → Fin (e + 1) → K := fun i α ↦
    if hα : α ∈ S then
      (exists_eq_sum_descPochhammer (taylor (-(i : K)) (p i α)) (htaylor_le i α hα)).choose
    else 0
  have hc_last : ∀ (i : Fin (r₀ + 1)) (α : K), α ∈ S →
      cCoeff i α (Fin.last e) = (taylor (-(i : K)) (p i α)).coeff e := fun i α hα ↦ by
    simp only [cCoeff, hα, ↓reduceDIte]
    exact (exists_eq_sum_descPochhammer _ (htaylor_le i α hα)).choose_spec.1
  have hc_sum : ∀ (i : Fin (r₀ + 1)) (α : K), α ∈ S →
      taylor (-(i : K)) (p i α) = ∑ j : Fin (e + 1), C (cCoeff i α j) * descPochhammer K j :=
    fun i α hα ↦ by
      simp only [cCoeff, hα, ↓reduceDIte]
      exact (exists_eq_sum_descPochhammer _ (htaylor_le i α hα)).choose_spec.2
  let q : K → Fin (e + 1) → K[X] := fun α j ↦
    if α ∈ S then
      ∑ i : Fin (r₀ + 1), C ((α ^ (i : ℕ))⁻¹ * cCoeff i α j) * X ^ ((j : ℕ) + (r₀ - (i : ℕ)))
    else 0
  set f : K⟦X⟧ := PowerSeries.mk a
  set lhs : K⟦X⟧ := ∑ α ∈ S, ∑ j : Fin (e + 1), q α j • dilatedDeriv α j f
  let R : K[X] := ∑ m ∈ Finset.range r₀, C (PowerSeries.coeff m lhs) * X ^ m
  refine ⟨e, he_le_k, q, R, ?_, hS0, ⟨α₁, hα₁S, ?_⟩, fun α hα j ↦ ?_, ?_⟩
  · rcases eq_or_ne r₀ 0 with rfl | hr₀_ne
    · simp only [R, Finset.range_zero, Finset.sum_empty, degree_zero]
      exact WithBot.bot_lt_coe r
    · obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_add_one_of_ne_zero hr₀_ne
      have hdeg_le : R.degree ≤ (m₀ : WithBot ℕ) := (degree_sum_le _ _).trans
        (Finset.sup_le fun m hm ↦ (degree_C_mul_X_pow_le m _).trans
          (Nat.cast_le.mpr (by have h := Finset.mem_range.mp hm; omega)))
      exact hdeg_le.trans_lt (Nat.cast_lt.mpr (by omega))
  · intro hq0
    have hcoeff := congrArg (fun P : K[X] ↦ P.coeff (e + (r₀ - (i₁ : ℕ)))) hq0
    simp only [q, hα₁S, ↓reduceIte, Fin.val_last, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
      coeff_zero] at hcoeff
    rw [Finset.sum_eq_single i₁] at hcoeff
    · simp only [↓reduceIte, mul_one] at hcoeff
      rw [hc_last i₁ α₁ hα₁S, ← hp₁_deg, coeff_taylor_natDegree] at hcoeff
      exact leadingCoeff_ne_zero.mpr hp₁_ne
        ((mul_eq_zero.mp hcoeff).resolve_left (inv_ne_zero (pow_ne_zero _ (hS0 α₁ hα₁S))))
    · intro i _ hne_i
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hne_i, mul_zero]
      have := i.isLt; have := i₁.isLt; omega
    · intro hi₁_mem; exact absurd (Finset.mem_univ i₁) hi₁_mem
  · simp only [q, hα, ↓reduceIte]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_⟩
    have hj : (j : ℕ) ≤ e := Nat.lt_succ_iff.mp j.isLt; omega
  · ext M
    rw [Polynomial.coeff_coe]
    have hRcoeff : R.coeff M = if M < r₀ then PowerSeries.coeff M lhs else 0 := by
      simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      split_ifs with hM
      · rw [Finset.sum_eq_single M (fun m _ hne ↦ by simp [hne.symm])
          (fun hmem ↦ absurd (Finset.mem_range.mpr hM) hmem)]; simp
      · refine Finset.sum_eq_zero fun m hm ↦ ?_
        have := Finset.mem_range.mp hm; rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    rw [hRcoeff]; split_ifs with hM
    · rfl
    · set n := M - r₀
      rw [(Nat.sub_add_cancel (not_lt.mp hM)).symm]
      have hlhs_n : PowerSeries.coeff (n + r₀) lhs =
          ∑ α ∈ S, ∑ i : Fin (r₀ + 1), (p i α).eval (n : K) * α ^ n * a (n + i) := by
        simp only [lhs, map_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        simp only [q, hα, ↓reduceIte, Finset.sum_smul, map_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_le : (i : ℕ) ≤ r₀ := Nat.lt_succ_iff.mp i.isLt
        have hstep : ∑ j : Fin (e + 1), PowerSeries.coeff (n + r₀)
              ((C ((α ^ (i : ℕ))⁻¹ * cCoeff i α j) * X ^ ((j : ℕ) + (r₀ - (i : ℕ)))) •
                dilatedDeriv α j f) =
            (α ^ (i : ℕ))⁻¹ *
              (∑ j : Fin (e + 1), cCoeff i α j * (descPochhammer K j).eval ((n + i : ℕ) : K)) *
              α ^ (n + i) * a (n + i) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpoly : C ((α ^ (i : ℕ))⁻¹ * cCoeff i α j) * X ^ ((j : ℕ) + (r₀ - (i : ℕ))) =
              C ((α ^ (i : ℕ))⁻¹ * cCoeff i α j) * (X ^ (r₀ - (i : ℕ)) * X ^ (j : ℕ)) := by
            rw [add_comm (j : ℕ), pow_add]
          rw [hpoly, mul_smul, mul_smul, PowerSeries.polynomial_C_smul,
            PowerSeries.polynomial_X_pow_smul, PowerSeries.coeff_smul, smul_eq_mul,
            PowerSeries.coeff_X_pow_mul']
          simp only [show r₀ - (i : ℕ) ≤ n + r₀ by omega, ↓reduceIte,
            show n + r₀ - (r₀ - (i : ℕ)) = n + i by omega, coeff_X_pow_smul_dilatedDeriv, f,
            PowerSeries.coeff_mk]; ring
        have heval : ∑ j : Fin (e + 1),
            cCoeff i α j * (descPochhammer K j).eval ((n + i : ℕ) : K) = (p i α).eval (n : K) := by
          have ht := congrArg (Polynomial.eval ((n + i : ℕ) : K)) (hc_sum i α hα)
          rw [taylor_eval, eval_finsetSum, show ((n + i : ℕ) : K) + -(i : K) = (n : K) by
            push_cast; ring] at ht
          simp only [eval_mul, eval_C] at ht; exact ht.symm
        rw [hstep, heval, pow_add]
        have hα_ne : α ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (hS0 α hα)
        calc (α ^ (i : ℕ))⁻¹ * (p i α).eval (n : K) * (α ^ n * α ^ (i : ℕ)) * a (n + i)
            = (p i α).eval (n : K) * α ^ n * ((α ^ (i : ℕ))⁻¹ * α ^ (i : ℕ)) * a (n + i) := by ring
          _ = (p i α).eval (n : K) * α ^ n * a (n + i) := by rw [inv_mul_cancel₀ hα_ne, mul_one]
      rw [hlhs_n, Finset.sum_comm]
      have hmatch : ∑ i : Fin (r₀ + 1), ∑ α ∈ S, (p i α).eval (n : K) * α ^ n * a (n + i) =
          ∑ i : Fin (r₀ + 1), Cseq i n * a (n + i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hCeq i n]
      rw [hmatch, hrec n]

/-- Algebraically closed variant of `exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDeg`: over an
algebraically closed field `K` of characteristic zero, every sequence satisfying
`IsC2FiniteOfOrderDegAlgClosed r k a` has a generating series satisfying an inhomogeneous
$DC$-finite equation of order `r' ≤ k`, polynomial degree `≤ r + k`, and RHS degree `< r`. -/
theorem exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDegAlgClosed [IsAlgClosed K] {r k : ℕ}
    {a : ℕ → K} (ha : IsC2FiniteOfOrderDegAlgClosed r k a) :
    ∃ S : Finset K, ∃ r' ≤ k, ∃ q : K → Fin (r' + 1) → K[X], ∃ R : K[X],
      R.degree < (r : WithBot ℕ) ∧ IsDCFiniteInhomogEq r' (r + k) S q R (PowerSeries.mk a) :=
  let ⟨S, haS⟩ := (isC2FiniteOfOrderDegAlgClosed_iff_exists_finset r k a).mp ha
  ⟨S, exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDeg haS⟩

/-- **Homogeneous $DC$-finite differential equation for a $C^2$-finite generating function.**
Differentiating the inhomogeneous $DC$-finite equation `r` times annihilates `R` (since
`R.degree < r`) and yields a homogeneous $DC$-finite equation of order `r'' ≤ r + k` and polynomial
coefficient degree at most `r + k`. -/
theorem exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDeg {r k : ℕ} {S : Finset K} {a : ℕ → K}
    (ha : IsC2FiniteOfOrderDeg r k S a) :
    ∃ r'' ≤ r + k, ∃ q : K → Fin (r'' + 1) → K[X],
      IsDCFiniteHomogEq r'' (r + k) S q (PowerSeries.mk a) := by
  classical
  obtain ⟨r', _, q₀, R, hRdeg, hS0, ⟨α₁, hα₁S, hq₀_ne⟩, hq₀_deg, heq⟩ :=
    exists_isDCFiniteInhomogEq_of_isC2FiniteOfOrderDeg ha
  let q : K → Fin (r' + r + 1) → K[X] := fun α ↦
    if hα : α ∈ S then
      (iterate_derivative_sum_dilatedDeriv r (q₀ α) (hq₀_deg α hα) α (PowerSeries.mk a)).choose
    else 0
  refine ⟨r' + r, by omega, q, hS0, ⟨α₁, hα₁S, ?_⟩, fun α hα t ↦ ?_, ?_⟩
  · simp only [q, hα₁S, ↓reduceDIte]
    rwa [(iterate_derivative_sum_dilatedDeriv r (q₀ α₁) (hq₀_deg α₁ hα₁S) α₁ _).choose_spec.1]
  · simp only [q, hα, ↓reduceDIte]
    exact (iterate_derivative_sum_dilatedDeriv r (q₀ α) (hq₀_deg α hα) α _).choose_spec.2.1 t
  · have hderiv_eq : ∑ α ∈ S, ∑ t : Fin (r' + r + 1), q α t • dilatedDeriv α t (PowerSeries.mk a) =
        (d⁄dX)^[r] (R : K⟦X⟧) := by
      rw [← heq, iterate_derivative_finset_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_; simp only [q, hα, ↓reduceDIte]
      exact ((iterate_derivative_sum_dilatedDeriv r (q₀ α) (hq₀_deg α hα) α _).choose_spec.2.2).symm
    rw [hderiv_eq, PowerSeries.iterate_derivative_coe]
    have hR_zero : Polynomial.derivative^[r] R = 0 := by
      by_cases hR0 : R = 0 <;> [simp [hR0]; exact iterate_derivative_eq_zero
        ((natDegree_lt_iff_degree_lt hR0).mpr hRdeg)]
    rw [hR_zero, Polynomial.coe_zero]

/-- Algebraically closed variant of `exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDeg`. -/
theorem exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDegAlgClosed [IsAlgClosed K] {r k : ℕ}
    {a : ℕ → K} (ha : IsC2FiniteOfOrderDegAlgClosed r k a) :
    ∃ S : Finset K, ∃ r'' ≤ r + k, ∃ q : K → Fin (r'' + 1) → K[X],
      IsDCFiniteHomogEq r'' (r + k) S q (PowerSeries.mk a) :=
  let ⟨S, haS⟩ := (isC2FiniteOfOrderDegAlgClosed_iff_exists_finset r k a).mp ha
  ⟨S, exists_isDCFiniteHomogEq_of_isC2FiniteOfOrderDeg haS⟩

end GenC2Theorem

/-! ### Part 5: Worked generating-function examples -/

section Examples34

variable {K : Type*} [CommRing K]

/-- If `a : ℕ → K` satisfies `a (n + 1) = (c₁ * α₁ ^ (n + 2) + c₂ * α₂ ^ (n + 2)) * a n` for all
`n : ℕ`, then its generating series `f = PowerSeries.mk a` satisfies
`f = C (a 0) + C (c₁ * α₁ ^ 2) * X * rescale α₁ f + C (c₂ * α₂ ^ 2) * X * rescale α₂ f`. -/
theorem genFunc_eq_of_binet_rec {a : ℕ → K} {c₁ c₂ α₁ α₂ : K}
    (ha : ∀ n : ℕ, a (n + 1) = (c₁ * α₁ ^ (n + 2) + c₂ * α₂ ^ (n + 2)) * a n) :
    let f := PowerSeries.mk a
    f = PowerSeries.C (a 0) +
      PowerSeries.C (c₁ * α₁ ^ 2) * PowerSeries.X * PowerSeries.rescale α₁ f +
      PowerSeries.C (c₂ * α₂ ^ 2) * PowerSeries.X * PowerSeries.rescale α₂ f := by
  dsimp only; ext (_ | n)
  · simp
  · simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, ha n]; ring

/-- Differentiating the functional equation for
`a (n + 1) = (c₁ * α₁ ^ (n + 2) + c₂ * α₂ ^ (n + 2)) * a n` yields the homogeneous
differential-dilation equation
`d⁄dX f - (c₁ * α₁ ^ 2) • (dilatedDeriv α₁ 0 f + X • dilatedDeriv α₁ 1 f) -
(c₂ * α₂ ^ 2) • (dilatedDeriv α₂ 0 f + X • dilatedDeriv α₂ 1 f) = 0`. -/
theorem homog_diff_eq_of_binet_rec {a : ℕ → K} {c₁ c₂ α₁ α₂ : K}
    (ha : ∀ n : ℕ, a (n + 1) = (c₁ * α₁ ^ (n + 2) + c₂ * α₂ ^ (n + 2)) * a n) :
    let f := PowerSeries.mk a
    d⁄dX f - (c₁ * α₁ ^ 2) • (dilatedDeriv α₁ 0 f + (X : K[X]) • dilatedDeriv α₁ 1 f) -
      (c₂ * α₂ ^ 2) • (dilatedDeriv α₂ 0 f + (X : K[X]) • dilatedDeriv α₂ 1 f) = 0 := by
  dsimp only; set f := PowerSeries.mk a
  have hdf := congrArg (PowerSeries.derivative (R := K)) (genFunc_eq_of_binet_rec ha)
  have hterm (c α : K) :
      d⁄dX (PowerSeries.C c * PowerSeries.X * PowerSeries.rescale α f) =
        c • (dilatedDeriv α 0 f + (X : K[X]) • dilatedDeriv α 1 f) := by
    have hsmul : PowerSeries.C c * PowerSeries.X * PowerSeries.rescale α f =
        c • ((X : K[X]) • dilatedDeriv α 0 f) := by
      rw [PowerSeries.polynomial_X_smul, dilatedDeriv_zero, mul_assoc, Algebra.smul_def,
        PowerSeries.algebraMap_eq]
    rw [hsmul, Derivation.map_smul, PowerSeries.derivative_polynomial_smul, derivative_X,
      one_smul, derivative_dilatedDeriv]
  rw [map_add, map_add, PowerSeries.derivative_C, zero_add, hterm, hterm] at hdf
  rw [hdf]; abel

/-- If `a : ℕ → K` satisfies `a (n + 1) = (n + 1 : K) * 2 ^ n * a n` for all `n : ℕ`, then
`f = PowerSeries.mk a` satisfies
`f = C (a 0) + X ^ 2 * dilatedDeriv 2 1 f + X * dilatedDeriv 2 0 f`. -/
theorem genFunc_eq_of_succ_mul_two_pow_rec {a : ℕ → K}
    (ha : ∀ n : ℕ, a (n + 1) = ((n : K) + 1) * (2 : K) ^ n * a n) :
    let f := PowerSeries.mk a
    f = PowerSeries.C (a 0) + PowerSeries.X ^ 2 * dilatedDeriv (2 : K) 1 f +
      PowerSeries.X * dilatedDeriv (2 : K) 0 f := by
  dsimp only; ext (_ | _ | n)
  · simp
  · simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
      zero_add, PowerSeries.coeff_X_pow_mul', show ¬ (2 ≤ 1) by omega,
      PowerSeries.coeff_succ_X_mul, dilatedDeriv_zero, PowerSeries.coeff_rescale, pow_zero, one_mul,
      ha 0, Nat.cast_zero]
  · simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C,
      show n + 1 + 1 ≠ 0 by omega, ↓reduceIte, zero_add, PowerSeries.coeff_X_pow_mul',
      show 2 ≤ n + 1 + 1 by omega, show n + 1 + 1 - 2 = n by omega, coeff_dilatedDeriv,
      Nat.descFactorial_one, PowerSeries.coeff_succ_X_mul, dilatedDeriv_zero,
      PowerSeries.coeff_rescale, ha (n + 1), Nat.cast_add, Nat.cast_one]; ring

/-- If `a : ℕ → K` satisfies `a (n + 2) = a (n + 1) + 2 ^ n * a n` for all `n : ℕ`, then
`f = PowerSeries.mk a` satisfies
`f = C (a 0) + C (a 1 - a 0) * X + X * f + X ^ 2 * rescale 2 f`. -/
theorem genFunc_eq_of_add_two_pow_rec {a : ℕ → K}
    (ha : ∀ n : ℕ, a (n + 2) = a (n + 1) + (2 : K) ^ n * a n) :
    let f := PowerSeries.mk a
    f = PowerSeries.C (a 0) + PowerSeries.C (a 1 - a 0) * PowerSeries.X +
      PowerSeries.X * f + PowerSeries.X ^ 2 * PowerSeries.rescale (2 : K) f := by
  dsimp only; ext (_ | _ | n)
  · simp
  · simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
      zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', show ¬ (2 ≤ 1) by omega]; ring
  · simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C,
      show n + 1 + 1 ≠ 0 by omega, ↓reduceIte, zero_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, show n + 1 + 1 ≠ 1 by omega, mul_zero, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', show 2 ≤ n + 1 + 1 by omega, show n + 1 + 1 - 2 = n by omega,
      PowerSeries.coeff_rescale, ha n]

end Examples34

end Papers.arxiv_2201_08035

