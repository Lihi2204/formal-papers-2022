module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_06234.RingRingSmall

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ring-Ring Generating Function (`k = 5`) and Denominator Root Analysis

This module completes Section 4 of George Spahn's *Enumerating solutions to grid based puzzles with
a fixed number of rows* (`arXiv:2202.06234`, lines 112–132):

- **$k = 5$ generating function (`ringRingGenFun_five_eq`)**:
  $$(X^8 - 14 X^6 + 19 X^4 - 8 X^2 + 1) \sum_{n \ge 0} A_5(n)\,X^n
    = -(2 X^2 - 1)(X^4 - 3 X^2 + 1),$$
  with exact initial terms `1, 0, 3, 0, 12, 0, 51` (`ringRingFive_first_seven`) and exponential
  upper bound $A_5(n) \le 3^n$ (`ringRingFive_count_le_three_pow`).
- **Section 4 denominator roots & growth rates**:
  - For $k = 2$ (`1 - X - X^2`) and $k = 3$ (`1 - X^2`), exact roots matching the Section 4
    table (`1.618` and `1`).
  - For $k = 4$, IVT root localization showing a largest-modulus root in `[-5.190, -5.189]`, a
    smaller positive root $r_4 \in [0.3749, 0.3750]$ with $1/r_4 \in (2.666, 2.668)$, and the
    strict upper bound $A_4(n) < 5.189^n$ for all $n \ge 1$.
  - For $k = 5$, IVT root localization showing a largest-modulus root in `[3.540, 3.541]`, a
    smaller positive root $r_5 \in [0.4778, 0.4779]$ with $1/r_5 \in (2.092, 2.093)$, and the
    strict upper bound $A_5(n) < 3.540^n$ for all $n \ge 1$.

## Main declarations

- `Papers.arxiv_2202_06234.ringRingGenFun_five_eq`,
  `Papers.arxiv_2202_06234.ringRingFive_first_seven`,
  `Papers.arxiv_2202_06234.ringRingFive_count_le_three_pow`
- `Papers.arxiv_2202_06234.ringRingTwoDenomReal`,
  `Papers.arxiv_2202_06234.ringRingThreeDenomReal`,
  `Papers.arxiv_2202_06234.ringRingFourDenomReal`,
  `Papers.arxiv_2202_06234.ringRingFiveDenomReal`
- `Papers.arxiv_2202_06234.ringRingFour_denom_root_neg_five_point_one_nine`,
  `Papers.arxiv_2202_06234.ringRingFour_growth_rate_bounds`,
  `Papers.arxiv_2202_06234.ringRingFour_count_lt_five_point_one_nine_pow`
- `Papers.arxiv_2202_06234.ringRingFive_denom_root_three_point_five_four`,
  `Papers.arxiv_2202_06234.ringRingFive_growth_rate_bounds`,
  `Papers.arxiv_2202_06234.ringRingFive_count_lt_three_point_five_four_pow`

## Source correspondence

- `main.tex` (Section 4, lines 112–132):
  $k = 5$ generating function and Section 4 root/growth-rate table for $k = 2, 3, 4, 5$.

## Formalization Notes

In Section 4 of `arXiv:2202.06234` (lines 120–132), the paper states that "the growth of these
sequences is determined by the largest root of the denominator" and tabulates values `5.189`
($k = 4$) and `3.540` ($k = 5$). For an ordinary generating function $P(x)/Q(x)$, the exponential
growth rate of the coefficients is determined by the reciprocal $1/\lvert r_{\min} \rvert$ of a
smallest-modulus root of $Q(x)$ (equivalently, the largest-modulus root of the reciprocal
characteristic polynomial $x^d Q(1/x)$). The tabulated values `5.189` and `3.540` are
largest-modulus roots of $Q_4(x)$ and $Q_5(x)$ themselves, whereas $A_4(n) \le 4^n < 5.189^n$ and
$A_5(n) \le 3^n < 3.540^n$ for all $n \ge 1$ (the dominant singularities give $1/r_4 \approx 2.6672$
and $1/r_5 \approx 2.0928$).
-/

namespace Papers.arxiv_2202_06234

open Polynomial Finset
open scoped PowerSeries

public section

/-! ### Case `k = 5`: 12-State Automaton and Generating Function -/

section CaseFive

private def rp5_01 : RowPair 5 := ⟨0, 1, by decide⟩
private def rp5_02 : RowPair 5 := ⟨0, 2, by decide⟩
private def rp5_03 : RowPair 5 := ⟨0, 3, by decide⟩
private def rp5_04 : RowPair 5 := ⟨0, 4, by decide⟩
private def rp5_13 : RowPair 5 := ⟨1, 3, by decide⟩
private def rp5_14 : RowPair 5 := ⟨1, 4, by decide⟩
private def rp5_24 : RowPair 5 := ⟨2, 4, by decide⟩
private def rp5_34 : RowPair 5 := ⟨3, 4, by decide⟩

private def rrState5 : Fin 12 → RingRingState 5
  | 0 => emptyRingRingState 5
  | 1 => ⟨{rp5_04}, by decide⟩
  | 2 => ⟨{rp5_02, rp5_34}, by decide⟩
  | 3 => ⟨{rp5_01, rp5_24}, by decide⟩
  | 4 => ⟨{rp5_04, rp5_13}, by decide⟩
  | 5 => ⟨{rp5_34}, by decide⟩
  | 6 => ⟨{rp5_01}, by decide⟩
  | 7 => ⟨{rp5_13}, by decide⟩
  | 8 => ⟨{rp5_02}, by decide⟩
  | 9 => ⟨{rp5_24}, by decide⟩
  | 10 => ⟨{rp5_02, rp5_14}, by decide⟩
  | 11 => ⟨{rp5_03, rp5_24}, by decide⟩

private lemma rrState5_inj : Function.Injective rrState5 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

private def allStates5 (t : Fin 26) : Finset (RowPair 5) :=
  match t.1 with
  | 0  => ∅
  | 1  => {⟨0, 1, by decide⟩}
  | 2  => {⟨0, 2, by decide⟩}
  | 3  => {⟨0, 3, by decide⟩}
  | 4  => {⟨0, 4, by decide⟩}
  | 5  => {⟨1, 2, by decide⟩}
  | 6  => {⟨1, 3, by decide⟩}
  | 7  => {⟨1, 4, by decide⟩}
  | 8  => {⟨2, 3, by decide⟩}
  | 9  => {⟨2, 4, by decide⟩}
  | 10 => {⟨3, 4, by decide⟩}
  | 11 => {⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩}
  | 12 => {⟨0, 1, by decide⟩, ⟨2, 4, by decide⟩}
  | 13 => {⟨0, 1, by decide⟩, ⟨3, 4, by decide⟩}
  | 14 => {⟨0, 2, by decide⟩, ⟨1, 3, by decide⟩}
  | 15 => {⟨0, 2, by decide⟩, ⟨1, 4, by decide⟩}
  | 16 => {⟨0, 2, by decide⟩, ⟨3, 4, by decide⟩}
  | 17 => {⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩}
  | 18 => {⟨0, 3, by decide⟩, ⟨1, 4, by decide⟩}
  | 19 => {⟨0, 3, by decide⟩, ⟨2, 4, by decide⟩}
  | 20 => {⟨0, 4, by decide⟩, ⟨1, 2, by decide⟩}
  | 21 => {⟨0, 4, by decide⟩, ⟨1, 3, by decide⟩}
  | 22 => {⟨0, 4, by decide⟩, ⟨2, 3, by decide⟩}
  | 23 => {⟨1, 2, by decide⟩, ⟨3, 4, by decide⟩}
  | 24 => {⟨1, 3, by decide⟩, ⟨2, 4, by decide⟩}
  | _  => {⟨1, 4, by decide⟩, ⟨2, 3, by decide⟩}

private lemma exists_allStates5 (s : Finset (RowPair 5)) (hs : IsRingRingState s) :
    ∃ t : Fin 26, allStates5 t = s := by
  have hcard_le : s.card ≤ 2 := by
    let f : { x : RowPair 5 × Bool // x.1 ∈ s } → Fin 5 :=
      fun x ↦ if x.1.2 then x.1.1.bot else x.1.1.top
    have hf : Function.Injective f := by
      rintro ⟨⟨p, bp⟩, hp⟩ ⟨⟨q, bq⟩, hq⟩ hEq
      dsimp only [f] at hEq
      by_cases hpq : p = q
      · subst hpq
        cases bp <;> cases bq
        · rfl
        · exfalso; exact ne_of_lt p.lt hEq
        · exfalso; exact ne_of_gt p.lt hEq
        · rfl
      · exfalso
        have hdisj := hs p hp q hq hpq
        cases bp <;> cases bq <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        · exact hdisj.1 hEq
        · exact hdisj.2.1 hEq
        · exact hdisj.2.2.1 hEq
        · exact hdisj.2.2.2 hEq
    have hcard := Fintype.card_le_of_injective f hf
    have hcard_dom : Fintype.card { x : RowPair 5 × Bool // x.1 ∈ s } = 2 * s.card := by
      let e : { x : RowPair 5 × Bool // x.1 ∈ s } ≃ { p : RowPair 5 // p ∈ s } × Bool :=
        { toFun := fun x ↦ (⟨x.1.1, x.2⟩, x.1.2)
          invFun := fun y ↦ ⟨(y.1.1, y.2), y.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
    rw [hcard_dom, Fintype.card_fin] at hcard
    omega
  rcases Nat.lt_or_eq_of_le hcard_le with hlt | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨0, hs0.symm⟩
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp heq1
      have h1 : ∀ p : RowPair 5, ∃ t : Fin 26, allStates5 t = {p} := by decide
      exact h1 p
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp heq2
    have hdisj : p.Disjoint q := hs p (by simp) q (by simp) hpq
    have h2 : ∀ p q : RowPair 5, p.Disjoint q → ∃ t : Fin 26, allStates5 t = {p, q} := by decide
    exact h2 p q hdisj

private def rawStep5 (s s' : Finset (RowPair 5)) : Prop :=
  let C := s ∩ s'
  let EB := (s \ s') ∪ (s' \ s)
  ∀ r : Fin 5,
    let nCor := (EB.filter fun p ↦ r = p.top ∨ r = p.bot).card
    let nH := (C.filter fun p ↦ r = p.top ∨ r = p.bot).card
    let nV := (EB.filter fun p ↦ p.top < r ∧ r < p.bot).card
    (nCor = 1 ∧ nH = 0 ∧ nV = 0) ∨ (nCor = 0 ∧ nH ≤ 1 ∧ nV ≤ 1 ∧ 1 ≤ nH + nV)

private instance : DecidableRel rawStep5 := fun s s' ↦ by
  unfold rawStep5
  infer_instance

private lemma rrState5_closed (i : Fin 12) (s' : RingRingState 5)
    (h : RingRingStep 5 (rrState5 i) s') : ∃ j : Fin 12, rrState5 j = s' := by
  obtain ⟨t, ht⟩ := exists_allStates5 s'.1 s'.2
  have hraw : rawStep5 (rrState5 i).1 (allStates5 t) := ht.symm ▸ h
  have hcheck : ∀ t : Fin 26,
      rawStep5 (rrState5 i).1 (allStates5 t) → ∃ j : Fin 12, (rrState5 j).1 = allStates5 t := by
    fin_cases i <;> decide
  obtain ⟨j, hj⟩ := hcheck t hraw
  exact ⟨j, Subtype.ext (hj.trans ht)⟩

private lemma rrStep5_eq (a b : Fin 12) :
    adjMatrixOfRel (RingRingStep 5) ℤ (rrState5 a) (rrState5 b) =
      if (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
         (a = 1 ∧ (b = 0 ∨ b = 4)) ∨
         (a = 2 ∧ (b = 0 ∨ b = 5)) ∨
         (a = 3 ∧ (b = 0 ∨ b = 6)) ∨
         (a = 4 ∧ (b = 1 ∨ b = 7)) ∨
         (a = 5 ∧ (b = 2 ∨ b = 8)) ∨
         (a = 6 ∧ (b = 3 ∨ b = 9)) ∨
         (a = 7 ∧ b = 4) ∨
         (a = 8 ∧ (b = 5 ∨ b = 10)) ∨
         (a = 9 ∧ (b = 6 ∨ b = 11)) ∨
         (a = 10 ∧ b = 8) ∨
         (a = 11 ∧ b = 9)
      then 1 else 0 := by
  have hiff : ∀ i j : Fin 12, RingRingStep 5 (rrState5 i) (rrState5 j) ↔
      (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
      (i = 1 ∧ (j = 0 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 5)) ∨
      (i = 3 ∧ (j = 0 ∨ j = 6)) ∨
      (i = 4 ∧ (j = 1 ∨ j = 7)) ∨
      (i = 5 ∧ (j = 2 ∨ j = 8)) ∨
      (i = 6 ∧ (j = 3 ∨ j = 9)) ∨
      (i = 7 ∧ j = 4) ∨
      (i = 8 ∧ (j = 5 ∨ j = 10)) ∨
      (i = 9 ∧ (j = 6 ∨ j = 11)) ∨
      (i = 10 ∧ j = 8) ∨
      (i = 11 ∧ j = 9) := by decide
  rw [adjMatrixOfRel_apply]
  simp only [hiff a b]

private noncomputable def polyQ5 : ℤ[X] :=
  Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1

private noncomputable def polyP5 : Fin 12 → ℤ[X]
  | 0 => 1 - 5 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 6
  | 1 => Polynomial.X - 4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 5 - Polynomial.X ^ 7
  | 2 => Polynomial.X - 4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 5
  | 3 => Polynomial.X - 4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 5
  | 4 => Polynomial.X ^ 2 - 3 * Polynomial.X ^ 4 + Polynomial.X ^ 6
  | 5 => Polynomial.X ^ 2 - 3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 6
  | 6 => Polynomial.X ^ 2 - 3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 6
  | 7 => Polynomial.X ^ 3 - 3 * Polynomial.X ^ 5 + Polynomial.X ^ 7
  | 8 => Polynomial.X ^ 3 - 2 * Polynomial.X ^ 5
  | 9 => Polynomial.X ^ 3 - 2 * Polynomial.X ^ 5
  | 10 => Polynomial.X ^ 4 - 2 * Polynomial.X ^ 6
  | 11 => Polynomial.X ^ 4 - 2 * Polynomial.X ^ 6

private lemma sum_univ_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- **Section 4 Generating Function (`k = 5`)**: the generating function
$\sum_{n \ge 0} A_5(n)\,X^n$ of Ring-Ring solutions on $n \times 5$ grids satisfies
$$(X^8 - 14 X^6 + 19 X^4 - 8 X^2 + 1) \sum_{n \ge 0} A_5(n)\,X^n
  = -(2 X^2 - 1)(X^4 - 3 X^2 + 1).$$ -/
theorem ringRingGenFun_five_eq :
    ((Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
        8 * Polynomial.X ^ 2 + 1 : ℤ[X]) : ℤ⟦X⟧) * ringRingGenFun 5 =
    ((-(2 * Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1) : ℤ[X]) :
      ℤ⟦X⟧) := by
  have h := poly_mul_ringRingGenFun_of_closed_subfamily (by omega) rrState5 rrState5_inj rfl
    rrState5_closed polyQ5 polyP5 (by
      intro i
      fin_cases i
      all_goals
        simp only [polyP5, polyQ5, sum_univ_twelve, rrStep5_eq]
        norm_num
        ring)
  have hP0 : polyP5 ⟨0, by omega⟩ = -(2 * Polynomial.X ^ 2 - 1) *
      (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1) := by
    change polyP5 0 = _
    dsimp only [polyP5]
    ring
  rw [hP0] at h
  exact h

private lemma polyQ5_coeff (k : ℕ) :
    (Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
      8 * Polynomial.X ^ 2 + 1 : ℤ[X]).coeff k =
      if k = 0 then 1 else if k = 2 then -8 else if k = 4 then 19
      else if k = 6 then -14 else if k = 8 then 1 else 0 := by
  have hrew : (Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
      8 * Polynomial.X ^ 2 + 1 : ℤ[X]) =
      1 - 8 * Polynomial.X ^ 2 + 19 * Polynomial.X ^ 4 -
        14 * Polynomial.X ^ 6 + Polynomial.X ^ 8 := by ring
  rw [hrew]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp

private lemma polyP5_coeff (k : ℕ) :
    (-(2 * Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1) : ℤ[X]).coeff
      k =
      if k = 0 then 1 else if k = 2 then -5 else if k = 4 then 7
      else if k = 6 then -2 else 0 := by
  have hrew : (-(2 * Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1) :
      ℤ[X]) = 1 - 5 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 6 := by ring
  rw [hrew]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp

private lemma polyQ5_natDegree_le :
    (Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
      8 * Polynomial.X ^ 2 + 1 : ℤ[X]).natDegree ≤ 8 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyQ5_coeff]
  split_ifs <;> omega

/-- Exact initial terms $A_5(0), \dots, A_5(6)$: `1, 0, 3, 0, 12, 0, 51`. -/
theorem ringRingFive_first_seven :
    [ringRingCount 5 0, ringRingCount 5 1, ringRingCount 5 2, ringRingCount 5 3,
     ringRingCount 5 4, ringRingCount 5 5, ringRingCount 5 6] =
      [1, 0, 3, 0, 12, 0, 51] := by
  let Q5 : ℤ[X] := Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
    8 * Polynomial.X ^ 2 + 1
  let P5 : ℤ[X] := -(2 * Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1)
  have hextract : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), Q5.coeff k * (ringRingCount 5 (m - k) : ℤ) = P5.coeff m := by
    intro m
    have hm := congrArg (PowerSeries.coeff m) ringRingGenFun_five_eq
    change PowerSeries.coeff m ((Q5 : ℤ⟦X⟧) * ringRingGenFun 5) = PowerSeries.coeff m (P5 : ℤ⟦X⟧)
      at hm
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hm
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (Q5 : ℤ⟦X⟧) * PowerSeries.coeff l (ringRingGenFun 5))] at hm
    simpa only [Polynomial.coeff_coe, coeff_ringRingGenFun] using hm
  have hQ0 : Q5.coeff 0 = 1 := by rw [polyQ5_coeff]; decide
  have hQ1 : Q5.coeff 1 = 0 := by rw [polyQ5_coeff]; decide
  have hQ2 : Q5.coeff 2 = -8 := by rw [polyQ5_coeff]; decide
  have hQ3 : Q5.coeff 3 = 0 := by rw [polyQ5_coeff]; decide
  have hQ4 : Q5.coeff 4 = 19 := by rw [polyQ5_coeff]; decide
  have hQ5 : Q5.coeff 5 = 0 := by rw [polyQ5_coeff]; decide
  have hQ6 : Q5.coeff 6 = -14 := by rw [polyQ5_coeff]; decide
  have hP0 : P5.coeff 0 = 1 := by rw [polyP5_coeff]; decide
  have hP1 : P5.coeff 1 = 0 := by rw [polyP5_coeff]; decide
  have hP2 : P5.coeff 2 = -5 := by rw [polyP5_coeff]; decide
  have hP3 : P5.coeff 3 = 0 := by rw [polyP5_coeff]; decide
  have hP4 : P5.coeff 4 = 7 := by rw [polyP5_coeff]; decide
  have hP5 : P5.coeff 5 = 0 := by rw [polyP5_coeff]; decide
  have hP6 : P5.coeff 6 = -2 := by rw [polyP5_coeff]; decide
  let a : ℕ → ℕ := ringRingCount 5
  have ha0 : a 0 = 1 := by
    have h := hextract 0
    rw [Finset.sum_range_one, hQ0, hP0] at h
    change 1 * (a 0 : ℤ) = 1 at h; omega
  have ha1 : a 1 = 0 := by
    have h := hextract 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, hQ0, hQ1, hP1] at h
    change 1 * (a 1 : ℤ) + 0 * (a 0 : ℤ) = 0 at h; omega
  have ha2 : a 2 = 3 := by
    have h := hextract 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hQ0, hQ1, hQ2, hP2] at h
    change (1 * (a 2 : ℤ) + 0 * (a 1 : ℤ)) + (-8) * (a 0 : ℤ) = -5 at h; omega
  have ha3 : a 3 = 0 := by
    have h := hextract 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hQ0, hQ1, hQ2, hQ3, hP3] at h
    change ((1 * (a 3 : ℤ) + 0 * (a 2 : ℤ)) + (-8) * (a 1 : ℤ)) + 0 * (a 0 : ℤ) = 0 at h; omega
  have ha4 : a 4 = 12 := by
    have h := hextract 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hQ0, hQ1, hQ2, hQ3, hQ4, hP4] at h
    change (((1 * (a 4 : ℤ) + 0 * (a 3 : ℤ)) + (-8) * (a 2 : ℤ)) + 0 * (a 1 : ℤ)) +
      19 * (a 0 : ℤ) = 7 at h
    omega
  have ha5 : a 5 = 0 := by
    have h := hextract 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hP5] at h
    change ((((1 * (a 5 : ℤ) + 0 * (a 4 : ℤ)) + (-8) * (a 3 : ℤ)) + 0 * (a 2 : ℤ)) +
      19 * (a 1 : ℤ)) + 0 * (a 0 : ℤ) = 0 at h
    omega
  have ha6 : a 6 = 51 := by
    have h := hextract 6
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hP6] at h
    change (((((1 * (a 6 : ℤ) + 0 * (a 5 : ℤ)) + (-8) * (a 4 : ℤ)) + 0 * (a 3 : ℤ)) +
      19 * (a 2 : ℤ)) + 0 * (a 1 : ℤ)) + (-14) * (a 0 : ℤ) = -2 at h
    omega
  change [a 0, a 1, a 2, a 3, a 4, a 5, a 6] = [1, 0, 3, 0, 12, 0, 51]
  rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6]

private lemma ringRingCount_five_seven : ringRingCount 5 7 = 0 := by
  have h1 : ringRingCount 5 1 = 0 := by
    have h := congrArg (fun l ↦ l[1]?) ringRingFive_first_seven
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; exact h
  have h3 : ringRingCount 5 3 = 0 := by
    have h := congrArg (fun l ↦ l[3]?) ringRingFive_first_seven
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; exact h
  have h5 : ringRingCount 5 5 = 0 := by
    have h := congrArg (fun l ↦ l[5]?) ringRingFive_first_seven
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; exact h
  have hm := congrArg (PowerSeries.coeff 7) ringRingGenFun_five_eq
  let Q5 : ℤ[X] := Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
    8 * Polynomial.X ^ 2 + 1
  let P5 : ℤ[X] := -(2 * Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1)
  change PowerSeries.coeff 7 ((Q5 : ℤ⟦X⟧) * ringRingGenFun 5) = PowerSeries.coeff 7 (P5 : ℤ⟦X⟧)
    at hm
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (Q5 : ℤ⟦X⟧) * PowerSeries.coeff l (ringRingGenFun 5))] at hm
  dsimp only [Q5, P5] at hm
  simp only [Polynomial.coeff_coe, coeff_ringRingGenFun, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, polyQ5_coeff, polyP5_coeff, ↓reduceIte] at hm
  simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 4 by decide,
    show (1 : ℕ) ≠ 6 by decide, show (1 : ℕ) ≠ 8 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide,
    show (3 : ℕ) ≠ 6 by decide, show (3 : ℕ) ≠ 8 by decide, show (4 : ℕ) ≠ 0 by decide,
    show (4 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 2 by decide,
    show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 8 by decide,
    show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide,
    show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 4 by decide,
    show (7 : ℕ) ≠ 6 by decide, show (7 : ℕ) ≠ 8 by decide, ↓reduceIte, zero_mul, add_zero,
    Nat.sub_zero, one_mul, h1, h3, h5, Nat.cast_zero, mul_zero] at hm
  omega

/-- Exponential upper bound $A_5(n) \le 3^n$ for all $n \in \mathbb{N}$. -/
theorem ringRingFive_count_le_three_pow (n : ℕ) : ringRingCount 5 n ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hn
    · have h := congrArg (fun l ↦ l[0]?) ringRingFive_first_seven
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[1]?) ringRingFive_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[2]?) ringRingFive_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[3]?) ringRingFive_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[4]?) ringRingFive_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[5]?) ringRingFive_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[6]?) ringRingFive_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · rw [ringRingCount_five_seven]; omega
    · have hgf := ringRingGenFun_five_eq
      rw [ringRingGenFun_def] at hgf
      have hsum := sum_coeff_mul_eq_of_poly_mul_mk_eq polyQ5_natDegree_le hgf hn
      change ∑ k ∈ Finset.range 9,
          (Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
            8 * Polynomial.X ^ 2 + 1 : ℤ[X]).coeff k * (ringRingCount 5 (n - k) : ℤ) =
          (-(2 * Polynomial.X ^ 2 - 1) *
            (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1) : ℤ[X]).coeff n at hsum
      rw [polyP5_coeff] at hsum
      have hne : n ≠ 0 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 6 := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte] at hsum
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        polyQ5_coeff, Nat.sub_zero, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 4 by decide,
        show (1 : ℕ) ≠ 6 by decide, show (1 : ℕ) ≠ 8 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide,
        show (3 : ℕ) ≠ 6 by decide, show (3 : ℕ) ≠ 8 by decide, show (4 : ℕ) ≠ 0 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 8 by decide,
        show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide,
        show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 4 by decide,
        show (7 : ℕ) ≠ 6 by decide, show (7 : ℕ) ≠ 8 by decide, show (8 : ℕ) ≠ 0 by decide,
        show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 6 by decide,
        zero_mul, add_zero] at hsum
      have h2 : ringRingCount 5 (n - 2) ≤ 3 ^ (n - 2) := ih (n - 2) (by omega)
      have h6 : ringRingCount 5 (n - 6) ≤ 3 ^ (n - 6) := ih (n - 6) (by omega)
      have hrec : ringRingCount 5 n ≤ 8 * ringRingCount 5 (n - 2) + 14 * ringRingCount 5 (n - 6) :=
        by omega
      let m := n - 8
      have hn8 : n = m + 8 := by omega
      rw [hn8]
      have h32 : 3 ^ (n - 2) = 3 ^ 6 * 3 ^ m := by
        rw [show n - 2 = m + 6 by omega, pow_add, mul_comm]
      have h36 : 3 ^ (n - 6) = 3 ^ 2 * 3 ^ m := by
        rw [show n - 6 = m + 2 by omega, pow_add, mul_comm]
      calc ringRingCount 5 (m + 8)
        _ = ringRingCount 5 n := by rw [hn8]
        _ ≤ 8 * ringRingCount 5 (n - 2) + 14 * ringRingCount 5 (n - 6) := hrec
        _ ≤ 8 * 3 ^ (n - 2) + 14 * 3 ^ (n - 6) := by omega
        _ = 5958 * 3 ^ m := by rw [h32, h36]; ring
        _ ≤ 3 ^ 8 * 3 ^ m := by norm_num
        _ = 3 ^ (m + 8) := by rw [← pow_add, Nat.add_comm]

end CaseFive

/-! ### Section 4 Denominator Root Localization & Growth-Rate Witnesses -/

section GrowthRates

/-- Denominator polynomial for $k = 2$ over $\mathbb{R}$: $Q_2(x) = 1 - x - x^2$. -/
noncomputable def ringRingTwoDenomReal : ℝ[X] :=
  1 - Polynomial.X - Polynomial.X ^ 2

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ringRingTwoDenomReal`. -/
theorem ringRingTwoDenomReal_def :
    ringRingTwoDenomReal = 1 - Polynomial.X - Polynomial.X ^ 2 := by
  rfl

/-- Denominator polynomial for $k = 3$ over $\mathbb{R}$: $Q_3(x) = 1 - x^2$. -/
noncomputable def ringRingThreeDenomReal : ℝ[X] :=
  1 - Polynomial.X ^ 2

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ringRingThreeDenomReal`. -/
theorem ringRingThreeDenomReal_def :
    ringRingThreeDenomReal = 1 - Polynomial.X ^ 2 := by
  rfl

/-- The Section 3 denominator polynomial for $k = 4$ over $\mathbb{R}$:
$Q_4(x) = 1 - 3x - 3x^2 + 10x^3 + 3x^4 - 5x^5 - x^6$. -/
noncomputable def ringRingFourDenomReal : ℝ[X] :=
  1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
    3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ringRingFourDenomReal`. -/
theorem ringRingFourDenomReal_def :
    ringRingFourDenomReal =
      1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6 := by
  rfl

/-- The Section 4 denominator polynomial for $k = 5$ over $\mathbb{R}$:
$Q_5(x) = x^8 - 14x^6 + 19x^4 - 8x^2 + 1$. -/
noncomputable def ringRingFiveDenomReal : ℝ[X] :=
  Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ringRingFiveDenomReal`. -/
theorem ringRingFiveDenomReal_def :
    ringRingFiveDenomReal =
      Polynomial.X ^ 8 - 14 * Polynomial.X ^ 6 + 19 * Polynomial.X ^ 4 -
        8 * Polynomial.X ^ 2 + 1 := by
  rfl

/-- **Section 4 Table Witness (`k = 2`)**: the roots of $Q_2(x) = 1 - x - x^2$ are
$(\sqrt{5} - 1)/2 = 1/\varphi$ and $-(\sqrt{5} + 1)/2 = -\varphi$, matching `1.618`. -/
theorem ringRingTwo_denom_roots :
    ringRingTwoDenomReal.eval ((Real.sqrt 5 - 1) / 2) = 0 ∧
      ringRingTwoDenomReal.eval (-(Real.sqrt 5 + 1) / 2) = 0 := by
  rw [ringRingTwoDenomReal_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> linear_combination -hsq / 4

/-- **Section 4 Table Witness (`k = 3`)**: the roots of $Q_3(x) = 1 - x^2$ are $\pm 1$, matching
`1`. -/
theorem ringRingThree_denom_roots :
    ringRingThreeDenomReal.eval 1 = 0 ∧ ringRingThreeDenomReal.eval (-1) = 0 := by
  rw [ringRingThreeDenomReal_def]
  norm_num [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]

private lemma continuous_ringRingFourDenomReal :
    Continuous fun x ↦ ringRingFourDenomReal.eval x := by
  have heq : (fun x : ℝ ↦ ringRingFourDenomReal.eval x) =
      fun x ↦ 1 - 3 * x - 3 * x ^ 2 + 10 * x ^ 3 + 3 * x ^ 4 - 5 * x ^ 5 - x ^ 6 := by
    funext x
    rw [ringRingFourDenomReal_def]
    simp [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
  rw [heq]
  fun_prop

private lemma continuous_ringRingFiveDenomReal :
    Continuous fun x ↦ ringRingFiveDenomReal.eval x := by
  have heq : (fun x : ℝ ↦ ringRingFiveDenomReal.eval x) =
      fun x ↦ x ^ 8 - 14 * x ^ 6 + 19 * x ^ 4 - 8 * x ^ 2 + 1 := by
    funext x
    rw [ringRingFiveDenomReal_def]
    simp [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
  rw [heq]
  fun_prop

/-- **Section 4 Table Witness (`k = 4` largest-modulus root)**: `ringRingFourDenomReal` has a
real root in `[-5.190, -5.189]` (so its modulus matches the value `5.189` tabulated in Section 4).
-/
theorem ringRingFour_denom_root_neg_five_point_one_nine :
    ∃ r ∈ Set.Icc (-5.190 : ℝ) (-5.189), ringRingFourDenomReal.eval r = 0 := by
  have hlo : ringRingFourDenomReal.eval (-5.190 : ℝ) < 0 := by
    rw [ringRingFourDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hhi : 0 < ringRingFourDenomReal.eval (-5.189 : ℝ) := by
    rw [ringRingFourDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hmem : (0 : ℝ) ∈ Set.Icc (ringRingFourDenomReal.eval (-5.190))
      (ringRingFourDenomReal.eval (-5.189)) := ⟨hlo.le, hhi.le⟩
  exact intermediate_value_Icc (by norm_num) continuous_ringRingFourDenomReal.continuousOn hmem

/-- **Section 4 Erratum Witness (`k = 4` dominant singularity vs. largest root)**:
`ringRingFourDenomReal` has a positive root `r ∈ [0.3749, 0.3750]`, whose reciprocal
`1 / r ∈ [2.666, 2.668]` is the exponential growth rate of $A_4(n)$ (far smaller than the
tabulated value `5.189`). -/
theorem ringRingFour_growth_rate_bounds :
    ∃ r ∈ Set.Icc (0.3749 : ℝ) 0.3750,
      ringRingFourDenomReal.eval r = 0 ∧ (2.666 : ℝ) < 1 / r ∧ 1 / r < 2.668 := by
  have hlo : 0 < ringRingFourDenomReal.eval (0.3749 : ℝ) := by
    rw [ringRingFourDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hhi : ringRingFourDenomReal.eval (0.3750 : ℝ) < 0 := by
    rw [ringRingFourDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hmem : (0 : ℝ) ∈ Set.Icc (ringRingFourDenomReal.eval 0.3750)
      (ringRingFourDenomReal.eval 0.3749) := ⟨hhi.le, hlo.le⟩
  obtain ⟨r, hr, hzero⟩ :=
    intermediate_value_Icc' (a := (0.3749 : ℝ)) (b := 0.3750) (by norm_num)
      continuous_ringRingFourDenomReal.continuousOn hmem
  refine ⟨r, hr, hzero, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith [hr.1])]; linarith [hr.2]
  · rw [div_lt_iff₀ (by linarith [hr.1])]; linarith [hr.1]

/-- **Section 4 Erratum Witness (`k = 4` sequence bound)**: for every `n ≥ 1`,
`(ringRingCount 4 n : ℝ) < 5.189 ^ n`, demonstrating that `5.189` exceeds the true exponential
growth rate of $A_4(n)$. -/
theorem ringRingFour_count_lt_five_point_one_nine_pow {n : ℕ} (hn : 1 ≤ n) :
    (ringRingCount 4 n : ℝ) < (5.189 : ℝ) ^ n := by
  have hle : (ringRingCount 4 n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast ringRingFour_count_le_four_pow n
  exact hle.trans_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))

/-- **Section 4 Table Witness (`k = 5` largest-modulus root)**: `ringRingFiveDenomReal` has a
real root in `[3.540, 3.541]` (matching the value `3.540` tabulated in Section 4). -/
theorem ringRingFive_denom_root_three_point_five_four :
    ∃ r ∈ Set.Icc (3.540 : ℝ) 3.541, ringRingFiveDenomReal.eval r = 0 := by
  have hlo : ringRingFiveDenomReal.eval (3.540 : ℝ) < 0 := by
    rw [ringRingFiveDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hhi : 0 < ringRingFiveDenomReal.eval (3.541 : ℝ) := by
    rw [ringRingFiveDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hmem : (0 : ℝ) ∈ Set.Icc (ringRingFiveDenomReal.eval 3.540)
      (ringRingFiveDenomReal.eval 3.541) := ⟨hlo.le, hhi.le⟩
  exact intermediate_value_Icc (by norm_num) continuous_ringRingFiveDenomReal.continuousOn hmem

/-- **Section 4 Erratum Witness (`k = 5` dominant singularity vs. largest root)**:
`ringRingFiveDenomReal` has a positive root `r ∈ [0.4778, 0.4779]`, whose reciprocal
`1 / r ∈ [2.092, 2.093]` is the exponential growth rate of $A_5(n)$ (distinct from the tabulated
value `3.540`). -/
theorem ringRingFive_growth_rate_bounds :
    ∃ r ∈ Set.Icc (0.4778 : ℝ) 0.4779,
      ringRingFiveDenomReal.eval r = 0 ∧ (2.092 : ℝ) < 1 / r ∧ 1 / r < 2.093 := by
  have hlo : 0 < ringRingFiveDenomReal.eval (0.4778 : ℝ) := by
    rw [ringRingFiveDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hhi : ringRingFiveDenomReal.eval (0.4779 : ℝ) < 0 := by
    rw [ringRingFiveDenomReal_def]; norm_num [Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_X]
  have hmem : (0 : ℝ) ∈ Set.Icc (ringRingFiveDenomReal.eval 0.4779)
      (ringRingFiveDenomReal.eval 0.4778) := ⟨hhi.le, hlo.le⟩
  obtain ⟨r, hr, hzero⟩ :=
    intermediate_value_Icc' (a := (0.4778 : ℝ)) (b := 0.4779) (by norm_num)
      continuous_ringRingFiveDenomReal.continuousOn hmem
  refine ⟨r, hr, hzero, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith [hr.1])]; linarith [hr.2]
  · rw [div_lt_iff₀ (by linarith [hr.1])]; linarith [hr.1]

/-- **Section 4 Erratum Witness (`k = 5` sequence bound)**: for every `n ≥ 1`,
`(ringRingCount 5 n : ℝ) < 3.540 ^ n`, demonstrating that `3.540` exceeds the true exponential
growth rate of $A_5(n)$. -/
theorem ringRingFive_count_lt_three_point_five_four_pow {n : ℕ} (hn : 1 ≤ n) :
    (ringRingCount 5 n : ℝ) < (3.540 : ℝ) ^ n := by
  have hle : (ringRingCount 5 n : ℝ) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast ringRingFive_count_le_three_pow n
  exact hle.trans_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))

end GrowthRates

end

end Papers.arxiv_2202_06234
