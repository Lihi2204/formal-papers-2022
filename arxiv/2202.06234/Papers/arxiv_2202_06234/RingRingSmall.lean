module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_06234.RingRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Generating Functions for Ring-Ring (`k = 2, 3, 4`)

This module proves the exact rational generating functions for the Ring-Ring puzzle from Sections
2–4 of George Spahn's *Enumerating solutions to grid based puzzles with a fixed number of rows*
(`arXiv:2202.06234`) for $k = 2, 3, 4$, together with the concrete $6 \times 4$ solution
`AKGCLF` from Section 2, the Section 2 transition verifications from $\emptyset$ (`A, B`) and
$\{1, 2\}$ (`J, O`), the first $7$ terms for $k = 4$, and the exponential upper bound
$A_4(n) \le 4^n$.

## Main declarations

- `Papers.arxiv_2202_06234.ringRingGenFun_two_eq`
- `Papers.arxiv_2202_06234.ringRingGenFun_three_eq`
- `Papers.arxiv_2202_06234.ringRingGenFun_four_eq`
- `Papers.arxiv_2202_06234.ringRingFour_AKGCLF_witness`
- `Papers.arxiv_2202_06234.ringRingFour_first_seven`
- `Papers.arxiv_2202_06234.ringRingFour_count_le_four_pow`

## Source correspondence

- `main.tex` (Sections 2–4, lines 30–125):
  $k = 4$ finite state machine, `AKGCLF` $6 \times 4$ example, $k = 4$ generating function,
  and generating functions for $k = 2, 3$.

## Formalization Notes

None in this module (see `Papers.arxiv_2202_06234.RingRingFive` for Section 4 root bounds).
-/

namespace Papers.arxiv_2202_06234

open Polynomial Finset
open scoped PowerSeries

public section

/-! ### Case `k = 2`: Shifted Fibonacci Generating Function -/

section CaseTwo

private def rp2 : RowPair 2 := ⟨0, 1, by decide⟩

private def rrState2 : Fin 2 → RingRingState 2
  | 0 => emptyRingRingState 2
  | 1 => ⟨{rp2}, by decide⟩

private lemma rrState2_inj : Function.Injective rrState2 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

private lemma rrState2_closed (i : Fin 2) (s' : RingRingState 2)
    (h : RingRingStep 2 (rrState2 i) s') : ∃ j : Fin 2, rrState2 j = s' := by
  have hall : ∀ i : Fin 2, ∀ s' : RingRingState 2,
      RingRingStep 2 (rrState2 i) s' → ∃ j : Fin 2, rrState2 j = s' := by decide
  exact hall i s' h

private lemma rrStep2_eq (a b : Fin 2) :
    adjMatrixOfRel (RingRingStep 2) ℤ (rrState2 a) (rrState2 b) =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 0 ∨ b = 1)) then 1 else 0 := by
  have hiff : ∀ i j : Fin 2, RingRingStep 2 (rrState2 i) (rrState2 j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 0 ∨ j = 1)) := by decide
  rw [adjMatrixOfRel_apply]
  simp only [hiff a b]

/-- **Section 4 Generating Function (`k = 2`)**: the generating function
$\sum_{n \ge 0} A_2(n)\,X^n$ of Ring-Ring solutions on $n \times 2$ grids satisfies
$$(1 - X - X^2) \sum_{n \ge 0} A_2(n)\,X^n = 1 - X.$$ -/
theorem ringRingGenFun_two_eq :
    ((1 - Polynomial.X - Polynomial.X ^ 2 : ℤ[X]) : ℤ⟦X⟧) * ringRingGenFun 2 =
      ((1 - Polynomial.X : ℤ[X]) : ℤ⟦X⟧) := by
  let Q : ℤ[X] := 1 - Polynomial.X - Polynomial.X ^ 2
  let P : Fin 2 → ℤ[X] := ![1 - Polynomial.X, Polynomial.X]
  refine poly_mul_ringRingGenFun_of_closed_subfamily (by omega) rrState2 rrState2_inj rfl
    rrState2_closed Q P ?_
  intro i
  fin_cases i
  · simp only [P, Q, Fin.sum_univ_two, rrStep2_eq]
    norm_num
    ring
  · simp only [P, Q, Fin.sum_univ_two, rrStep2_eq]
    norm_num

end CaseTwo

/-! ### Case `k = 3`: Alternating Period-2 Generating Function -/

section CaseThree

private def rp3_02 : RowPair 3 := ⟨0, 2, by decide⟩

private def rrState3 : Fin 2 → RingRingState 3
  | 0 => emptyRingRingState 3
  | 1 => ⟨{rp3_02}, by decide⟩

private lemma rrState3_inj : Function.Injective rrState3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

private lemma rrState3_closed (i : Fin 2) (s' : RingRingState 3)
    (h : RingRingStep 3 (rrState3 i) s') : ∃ j : Fin 2, rrState3 j = s' := by
  have hall : ∀ i : Fin 2, ∀ s' : RingRingState 3,
      RingRingStep 3 (rrState3 i) s' → ∃ j : Fin 2, rrState3 j = s' := by decide
  exact hall i s' h

private lemma rrStep3_eq (a b : Fin 2) :
    adjMatrixOfRel (RingRingStep 3) ℤ (rrState3 a) (rrState3 b) =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0 := by
  have hiff : ∀ i j : Fin 2, RingRingStep 3 (rrState3 i) (rrState3 j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  rw [adjMatrixOfRel_apply]
  simp only [hiff a b]

/-- **Section 4 Generating Function (`k = 3`)**: the generating function
$\sum_{n \ge 0} A_3(n)\,X^n$ of Ring-Ring solutions on $n \times 3$ grids satisfies
$$(1 - X^2) \sum_{n \ge 0} A_3(n)\,X^n = 1.$$ -/
theorem ringRingGenFun_three_eq :
    ((1 - Polynomial.X ^ 2 : ℤ[X]) : ℤ⟦X⟧) * ringRingGenFun 3 = (1 : ℤ⟦X⟧) := by
  let Q : ℤ[X] := 1 - Polynomial.X ^ 2
  let P : Fin 2 → ℤ[X] := ![1, Polynomial.X]
  have h := poly_mul_ringRingGenFun_of_closed_subfamily (by omega) rrState3 rrState3_inj rfl
    rrState3_closed Q P (by
      intro i
      fin_cases i
      · simp only [P, Q, Fin.sum_univ_two, rrStep3_eq]
        norm_num
        ring
      · simp only [P, Q, Fin.sum_univ_two, rrStep3_eq]
        norm_num)
  have hP0 : P ⟨0, by omega⟩ = 1 := rfl
  rw [hP0, Polynomial.coe_one] at h
  exact h

end CaseThree

/-! ### Case `k = 4`: 7-State Automaton, Generating Function, and `AKGCLF` Example -/

section CaseFour

private def rp4_01 : RowPair 4 := ⟨0, 1, by decide⟩
private def rp4_03 : RowPair 4 := ⟨0, 3, by decide⟩
private def rp4_12 : RowPair 4 := ⟨1, 2, by decide⟩
private def rp4_23 : RowPair 4 := ⟨2, 3, by decide⟩

private def rrState4 : Fin 7 → RingRingState 4
  | 0 => emptyRingRingState 4
  | 1 => ⟨{rp4_03}, by decide⟩
  | 2 => ⟨{rp4_01, rp4_23}, by decide⟩
  | 3 => ⟨{rp4_03, rp4_12}, by decide⟩
  | 4 => ⟨{rp4_23}, by decide⟩
  | 5 => ⟨{rp4_01}, by decide⟩
  | 6 => ⟨{rp4_12}, by decide⟩

private lemma rrState4_inj : Function.Injective rrState4 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

private def rawStep4 (s s' : Finset (RowPair 4)) : Prop :=
  let C := s ∩ s'
  let EB := (s \ s') ∪ (s' \ s)
  ∀ r : Fin 4,
    let nCor := (EB.filter fun p ↦ r = p.top ∨ r = p.bot).card
    let nH := (C.filter fun p ↦ r = p.top ∨ r = p.bot).card
    let nV := (EB.filter fun p ↦ p.top < r ∧ r < p.bot).card
    (nCor = 1 ∧ nH = 0 ∧ nV = 0) ∨ (nCor = 0 ∧ nH ≤ 1 ∧ nV ≤ 1 ∧ 1 ≤ nH + nV)

private instance : DecidableRel rawStep4 := fun s s' ↦ by
  unfold rawStep4
  infer_instance

private lemma rrState4_closed (i : Fin 7) (s' : RingRingState 4)
    (h : RingRingStep 4 (rrState4 i) s') : ∃ j : Fin 7, rrState4 j = s' := by
  have hsub : ∀ i : Fin 7, ∀ s : Finset (RowPair 4),
      IsRingRingState s → rawStep4 (rrState4 i).1 s →
      ∃ j : Fin 7, (rrState4 j).1 = s := by decide
  obtain ⟨j, hj⟩ := hsub i s'.1 s'.2 h
  exact ⟨j, Subtype.ext hj⟩

private lemma rrStep4_eq (a b : Fin 7) :
    adjMatrixOfRel (RingRingStep 4) ℤ (rrState4 a) (rrState4 b) =
      if (a = 0 ∧ (b = 1 ∨ b = 2)) ∨
         (a = 1 ∧ (b = 0 ∨ b = 3)) ∨
         (a = 2 ∧ (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 5)) ∨
         (a = 3 ∧ (b = 1 ∨ b = 3 ∨ b = 6)) ∨
         (a = 4 ∧ (b = 2 ∨ b = 5)) ∨
         (a = 5 ∧ (b = 2 ∨ b = 4)) ∨
         (a = 6 ∧ b = 3)
      then 1 else 0 := by
  have hiff : ∀ i j : Fin 7, RingRingStep 4 (rrState4 i) (rrState4 j) ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨
      (i = 1 ∧ (j = 0 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 5)) ∨
      (i = 3 ∧ (j = 1 ∨ j = 3 ∨ j = 6)) ∨
      (i = 4 ∧ (j = 2 ∨ j = 5)) ∨
      (i = 5 ∧ (j = 2 ∨ j = 4)) ∨
      (i = 6 ∧ j = 3) := by decide
  rw [adjMatrixOfRel_apply]
  simp only [hiff a b]

/-- **Section 2 Transition Check (Empty State)**: from the empty state `∅`, the only legal
next states for $k = 4$ are `{0, 3}` (symbol `A`) and `{0, 1}, {2, 3}` (symbol `B`). -/
theorem ringRingFour_step_empty_iff (s' : RingRingState 4) :
    RingRingStep 4 (emptyRingRingState 4) s' ↔
      s'.1 = {⟨0, 3, by decide⟩} ∨ s'.1 = {⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩} := by
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := rrState4_closed 0 s' h
    fin_cases j
    · exfalso; revert h; decide
    · left; decide
    · right; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
  · rintro (hs | hs)
    · have : s' = rrState4 1 := Subtype.ext hs
      rw [this]; decide
    · have : s' = rrState4 2 := Subtype.ext hs
      rw [this]; decide

/-- **Section 2 Transition Check (Top-Pair State `{0, 1}`)**: when only rows `0` and `1` (rows `1`
and `2` in 1-based indexing) are active, the only legal next states are `{0, 1}, {2, 3}`
(symbol `O`) and `{2, 3}` (symbol `J`). -/
theorem ringRingFour_step_topPair_iff (s' : RingRingState 4) :
    RingRingStep 4 ⟨{⟨0, 1, by decide⟩}, by decide⟩ s' ↔
      s'.1 = {⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩} ∨ s'.1 = {⟨2, 3, by decide⟩} := by
  change RingRingStep 4 (rrState4 5) s' ↔ _
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := rrState4_closed 5 s' h
    fin_cases j
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · left; decide
    · exfalso; revert h; decide
    · right; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
  · rintro (hs | hs)
    · have : s' = rrState4 2 := Subtype.ext hs
      rw [this]; decide
    · have : s' = rrState4 4 := Subtype.ext hs
      rw [this]; decide

private noncomputable def polyQ4 : ℤ[X] :=
  1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
    3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6

private noncomputable def polyP4 : Fin 7 → ℤ[X]
  | 0 => 1 - 3 * Polynomial.X - Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4
  | 1 => Polynomial.X - 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 4 + Polynomial.X ^ 5
  | 2 => Polynomial.X - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4
  | 3 => Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4
  | 4 => Polynomial.X ^ 2 - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4
  | 5 => Polynomial.X ^ 2 - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4
  | 6 => Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 - Polynomial.X ^ 5

/-- **Section 3 Generating Function (`k = 4`)**: the generating function
$\sum_{n \ge 0} A_4(n)\,X^n$ of Ring-Ring solutions on $n \times 4$ grids satisfies
$$(1 - 3 X - 3 X^2 + 10 X^3 + 3 X^4 - 5 X^5 - X^6) \sum_{n \ge 0} A_4(n)\,X^n
  = (1 + X)(1 - 2 X)(1 - 2 X - X^2).$$ -/
theorem ringRingGenFun_four_eq :
    ((1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6 : ℤ[X]) : ℤ⟦X⟧) *
      ringRingGenFun 4 =
    (((1 + Polynomial.X) * (1 - 2 * Polynomial.X) *
        (1 - 2 * Polynomial.X - Polynomial.X ^ 2) : ℤ[X]) : ℤ⟦X⟧) := by
  have h := poly_mul_ringRingGenFun_of_closed_subfamily (by omega) rrState4 rrState4_inj rfl
    rrState4_closed polyQ4 polyP4 (by
      intro i
      fin_cases i
      all_goals
        simp only [polyP4, polyQ4, Fin.sum_univ_seven, rrStep4_eq]
        norm_num
        ring)
  have hP0 : polyP4 ⟨0, by omega⟩ = (1 + Polynomial.X) * (1 - 2 * Polynomial.X) *
      (1 - 2 * Polynomial.X - Polynomial.X ^ 2) := by
    change polyP4 0 = _
    dsimp only [polyP4]
    ring
  rw [hP0] at h
  exact h

/-- **Section 2 Concrete Example (`AKGCLF`)**: the 3-rectangle configuration on the $6 \times 4$
grid corresponding to the path
$\emptyset \xrightarrow{A} \{1,4\} \xrightarrow{K} \{1,4\},\{2,3\} \xrightarrow{G} \{2,3\}
\xrightarrow{C} \{1,4\},\{2,3\} \xrightarrow{L} \{1,4\} \xrightarrow{F} \emptyset$
is a legal Ring-Ring solution (`IsRingRingSolution`), witnessing `1 ≤ ringRingCount 4 6`. -/
theorem ringRingFour_AKGCLF_witness :
    ∃ S : RingRingSolution 6 4,
      S.1 = {⟨0, 2, by decide, ⟨0, 3, by decide⟩⟩,
             ⟨1, 4, by decide, ⟨1, 2, by decide⟩⟩,
             ⟨3, 5, by decide, ⟨0, 3, by decide⟩⟩} := by
  let S : Finset (GridRect 6 4) :=
    {⟨0, 2, by decide, ⟨0, 3, by decide⟩⟩,
     ⟨1, 4, by decide, ⟨1, 2, by decide⟩⟩,
     ⟨3, 5, by decide, ⟨0, 3, by decide⟩⟩}
  have hS : IsRingRingSolution S := by decide
  exact ⟨⟨S, hS⟩, rfl⟩

private lemma polyQ4_coeff (k : ℕ) :
    (1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
      3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6 : ℤ[X]).coeff k =
      if k = 0 then 1 else if k = 1 then -3 else if k = 2 then -3 else if k = 3 then 10
      else if k = 4 then 3 else if k = 5 then -5 else if k = 6 then -1 else 0 := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp

private lemma polyP4_coeff (k : ℕ) :
    ((1 + Polynomial.X) * (1 - 2 * Polynomial.X) *
      (1 - 2 * Polynomial.X - Polynomial.X ^ 2) : ℤ[X]).coeff k =
      if k = 0 then 1 else if k = 1 then -3 else if k = 2 then -1 else if k = 3 then 5
      else if k = 4 then 2 else 0 := by
  have hrew : ((1 + Polynomial.X) * (1 - 2 * Polynomial.X) *
      (1 - 2 * Polynomial.X - Polynomial.X ^ 2) : ℤ[X]) =
      1 - 3 * Polynomial.X - Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 := by ring
  rw [hrew]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

private lemma polyQ4_natDegree_le :
    (1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
      3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6 : ℤ[X]).natDegree ≤ 6 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyQ4_coeff]
  split_ifs <;> omega

/-- Exact initial terms $A_4(0), \dots, A_4(6)$: `1, 0, 2, 1, 8, 12, 45`. -/
theorem ringRingFour_first_seven :
    [ringRingCount 4 0, ringRingCount 4 1, ringRingCount 4 2, ringRingCount 4 3,
     ringRingCount 4 4, ringRingCount 4 5, ringRingCount 4 6] =
      [1, 0, 2, 1, 8, 12, 45] := by
  let Q4 : ℤ[X] := 1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
    3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6
  let P4 : ℤ[X] := (1 + Polynomial.X) * (1 - 2 * Polynomial.X) *
    (1 - 2 * Polynomial.X - Polynomial.X ^ 2)
  have hextract : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), Q4.coeff k * (ringRingCount 4 (m - k) : ℤ) = P4.coeff m := by
    intro m
    have hm := congrArg (PowerSeries.coeff m) ringRingGenFun_four_eq
    change PowerSeries.coeff m ((Q4 : ℤ⟦X⟧) * ringRingGenFun 4) = PowerSeries.coeff m (P4 : ℤ⟦X⟧)
      at hm
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hm
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (Q4 : ℤ⟦X⟧) * PowerSeries.coeff l (ringRingGenFun 4))] at hm
    simpa only [Polynomial.coeff_coe, coeff_ringRingGenFun] using hm
  have hQ0 : Q4.coeff 0 = 1 := by rw [polyQ4_coeff]; decide
  have hQ1 : Q4.coeff 1 = -3 := by rw [polyQ4_coeff]; decide
  have hQ2 : Q4.coeff 2 = -3 := by rw [polyQ4_coeff]; decide
  have hQ3 : Q4.coeff 3 = 10 := by rw [polyQ4_coeff]; decide
  have hQ4 : Q4.coeff 4 = 3 := by rw [polyQ4_coeff]; decide
  have hQ5 : Q4.coeff 5 = -5 := by rw [polyQ4_coeff]; decide
  have hQ6 : Q4.coeff 6 = -1 := by rw [polyQ4_coeff]; decide
  have hP0 : P4.coeff 0 = 1 := by rw [polyP4_coeff]; decide
  have hP1 : P4.coeff 1 = -3 := by rw [polyP4_coeff]; decide
  have hP2 : P4.coeff 2 = -1 := by rw [polyP4_coeff]; decide
  have hP3 : P4.coeff 3 = 5 := by rw [polyP4_coeff]; decide
  have hP4 : P4.coeff 4 = 2 := by rw [polyP4_coeff]; decide
  have hP5 : P4.coeff 5 = 0 := by rw [polyP4_coeff]; decide
  have hP6 : P4.coeff 6 = 0 := by rw [polyP4_coeff]; decide
  let a : ℕ → ℕ := ringRingCount 4
  have ha0 : a 0 = 1 := by
    have h := hextract 0
    rw [Finset.sum_range_one, hQ0, hP0] at h
    change 1 * (a 0 : ℤ) = 1 at h; omega
  have ha1 : a 1 = 0 := by
    have h := hextract 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, hQ0, hQ1, hP1] at h
    change 1 * (a 1 : ℤ) + (-3) * (a 0 : ℤ) = -3 at h; omega
  have ha2 : a 2 = 2 := by
    have h := hextract 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hQ0, hQ1, hQ2, hP2] at h
    change (1 * (a 2 : ℤ) + (-3) * (a 1 : ℤ)) + (-3) * (a 0 : ℤ) = -1 at h; omega
  have ha3 : a 3 = 1 := by
    have h := hextract 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hQ0, hQ1, hQ2, hQ3, hP3] at h
    change ((1 * (a 3 : ℤ) + (-3) * (a 2 : ℤ)) + (-3) * (a 1 : ℤ)) + 10 * (a 0 : ℤ) = 5 at h
    omega
  have ha4 : a 4 = 8 := by
    have h := hextract 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hQ0, hQ1, hQ2, hQ3, hQ4, hP4] at h
    change (((1 * (a 4 : ℤ) + (-3) * (a 3 : ℤ)) + (-3) * (a 2 : ℤ)) + 10 * (a 1 : ℤ)) +
      3 * (a 0 : ℤ) = 2 at h
    omega
  have ha5 : a 5 = 12 := by
    have h := hextract 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hP5] at h
    change ((((1 * (a 5 : ℤ) + (-3) * (a 4 : ℤ)) + (-3) * (a 3 : ℤ)) + 10 * (a 2 : ℤ)) +
      3 * (a 1 : ℤ)) + (-5) * (a 0 : ℤ) = 0 at h
    omega
  have ha6 : a 6 = 45 := by
    have h := hextract 6
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hP6] at h
    change (((((1 * (a 6 : ℤ) + (-3) * (a 5 : ℤ)) + (-3) * (a 4 : ℤ)) + 10 * (a 3 : ℤ)) +
      3 * (a 2 : ℤ)) + (-5) * (a 1 : ℤ)) + (-1) * (a 0 : ℤ) = 0 at h
    omega
  change [a 0, a 1, a 2, a 3, a 4, a 5, a 6] = [1, 0, 2, 1, 8, 12, 45]
  rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6]

/-- Exponential upper bound $A_4(n) \le 4^n$ for all $n \in \mathbb{N}$. -/
theorem ringRingFour_count_le_four_pow (n : ℕ) : ringRingCount 4 n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with
      rfl | rfl | rfl | rfl | rfl | rfl | hn
    · have h := congrArg (fun l ↦ l[0]?) ringRingFour_first_seven
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[1]?) ringRingFour_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[2]?) ringRingFour_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[3]?) ringRingFour_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[4]?) ringRingFour_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have h := congrArg (fun l ↦ l[5]?) ringRingFour_first_seven
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h; omega
    · have hgf := ringRingGenFun_four_eq
      rw [ringRingGenFun_def] at hgf
      have hsum := sum_coeff_mul_eq_of_poly_mul_mk_eq polyQ4_natDegree_le hgf hn
      change ∑ k ∈ Finset.range 7,
          (1 - 3 * Polynomial.X - 3 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
            3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 - Polynomial.X ^ 6 : ℤ[X]).coeff k *
            (ringRingCount 4 (n - k) : ℤ) =
          ((1 + Polynomial.X) * (1 - 2 * Polynomial.X) *
            (1 - 2 * Polynomial.X - Polynomial.X ^ 2) : ℤ[X]).coeff n at hsum
      rw [polyP4_coeff] at hsum
      have hne : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, ↓reduceIte] at hsum
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        polyQ4_coeff, Nat.sub_zero, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
        show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
        show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide] at hsum
      have h1 : ringRingCount 4 (n - 1) ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
      have h2 : ringRingCount 4 (n - 2) ≤ 4 ^ (n - 2) := ih (n - 2) (by omega)
      have h5 : ringRingCount 4 (n - 5) ≤ 4 ^ (n - 5) := ih (n - 5) (by omega)
      have h6 : ringRingCount 4 (n - 6) ≤ 4 ^ (n - 6) := ih (n - 6) (by omega)
      have hrec : ringRingCount 4 n ≤
          3 * ringRingCount 4 (n - 1) + 3 * ringRingCount 4 (n - 2) +
            5 * ringRingCount 4 (n - 5) + ringRingCount 4 (n - 6) := by omega
      let m := n - 6
      have hn6 : n = m + 6 := by omega
      rw [hn6]
      have h41 : 4 ^ (n - 1) = 4 ^ 5 * 4 ^ m := by
        rw [show n - 1 = m + 5 by omega, pow_add, mul_comm]
      have h42 : 4 ^ (n - 2) = 4 ^ 4 * 4 ^ m := by
        rw [show n - 2 = m + 4 by omega, pow_add, mul_comm]
      have h45 : 4 ^ (n - 5) = 4 * 4 ^ m := by
        rw [show n - 5 = m + 1 by omega, pow_add, pow_one, mul_comm]
      have h46 : 4 ^ (n - 6) = 4 ^ m := by rw [show n - 6 = m by omega]
      calc ringRingCount 4 (m + 6)
        _ = ringRingCount 4 n := by rw [hn6]
        _ ≤ 3 * ringRingCount 4 (n - 1) + 3 * ringRingCount 4 (n - 2) +
            5 * ringRingCount 4 (n - 5) + ringRingCount 4 (n - 6) := hrec
        _ ≤ 3 * 4 ^ (n - 1) + 3 * 4 ^ (n - 2) + 5 * 4 ^ (n - 5) + 4 ^ (n - 6) := by omega
        _ = 3861 * 4 ^ m := by rw [h41, h42, h45, h46]; ring
        _ ≤ 4 ^ 6 * 4 ^ m := by norm_num
        _ = 4 ^ (m + 6) := by rw [← pow_add, Nat.add_comm]

end CaseFour

end

end Papers.arxiv_2202_06234
