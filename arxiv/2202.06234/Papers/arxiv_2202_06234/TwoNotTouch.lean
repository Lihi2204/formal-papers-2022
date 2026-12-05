module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_06234.TwoNotTouchDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Not-Touch Worked Example `gen_fun(5, 2, [1, 1, 0])`

This module specializes the general "2 Not Touch" matrix enumeration from
`Papers.arxiv_2202_06234.TwoNotTouchDefs` to George Spahn's worked example $k = 5$, column sum
$r = 2$, and restrictions `(i)` and `(ii)` (code `[1, 1, 0]`) in Section 5 of
*Enumerating solutions to grid based puzzles with a fixed number of rows* (`arXiv:2202.06234`,
lines 134–149):

1. Exact column state space of size $6$ (`twoNotTouchFiveTwo_card_cols`).
2. The exact generating function identity in $\mathbb{Z}\llbracket X \rrbracket$:
   $$(X^3 + 4 X^2 - 1) \sum_{n \ge 1} a_{5,2,\{\mathrm{(i),(ii)}\}}(n)\,X^n
     = -2 X (X^2 + 6 X + 3),$$
   (`twoNotTouchFiveTwo_genFun_eq`) and normalized form (`twoNotTouchFiveTwo_genFun_eq_normalized`).
3. Exact recurrence $a_{5,2,\{\mathrm{(i),(ii)}\}}(n + 3) = 4 a(n + 1) + a(n)$ for $n \ge 1$
   (`twoNotTouchFiveTwo_recurrence`), exact first $9$ terms
   `6, 12, 26, 54, 116, 242, 518, 1084, 2314` (`twoNotTouchFiveTwo_first_nine`), and erratum
   witnesses for lines 139 and 148 (`twoNotTouchFiveTwo_rowSum_one_isEmpty`,
   `twoNotTouchFiveTwo_count_two_ne_printed`).

## Main declarations

- `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_card_cols`,
  `Papers.arxiv_2202_06234.twoNotTouchFiveTwoGenFun`,
  `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_genFun_eq`,
  `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_genFun_eq_normalized`
- `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_recurrence`,
  `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_initial`,
  `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_first_nine`
- `Papers.arxiv_2202_06234.HasConstRowSum`,
  `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_rowSum_one_isEmpty`,
  `Papers.arxiv_2202_06234.twoNotTouchFiveTwo_count_two_ne_printed`

## Source correspondence

- `main.tex` (Section 5, lines 134–149):
  `gen_fun(5, 2, [1, 1, 0])` giving $-2x(x^2 + 6x + 3)/(x^3 + 4x^2 - 1)$ and the initial terms.

## Formalization Notes

In Section 5 of `arXiv:2202.06234` (lines 139 and 147–148):
1. Line 139 writes "sum of each row equal to $r$" whereas lines 135 and 147 describe fixed column
   sum $r$. For $k = 5, r = 2$ at $n = 1$ column, no $5 \times 1$ `0`-`1` matrix can have row
   sum $2$ (`twoNotTouchFiveTwo_rowSum_one_isEmpty`), whereas column sum $2$ gives $6$.
2. Line 148 lists the series coefficients as `6, 23, 95, 384, 1567, 6361, 25902, 105275, 428363`,
   whereas the actual power series expansion of $-2x(x^2 + 6x + 3)/(x^3 + 4x^2 - 1)$ (and the
   exact matrix count $a_{5,2,\{\mathrm{(i),(ii)}\}}(n)$) begins
   `6, 12, 26, 54, 116, 242, 518, 1084, 2314` (`twoNotTouchFiveTwo_count_two_ne_printed`).
-/

namespace Papers.arxiv_2202_06234

open Polynomial
open scoped PowerSeries

public section

section ExampleFiveTwo

private def col52OfFin : Fin 6 → (Fin 5 → Bool)
  | 0 => ![true, false, true, false, false]
  | 1 => ![true, false, false, true, false]
  | 2 => ![true, false, false, false, true]
  | 3 => ![false, true, false, true, false]
  | 4 => ![false, true, false, false, true]
  | 5 => ![false, false, true, false, true]

private lemma col52OfFin_valid (m : Fin 6) : IsValidColumn 5 2 ruleNoColNoRow (col52OfFin m) := by
  fin_cases m <;> decide

private def col52ToValid (m : Fin 6) : ValidColumn 5 2 ruleNoColNoRow :=
  ⟨col52OfFin m, col52OfFin_valid m⟩

private lemma col52_exhaust (c : Fin 5 → Bool) (hc : IsValidColumn 5 2 ruleNoColNoRow c) :
    ∃ m : Fin 6, col52OfFin m = c := by
  have hall : ∀ v : Fin 5 → Bool, IsValidColumn 5 2 ruleNoColNoRow v →
      ∃ m : Fin 6, col52OfFin m = v := by decide
  exact hall c hc

private noncomputable def validColFiveTwoEquiv : Fin 6 ≃ ValidColumn 5 2 ruleNoColNoRow :=
  Equiv.ofBijective col52ToValid
    ⟨fun a b hab ↦ by
        have h : col52OfFin a = col52OfFin b := congrArg Subtype.val hab
        fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide),
      fun ⟨c, hc⟩ ↦ by
        obtain ⟨m, hm⟩ := col52_exhaust c hc
        exact ⟨m, Subtype.ext hm⟩⟩

/-- There are exactly $6$ legal columns of height $5$ with column sum $2$ and no consecutive `1`s
in a column (`{0,2}, {0,3}, {0,4}, {1,3}, {1,4}, {2,4}`). -/
theorem twoNotTouchFiveTwo_card_cols :
    Fintype.card (ValidColumn 5 2 ruleNoColNoRow) = 6 := by
  rw [← Fintype.card_congr validColFiveTwoEquiv, Fintype.card_fin]

private def step52 (i j : Fin 6) : Prop :=
  ValidColStep 5 2 ruleNoColNoRow (col52ToValid i) (col52ToValid j)

private instance : DecidableRel step52 := fun i j ↦
  instDecidableValidColStep 5 2 ruleNoColNoRow (col52ToValid i) (col52ToValid j)

private lemma step52_bool_eq (i j : Fin 6) :
    adjMatrixOfRel step52 ℤ i j =
      if (i = 0 ∧ (j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 4 ∨ j = 5)) ∨ (i = 2 ∧ j = 3) ∨
         (i = 3 ∧ (j = 0 ∨ j = 2 ∨ j = 5)) ∨ (i = 4 ∧ (j = 0 ∨ j = 1)) ∨
         (i = 5 ∧ (j = 1 ∨ j = 3))
      then 1 else 0 := by
  have hiff : ∀ a b : Fin 6, step52 a b ↔
      (a = 0 ∧ (b = 3 ∨ b = 4)) ∨ (a = 1 ∧ (b = 4 ∨ b = 5)) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ (b = 0 ∨ b = 2 ∨ b = 5)) ∨ (a = 4 ∧ (b = 0 ∨ b = 1)) ∨
      (a = 5 ∧ (b = 1 ∨ b = 3)) := by
    decide
  rw [adjMatrixOfRel_apply]
  simp only [hiff i j]

private lemma walkCount_reindex_fiveTwo (n : ℕ) (i : Fin 6) :
    walkCount (adjMatrixOfRel (ValidColStep 5 2 ruleNoColNoRow) ℤ) (fun _ ↦ 1) n
        (validColFiveTwoEquiv i) =
      walkCount (adjMatrixOfRel step52 ℤ) (fun _ ↦ 1) n i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [walkCount_succ, walkCount_succ]
    rw [← Equiv.sum_comp validColFiveTwoEquiv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j]
    rfl

private noncomputable def polyQ52 : ℤ[X] :=
  1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3

private noncomputable def polyP52 : Fin 6 → ℤ[X]
  | 0 => 1 + 2 * Polynomial.X + Polynomial.X ^ 2
  | 1 => 1 + 2 * Polynomial.X
  | 2 => 1 + Polynomial.X - Polynomial.X ^ 2
  | 3 => 1 + 3 * Polynomial.X + Polynomial.X ^ 2
  | 4 => 1 + 2 * Polynomial.X
  | 5 => 1 + 2 * Polynomial.X + Polynomial.X ^ 2

private lemma step52_poly_system (i : Fin 6) :
    polyP52 i = Polynomial.C (1 : ℤ) * polyQ52 +
      Polynomial.X * ∑ j : Fin 6, Polynomial.C (adjMatrixOfRel step52 ℤ j i) * polyP52 j := by
  fin_cases i
  all_goals
    simp only [polyP52, polyQ52, Fin.sum_univ_six, step52_bool_eq]
    norm_num
    ring

/-- The formal power series $\sum_{n \ge 1} a_{5,2,\{\mathrm{(i),(ii)}\}}(n)\, X^n \in
\mathbb{Z}\llbracket X \rrbracket$ counting $5 \times n$ $0$-$1$ matrices with column sum $2$ and
no consecutive `1`s in a column or row. -/
noncomputable def twoNotTouchFiveTwoGenFun : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (twoNotTouchCount 5 2 ruleNoColNoRow n : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.twoNotTouchFiveTwoGenFun`. -/
theorem twoNotTouchFiveTwoGenFun_def :
    twoNotTouchFiveTwoGenFun =
      PowerSeries.mk (fun n ↦ if n = 0 then 0 else (twoNotTouchCount 5 2 ruleNoColNoRow n : ℤ)) :=
  by rfl

/-- Coefficient extraction for `Papers.arxiv_2202_06234.twoNotTouchFiveTwoGenFun`. -/
@[simp, grind =]
theorem coeff_twoNotTouchFiveTwoGenFun_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) twoNotTouchFiveTwoGenFun =
      (twoNotTouchCount 5 2 ruleNoColNoRow (n + 1) : ℤ) := by
  simp [twoNotTouchFiveTwoGenFun_def]

@[simp, grind =]
theorem coeff_twoNotTouchFiveTwoGenFun_zero :
    PowerSeries.coeff 0 twoNotTouchFiveTwoGenFun = 0 := by
  simp [twoNotTouchFiveTwoGenFun_def]

private lemma twoNotTouchFiveTwoGenFun_eq_X_mul_total :
    twoNotTouchFiveTwoGenFun =
      PowerSeries.X * totalGenFun (adjMatrixOfRel step52 ℤ) (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    rw [coeff_twoNotTouchFiveTwoGenFun_succ, PowerSeries.coeff_succ_X_mul, coeff_totalGenFun,
      twoNotTouchCount_succ_eq_sum_walkCount, ← Equiv.sum_comp validColFiveTwoEquiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_mul, walkCount_reindex_fiveTwo]

/-- **Section 5 Generating Function (`gen_fun(5, 2, [1, 1, 0])`)**: in $\mathbb{Z}\llbracket X
\rrbracket$, the generating function $F(X) = \sum_{n \ge 1} a_{5,2,\{\mathrm{(i),(ii)}\}}(n)\,X^n$
satisfies
$$(X^3 + 4 X^2 - 1) F(X) = -2 X (X^2 + 6 X + 3).$$ -/
theorem twoNotTouchFiveTwo_genFun_eq :
    ((Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 1 : ℤ[X]) : ℤ⟦X⟧) * twoNotTouchFiveTwoGenFun =
      ((-2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]) : ℤ⟦X⟧) := by
  have hcert := poly_mul_totalGenFun_eq (adjMatrixOfRel step52 ℤ) (fun _ ↦ 1) (fun _ ↦ 1)
    polyQ52 polyP52 step52_poly_system
  have hsum : ∑ i : Fin 6, Polynomial.C (1 : ℤ) * polyP52 i =
      6 + 12 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
    simp only [Fin.sum_univ_six, polyP52, map_one, one_mul]
    ring
  rw [hsum] at hcert
  have hnegQ : (Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 1 : ℤ[X]) = -polyQ52 := by
    rw [polyQ52]
    ring
  have hnegP : (-2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]) =
      -(Polynomial.X * (6 + 12 * Polynomial.X + 2 * Polynomial.X ^ 2)) := by
    ring
  rw [hnegQ, hnegP, twoNotTouchFiveTwoGenFun_eq_X_mul_total]
  simp only [Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_X]
  rw [neg_mul, ← mul_left_comm, hcert]

/-- Normalized denominator form $(1 - 4 X^2 - X^3) F(X) = 2 X (X^2 + 6 X + 3)$. -/
theorem twoNotTouchFiveTwo_genFun_eq_normalized :
    ((1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]) : ℤ⟦X⟧) * twoNotTouchFiveTwoGenFun =
      ((2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]) : ℤ⟦X⟧) := by
  have h := congrArg Neg.neg twoNotTouchFiveTwo_genFun_eq
  have h1 : -((Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 1 : ℤ[X]) : ℤ⟦X⟧) =
      ((1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]) : ℤ⟦X⟧) := by
    rw [← Polynomial.coe_neg]; congr 1; ring
  have h2 : -((-2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]) : ℤ⟦X⟧) =
      ((2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]) : ℤ⟦X⟧) := by
    rw [← Polynomial.coe_neg]; congr 1; ring
  rw [← neg_mul, h1, h2] at h
  exact h

private lemma polyQ52_coeff (k : ℕ) :
    (1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]).coeff k =
      if k = 0 then 1 else if k = 2 then -4 else if k = 3 then -1 else 0 := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | k <;> simp

private lemma polyP52_total_coeff (k : ℕ) :
    (2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]).coeff k =
      if k = 1 then 6 else if k = 2 then 12 else if k = 3 then 2 else 0 := by
  have hrew : (2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]) =
      6 * Polynomial.X + 12 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by ring
  rw [hrew]
  simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | k <;> simp

private lemma polyQ52_natDegree_le :
    (1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]).natDegree ≤ 3 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyQ52_coeff]
  split_ifs <;> omega

/-- Explicit order-$3$ linear recurrence for $a_{5,2,\{\mathrm{(i),(ii)}\}}(n)$: for every
$n \ge 1$,
$$a_{5,2,\{\mathrm{(i),(ii)}\}}(n + 3) = 4\,a_{5,2,\{\mathrm{(i),(ii)}\}}(n + 1) +
a_{5,2,\{\mathrm{(i),(ii)}\}}(n).$$ -/
theorem twoNotTouchFiveTwo_recurrence (n : ℕ) (hn : 1 ≤ n) :
    twoNotTouchCount 5 2 ruleNoColNoRow (n + 3) =
      4 * twoNotTouchCount 5 2 ruleNoColNoRow (n + 1) +
        twoNotTouchCount 5 2 ruleNoColNoRow n := by
  have hsum := sum_coeff_mul_eq_of_poly_mul_mk_eq polyQ52_natDegree_le
    twoNotTouchFiveTwo_genFun_eq_normalized (n := n + 3) (by omega)
  rw [polyP52_total_coeff] at hsum
  have hge4 : n + 3 ≠ 1 ∧ n + 3 ≠ 2 ∧ n + 3 ≠ 3 := by omega
  simp only [hge4.1, hge4.2.1, hge4.2.2, ↓reduceIte] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    polyQ52_coeff] at hsum
  have hn0 : n ≠ 0 := by omega
  simp only [Nat.sub_zero, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega, Nat.add_eq_zero_iff, and_false,
    ↓reduceIte, hn0, one_mul, zero_mul, add_zero, show (1 : ℕ) ≠ 0 by decide,
    show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide] at hsum
  omega

/-- Exact initial values $a_{5,2,\{\mathrm{(i),(ii)}\}}(1) = 6$,
$a_{5,2,\{\mathrm{(i),(ii)}\}}(2) = 12$, and $a_{5,2,\{\mathrm{(i),(ii)}\}}(3) = 26$. -/
theorem twoNotTouchFiveTwo_initial :
    twoNotTouchCount 5 2 ruleNoColNoRow 1 = 6 ∧
    twoNotTouchCount 5 2 ruleNoColNoRow 2 = 12 ∧
    twoNotTouchCount 5 2 ruleNoColNoRow 3 = 26 := by
  have hgen := twoNotTouchFiveTwo_genFun_eq_normalized
  have hextract : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1),
        (1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]).coeff k *
          PowerSeries.coeff (m - k) twoNotTouchFiveTwoGenFun =
      (2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]).coeff m := by
    intro m
    have hm := congrArg (PowerSeries.coeff m) hgen
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hm
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦
        PowerSeries.coeff k ((1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]) : ℤ⟦X⟧) *
        PowerSeries.coeff l twoNotTouchFiveTwoGenFun)] at hm
    simpa only [Polynomial.coeff_coe] using hm
  have hc0 : PowerSeries.coeff 0 twoNotTouchFiveTwoGenFun = 0 :=
    coeff_twoNotTouchFiveTwoGenFun_zero
  have hc1 : PowerSeries.coeff 1 twoNotTouchFiveTwoGenFun =
      (twoNotTouchCount 5 2 ruleNoColNoRow 1 : ℤ) := coeff_twoNotTouchFiveTwoGenFun_succ 0
  have hc2 : PowerSeries.coeff 2 twoNotTouchFiveTwoGenFun =
      (twoNotTouchCount 5 2 ruleNoColNoRow 2 : ℤ) := coeff_twoNotTouchFiveTwoGenFun_succ 1
  have hc3 : PowerSeries.coeff 3 twoNotTouchFiveTwoGenFun =
      (twoNotTouchCount 5 2 ruleNoColNoRow 3 : ℤ) := coeff_twoNotTouchFiveTwoGenFun_succ 2
  have hQ0 : (1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]).coeff 0 = 1 := by
    rw [polyQ52_coeff]; decide
  have hQ1 : (1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]).coeff 1 = 0 := by
    rw [polyQ52_coeff]; decide
  have hQ2 : (1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]).coeff 2 = -4 := by
    rw [polyQ52_coeff]; decide
  have hQ3 : (1 - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 : ℤ[X]).coeff 3 = -1 := by
    rw [polyQ52_coeff]; decide
  have hP1 :
      (2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]).coeff 1 = 6 := by
    rw [polyP52_total_coeff]; decide
  have hP2 :
      (2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]).coeff 2 = 12 := by
    rw [polyP52_total_coeff]; decide
  have hP3 :
      (2 * Polynomial.X * (Polynomial.X ^ 2 + 6 * Polynomial.X + 3) : ℤ[X]).coeff 3 = 2 := by
    rw [polyP52_total_coeff]; decide
  have h1 := hextract 1
  have h2 := hextract 2
  have h3 := hextract 3
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h3
  have hsub10 : (1 : ℕ) - 0 = 1 := rfl
  have hsub11 : (1 : ℕ) - 1 = 0 := rfl
  have hsub20 : (2 : ℕ) - 0 = 2 := rfl
  have hsub21 : (2 : ℕ) - 1 = 1 := rfl
  have hsub22 : (2 : ℕ) - 2 = 0 := rfl
  have hsub30 : (3 : ℕ) - 0 = 3 := rfl
  have hsub31 : (3 : ℕ) - 1 = 2 := rfl
  have hsub32 : (3 : ℕ) - 2 = 1 := rfl
  have hsub33 : (3 : ℕ) - 3 = 0 := rfl
  rw [hQ0, hQ1, hP1, hsub10, hsub11, hc0, hc1] at h1
  rw [hQ0, hQ1, hQ2, hP2, hsub20, hsub21, hsub22, hc0, hc1, hc2] at h2
  rw [hQ0, hQ1, hQ2, hQ3, hP3, hsub30, hsub31, hsub32, hsub33, hc0, hc1, hc2, hc3] at h3
  omega

/-- Exact first $9$ terms of $a_{5,2,\{\mathrm{(i),(ii)}\}}(n)$ ($n = 1, \dots, 9$):
`6, 12, 26, 54, 116, 242, 518, 1084, 2314`. -/
theorem twoNotTouchFiveTwo_first_nine :
    [twoNotTouchCount 5 2 ruleNoColNoRow 1,
     twoNotTouchCount 5 2 ruleNoColNoRow 2,
     twoNotTouchCount 5 2 ruleNoColNoRow 3,
     twoNotTouchCount 5 2 ruleNoColNoRow 4,
     twoNotTouchCount 5 2 ruleNoColNoRow 5,
     twoNotTouchCount 5 2 ruleNoColNoRow 6,
     twoNotTouchCount 5 2 ruleNoColNoRow 7,
     twoNotTouchCount 5 2 ruleNoColNoRow 8,
     twoNotTouchCount 5 2 ruleNoColNoRow 9] =
      [6, 12, 26, 54, 116, 242, 518, 1084, 2314] := by
  obtain ⟨h1, h2, h3⟩ := twoNotTouchFiveTwo_initial
  have h4 : twoNotTouchCount 5 2 ruleNoColNoRow 4 = 54 := by
    have h := twoNotTouchFiveTwo_recurrence 1 (by omega); norm_num [h1, h2] at h; exact h
  have h5 : twoNotTouchCount 5 2 ruleNoColNoRow 5 = 116 := by
    have h := twoNotTouchFiveTwo_recurrence 2 (by omega); norm_num [h2, h3] at h; exact h
  have h6 : twoNotTouchCount 5 2 ruleNoColNoRow 6 = 242 := by
    have h := twoNotTouchFiveTwo_recurrence 3 (by omega); norm_num [h3, h4] at h; exact h
  have h7 : twoNotTouchCount 5 2 ruleNoColNoRow 7 = 518 := by
    have h := twoNotTouchFiveTwo_recurrence 4 (by omega); norm_num [h4, h5] at h; exact h
  have h8 : twoNotTouchCount 5 2 ruleNoColNoRow 8 = 1084 := by
    have h := twoNotTouchFiveTwo_recurrence 5 (by omega); norm_num [h5, h6] at h; exact h
  have h9 : twoNotTouchCount 5 2 ruleNoColNoRow 9 = 2314 := by
    have h := twoNotTouchFiveTwo_recurrence 6 (by omega); norm_num [h6, h7] at h; exact h
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Predicate asserting that every row of a $k \times n$ $0$-$1$ matrix `M` has sum `r`
(formalizing the literal row-sum reading on line 139 of `arXiv:2202.06234`). -/
def HasConstRowSum (k r n : ℕ) (M : Matrix (Fin k) (Fin n) Bool) : Prop :=
  ∀ i : Fin k, (Finset.univ.filter fun j : Fin n ↦ M i j = true).card = r

/-- Definitional unfolding of `Papers.arxiv_2202_06234.HasConstRowSum`. -/
theorem hasConstRowSum_def (k r n : ℕ) (M : Matrix (Fin k) (Fin n) Bool) :
    HasConstRowSum k r n M =
      ∀ i : Fin k, (Finset.univ.filter fun j : Fin n ↦ M i j = true).card = r := by
  rfl

/-- Row-sum characterization for `Papers.arxiv_2202_06234.HasConstRowSum`. -/
@[simp, grind =]
theorem hasConstRowSum_iff {k r n : ℕ} {M : Matrix (Fin k) (Fin n) Bool} :
    HasConstRowSum k r n M ↔
      ∀ i : Fin k, (Finset.univ.filter fun j : Fin n ↦ M i j = true).card = r := by
  rfl

/-- **Erratum Witness (Section 5, line 139 "row sum" vs. column sum)**: on a $5 \times 1$ grid,
no `0`-`1` matrix can have every row sum equal to `2` (so the literal row-sum interpretation yields
count `0` at $n = 1$), whereas the column-sum formulation used by `gen_fun(5, 2, [1, 1, 0])` yields
`6` solutions (`twoNotTouchCount 5 2 ruleNoColNoRow 1 = 6`). -/
theorem twoNotTouchFiveTwo_rowSum_one_isEmpty :
    IsEmpty { M : Matrix (Fin 5) (Fin 1) Bool // HasConstRowSum 5 2 1 M } ∧
      twoNotTouchCount 5 2 ruleNoColNoRow 1 = 6 := by
  refine ⟨⟨fun ⟨M, hM⟩ ↦ ?_⟩, twoNotTouchFiveTwo_initial.1⟩
  rw [hasConstRowSum_iff] at hM
  have hrow := hM 0
  have hle : (Finset.univ.filter fun j : Fin 1 ↦ M 0 j = true).card ≤ Fintype.card (Fin 1) :=
    Finset.card_le_univ _
  rw [Fintype.card_fin] at hle
  omega

/-- **Erratum Witness (Section 5, line 148)**: the exact count $a_{5,2,\{\mathrm{(i),(ii)}\}}(2)$
(and $x^2$-coefficient of $-2x(x^2 + 6x + 3)/(x^3 + 4x^2 - 1)$) is $12$, not $23$ as printed on
line 148 of `arXiv:2202.06234`. -/
theorem twoNotTouchFiveTwo_count_two_ne_printed :
    twoNotTouchCount 5 2 ruleNoColNoRow 2 = 12 ∧
      twoNotTouchCount 5 2 ruleNoColNoRow 2 ≠ 23 := by
  have h2 := twoNotTouchFiveTwo_initial.2.1
  omega

end ExampleFiveTwo

end

end Papers.arxiv_2202_06234
