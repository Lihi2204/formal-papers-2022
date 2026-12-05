module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filip Gawron and Maciej Ulas,
"Signs behaviour of sums of weighted numbers of partitions", arXiv:2202.05221 (v1),
https://arxiv.org/abs/2202.05221v1. Original paper copyright (c) 2022 Filip Gawron and Maciej Ulas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2202_05221.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_05221.AlternatingSigns

/-!
# Section 4 Generating Series, Sign Thresholds, Disproofs, and Open Conjectures

This module formalizes Section 4 (`main.tex` lines 471--535) of *"Signs behaviour of sums of
weighted numbers of partitions"* by Filip Gawron and Maciej Ulas (`arXiv:2202.05221v1`), covering
the rational generating series and sharp period-$4$ sign thresholds for $A = \{1, 2, 6\}$ at
$k = 0, 1, 2$, the elementary disproof of eventual alternating sign behaviour for $A = \{1, 2, 6\}$
at every $k \in \mathbb{N}$, the resulting disproof of the printed factorial-prefix sign conjecture
at $m = 3$, and the `Prop` formulations of Section 4's open conjectures and problems.

## Main declarations

- **Generating series and period-$4$ thresholds for $A = \{1, 2, 6\}$ at $k = 0, 1$**:
  `Papers.arxiv_2202_05221.one_two_six_series_zero`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_zero_three`,
  `Papers.arxiv_2202_05221.not_pos_one_two_six_zero_three`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_zero_nonneg`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_zero_pos`,
  `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_one_two_six_zero`,
  `Papers.arxiv_2202_05221.eval_neg_one_derivative_partBivariateSeries_one_two_six`,
  `Papers.arxiv_2202_05221.one_two_six_series_one`,
  `Papers.arxiv_2202_05221.coeff_one_derivative_partBivariateSeries_one_two_six_ne`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_one_seven`,
  `Papers.arxiv_2202_05221.not_pos_one_two_six_one_seven`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_one_pos`,
  `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_one_two_six_one`.
- **Exact cubics and sharp period-$4$ threshold ($n \ge 27$) for $A = \{1, 2, 6\}$ at $k = 2$**:
  `Papers.arxiv_2202_05221.seqTwoThree`,
  `Papers.arxiv_2202_05221.three_mul_partSignedMoment_one_two_six_two`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_two_twenty_six`,
  `Papers.arxiv_2202_05221.not_pos_period_four_one_two_six_two_twenty_six`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_two_twenty_seven`,
  `Papers.arxiv_2202_05221.neg_alternating_one_two_six_two_twenty_seven`,
  `Papers.arxiv_2202_05221.partSignedMoment_one_two_six_two_pos`,
  `Papers.arxiv_2202_05221.eventuallyPeriodic_sign_one_two_six_two`.
- **Refutation of eventual alternating signs for $A = \{1, 2, 6\}$ for all $k \in \mathbb{N}$**:
  `Papers.arxiv_2202_05221.exists_infinitely_many_neg_alternating_one_two_six`,
  `Papers.arxiv_2202_05221.not_eventually_pos_alternating_one_two_six`,
  `Papers.arxiv_2202_05221.not_eventually_nonneg_alternating_one_two_six`.
- **Disproofs of literal formulations and open conjectures and problems**:
  `Papers.arxiv_2202_05221.not_eventuallyPeriodic_partSignedMoment_singleton_one`,
  `Papers.arxiv_2202_05221.not_eventuallyPeriodic_partSignedMoment_one_two_six_zero`,
  `Papers.arxiv_2202_05221.finiteCoprimeSignPeriodicConjecture`,
  `Papers.arxiv_2202_05221.eventualAlternatingShiftProblem`,
  `Papers.arxiv_2202_05221.modThreeOneSignNonperiodicConjecture`,
  `Papers.arxiv_2202_05221.factorialPrefixSignConjecture`,
  `Papers.arxiv_2202_05221.factorialPrefixSign_two`,
  `Papers.arxiv_2202_05221.not_factorialPrefixSignConjecture`,
  `Papers.arxiv_2202_05221.repairedFactorialPrefixSignConjecture`,
  `Papers.arxiv_2202_05221.repairedFactorialPrefixSign_three_le_two`,
  `Papers.arxiv_2202_05221.factorialSetSignPeriodicFourConjecture`.

## Source correspondence

- Section 4 (`main.tex` lines 475--477): literal value-periodicity counterexamples and
  `Papers.arxiv_2202_05221.finiteCoprimeSignPeriodicConjecture`.
- Section 4 (`main.tex` lines 479--488, $A = \{1, 2, 6\}$): generating series and period-$4$
  thresholds for $k = 0, 1, 2$ (`one_two_six_series_zero`, `one_two_six_series_one`, `seqTwoThree`,
  `three_mul_partSignedMoment_one_two_six_two`, `partSignedMoment_one_two_six_two_pos`) and general
  $k \in \mathbb{N}$ alternating-sign refutations
  (`exists_infinitely_many_neg_alternating_one_two_six`,
  `not_eventually_pos_alternating_one_two_six`, `not_eventually_nonneg_alternating_one_two_six`).
- Section 4 (`main.tex` lines 490--511; lines 514--535, `\label{rootsofunity}`, are open-ended
  qualitative research prompts): `eventualAlternatingShiftProblem`,
  `modThreeOneSignNonperiodicConjecture`, `factorialPrefixSignConjecture`,
  `factorialPrefixSign_two`, `not_factorialPrefixSignConjecture`,
  `repairedFactorialPrefixSignConjecture`, `repairedFactorialPrefixSign_three_le_two`,
  `factorialSetSignPeriodicFourConjecture`.
  See `Papers/arxiv_2202_05221/README.md` (`## Formalization Notes`) for paper-discrepancy notes.
-/

@[expose] public section

open scoped Finset BigOperators PowerSeries

namespace Papers.arxiv_2202_05221

/-! ### 1. Generating series and period-$4$ sign thresholds for $A = \{1, 2, 6\}$ at $k = 0, 1$ -/

private lemma int_sign_neg_one_pow (m : ℕ) : Int.sign ((-1 : ℤ) ^ m) = (-1 : ℤ) ^ m := by
  rcases Nat.even_or_odd m with hm | hm <;> rw [hm.neg_one_pow] <;> rfl

private lemma int_sign_neg_one_pow_mul_of_pos (m : ℕ) {x : ℤ} (hx : 0 < x) :
    Int.sign ((-1 : ℤ) ^ m * x) = (-1 : ℤ) ^ m := by
  rw [Int.sign_mul, int_sign_neg_one_pow, Int.sign_eq_one_of_pos hx, mul_one]

private lemma neg_one_pow_mul_self_mul (m : ℕ) (x : ℤ) :
    (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * x) = x := by
  rw [← mul_assoc, ← mul_pow]; norm_num

private lemma int_sign_eq_of_neg_one_pow_mul_pos {m : ℕ} {x : ℤ}
    (h : 0 < (-1 : ℤ) ^ m * x) : Int.sign x = (-1 : ℤ) ^ m := by
  rw [← neg_one_pow_mul_self_mul m x, int_sign_neg_one_pow_mul_of_pos m h]

private lemma sign_add_four_of_period_four_pos {f : ℕ → ℤ} {n : ℕ}
    (h1 : 0 < (-1 : ℤ) ^ ((n + 1) / 2) * f n)
    (h2 : 0 < (-1 : ℤ) ^ ((n + 4 + 1) / 2) * f (n + 4)) :
    Int.sign (f (n + 4)) = Int.sign (f n) := by
  rw [int_sign_eq_of_neg_one_pow_mul_pos h2, int_sign_eq_of_neg_one_pow_mul_pos h1,
    show (n + 4 + 1) / 2 = (n + 1) / 2 + 2 by omega, pow_add]
  norm_num

private lemma map_eval_neg_one_partBivariateSeries (A : Set ℕ) :
    PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)) (partBivariateSeries ℤ A) =
      PowerSeries.mk (partSignedMoment A 0) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_partBivariateSeries, PowerSeries.coeff_mk,
    Polynomial.coe_evalRingHom, partSignedMoment_zero_left]

private lemma map_eval_neg_one_factor (a : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ))
        (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ a) =
      1 + (PowerSeries.X : ℤ⟦X⟧) ^ a := by
  rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X,
    Polynomial.coe_evalRingHom, Polynomial.eval_X]
  simp [sub_eq_add_neg]

private noncomputable def monoTX (c : ℤ) (m d : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.C (Polynomial.C c * (Polynomial.X : Polynomial ℤ) ^ m) * PowerSeries.X ^ d

private lemma bivariate_one_two_six_mul_eq_one :
    partBivariateSeries ℤ ({1, 2, 6} : Set ℕ) *
      (1 - monoTX 1 1 1 - monoTX 1 1 2 - monoTX 1 1 6 +
        monoTX 1 2 3 + monoTX 1 2 7 + monoTX 1 2 8 - monoTX 1 3 9) = 1 := by
  let S : Finset ℕ := {1, 2, 6}
  have hS : ∀ a ∈ S, 0 < a := by decide
  have hS_coe : (↑S : Set ℕ) = ({1, 2, 6} : Set ℕ) := by simp [S]
  have hbase := partBivariateSeries_mul_prod_eq_one (R := ℤ) hS
  rw [hS_coe] at hbase
  have hprod :
      (∏ a ∈ S, (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ a)) =
        1 - monoTX 1 1 1 - monoTX 1 1 2 - monoTX 1 1 6 +
          monoTX 1 2 3 + monoTX 1 2 7 + monoTX 1 2 8 - monoTX 1 3 9 := by
    simp only [S, monoTX, Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 6} : Finset ℕ)),
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({6} : Finset ℕ)), Finset.prod_singleton,
      map_one, one_mul, map_pow]
    ring
  change partBivariateSeries ℤ ({1, 2, 6} : Set ℕ) *
    (∏ a ∈ S, (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ a)) = 1 at hbase
  rwa [hprod] at hbase

private lemma map_eval_neg_one_monoTX (c : ℤ) (m d : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)) (monoTX c m d) =
      PowerSeries.C (c * (-1 : ℤ) ^ m) * (PowerSeries.X : ℤ⟦X⟧) ^ d := by
  rw [monoTX, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul]

/-- Rational generating-series identity for $S_{\{1,2,6\}, 0}(n)$ in
$\mathbb{Z}\llbracket X \rrbracket$:
$(1 + X)(1 + X^2)(1 + X^6) \sum_{n=0}^\infty S_{\{1,2,6\}, 0}(n) X^n = 1$. -/
theorem one_two_six_series_zero :
    (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) *
      PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 0) = (1 : ℤ⟦X⟧) := by
  have hmul := congrArg (PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)))
    bivariate_one_two_six_mul_eq_one
  simp only [map_mul, map_add, map_sub, map_one, map_eval_neg_one_partBivariateSeries,
    map_eval_neg_one_monoTX, Int.reducePow, Int.reduceMul, Int.reduceNeg, map_neg] at hmul
  linear_combination hmul

private lemma coeff_X_pow_mul_mk (d n : ℕ) (f : ℕ → ℤ) :
    PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ d * PowerSeries.mk f) =
      if d ≤ n then f (n - d) else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with hdn
  · rw [Finset.sum_eq_single (d, n - d)]
    · simp
    · intro uv huv hne
      rw [Finset.mem_antidiagonal] at huv
      rw [PowerSeries.coeff_X_pow]
      split_ifs with h1
      · exfalso; apply hne; ext <;> omega
      · simp
    · intro hnot
      exfalso; exact hnot (Finset.mem_antidiagonal.mpr (by omega))
  · refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]

private lemma coeff_C_X_pow_mul_mk_twelve (c : ℤ) (d q r M : ℕ) (f : ℕ → ℤ) :
    PowerSeries.coeff (12 * q + (r + M))
        (PowerSeries.C c * PowerSeries.X ^ d * PowerSeries.mk f) =
      if d ≤ M then c * f (12 * q + (r + (M - d)))
      else if d ≤ 12 * q + (r + M) then c * f (12 * q + (r + M) - d) else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_mk]
  split_ifs with h1 h2
  · congr 2; omega
  · rfl
  · exfalso; omega
  · simp

private lemma coeff_X_pow_mul_mk_twelve (d q r M : ℕ) (f : ℕ → ℤ) :
    PowerSeries.coeff (12 * q + (r + M)) ((PowerSeries.X : ℤ⟦X⟧) ^ d * PowerSeries.mk f) =
      if d ≤ M then f (12 * q + (r + (M - d)))
      else if d ≤ 12 * q + (r + M) then f (12 * q + (r + M) - d) else 0 := by
  simpa using coeff_C_X_pow_mul_mk_twelve 1 d q r M f

private lemma coeff_C_X_pow_twelve (c : ℤ) (d q r M : ℕ) :
    PowerSeries.coeff (12 * q + (r + M)) (PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ d) =
      if M ≤ d then (if 12 * q + (r + M) = d then c else 0) else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> omega

private lemma coeff_X_pow_twelve (d q r M : ℕ) :
    PowerSeries.coeff (12 * q + (r + M)) ((PowerSeries.X : ℤ⟦X⟧) ^ d) =
      if M ≤ d then (if 12 * q + (r + M) = d then 1 else 0) else 0 := by
  simpa using coeff_C_X_pow_twelve 1 d q r M

private lemma exists_twelve_mul_add_of_ge {M n : ℕ} (hn : M ≤ n) :
    ∃ q r : ℕ, r < 12 ∧ n = 12 * q + (r + M) :=
  ⟨(n - M) / 12, (n - M) % 12, Nat.mod_lt _ (by decide), by
    have hm := Nat.div_add_mod (n - M) 12; omega⟩

private def magZeroPoly (q : ℤ) : ℕ → ℤ
  | 2 | 3 => q
  | _ => q + 1

private def magZero (n : ℕ) : ℤ :=
  magZeroPoly ((n / 12 : ℕ) : ℤ) (n % 12)

private def seqZero (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((n + 1) / 2) * magZero n

private lemma neg_one_pow_twelve_mul_add (q k : ℕ) :
    (-1 : ℤ) ^ ((12 * q + k + 1) / 2) = (-1 : ℤ) ^ ((k + 1) / 2) := by
  have hdiv : (12 * q + k + 1) / 2 = (k + 1) / 2 + 2 * (3 * q) := by
    have : 12 * q + k + 1 = (k + 1) + 2 * (6 * q) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; ring
  rw [hdiv, pow_add, pow_mul]; norm_num

private lemma seqZero_twelve_mul_add (q k : ℕ) :
    seqZero (12 * q + k) =
      (-1 : ℤ) ^ ((k + 1) / 2) * magZeroPoly ((q : ℤ) + (k / 12 : ℕ)) (k % 12) := by
  have hmod : (12 * q + k) % 12 = k % 12 := Nat.mul_add_mod 12 q k
  have hdiv : (12 * q + k) / 12 = q + k / 12 := by
    rw [add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 12), add_comm]
  rw [seqZero, neg_one_pow_twelve_mul_add, magZero, hmod, hdiv, Nat.cast_add]

private lemma series_mul_seqZero :
    (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) *
      PowerSeries.mk seqZero = (1 : ℤ⟦X⟧) := by
  have hexp :
      ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) : ℤ⟦X⟧) =
        1 + PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
          PowerSeries.X ^ 6 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 + PowerSeries.X ^ 9 := by
    ring
  rw [hexp]
  ext n
  by_cases hn : n < 9
  · simp only [add_mul, one_mul, map_add, PowerSeries.coeff_mk, coeff_X_pow_mul_mk,
      PowerSeries.coeff_one]
    interval_cases n <;> decide
  · push Not at hn
    obtain ⟨q, r, hr, rfl⟩ := exists_twelve_mul_add_of_ge hn
    simp only [add_mul, one_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (by omega : 12 * q + (r + 9) ≠ 0),
      coeff_X_pow_mul_mk_twelve, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    interval_cases r <;>
      { simp only [seqZero_twelve_mul_add, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv,
          Int.reducePow]
        dsimp only [magZeroPoly]
        push_cast
        ring }

private lemma partSignedMoment_one_two_six_zero_eq_seqZero (n : ℕ) :
    partSignedMoment ({1, 2, 6} : Set ℕ) 0 n = seqZero n := by
  have heq : PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 0) =
      PowerSeries.mk seqZero := by
    linear_combination
      PowerSeries.mk seqZero * one_two_six_series_zero -
        PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 0) * series_mul_seqZero
  simpa using congrArg (PowerSeries.coeff n) heq

/-- At $n = 3$, $S_{\{1,2,6\}, 0}(3) = 0$ (the partitions of $3$ into $\{1, 2, 6\}$ are $2 + 1$
with $2$ parts and $1 + 1 + 1$ with $3$ parts, whose alternating count vanishes). -/
theorem partSignedMoment_one_two_six_zero_three :
    partSignedMoment ({1, 2, 6} : Set ℕ) 0 3 = 0 := by
  rw [partSignedMoment_one_two_six_zero_eq_seqZero]; decide

/-- Counterexample at $n = 3$ to strict positivity
$(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 0}(n) > 0$ for $n \ge 3$. -/
theorem not_pos_one_two_six_zero_three :
    ¬ (0 < (-1 : ℤ) ^ ((3 + 1) / 2) * partSignedMoment ({1, 2, 6} : Set ℕ) 0 3) := by
  rw [partSignedMoment_one_two_six_zero_three]; decide

/-- Non-negativity $(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 0}(n) \ge 0$ holds for every
$n \in \mathbb{N}$. -/
theorem partSignedMoment_one_two_six_zero_nonneg (n : ℕ) :
    0 ≤ (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment ({1, 2, 6} : Set ℕ) 0 n := by
  rw [partSignedMoment_one_two_six_zero_eq_seqZero, seqZero, neg_one_pow_mul_self_mul, magZero]
  obtain ⟨r, hr_eq, hr⟩ : ∃ r, n % 12 = r ∧ r < 12 := ⟨n % 12, rfl, Nat.mod_lt n (by decide)⟩
  rw [hr_eq]
  interval_cases r <;> { simp only [magZeroPoly]; positivity }

/-- Sharp strict positivity $(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 0}(n) > 0$ for all
$n \ge 4$. -/
theorem partSignedMoment_one_two_six_zero_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment ({1, 2, 6} : Set ℕ) 0 n := by
  rw [partSignedMoment_one_two_six_zero_eq_seqZero, seqZero, neg_one_pow_mul_self_mul, magZero]
  obtain ⟨r, hr_eq, hr⟩ : ∃ r, n % 12 = r ∧ r < 12 := ⟨n % 12, rfl, Nat.mod_lt n (by decide)⟩
  have hdm : 12 * (n / 12) + r = n := by rw [← hr_eq]; exact Nat.div_add_mod n 12
  rw [hr_eq]
  interval_cases r <;> { simp only [magZeroPoly]; omega }

/-- Eventual period-$4$ sign periodicity of $S_{\{1,2,6\}, 0}(n)$: for all $n \ge 4$,
$\mathrm{sign}(S_{\{1,2,6\}, 0}(n + 4)) = \mathrm{sign}(S_{\{1,2,6\}, 0}(n))$. -/
theorem eventuallyPeriodic_sign_one_two_six_zero :
    ∀ n ≥ 4,
      Int.sign (partSignedMoment ({1, 2, 6} : Set ℕ) 0 (n + 4)) =
        Int.sign (partSignedMoment ({1, 2, 6} : Set ℕ) 0 n) :=
  fun _n hn ↦ sign_add_four_of_period_four_pos
    (partSignedMoment_one_two_six_zero_pos hn)
    (partSignedMoment_one_two_six_zero_pos (by omega))

private lemma eval_neg_one_derivative_partPoly (A : Set ℕ) (n : ℕ) :
    (partPoly ℤ A n).derivative.eval (-1) = - partSignedMoment A 1 n := by
  rw [partSignedMoment_eq_eval_iterate_eulerDeriv A 1 n, Function.iterate_one,
    eulerDeriv_apply, Polynomial.eval_mul, Polynomial.eval_X]; ring

/-- Applying $\partial_t$ at $t = -1$ coefficientwise to $F_{\{1,2,6\}}(t, x)$ yields
$-\sum_{n=0}^\infty S_{\{1,2,6\}, 1}(n) X^n$ (reflecting the factor $t|_{t=-1} = -1$ relating
$\delta = t \partial_t$ to $\partial_t$). -/
theorem eval_neg_one_derivative_partBivariateSeries_one_two_six :
    PowerSeries.mk (fun n ↦
        (PowerSeries.coeff n
          (partBivariateSeries ℤ ({1, 2, 6} : Set ℕ))).derivative.eval (-1)) =
      - PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 1) := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_partBivariateSeries, map_neg, PowerSeries.coeff_mk,
    eval_neg_one_derivative_partPoly]

private noncomputable def seriesEulerDeriv (F : (Polynomial ℤ)⟦X⟧) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ eulerDeriv ℤ (PowerSeries.coeff n F)

private lemma seriesEulerDeriv_zero : seriesEulerDeriv 0 = 0 := by
  ext n; simp [seriesEulerDeriv, eulerDeriv_zero]

private lemma seriesEulerDeriv_one : seriesEulerDeriv 1 = 0 := by
  ext n; rw [seriesEulerDeriv, PowerSeries.coeff_mk, map_zero, PowerSeries.coeff_one]
  split_ifs <;> simp [eulerDeriv_zero]

private lemma seriesEulerDeriv_add (F G : (Polynomial ℤ)⟦X⟧) :
    seriesEulerDeriv (F + G) = seriesEulerDeriv F + seriesEulerDeriv G := by
  ext n; simp [seriesEulerDeriv]

private lemma seriesEulerDeriv_sub (F G : (Polynomial ℤ)⟦X⟧) :
    seriesEulerDeriv (F - G) = seriesEulerDeriv F - seriesEulerDeriv G := by
  ext n; simp [seriesEulerDeriv]

private lemma seriesEulerDeriv_mul (F G : (Polynomial ℤ)⟦X⟧) :
    seriesEulerDeriv (F * G) = seriesEulerDeriv F * G + F * seriesEulerDeriv G := by
  ext n
  simp only [seriesEulerDeriv, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, map_sum,
    eulerDeriv_mul, Finset.sum_add_distrib]

private lemma seriesEulerDeriv_monoTX (c : ℤ) (m d : ℕ) :
    seriesEulerDeriv (monoTX c m d) = monoTX (c * (m : ℤ)) m d := by
  ext n
  rw [seriesEulerDeriv, monoTX, monoTX, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with hnd
  · simp only [mul_one, eulerDeriv_mul, eulerDeriv_C, zero_mul, zero_add,
      eulerDeriv_X_pow, ← mul_assoc, ← Polynomial.C_mul]
  · simp [eulerDeriv_zero]

private lemma map_eval_neg_one_seriesEulerDeriv_biv :
    PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ))
        (seriesEulerDeriv (partBivariateSeries ℤ ({1, 2, 6} : Set ℕ))) =
      PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 1) := by
  ext n
  rw [PowerSeries.coeff_map, seriesEulerDeriv, PowerSeries.coeff_mk, coeff_partBivariateSeries,
    PowerSeries.coeff_mk, Polynomial.coe_evalRingHom,
    partSignedMoment_eq_eval_iterate_eulerDeriv, Function.iterate_one]

/-- Rational generating-series identity for $S_{\{1,2,6\}, 1}(n)$ in
$\mathbb{Z}\llbracket X \rrbracket$:
$(1 + X)^2 (1 + X^2) (1 + X^6)^2 \sum_{n=0}^\infty S_{\{1,2,6\}, 1}(n) X^n =
  - X (3 X^6 + 2 X^5 - X^4 - X^3 + X^2 + X + 1)$. -/
theorem one_two_six_series_one :
    (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) ^ 2 *
      PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 1) =
      -(PowerSeries.X *
        (3 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 5 - PowerSeries.X ^ 4 -
          PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1) : ℤ⟦X⟧) := by
  have hder := congrArg (PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)))
    (congrArg seriesEulerDeriv bivariate_one_two_six_mul_eq_one)
  simp only [seriesEulerDeriv_one, seriesEulerDeriv_mul, seriesEulerDeriv_add,
    seriesEulerDeriv_sub, seriesEulerDeriv_monoTX, map_add, map_sub, map_mul, map_one, map_zero,
    map_eval_neg_one_seriesEulerDeriv_biv, map_eval_neg_one_partBivariateSeries,
    map_eval_neg_one_monoTX, Nat.cast_one, Nat.cast_ofNat, Int.reducePow, Int.reduceMul,
    Int.reduceNeg, map_neg, map_ofNat] at hder
  linear_combination
    (1 + (PowerSeries.X : ℤ⟦X⟧)) * (1 + PowerSeries.X ^ 6) * hder -
      (PowerSeries.X *
        (3 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 5 - PowerSeries.X ^ 4 -
          PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1)) * one_two_six_series_zero

private def magOnePoly (q : ℤ) : ℕ → ℤ
  | 0 => 4 * q ^ 2 + 5 * q
  | 1 => 4 * q ^ 2 + 6 * q + 1
  | 2 => 4 * q ^ 2 - q - 1
  | 3 => 4 * q ^ 2 - 1
  | 4 => 4 * q ^ 2 + 7 * q + 3
  | 5 => 4 * q ^ 2 + 8 * q + 4
  | 6 => 4 * q ^ 2 + 3 * q - 1
  | 7 => 4 * q ^ 2 + 4 * q
  | 8 => 4 * q ^ 2 + 9 * q + 5
  | 9 => 4 * q ^ 2 + 10 * q + 6
  | 10 => 4 * q ^ 2 + 5 * q + 1
  | _ => 4 * q ^ 2 + 6 * q + 2

private def magOne (n : ℕ) : ℤ :=
  magOnePoly ((n / 12 : ℕ) : ℤ) (n % 12)

private def seqOne (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((n + 1) / 2) * magOne n

private lemma seqOne_twelve_mul_add (q k : ℕ) :
    seqOne (12 * q + k) =
      (-1 : ℤ) ^ ((k + 1) / 2) * magOnePoly ((q : ℤ) + (k / 12 : ℕ)) (k % 12) := by
  have hmod : (12 * q + k) % 12 = k % 12 := Nat.mul_add_mod 12 q k
  have hdiv : (12 * q + k) / 12 = q + k / 12 := by
    rw [add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 12), add_comm]
  rw [seqOne, neg_one_pow_twelve_mul_add, magOne, hmod, hdiv, Nat.cast_add]

private lemma series_mul_seqOne :
    (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) ^ 2 *
      PowerSeries.mk seqOne =
      -(PowerSeries.X *
        (3 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 5 - PowerSeries.X ^ 4 -
          PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1) : ℤ⟦X⟧) := by
  let C := (PowerSeries.C : ℤ → ℤ⟦X⟧)
  let X := (PowerSeries.X : ℤ⟦X⟧)
  have hexpL : ((1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
      (1 + PowerSeries.X ^ 6) ^ 2 : ℤ⟦X⟧) =
      1 + C 2 * X ^ 1 + C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 + C 2 * X ^ 6 + C 4 * X ^ 7 +
        C 4 * X ^ 8 + C 4 * X ^ 9 + C 2 * X ^ 10 + X ^ 12 + C 2 * X ^ 13 + C 2 * X ^ 14 +
        C 2 * X ^ 15 + X ^ 16 := by simp only [C, X, map_ofNat]; ring
  have hexpR : (-(PowerSeries.X * (3 * PowerSeries.X ^ 6 + 2 * PowerSeries.X ^ 5 -
      PowerSeries.X ^ 4 - PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1) : ℤ⟦X⟧)) =
      -(X ^ 1) - X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5 - C 2 * X ^ 6 - C 3 * X ^ 7 := by
    simp only [C, X, map_ofNat]; ring
  rw [hexpL, hexpR]
  ext n
  by_cases hn : n < 16
  · simp only [C, X, add_mul, one_mul, mul_assoc, map_add, map_sub, map_neg,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, coeff_X_pow_mul_mk, PowerSeries.coeff_X_pow]
    interval_cases n <;> decide
  · push Not at hn
    obtain ⟨q, r, hr, rfl⟩ := exists_twelve_mul_add_of_ge hn
    simp only [C, X, add_mul, one_mul, map_add, map_sub, map_neg, PowerSeries.coeff_mk,
      coeff_C_X_pow_mul_mk_twelve, coeff_X_pow_mul_mk_twelve, coeff_C_X_pow_twelve,
      coeff_X_pow_twelve, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    interval_cases r <;>
      { simp only [seqOne_twelve_mul_add, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv,
          Int.reducePow]
        dsimp only [magOnePoly]
        push_cast
        ring }

private lemma partSignedMoment_one_two_six_one_eq_seqOne (n : ℕ) :
    partSignedMoment ({1, 2, 6} : Set ℕ) 1 n = seqOne n := by
  have hinv :
      ((1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) ^ 2) *
        ((1 + PowerSeries.X ^ 2) * PowerSeries.mk seqZero ^ 2) = (1 : ℤ⟦X⟧) := by
    linear_combination
      ((1 + (PowerSeries.X : ℤ⟦X⟧)) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) *
        PowerSeries.mk seqZero + 1) * series_mul_seqZero
  have hdiff :
      (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) ^ 2 *
        (PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 1) - PowerSeries.mk seqOne) =
        (0 : ℤ⟦X⟧) := by
    linear_combination one_two_six_series_one - series_mul_seqOne
  have heq : PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 1) = PowerSeries.mk seqOne := by
    linear_combination
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) * PowerSeries.mk seqZero ^ 2) * hdiff -
        (PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 1) - PowerSeries.mk seqOne) * hinv
  simpa using congrArg (PowerSeries.coeff n) heq

/-- Sign-discrepancy witness at $X^1$: the $X^1$-coefficient of $\partial_t F_{\{1,2,6\}}(t, x)$
at $t = -1$ is $1$, whereas $S_{\{1,2,6\}, 1}(1) = -1$. -/
theorem coeff_one_derivative_partBivariateSeries_one_two_six_ne :
    PowerSeries.coeff 1
        (PowerSeries.mk fun n ↦
          (PowerSeries.coeff n
            (partBivariateSeries ℤ ({1, 2, 6} : Set ℕ))).derivative.eval (-1)) ≠
      partSignedMoment ({1, 2, 6} : Set ℕ) 1 1 := by
  rw [eval_neg_one_derivative_partBivariateSeries_one_two_six, map_neg, PowerSeries.coeff_mk,
    partSignedMoment_one_two_six_one_eq_seqOne]
  decide

/-- At $n = 7$, $S_{\{1,2,6\}, 1}(7) = 0$, showing that the threshold $n \ge 8$ for strict
positivity of $(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 1}(n)$ is sharp. -/
theorem partSignedMoment_one_two_six_one_seven :
    partSignedMoment ({1, 2, 6} : Set ℕ) 1 7 = 0 := by
  rw [partSignedMoment_one_two_six_one_eq_seqOne]; decide

/-- Sharpness witness at $n = 7$: strict positivity
$(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 1}(n) > 0$ fails at $n = 7$. -/
theorem not_pos_one_two_six_one_seven :
    ¬ (0 < (-1 : ℤ) ^ ((7 + 1) / 2) * partSignedMoment ({1, 2, 6} : Set ℕ) 1 7) := by
  rw [partSignedMoment_one_two_six_one_seven]; decide

/-- Strict positivity $(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 1}(n) > 0$ for all $n \ge 8$. -/
theorem partSignedMoment_one_two_six_one_pos {n : ℕ} (hn : 8 ≤ n) :
    0 < (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment ({1, 2, 6} : Set ℕ) 1 n := by
  rw [partSignedMoment_one_two_six_one_eq_seqOne, seqOne, neg_one_pow_mul_self_mul]
  by_cases hn12 : n < 12
  · interval_cases n <;> decide
  · push Not at hn12
    rw [magOne]
    set q : ℤ := ((n / 12 : ℕ) : ℤ)
    have hq : 1 ≤ q := Nat.cast_le.mpr (by omega : 1 ≤ n / 12)
    obtain ⟨r, hr_eq, hr⟩ : ∃ r, n % 12 = r ∧ r < 12 := ⟨n % 12, rfl, Nat.mod_lt n (by decide)⟩
    rw [hr_eq]
    interval_cases r <;> { simp only [magOnePoly]; nlinarith }

/-- Eventual period-$4$ sign periodicity of $S_{\{1,2,6\}, 1}(n)$: for all $n \ge 8$,
$\mathrm{sign}(S_{\{1,2,6\}, 1}(n + 4)) = \mathrm{sign}(S_{\{1,2,6\}, 1}(n))$. -/
theorem eventuallyPeriodic_sign_one_two_six_one :
    ∀ n ≥ 8,
      Int.sign (partSignedMoment ({1, 2, 6} : Set ℕ) 1 (n + 4)) =
        Int.sign (partSignedMoment ({1, 2, 6} : Set ℕ) 1 n) :=
  fun _n hn ↦ sign_add_four_of_period_four_pos
    (partSignedMoment_one_two_six_one_pos hn)
    (partSignedMoment_one_two_six_one_pos (by omega))

/-! ### 2. Exact integer cubics and sharp period-$4$ sign threshold for $A = \{1, 2, 6\}$ at
$k = 2$ -/

private lemma one_two_six_series_two :
    (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) ^ 2 * (1 + PowerSeries.X ^ 6) ^ 3 *
      PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 2) =
      (-(PowerSeries.X : ℤ⟦X⟧) - PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 4 +
        4 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 7 +
        2 * PowerSeries.X ^ 8 + 6 * PowerSeries.X ^ 9 + 11 * PowerSeries.X ^ 10 +
        4 * PowerSeries.X ^ 11 + PowerSeries.X ^ 12 - PowerSeries.X ^ 13 +
        6 * PowerSeries.X ^ 14 + 11 * PowerSeries.X ^ 15 + 9 * PowerSeries.X ^ 16) := by
  have hev_biv2 :
      PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ))
          (seriesEulerDeriv (seriesEulerDeriv (partBivariateSeries ℤ ({1, 2, 6} : Set ℕ)))) =
        PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 2) := by
    ext n
    rw [PowerSeries.coeff_map, seriesEulerDeriv, PowerSeries.coeff_mk, seriesEulerDeriv,
      PowerSeries.coeff_mk, coeff_partBivariateSeries, PowerSeries.coeff_mk,
      Polynomial.coe_evalRingHom, partSignedMoment_eq_eval_iterate_eulerDeriv]
    rfl
  have hev2 := congrArg (PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)))
    (congrArg seriesEulerDeriv (congrArg seriesEulerDeriv bivariate_one_two_six_mul_eq_one))
  simp only [seriesEulerDeriv_one, seriesEulerDeriv_zero, seriesEulerDeriv_mul,
    seriesEulerDeriv_add, seriesEulerDeriv_sub, seriesEulerDeriv_monoTX, map_add, map_sub, map_mul,
    map_one, map_zero, hev_biv2, map_eval_neg_one_seriesEulerDeriv_biv,
    map_eval_neg_one_partBivariateSeries, map_eval_neg_one_monoTX, Nat.cast_one, Nat.cast_ofNat,
    Int.reducePow, Int.reduceMul, Int.reduceNeg, map_neg, map_ofNat] at hev2
  set E1 : ℤ⟦X⟧ := PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 6 +
    2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 + 3 * PowerSeries.X ^ 9
  set E2 : ℤ⟦X⟧ := PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 6 +
    4 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 7 + 4 * PowerSeries.X ^ 8 + 9 * PowerSeries.X ^ 9
  linear_combination
    (1 + (PowerSeries.X : ℤ⟦X⟧)) ^ 2 * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6) ^ 2 *
        hev2 -
      2 * E1 * one_two_six_series_one -
      (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 6) * E2 * one_two_six_series_zero

/-- Explicit integer cubic sequence on residue classes modulo $12$ equal to
$3 S_{\{1,2,6\}, 2}(n)$ for every $n \in \mathbb{N}$. -/
def seqTwoThree (n : ℕ) : ℤ :=
  let q : ℤ := ((n / 12 : ℕ) : ℤ)
  match n % 12 with
  | 0 => 52 * q ^ 3 + 129 * q ^ 2 + 44 * q
  | 1 => -(52 * q ^ 3 + 153 * q ^ 2 + 77 * q + 3)
  | 2 => -52 * q ^ 3 + 69 * q ^ 2 + 82 * q + 9
  | 3 => 52 * q ^ 3 - 45 * q ^ 2 - 85 * q - 15
  | 4 => 52 * q ^ 3 + 177 * q ^ 2 + 158 * q + 33
  | 5 => -(52 * q ^ 3 + 201 * q ^ 2 + 203 * q + 54)
  | 6 => -52 * q ^ 3 + 9 * q ^ 2 + 112 * q + 51
  | 7 => 52 * q ^ 3 + 15 * q ^ 2 - 91 * q - 54
  | 8 => 52 * q ^ 3 + 225 * q ^ 2 + 284 * q + 111
  | 9 => -(52 * q ^ 3 + 249 * q ^ 2 + 341 * q + 144)
  | 10 => -52 * q ^ 3 - 39 * q ^ 2 + 94 * q + 81
  | _ => 52 * q ^ 3 + 63 * q ^ 2 - 61 * q - 72

/-- Definitional unfolding of `Papers.arxiv_2202_05221.seqTwoThree`. -/
theorem seqTwoThree_def (n : ℕ) :
    seqTwoThree n =
      let q : ℤ := ((n / 12 : ℕ) : ℤ)
      match n % 12 with
      | 0 => 52 * q ^ 3 + 129 * q ^ 2 + 44 * q
      | 1 => -(52 * q ^ 3 + 153 * q ^ 2 + 77 * q + 3)
      | 2 => -52 * q ^ 3 + 69 * q ^ 2 + 82 * q + 9
      | 3 => 52 * q ^ 3 - 45 * q ^ 2 - 85 * q - 15
      | 4 => 52 * q ^ 3 + 177 * q ^ 2 + 158 * q + 33
      | 5 => -(52 * q ^ 3 + 201 * q ^ 2 + 203 * q + 54)
      | 6 => -52 * q ^ 3 + 9 * q ^ 2 + 112 * q + 51
      | 7 => 52 * q ^ 3 + 15 * q ^ 2 - 91 * q - 54
      | 8 => 52 * q ^ 3 + 225 * q ^ 2 + 284 * q + 111
      | 9 => -(52 * q ^ 3 + 249 * q ^ 2 + 341 * q + 144)
      | 10 => -52 * q ^ 3 - 39 * q ^ 2 + 94 * q + 81
      | _ => 52 * q ^ 3 + 63 * q ^ 2 - 61 * q - 72 := rfl

private lemma div_twelve_mul_add (q k : ℕ) : (12 * q + k) / 12 = q + k / 12 := by
  rw [add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 12), add_comm]

private lemma series_mul_seqTwoThree :
    (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) ^ 2 * (1 + PowerSeries.X ^ 6) ^ 3 *
      PowerSeries.mk seqTwoThree =
      (3 : ℤ⟦X⟧) *
        (-(PowerSeries.X : ℤ⟦X⟧) - PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 4 +
          4 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 7 +
          2 * PowerSeries.X ^ 8 + 6 * PowerSeries.X ^ 9 + 11 * PowerSeries.X ^ 10 +
          4 * PowerSeries.X ^ 11 + PowerSeries.X ^ 12 - PowerSeries.X ^ 13 +
          6 * PowerSeries.X ^ 14 + 11 * PowerSeries.X ^ 15 + 9 * PowerSeries.X ^ 16) := by
  let C := (PowerSeries.C : ℤ → ℤ⟦X⟧)
  let X := (PowerSeries.X : ℤ⟦X⟧)
  have hexpL : ((1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) ^ 2 *
      (1 + PowerSeries.X ^ 6) ^ 3 : ℤ⟦X⟧) =
      1 + C 3 * X ^ 1 + C 5 * X ^ 2 + C 7 * X ^ 3 + C 7 * X ^ 4 + C 5 * X ^ 5 + C 6 * X ^ 6 +
        C 10 * X ^ 7 + C 15 * X ^ 8 + C 21 * X ^ 9 + C 21 * X ^ 10 + C 15 * X ^ 11 +
        C 12 * X ^ 12 + C 12 * X ^ 13 + C 15 * X ^ 14 + C 21 * X ^ 15 + C 21 * X ^ 16 +
        C 15 * X ^ 17 + C 10 * X ^ 18 + C 6 * X ^ 19 + C 5 * X ^ 20 + C 7 * X ^ 21 +
        C 7 * X ^ 22 + C 5 * X ^ 23 + C 3 * X ^ 24 + X ^ 25 := by
    simp only [C, X, map_ofNat]; ring
  have hexpR : ((3 : ℤ⟦X⟧) *
      (-(PowerSeries.X : ℤ⟦X⟧) - PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 4 +
        4 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 7 +
        2 * PowerSeries.X ^ 8 + 6 * PowerSeries.X ^ 9 + 11 * PowerSeries.X ^ 10 +
        4 * PowerSeries.X ^ 11 + PowerSeries.X ^ 12 - PowerSeries.X ^ 13 +
        6 * PowerSeries.X ^ 14 + 11 * PowerSeries.X ^ 15 + 9 * PowerSeries.X ^ 16)) =
      -(C 3 * X ^ 1) - C 3 * X ^ 3 + C 12 * X ^ 4 + C 12 * X ^ 5 - C 3 * X ^ 6 - C 18 * X ^ 7 +
        C 6 * X ^ 8 + C 18 * X ^ 9 + C 33 * X ^ 10 + C 12 * X ^ 11 + C 3 * X ^ 12 -
        C 3 * X ^ 13 + C 18 * X ^ 14 + C 33 * X ^ 15 + C 27 * X ^ 16 := by
    simp only [C, X, map_ofNat]; ring
  rw [hexpL, hexpR]; ext n
  by_cases hn : n < 25
  · simp only [C, X, add_mul, one_mul, mul_assoc, map_add, map_sub, map_neg,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, coeff_X_pow_mul_mk, PowerSeries.coeff_X_pow]
    interval_cases n <;> decide
  · push Not at hn
    obtain ⟨q, r, hr, rfl⟩ := exists_twelve_mul_add_of_ge hn
    simp only [C, X, add_mul, one_mul, map_add, map_sub, map_neg, PowerSeries.coeff_mk,
      coeff_C_X_pow_mul_mk_twelve, coeff_X_pow_mul_mk_twelve, coeff_C_X_pow_twelve,
      Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    interval_cases r <;>
      { simp only [seqTwoThree, div_twelve_mul_add, Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceMod,
          Nat.reduceDiv]
        push_cast; ring }

/-- Exact closed-form identity $3 S_{\{1,2,6\}, 2}(n) = \mathrm{seqTwoThree}(n)$ for every
$n \in \mathbb{N}$. -/
theorem three_mul_partSignedMoment_one_two_six_two (n : ℕ) :
    3 * partSignedMoment ({1, 2, 6} : Set ℕ) 2 n = seqTwoThree n := by
  let S₀ := PowerSeries.mk seqZero
  let U := (1 + (PowerSeries.X : ℤ⟦X⟧)) * (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 6)
  have hinv :
      ((1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) ^ 2 * (1 + PowerSeries.X ^ 6) ^ 3) *
        ((1 + PowerSeries.X ^ 2) * S₀ ^ 3) = (1 : ℤ⟦X⟧) := by
    linear_combination ((U * S₀) ^ 2 + U * S₀ + 1) * series_mul_seqZero
  let M₃ := PowerSeries.mk (fun m ↦ 3 * partSignedMoment ({1, 2, 6} : Set ℕ) 2 m)
  have hM₃ : M₃ = (3 : ℤ⟦X⟧) * PowerSeries.mk (partSignedMoment ({1, 2, 6} : Set ℕ) 2) := by
    ext m; rw [PowerSeries.coeff_mk, show (3 : ℤ⟦X⟧) = PowerSeries.C 3 from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hdiff :
      (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) ^ 2 * (1 + PowerSeries.X ^ 6) ^ 3 *
        (M₃ - PowerSeries.mk seqTwoThree) = (0 : ℤ⟦X⟧) := by
    rw [hM₃]; linear_combination (3 : ℤ⟦X⟧) * one_two_six_series_two - series_mul_seqTwoThree
  have heq : M₃ = PowerSeries.mk seqTwoThree := by
    linear_combination
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) * S₀ ^ 3) * hdiff -
        (M₃ - PowerSeries.mk seqTwoThree) * hinv
  simpa [M₃] using congrArg (PowerSeries.coeff n) heq

/-- At $n = 26$, $S_{\{1,2,6\}, 2}(26) = 11$. -/
theorem partSignedMoment_one_two_six_two_twenty_six :
    partSignedMoment ({1, 2, 6} : Set ℕ) 2 26 = 11 := by
  have h := three_mul_partSignedMoment_one_two_six_two 26
  rw [show seqTwoThree 26 = 33 by decide] at h; omega

/-- Sharpness witness at $n = 26$: the period-$4$ sign inequality
$(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 2}(n) > 0$ fails at $n = 26$. -/
theorem not_pos_period_four_one_two_six_two_twenty_six :
    ¬ 0 < (-1 : ℤ) ^ ((26 + 1) / 2) * partSignedMoment ({1, 2, 6} : Set ℕ) 2 26 := by
  rw [partSignedMoment_one_two_six_two_twenty_six]; decide

/-- At $n = 27$, $S_{\{1,2,6\}, 2}(27) = 17$. -/
theorem partSignedMoment_one_two_six_two_twenty_seven :
    partSignedMoment ({1, 2, 6} : Set ℕ) 2 27 = 17 := by
  have h := three_mul_partSignedMoment_one_two_six_two 27
  rw [show seqTwoThree 27 = 51 by decide] at h; omega

/-- Explicit counterexample at $n = 27$ to $(-1)^n S_{\{1,2,6\}, 2}(n) \ge 0$:
$(-1)^{27} S_{\{1,2,6\}, 2}(27) = -17 < 0$. -/
theorem neg_alternating_one_two_six_two_twenty_seven :
    (-1 : ℤ) ^ 27 * partSignedMoment ({1, 2, 6} : Set ℕ) 2 27 < 0 := by
  rw [partSignedMoment_one_two_six_two_twenty_seven]; decide

/-- Sharp period-$4$ strict positivity $(-1)^{\lfloor(n+1)/2\rfloor} S_{\{1,2,6\}, 2}(n) > 0$ for
all $n \ge 27$. -/
theorem partSignedMoment_one_two_six_two_pos {n : ℕ} (hn : 27 ≤ n) :
    0 < (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment ({1, 2, 6} : Set ℕ) 2 n := by
  suffices h3 : 0 < (-1 : ℤ) ^ ((n + 1) / 2) * seqTwoThree n by
    rw [← three_mul_partSignedMoment_one_two_six_two n] at h3; linarith
  by_cases hn36 : n < 36
  · interval_cases n <;> decide
  · push Not at hn36
    obtain ⟨q, r, hr, rfl⟩ := exists_twelve_mul_add_of_ge hn36
    rw [show 12 * q + (r + 36) = 12 * (q + 3) + r by ring, neg_one_pow_twelve_mul_add, seqTwoThree,
      div_twelve_mul_add, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, add_zero]
    have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    interval_cases r <;>
      { simp only [Nat.reduceAdd, Nat.reduceDiv, Int.reducePow]; push_cast; ring_nf; positivity }

/-- Eventual period-$4$ sign periodicity of $S_{\{1,2,6\}, 2}(n)$. -/
theorem eventuallyPeriodic_sign_one_two_six_two :
    ∃ N : ℕ, ∀ n ≥ N,
      Int.sign (partSignedMoment ({1, 2, 6} : Set ℕ) 2 (n + 4)) =
        Int.sign (partSignedMoment ({1, 2, 6} : Set ℕ) 2 n) :=
  ⟨27, fun _n hn ↦ sign_add_four_of_period_four_pos
    (partSignedMoment_one_two_six_two_pos hn)
    (partSignedMoment_one_two_six_two_pos (by omega))⟩

/-! ### 3. Refutation of eventual alternating sign behaviour for $A = \{1, 2, 6\}$ for all
$k \in \mathbb{N}$ -/

private lemma partSignedMoment_eq_sum_restrictedSet (A : Set ℕ) (k n : ℕ) :
    partSignedMoment A k n =
      ∑ p ∈ restrictedSet A n, (-1 : ℤ) ^ p.parts.card * (p.parts.card : ℤ) ^ k := by
  rw [partSignedMoment_eq_eval_iterate_eulerDeriv, partPoly_eq_sum_restrictedSet,
    iterate_eulerDeriv_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [iterate_eulerDeriv_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

private lemma parts_eq_replicate_one_two_six {n : ℕ} {p : n.Partition}
    (hp : p ∈ restrictedSet ({1, 2, 6} : Set ℕ) n) :
    p.parts =
      Multiset.replicate (p.parts.count 1) 1 +
        Multiset.replicate (p.parts.count 2) 2 +
        Multiset.replicate (p.parts.count 6) 6 := by
  rw [mem_restrictedSet] at hp
  ext a
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h1 : 1 = a
  · subst h1; simp
  · by_cases h2 : 2 = a
    · subst h2; simp
    · by_cases h6 : 6 = a
      · subst h6; simp
      · simp only [h1, h2, h6, ↓reduceIte, add_zero]
        refine Multiset.count_eq_zero.mpr fun ha ↦ ?_
        rcases hp a ha with rfl | rfl | rfl <;> contradiction

private def mkOneTwoSixPart (n y z : ℕ) (h : 2 * y + 6 * z ≤ n) : n.Partition where
  parts :=
    Multiset.replicate (n - 2 * y - 6 * z) 1 +
      Multiset.replicate y 2 + Multiset.replicate z 6
  parts_pos {a} ha := by
    rcases Multiset.mem_add.mp ha with ha12 | ha6
    · rcases Multiset.mem_add.mp ha12 with ha1 | ha2 <;>
        { rw [Multiset.mem_replicate] at *; omega }
    · rw [Multiset.mem_replicate] at ha6; omega
  parts_sum := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; omega

private lemma mkOneTwoSixPart_mem {n y z : ℕ} (h : 2 * y + 6 * z ≤ n) :
    mkOneTwoSixPart n y z h ∈ restrictedSet ({1, 2, 6} : Set ℕ) n := by
  rw [mem_restrictedSet]
  intro a ha
  rcases Multiset.mem_add.mp ha with ha12 | ha6
  · rcases Multiset.mem_add.mp ha12 with ha1 | ha2
    · rw [Multiset.mem_replicate] at ha1; simp [ha1.2]
    · rw [Multiset.mem_replicate] at ha2; simp [ha2.2]
  · rw [Multiset.mem_replicate] at ha6; simp [ha6.2]

private lemma mkOneTwoSixPart_card {n y z : ℕ} (h : 2 * y + 6 * z ≤ n) :
    (mkOneTwoSixPart n y z h).parts.card = n - 5 * z - y := by
  simp only [mkOneTwoSixPart, Multiset.card_add, Multiset.card_replicate]; omega

private def innerSumOneTwoSix (k q z : ℕ) : ℤ :=
  ∑ y ∈ Finset.range ((6 * q + 1 - 3 * z) + 1),
    (-1 : ℤ) ^ y * ((12 * q + 2 - 5 * z - y : ℕ) : ℤ) ^ k

private lemma partSignedMoment_one_two_six_twelve_mul_add_two (k q : ℕ) :
    partSignedMoment ({1, 2, 6} : Set ℕ) k (12 * q + 2) =
      ∑ z ∈ Finset.range (2 * q + 1), (-1 : ℤ) ^ z * innerSumOneTwoSix k q z := by
  let S := (Finset.range (2 * q + 1)).sigma fun z ↦ Finset.range ((6 * q + 1 - 3 * z) + 1)
  have hmemS : ∀ zy : Σ _z : ℕ, ℕ, zy ∈ S ↔ 2 * zy.2 + 6 * zy.1 ≤ 12 * q + 2 := by
    intro ⟨z, y⟩; simp only [S, Finset.mem_sigma, Finset.mem_range]; omega
  rw [partSignedMoment_eq_sum_restrictedSet]
  have hbij :
      (∑ p ∈ restrictedSet ({1, 2, 6} : Set ℕ) (12 * q + 2),
          (-1 : ℤ) ^ p.parts.card * (p.parts.card : ℤ) ^ k) =
        ∑ zy ∈ S,
          (-1 : ℤ) ^ zy.1 * ((-1 : ℤ) ^ zy.2 *
            ((12 * q + 2 - 5 * zy.1 - zy.2 : ℕ) : ℤ) ^ k) := by
    symm
    refine Finset.sum_bij (fun zy hzy ↦ mkOneTwoSixPart (12 * q + 2) zy.2 zy.1 ((hmemS zy).mp hzy))
      (fun zy hzy ↦ mkOneTwoSixPart_mem ((hmemS zy).mp hzy))
      (fun ⟨z₁, y₁⟩ _ ⟨z₂, y₂⟩ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun ⟨z, y⟩ hzy ↦ ?_)
    · have hc2 := congrArg (fun p : (12 * q + 2).Partition ↦ p.parts.count 2) heq
      have hc6 := congrArg (fun p : (12 * q + 2).Partition ↦ p.parts.count 6) heq
      simp only [mkOneTwoSixPart, Multiset.count_add, Multiset.count_replicate,
        Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero] at hc2 hc6
      subst hc2 hc6; rfl
    · have hrep := parts_eq_replicate_one_two_six hp
      have hsum := p.parts_sum
      rw [hrep, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
        Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul,
        smul_eq_mul] at hsum
      have hle : 2 * p.parts.count 2 + 6 * p.parts.count 6 ≤ 12 * q + 2 := by omega
      refine ⟨⟨p.parts.count 6, p.parts.count 2⟩, (hmemS _).mpr hle, ?_⟩
      ext1; exact ( by dsimp only [mkOneTwoSixPart]; congr 3; omega : _ = _ ).trans hrep.symm
    · have hle : 2 * y + 6 * z ≤ 12 * q + 2 := (hmemS ⟨z, y⟩).mp hzy
      dsimp only; rw [mkOneTwoSixPart_card hle]
      have hpar : (-1 : ℤ) ^ (12 * q + 2 - 5 * z - y) = (-1 : ℤ) ^ z * (-1 : ℤ) ^ y := by
        have heven : Even ((12 * q + 2 - 5 * z - y) + (z + y)) := ⟨6 * q + 1 - 2 * z, by omega⟩
        have hsq : (-1 : ℤ) ^ (z + y) * (-1 : ℤ) ^ (z + y) = 1 := by
          rw [← pow_add]; exact Even.neg_one_pow ⟨z + y, rfl⟩
        calc (-1 : ℤ) ^ (12 * q + 2 - 5 * z - y)
            = (-1 : ℤ) ^ (12 * q + 2 - 5 * z - y) * ((-1 : ℤ) ^ (z + y) * (-1 : ℤ) ^ (z + y)) := by
              rw [hsq, mul_one]
          _ = (-1 : ℤ) ^ ((12 * q + 2 - 5 * z - y) + (z + y)) * (-1 : ℤ) ^ (z + y) := by
              rw [← mul_assoc, ← pow_add]
          _ = (-1 : ℤ) ^ z * (-1 : ℤ) ^ y := by rw [Even.neg_one_pow heven, one_mul, pow_add]
      rw [hpar, mul_assoc]
  rw [hbij, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun z _ ↦ by dsimp only; rw [← Finset.mul_sum, innerSumOneTwoSix]

private lemma pow_sub_pow_eq_sub_mul_sum (a b : ℤ) :
    ∀ k : ℕ, b ^ k - a ^ k =
      (b - a) * ∑ j ∈ Finset.range k, b ^ j * a ^ (k - 1 - j)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum :
        (∑ j ∈ Finset.range k, b ^ j * a ^ (k - j)) =
          a * ∑ j ∈ Finset.range k, b ^ j * a ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]; ring
    rw [hsum]
    linear_combination a * pow_sub_pow_eq_sub_mul_sum a b k

private lemma pow_sub_pow_le {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    b ^ k - a ^ k ≤ (b - a) * (k : ℤ) * b ^ (k - 1) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [pow_sub_pow_eq_sub_mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab)
  calc (∑ j ∈ Finset.range k, b ^ j * a ^ (k - 1 - j))
      ≤ ∑ _j ∈ Finset.range k, b ^ (k - 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        calc b ^ j * a ^ (k - 1 - j)
            ≤ b ^ j * b ^ (k - 1 - j) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb j)
          _ = b ^ (k - 1) := by rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
    _ = (k : ℤ) * b ^ (k - 1) := by simp

private lemma pow_second_diff_nonneg (u k : ℕ) :
    0 ≤ (u : ℤ) ^ k - 2 * ((u + 1 : ℕ) : ℤ) ^ k + ((u + 2 : ℕ) : ℤ) ^ k := by
  have hle : ((u + 1 : ℕ) : ℤ) ^ k - (u : ℤ) ^ k ≤
      ((u + 2 : ℕ) : ℤ) ^ k - ((u + 1 : ℕ) : ℤ) ^ k := by
    rw [pow_sub_pow_eq_sub_mul_sum, pow_sub_pow_eq_sub_mul_sum]
    push_cast
    rw [add_sub_cancel_left, one_mul, show (u : ℤ) + 2 - ((u : ℤ) + 1) = 1 by ring, one_mul]
    have hu : (0 : ℤ) ≤ (u : ℤ) := Nat.cast_nonneg u
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (pow_le_pow_left₀ hu (by linarith) _)
      (pow_nonneg hu _) (pow_nonneg (by linarith) _)
  linarith

private lemma two_mul_alternating_odd_eq (f : ℕ → ℤ) :
    ∀ m : ℕ,
      2 * ∑ y ∈ Finset.range (2 * m + 2), (-1 : ℤ) ^ y * f y =
        2 * f 0 - f 1 - f (2 * m + 1) -
          ∑ r ∈ Finset.range m, (f (2 * r + 1) - 2 * f (2 * r + 2) + f (2 * r + 3))
  | 0 => by
    rw [Nat.mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, Finset.sum_range_zero]; ring
  | m + 1 => by
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
      two_mul_alternating_odd_eq f m, Finset.sum_range_succ,
      Even.neg_one_pow ⟨m + 1, by ring⟩, Odd.neg_one_pow ⟨m + 1, by ring⟩,
      show 2 * (m + 1) + 1 = 2 * m + 3 by ring,
      show 2 * m + 2 + 1 = 2 * m + 3 by ring]; ring

private lemma two_mul_alternating_odd_le {f : ℕ → ℤ} {m : ℕ}
    (hf : ∀ y < 2 * m, 0 ≤ f y - 2 * f (y + 1) + f (y + 2)) :
    2 * ∑ y ∈ Finset.range (2 * m + 2), (-1 : ℤ) ^ y * f y ≤
      2 * f 0 - f 1 - f (2 * m + 1) := by
  rw [two_mul_alternating_odd_eq]
  have hsum : 0 ≤ ∑ r ∈ Finset.range m, (f (2 * r + 1) - 2 * f (2 * r + 2) + f (2 * r + 3)) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    simpa [Nat.add_assoc] using hf (2 * r + 1) (by omega)
  linarith

private lemma two_mul_alternating_even_eq (f : ℕ → ℤ) :
    ∀ m : ℕ,
      2 * ∑ y ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ y * f y =
        f 0 + f (2 * m) +
          ∑ r ∈ Finset.range m, (f (2 * r) - 2 * f (2 * r + 1) + f (2 * r + 2))
  | 0 => by rw [Nat.mul_zero, zero_add, Finset.sum_range_one, Finset.sum_range_zero]; ring
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
      two_mul_alternating_even_eq f m, Finset.sum_range_succ,
      Odd.neg_one_pow ⟨m, by ring⟩, Even.neg_one_pow ⟨m + 1, by ring⟩,
      show 2 * (m + 1) = 2 * m + 2 by ring,
      show 2 * m + 1 + 1 = 2 * m + 2 by ring]; ring

private lemma two_mul_alternating_even_ge {f : ℕ → ℤ} {m : ℕ}
    (hf : ∀ y < 2 * m + 1, 0 ≤ f y - 2 * f (y + 1) + f (y + 2)) :
    f 0 + f (2 * m) ≤ 2 * ∑ y ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ y * f y := by
  rw [two_mul_alternating_even_eq]
  have hsum : 0 ≤ ∑ r ∈ Finset.range m, (f (2 * r) - 2 * f (2 * r + 1) + f (2 * r + 2)) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; exact hf (2 * r) (by omega)
  linarith

private lemma sub_pow_second_diff_nonneg {M k y : ℕ} (hy : y + 2 ≤ M) :
    0 ≤ ((M - y : ℕ) : ℤ) ^ k - 2 * ((M - (y + 1) : ℕ) : ℤ) ^ k +
      ((M - (y + 2) : ℕ) : ℤ) ^ k := by
  rw [show M - y = (M - (y + 2)) + 2 by omega, show M - (y + 1) = (M - (y + 2)) + 1 by omega]
  linarith [pow_second_diff_nonneg (M - (y + 2)) k]

private lemma innerSumOneTwoSix_pair_le {k q w : ℕ} (hw : w < q) :
    2 * (innerSumOneTwoSix k q (2 * w) - innerSumOneTwoSix k q (2 * w + 1)) ≤
      6 * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) - ((2 * q : ℕ) : ℤ) ^ k := by
  let A : ℕ := 12 * q + 2 - 10 * w
  let B₀ : ℕ := 6 * q + 1 - 4 * w
  let B₁ : ℕ := 6 * q - 4 * w - 1
  have h_even : 2 * innerSumOneTwoSix k q (2 * w) ≤
      2 * (A : ℤ) ^ k - ((A - 1 : ℕ) : ℤ) ^ k - (B₀ : ℤ) ^ k := by
    rw [innerSumOneTwoSix,
      show (6 * q + 1 - 3 * (2 * w)) + 1 = 2 * (3 * q - 3 * w) + 2 by omega]
    have hbound := two_mul_alternating_odd_le
      (f := fun y ↦ ((12 * q + 2 - 5 * (2 * w) - y : ℕ) : ℤ) ^ k) (m := 3 * q - 3 * w)
      (fun y hy ↦ sub_pow_second_diff_nonneg (M := 12 * q + 2 - 5 * (2 * w)) (by omega))
    rwa [show 12 * q + 2 - 5 * (2 * w) - 0 = A by dsimp [A]; omega,
      show 12 * q + 2 - 5 * (2 * w) - 1 = A - 1 by dsimp [A]; omega,
      show 12 * q + 2 - 5 * (2 * w) - (2 * (3 * q - 3 * w) + 1) = B₀ by dsimp [B₀]; omega]
      at hbound
  have h_odd : ((A - 5 : ℕ) : ℤ) ^ k + (B₁ : ℤ) ^ k ≤
      2 * innerSumOneTwoSix k q (2 * w + 1) := by
    rw [innerSumOneTwoSix,
      show (6 * q + 1 - 3 * (2 * w + 1)) + 1 = 2 * (3 * q - 3 * w - 1) + 1 by omega]
    have hbound := two_mul_alternating_even_ge
      (f := fun y ↦ ((12 * q + 2 - 5 * (2 * w + 1) - y : ℕ) : ℤ) ^ k) (m := 3 * q - 3 * w - 1)
      (fun y hy ↦ sub_pow_second_diff_nonneg (M := 12 * q + 2 - 5 * (2 * w + 1)) (by omega))
    rwa [show 12 * q + 2 - 5 * (2 * w + 1) - 0 = A - 5 by dsimp [A]; omega,
      show 12 * q + 2 - 5 * (2 * w + 1) - 2 * (3 * q - 3 * w - 1) = B₁ by dsimp [B₁]; omega]
      at hbound
  have hApow : (A : ℤ) ^ (k - 1) ≤ ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg A) (Nat.cast_le.mpr (by dsimp [A]; omega)) _
  have hd1 : (A : ℤ) ^ k - ((A - 1 : ℕ) : ℤ) ^ k ≤
      1 * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) :=
    (pow_sub_pow_le (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) k).trans
      (by rw [show (A : ℤ) - ((A - 1 : ℕ) : ℤ) = 1 by dsimp [A]; omega]
          exact mul_le_mul_of_nonneg_left hApow (by positivity))
  have hd5 : (A : ℤ) ^ k - ((A - 5 : ℕ) : ℤ) ^ k ≤
      5 * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) :=
    (pow_sub_pow_le (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) k).trans
      (by rw [show (A : ℤ) - ((A - 5 : ℕ) : ℤ) = 5 by dsimp [A]; omega]
          exact mul_le_mul_of_nonneg_left hApow (by positivity))
  have hB0 : ((2 * q : ℕ) : ℤ) ^ k ≤ (B₀ : ℤ) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by dsimp [B₀]; omega)) k
  have hB1 : 0 ≤ (B₁ : ℤ) ^ k := pow_nonneg (Nat.cast_nonneg B₁) k
  linarith

private lemma sum_alternating_pairs (h : ℕ → ℤ) :
    ∀ q : ℕ,
      (∑ z ∈ Finset.range (2 * q), (-1 : ℤ) ^ z * h z) =
        ∑ w ∈ Finset.range q, (h (2 * w) - h (2 * w + 1))
  | 0 => by simp
  | q + 1 => by
    rw [show 2 * (q + 1) = 2 * q + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_alternating_pairs h q, Finset.sum_range_succ,
      Even.neg_one_pow ⟨q, by ring⟩, Odd.neg_one_pow ⟨q, rfl⟩]; ring

private lemma two_mul_partSignedMoment_one_two_six_le (k q : ℕ) :
    2 * partSignedMoment ({1, 2, 6} : Set ℕ) k (12 * q + 2) ≤
      (6 * (q : ℤ) + 2) * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) -
        (q : ℤ) * ((2 * q : ℕ) : ℤ) ^ k := by
  rw [partSignedMoment_one_two_six_twelve_mul_add_two, Finset.sum_range_succ,
    sum_alternating_pairs, Even.neg_one_pow ⟨q, by ring⟩, one_mul, mul_add, Finset.mul_sum]
  have hsum_le :
      (∑ w ∈ Finset.range q,
          2 * (innerSumOneTwoSix k q (2 * w) - innerSumOneTwoSix k q (2 * w + 1))) ≤
        (q : ℤ) *
          (6 * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) - ((2 * q : ℕ) : ℤ) ^ k) := by
    calc (∑ w ∈ Finset.range q,
            2 * (innerSumOneTwoSix k q (2 * w) - innerSumOneTwoSix k q (2 * w + 1)))
        ≤ ∑ _w ∈ Finset.range q,
            (6 * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) - ((2 * q : ℕ) : ℤ) ^ k) :=
          Finset.sum_le_sum fun w hw ↦ innerSumOneTwoSix_pair_le (Finset.mem_range.mp hw)
      _ = (q : ℤ) *
            (6 * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) - ((2 * q : ℕ) : ℤ) ^ k) := by
          simp [mul_sub]
  have htop : innerSumOneTwoSix k q (2 * q) ≤ (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) := by
    rw [innerSumOneTwoSix, show (6 * q + 1 - 3 * (2 * q)) + 1 = 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_mul,
      show 12 * q + 2 - 5 * (2 * q) - 0 = 2 * q + 2 by omega,
      show 12 * q + 2 - 5 * (2 * q) - 1 = 2 * q + 1 by omega]
    have hd := pow_sub_pow_le (a := ((2 * q + 1 : ℕ) : ℤ)) (b := ((2 * q + 2 : ℕ) : ℤ))
      (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) k
    have hpow : ((2 * q + 2 : ℕ) : ℤ) ^ (k - 1) ≤ ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _
    rw [show ((2 * q + 2 : ℕ) : ℤ) - ((2 * q + 1 : ℕ) : ℤ) = 1 by push_cast; ring, one_mul] at hd
    linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)]
  linarith

/-- For every $k, N \in \mathbb{N}$, there exists $n \ge N$ such that
$(-1)^n S_{\{1,2,6\}, k}(n) < 0$. -/
theorem exists_infinitely_many_neg_alternating_one_two_six (k N : ℕ) :
    ∃ n ≥ N, (-1 : ℤ) ^ n * partSignedMoment ({1, 2, 6} : Set ℕ) k n < 0 := by
  let q : ℕ := max (N + 1) ((7 * k + 1) * 7 ^ k)
  have hq1 : 1 ≤ q := le_trans (by omega : 1 ≤ N + 1) (le_max_left _ _)
  have hq2 : (7 * k + 1) * 7 ^ k ≤ q := le_max_right _ _
  refine ⟨12 * q + 2, by have : N + 1 ≤ q := le_max_left _ _; omega, ?_⟩
  rw [Even.neg_one_pow ⟨6 * q + 1, by ring⟩, one_mul]
  have hbound := two_mul_partSignedMoment_one_two_six_le k q
  have hstrict_nat : (6 * q + 2) * k * (12 * q + 2) ^ (k - 1) < q * (2 * q) ^ k := by
    rcases eq_zero_or_pos k with rfl | hk
    · simp only [mul_zero, zero_mul, pow_zero, mul_one]; omega
    · have h1 : 6 * q + 2 ≤ 7 * (2 * q) := by omega
      have h2 : (12 * q + 2) ^ (k - 1) ≤ 7 ^ (k - 1) * (2 * q) ^ (k - 1) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have h3 : (6 * q + 2) * k * (12 * q + 2) ^ (k - 1) ≤ (k * 7 ^ k) * (2 * q) ^ k := by
        calc (6 * q + 2) * k * (12 * q + 2) ^ (k - 1)
            ≤ (7 * (2 * q)) * k * (7 ^ (k - 1) * (2 * q) ^ (k - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right k h1) h2
          _ = k * (7 ^ (k - 1) * 7) * ((2 * q) ^ (k - 1) * (2 * q)) := by ring
          _ = (k * 7 ^ k) * (2 * q) ^ k := by
              rw [← pow_succ, ← pow_succ, show k - 1 + 1 = k by omega, mul_assoc]
      have h4 : k * 7 ^ k < q :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) hq2
      exact lt_of_le_of_lt h3 (Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (by omega)))
  have hstrict : (6 * (q : ℤ) + 2) * (k : ℤ) * ((12 * q + 2 : ℕ) : ℤ) ^ (k - 1) <
      (q : ℤ) * ((2 * q : ℕ) : ℤ) ^ k := by exact_mod_cast hstrict_nat
  linarith

/-- Refutation of eventual strict alternating positivity $(-1)^n S_{\{1,2,6\}, k}(n) > 0$ for every
$k \in \mathbb{N}$. -/
theorem not_eventually_pos_alternating_one_two_six (k : ℕ) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, 0 < (-1 : ℤ) ^ n * partSignedMoment ({1, 2, 6} : Set ℕ) k n := by
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, hlt⟩ := exists_infinitely_many_neg_alternating_one_two_six k N
  exact lt_asymm (hN n hn) hlt

/-- Refutation of eventual weak alternating non-negativity $(-1)^n S_{\{1,2,6\}, k}(n) \ge 0$ for
every $k \in \mathbb{N}$. -/
theorem not_eventually_nonneg_alternating_one_two_six (k : ℕ) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment ({1, 2, 6} : Set ℕ) k n := by
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, hlt⟩ := exists_infinitely_many_neg_alternating_one_two_six k N
  exact not_lt_of_ge (hN n hn) hlt

/-! ### 4. Disproofs of literal formulations and open conjectures and problems -/

private lemma partSignedMoment_singleton_one_one (n : ℕ) :
    partSignedMoment {1} 1 n = (-1 : ℤ) ^ n * (n : ℤ) := by
  let p₀ : n.Partition :=
    { parts := Multiset.replicate n 1
      parts_pos := fun {z} hz ↦ by rw [Multiset.mem_replicate] at hz; omega
      parts_sum := by simp }
  have huniq : restrictedSet {1} n = {p₀} := by
    ext p
    rw [Finset.mem_singleton, mem_restrictedSet]
    refine ⟨fun hp ↦ Nat.Partition.ext ?_, fun h ↦ ?_⟩
    · have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
        Multiset.eq_replicate_card.mpr fun z hz ↦ Set.mem_singleton_iff.mp (hp z hz)
      have hsum := p.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hrep.trans (by simp [p₀, hsum])
    · subst h; intro z hz
      have hmem : z ∈ Multiset.replicate n 1 := hz
      rw [Multiset.mem_replicate] at hmem; simp [hmem.2]
  rw [partSignedMoment_eq_sum_restrictedSet, huniq, Finset.sum_singleton]
  simp [p₀]

/-- Disproof of literal value-periodicity of $(S_{A,k}(n))_{n \in \mathbb{N}}$ for the finite
coprime set $A = \{1\}$ at $k = 1$: since $S_{\{1\}, 1}(n) = (-1)^n n$, the sequence is not
eventually periodic for any positive period $T$. -/
theorem not_eventuallyPeriodic_partSignedMoment_singleton_one :
    ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, partSignedMoment {1} 1 (n + T) = partSignedMoment {1} 1 n := by
  rintro ⟨N, T, hT, hper⟩
  have heq := congrArg Int.natAbs (hper N le_rfl)
  rw [partSignedMoment_singleton_one_one, partSignedMoment_singleton_one_one,
    Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at heq
  simp only [Int.reduceAbs, one_pow, one_mul, Int.natAbs_natCast] at heq
  omega

/-- Disproof of literal value-periodicity of $(S_{A,k}(n))_{n \in \mathbb{N}}$ for the finite
coprime set $A = \{1, 2, 6\}$ at $k = 0$: since $S_{\{1,2,6\}, 0}(12 q) = q + 1$, the sequence of
integer values is unbounded and therefore not eventually periodic. -/
theorem not_eventuallyPeriodic_partSignedMoment_one_two_six_zero :
    ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N,
      partSignedMoment ({1, 2, 6} : Set ℕ) 0 (n + T) =
        partSignedMoment ({1, 2, 6} : Set ℕ) 0 n := by
  rintro ⟨N, T, hT, hper⟩
  have hiter : ∀ m : ℕ,
      partSignedMoment ({1, 2, 6} : Set ℕ) 0 (12 * N + m * T) =
        partSignedMoment ({1, 2, 6} : Set ℕ) 0 (12 * N) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 12 * N + (m + 1) * T = (12 * N + m * T) + T by ring,
        hper (12 * N + m * T) (by omega), ih]
  have h12 := hiter 12
  rw [show 12 * N + 12 * T = 12 * (N + T) + 0 by ring,
    partSignedMoment_one_two_six_zero_eq_seqZero (12 * (N + T) + 0), seqZero_twelve_mul_add,
    show 12 * N = 12 * N + 0 by ring,
    partSignedMoment_one_two_six_zero_eq_seqZero (12 * N + 0), seqZero_twelve_mul_add] at h12
  dsimp [magZeroPoly] at h12; norm_num at h12; omega

/-- **Finite Coprime Sign-Periodicity Conjecture** (`arXiv:2202.05221v1`, Section 4,
repaired sign formulation): for every $k \in \mathbb{N}$ and every finite subset
$A \subseteq \mathbb{N}_+$ with $\gcd(A) = 1$, the sign sequence
$(\mathrm{sign}(S_{A,k}(n)))_{n \in \mathbb{N}}$ is eventually periodic. -/
def finiteCoprimeSignPeriodicConjecture : Prop :=
  ∀ (k : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N,
      Int.sign (partSignedMoment (↑A : Set ℕ) k (n + T)) =
        Int.sign (partSignedMoment (↑A : Set ℕ) k n)

/-- Definitional unfolding of `Papers.arxiv_2202_05221.finiteCoprimeSignPeriodicConjecture`. -/
theorem finiteCoprimeSignPeriodicConjecture_def :
    finiteCoprimeSignPeriodicConjecture =
      (∀ (k : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
        ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N,
          Int.sign (partSignedMoment (↑A : Set ℕ) k (n + T)) =
            Int.sign (partSignedMoment (↑A : Set ℕ) k n)) := rfl

@[simp, grind =]
theorem finiteCoprimeSignPeriodicConjecture_iff :
    finiteCoprimeSignPeriodicConjecture ↔
      ∀ (k : ℕ) (A : Finset ℕ), (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
        ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N,
          Int.sign (partSignedMoment (↑A : Set ℕ) k (n + T)) =
            Int.sign (partSignedMoment (↑A : Set ℕ) k n) := Iff.rfl

/-- **Eventual Alternating Shift Problem** (`arXiv:2202.05221v1`, Section 4): if
$A \subseteq \mathbb{N}_+$ and $(-1)^n S_{A,k}(n) \ge 0$ for all sufficiently large $n$, then for
every $i \in \mathbb{N}$ one also has $(-1)^n S_{A,k+i}(n) \ge 0$ for all sufficiently large
$n$. -/
def eventualAlternatingShiftProblem : Prop :=
  ∀ (A : Set ℕ), (∀ a ∈ A, 0 < a) → ∀ k : ℕ,
    (∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A k n) →
      ∀ i : ℕ, ∃ M : ℕ, ∀ n ≥ M, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A (k + i) n

/-- Definitional unfolding of `Papers.arxiv_2202_05221.eventualAlternatingShiftProblem`. -/
theorem eventualAlternatingShiftProblem_def :
    eventualAlternatingShiftProblem =
      (∀ (A : Set ℕ), (∀ a ∈ A, 0 < a) → ∀ k : ℕ,
        (∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A k n) →
          ∀ i : ℕ, ∃ M : ℕ, ∀ n ≥ M, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A (k + i) n) := rfl

@[simp, grind =]
theorem eventualAlternatingShiftProblem_iff :
    eventualAlternatingShiftProblem ↔
      ∀ (A : Set ℕ), (∀ a ∈ A, 0 < a) → ∀ k : ℕ,
        (∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A k n) →
          ∀ i : ℕ, ∃ M : ℕ, ∀ n ≥ M, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A (k + i) n := Iff.rfl

/-- **Mod-$3$ Congruence Sign Non-Periodicity Conjecture** (`arXiv:2202.05221v1`, Section 4):
for $A = \{3 r + 1 : r \in \mathbb{N}\}$, the sign sequence
$(\mathrm{sign}(f_{A,n}(-1)))_{n \in \mathbb{N}}$ is not eventually periodic. -/
def modThreeOneSignNonperiodicConjecture : Prop :=
  ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N,
    Int.sign ((partPoly ℤ {m | ∃ r, m = 3 * r + 1} (n + T)).eval (-1)) =
      Int.sign ((partPoly ℤ {m | ∃ r, m = 3 * r + 1} n).eval (-1))

/-- Definitional unfolding of `Papers.arxiv_2202_05221.modThreeOneSignNonperiodicConjecture`. -/
theorem modThreeOneSignNonperiodicConjecture_def :
    modThreeOneSignNonperiodicConjecture =
      (¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N,
        Int.sign ((partPoly ℤ {m | ∃ r, m = 3 * r + 1} (n + T)).eval (-1)) =
          Int.sign ((partPoly ℤ {m | ∃ r, m = 3 * r + 1} n).eval (-1))) := rfl

@[simp, grind =]
theorem modThreeOneSignNonperiodicConjecture_iff :
    modThreeOneSignNonperiodicConjecture ↔
      ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N,
        Int.sign ((partPoly ℤ {m | ∃ r, m = 3 * r + 1} (n + T)).eval (-1)) =
          Int.sign ((partPoly ℤ {m | ∃ r, m = 3 * r + 1} n).eval (-1)) := Iff.rfl

/-- **Literal Factorial-Prefix Sign Conjecture** (`arXiv:2202.05221v1`, Section 4, printed
formulation): for every $m \ge 2$ and $U_m = \{(i + 1)! : i < m\}$, if $k \le m - 2$ then
$(-1)^{\lfloor(n+1)/2\rfloor} S_{U_m,k}(n) \ge 0$ eventually and
$(\mathrm{sign}(S_{U_m,k}(n)))_{n \in \mathbb{N}}$ is eventually periodic of period $4$, while if
$k \ge m - 1$ then $(-1)^n S_{U_m,k}(n) \ge 0$ eventually. (Refuted at $m = 3$ by
`Papers.arxiv_2202_05221.not_factorialPrefixSignConjecture`.) -/
def factorialPrefixSignConjecture : Prop :=
  ∀ m ≥ 2,
    let U : Set ℕ := {(i + 1).factorial | i < m}
    (∀ k ≤ m - 2,
      (∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment U k n) ∧
        (∃ N : ℕ, ∀ n ≥ N,
          Int.sign (partSignedMoment U k (n + 4)) = Int.sign (partSignedMoment U k n))) ∧
      (∀ k ≥ m - 1, ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment U k n)

/-- Definitional unfolding of `Papers.arxiv_2202_05221.factorialPrefixSignConjecture`. -/
theorem factorialPrefixSignConjecture_def :
    factorialPrefixSignConjecture =
      (∀ m ≥ 2,
        let U : Set ℕ := {(i + 1).factorial | i < m}
        (∀ k ≤ m - 2,
          (∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment U k n) ∧
            (∃ N : ℕ, ∀ n ≥ N,
              Int.sign (partSignedMoment U k (n + 4)) = Int.sign (partSignedMoment U k n))) ∧
          (∀ k ≥ m - 1, ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment U k n)) := rfl

@[simp, grind =]
theorem factorialPrefixSignConjecture_iff :
    factorialPrefixSignConjecture ↔
      ∀ m ≥ 2,
        let U : Set ℕ := {(i + 1).factorial | i < m}
        (∀ k ≤ m - 2,
          (∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment U k n) ∧
            (∃ N : ℕ, ∀ n ≥ N,
              Int.sign (partSignedMoment U k (n + 4)) = Int.sign (partSignedMoment U k n))) ∧
          (∀ k ≥ m - 1, ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment U k n) := Iff.rfl

private def seqOneTwoZero (n : ℕ) : ℤ :=
  match n % 4 with | 0 => 1 | 1 => -1 | _ => 0

private lemma partSignedMoment_one_two_zero_eq (n : ℕ) :
    partSignedMoment ({1, 2} : Set ℕ) 0 n = seqOneTwoZero n := by
  let S : Finset ℕ := {1, 2}
  have hS : ∀ a ∈ S, 0 < a := by decide
  have hS_coe : (↑S : Set ℕ) = ({1, 2} : Set ℕ) := by simp [S]
  have hmul := congrArg (PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)))
    (partBivariateSeries_mul_prod_eq_one (R := ℤ) hS)
  have hprod :
      (∏ a ∈ S, (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ a)) =
        (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ 1) *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) := by simp [S]
  rw [hS_coe, hprod, map_mul, map_mul, map_one, map_eval_neg_one_partBivariateSeries,
    map_eval_neg_one_factor 1, map_eval_neg_one_factor 2, pow_one] at hmul
  have h1 : (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
      PowerSeries.mk (partSignedMoment ({1, 2} : Set ℕ) 0) = (1 : ℤ⟦X⟧) := by
    linear_combination hmul
  have h2 : (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
      PowerSeries.mk seqOneTwoZero = (1 : ℤ⟦X⟧) := by
    rw [show ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) : ℤ⟦X⟧) =
      1 + PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 by ring]
    ext m
    by_cases hm : m < 3
    · simp only [add_mul, one_mul, map_add, PowerSeries.coeff_mk, coeff_X_pow_mul_mk,
        PowerSeries.coeff_one]
      interval_cases m <;> decide
    · push Not at hm
      let q := (m - 3) / 4
      let r := (m - 3) % 4
      have hr : r < 4 := Nat.mod_lt _ (by decide)
      have hm_eq : m = 4 * q + (r + 3) := by have hdm := Nat.div_add_mod (m - 3) 4; omega
      rw [hm_eq]
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (by omega : 4 * q + (r + 3) ≠ 0), coeff_X_pow_mul_mk,
        ite_eq_left (by omega : 1 ≤ 4 * q + (r + 3)),
        ite_eq_left (by omega : 2 ≤ 4 * q + (r + 3)),
        ite_eq_left (by omega : 3 ≤ 4 * q + (r + 3)), seqOneTwoZero,
        show 4 * q + (r + 3) - 1 = 4 * q + (r + 2) by omega,
        show 4 * q + (r + 3) - 2 = 4 * q + (r + 1) by omega,
        show 4 * q + (r + 3) - 3 = 4 * q + r by omega, Nat.mul_add_mod]
      interval_cases r <;> decide
  have heq : PowerSeries.mk (partSignedMoment ({1, 2} : Set ℕ) 0) =
      PowerSeries.mk seqOneTwoZero := by
    linear_combination
      PowerSeries.mk seqOneTwoZero * h1 -
        PowerSeries.mk (partSignedMoment ({1, 2} : Set ℕ) 0) * h2
  simpa using congrArg (PowerSeries.coeff n) heq

/-- Unconditional verification of the $m = 2$ case ($U_2 = \{1!, 2!\} = \{1, 2\}$) of
`factorialPrefixSignConjecture`. -/
theorem factorialPrefixSign_two :
    let U : Set ℕ := {(i + 1).factorial | i < 2}
    (∀ k ≤ 2 - 2,
      (∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment U k n) ∧
        (∃ N : ℕ, ∀ n ≥ N,
          Int.sign (partSignedMoment U k (n + 4)) = Int.sign (partSignedMoment U k n))) ∧
      (∀ k ≥ 2 - 1, ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment U k n) := by
  have hU : ({(i + 1).factorial | i < 2} : Set ℕ) = {1, 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi, h⟩ ↦ by subst h; interval_cases i <;> decide,
      fun h ↦ h.elim (fun h ↦ ⟨0, by decide, h.symm⟩) (fun h ↦ ⟨1, by decide, h.symm⟩)⟩
  dsimp only; rw [hU]
  refine ⟨fun k hk ↦ ?_, fun k _ ↦ ⟨0, fun n _ ↦ ?_⟩⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨⟨0, fun n _ ↦ ?_⟩, ⟨0, fun n _ ↦ ?_⟩⟩
    · rw [partSignedMoment_one_two_zero_eq]
      let q := n / 4
      let r := n % 4
      have hr : r < 4 := Nat.mod_lt n (by decide)
      have hnq : n = 4 * q + r := (Nat.div_add_mod n 4).symm
      have hp : (-1 : ℤ) ^ ((4 * q + r + 1) / 2) = (-1 : ℤ) ^ ((r + 1) / 2) := by
        rw [show (4 * q + r + 1) / 2 = (r + 1) / 2 + 2 * q by omega, pow_add, pow_mul]; norm_num
      rw [hnq, hp, seqOneTwoZero, Nat.mul_add_mod]
      interval_cases r <;> decide
    · rw [partSignedMoment_one_two_zero_eq (n + 4), partSignedMoment_one_two_zero_eq n,
        seqOneTwoZero, seqOneTwoZero, Nat.add_mod_right]
  · rw [show ({1, 2} : Set ℕ) = Set.Icc 1 2 by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]; omega]
    exact alternating_partSignedMoment_Icc 2 k n

private lemma factorialPrefix_three_eq :
    ({(i + 1).factorial | i < 3} : Set ℕ) = ({1, 2, 6} : Set ℕ) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi, h⟩ ↦ by subst h; interval_cases i <;> decide, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩

/-- Disproof of the literal `factorialPrefixSignConjecture`: at $m = 3$, $U_3 = \{1, 2, 6\}$, and
the alternating clause at $k = 2 \ge 3 - 1$ contradicts
`not_eventually_nonneg_alternating_one_two_six 2`. -/
theorem not_factorialPrefixSignConjecture : ¬ factorialPrefixSignConjecture := by
  intro hconj
  have h3 := (hconj 3 (by decide)).2 2 (by decide)
  rw [factorialPrefix_three_eq] at h3
  exact not_eventually_nonneg_alternating_one_two_six 2 h3

/-- **Repaired Factorial-Prefix Period-$4$ Sign Conjecture**: for every $m \ge 3$ and every
$k \in \mathbb{N}$, the factorial-prefix part set $U_m = \{(i + 1)! : i < m\}$ satisfies
$(-1)^{\lfloor(n+1)/2\rfloor} S_{U_m, k}(n) > 0$ for all sufficiently large $n$ (and hence has
eventually period-$4$ sign sequence). -/
def repairedFactorialPrefixSignConjecture : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    0 < (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment {(i + 1).factorial | i < m} k n

/-- Definitional unfolding of `Papers.arxiv_2202_05221.repairedFactorialPrefixSignConjecture`. -/
theorem repairedFactorialPrefixSignConjecture_def :
    repairedFactorialPrefixSignConjecture =
      (∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        0 < (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment {(i + 1).factorial | i < m} k n) := rfl

@[simp, grind =]
theorem repairedFactorialPrefixSignConjecture_iff :
    repairedFactorialPrefixSignConjecture ↔
      ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        0 < (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment {(i + 1).factorial | i < m} k n := Iff.rfl

/-- Unconditional verification of `repairedFactorialPrefixSignConjecture` at $m = 3$
($U_3 = \{1, 2, 6\}$) for all $k \le 2$. -/
theorem repairedFactorialPrefixSign_three_le_two {k : ℕ} (hk : k ≤ 2) :
    ∃ N : ℕ, ∀ n ≥ N,
      0 < (-1 : ℤ) ^ ((n + 1) / 2) * partSignedMoment {(i + 1).factorial | i < 3} k n := by
  rw [factorialPrefix_three_eq]
  interval_cases k
  · exact ⟨4, fun _n hn ↦ partSignedMoment_one_two_six_zero_pos hn⟩
  · exact ⟨8, fun _n hn ↦ partSignedMoment_one_two_six_one_pos hn⟩
  · exact ⟨27, fun _n hn ↦ partSignedMoment_one_two_six_two_pos hn⟩

/-- **Infinite Factorial Set Period-$4$ Sign Conjecture** (`arXiv:2202.05221v1`, Section 4,
repaired standalone formulation): for $A = \{(i + 1)! : i \in \mathbb{N}\}$ and every
$k \in \mathbb{N}$, the sign sequence $(\mathrm{sign}(S_{A,k}(n)))_{n \in \mathbb{N}}$ is
eventually periodic of period $4$. -/
def factorialSetSignPeriodicFourConjecture : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    Int.sign (partSignedMoment {(i + 1).factorial | i : ℕ} k (n + 4)) =
      Int.sign (partSignedMoment {(i + 1).factorial | i : ℕ} k n)

/-- Definitional unfolding of `Papers.arxiv_2202_05221.factorialSetSignPeriodicFourConjecture`. -/
theorem factorialSetSignPeriodicFourConjecture_def :
    factorialSetSignPeriodicFourConjecture =
      (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        Int.sign (partSignedMoment {(i + 1).factorial | i : ℕ} k (n + 4)) =
          Int.sign (partSignedMoment {(i + 1).factorial | i : ℕ} k n)) := rfl

@[simp, grind =]
theorem factorialSetSignPeriodicFourConjecture_iff :
    factorialSetSignPeriodicFourConjecture ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        Int.sign (partSignedMoment {(i + 1).factorial | i : ℕ} k (n + 4)) =
          Int.sign (partSignedMoment {(i + 1).factorial | i : ℕ} k n) := Iff.rfl

end Papers.arxiv_2202_05221
