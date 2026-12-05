module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Step-Size Schedule and Growth Rates for SI-NNLS+

This module formalizes under standard Lean axioms the scalar step-size schedule $\{a_k\}$, the
cumulative step-size sequence $\{A_k\}$, and the primal convex-combination weights $\{a_i^k\}$
governing the Scale-Invariant Non-negative Least Squares with Non-negative Data (SI-NNLS+)
algorithm, together with their telescoping identities, step-size ratio bounds, Type I and Type II
update classification, and quadratic asymptotic growth rates.

## Main declarations

* `Papers.arxiv_2203_03808.stepPair`: simultaneous structural recursion computing `(a_k, A_k)`.
* `Papers.arxiv_2203_03808.stepSeq`: step-size sequence $a_k$.
* `Papers.arxiv_2203_03808.cumStepSeq`: cumulative step-size sequence $A_k = \sum_{i=1}^k a_i$.
* `Papers.arxiv_2203_03808.primalWeight`: primal averaging weights $a_i^k$ summing to $A_k$.
* `Papers.arxiv_2203_03808.sum_primalWeight_smul_Icc`: module-valued Abel telescoping identity
  relating $\sum_{i=1}^k a_i^k f_i$ to $\sum_{i=2}^k a_i (n f_i - (n - 1) f_{i-1})$.
* `Papers.arxiv_2203_03808.IsTypeIUpdate`, `Papers.arxiv_2203_03808.IsTypeIIUpdate`:
  classification of the two branches in $a_{k+1} = \min(n a_k / (n - 1), \sqrt{A_k} / (2n))$.
* `Papers.arxiv_2203_03808.stepSeq_le_succ`, `Papers.arxiv_2203_03808.cumStepSeq_lt_succ`:
  monotonicity of $a_k$ (for $k \ge 2$, $n \ge 4$) and strict growth of $A_k$ (for $n \ge 2$).
* `Papers.arxiv_2203_03808.cumStepSeq_ge_and_stepSeq_ge_of_typeII`: quadratic lower bound on
  $A_{s_k}$ and linear lower bound on $a_{s_k}$ along any strictly increasing sequence of Type II
  update indices.
* `Papers.arxiv_2203_03808.IsFastGrowthThreshold`,
  `Papers.arxiv_2203_03808.firstFastGrowthIter`: threshold predicate
  $a_{k_0} > (n - 1)/(12 n^2) \wedge A_{k_0} \ge 1/36$ and first iteration $k_0 \ge 2$ attaining it.
* `Papers.arxiv_2203_03808.stepSeq_ge_and_cumStepSeq_ge_of_isFastGrowthThreshold`: post-threshold
  linear and quadratic growth bounds for $k \ge k_0$.
* `Papers.arxiv_2203_03808.card_typeIUpdateFinset_le`: upper bound $\frac{3}{2} n \log n$ on the
  number of Type I updates before `firstFastGrowthIter n`.
* `Papers.arxiv_2203_03808.cumStepSeq_ge_of_log_bound`: explicit quadratic growth rate
  $A_k \ge (k - \frac{5}{2} n \log n)^2 / (36 n^2)$ for $k \ge \frac{5}{2} n \log n$.
* `Papers.arxiv_2203_03808.cumStepSeq_inv_le`: iteration-complexity bound
  $A_K^{-1} \le \varepsilon$ for $K \ge \frac{5}{2} n \log n + 6 n / \sqrt{\varepsilon}$.

## Source correspondence

* Step-size and cumulative schedule initialization and recurrence (`alg:SI-NNLS-analysis`,
  `akrequirements`): `stepPair`, `stepSeq`, `cumStepSeq`, `stepSeq_one_sub_mul_stepSeq_two`,
  `mul_stepSeq_le_of_three_le`, `stepSeq_le_sqrt_cumStepSeq_div_of_three_le`,
  `mul_sq_stepSeq_le_cumStepSeq_div_four`, `sq_mul_sq_stepSeq_le_cumStepSeq_div_four`.
* Primal weights and telescoping (`aikrequirements`, `eq:def-xktilde`, `lem:Psikt-diff`):
  `primalWeight`, `primalWeight_nonneg`, `sum_primalWeight_Icc`, `sum_primalWeight_smul_Icc`,
  `sum_primalWeight_smul_Icc_sub`.
* Type I / Type II updates (`sec:akgrowth`, `type1update`, `type2update`):
  `IsTypeIUpdate`, `IsTypeIIUpdate`, `isTypeIUpdate_or_isTypeIIUpdate`.
* Monotonicity of $a_k$ and $A_k$ (`lem:ak+1>ak`):
  `stepSeq_le_succ`, `cumStepSeq_lt_succ`, `stepSeq_le_succ_and_cumStepSeq_lt_succ`.
* Growth along Type II updates (`lem:tyep2update`):
  `cumStepSeq_ge_and_stepSeq_ge_of_typeII`, `cumStepSeq_ge_of_typeII`, `stepSeq_ge_of_typeII`.
* Post-threshold growth (`eq:k_0condition`, `lem:tyep1updateNumber`):
  `IsFastGrowthThreshold`, `stepSeq_ge_and_cumStepSeq_ge_of_isFastGrowthThreshold`.
* Bound on pre-threshold Type I updates (`lem:numTypeIUpdatesBeforek0`):
  `exists_isFastGrowthThreshold`, `firstFastGrowthIter`, `card_typeIUpdateFinset_le`,
  `card_filter_isTypeIUpdate_le`.
* Overall growth rate of $A_k$ and iteration complexity (`prop:RateOfGrowthOfAk`,
  `thm:FinalAKGKBound`): `cumStepSeq_ge_of_log_bound`, `one_div_sq_sqrt_le_cumStepSeq`,
  `cumStepSeq_inv_le`, `one_le_mul_cumStepSeq`.

## Formalization Notes

See `Papers/arxiv_2203_03808/Convergence.lean` (`not_fastGrowth_postThreshold_at_one`) and
`README.md#formalization-notes` for the `2 ≤ k₀` hypothesis repair in
 (`stepSeq_ge_and_cumStepSeq_ge_of_isFastGrowthThreshold` and
`firstFastGrowthIter`).
-/

public section

namespace Papers.arxiv_2203_03808

/-! ### Step-size schedule `{a_k}` and cumulative sums `{A_k}` -/

/-- Simultaneous structural recursion computing the scalar step size $a_k$ and cumulative step sum
$A_k = \sum_{i=1}^k a_i$ for dimension parameter $n$. -/
noncomputable def stepPair (n : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 =>
    let a₁ := 1 / (Real.sqrt 2 * (n : ℝ) ^ (1.5 : ℝ))
    (a₁, a₁)
  | 2 =>
    let a₁ := 1 / (Real.sqrt 2 * (n : ℝ) ^ (1.5 : ℝ))
    let a₂ := a₁ / ((n : ℝ) - 1)
    (a₂, a₁ + a₂)
  | k + 3 =>
    let prev := stepPair n (k + 2)
    let aNext := min ((n : ℝ) * prev.1 / ((n : ℝ) - 1)) (Real.sqrt prev.2 / (2 * (n : ℝ)))
    (aNext, prev.2 + aNext)

/-- Scalar step-size sequence $a_k$ parameterized by dimension $n$. -/
noncomputable def stepSeq (n k : ℕ) : ℝ := (stepPair n k).1

/-- Cumulative scalar step-size sequence $A_k = \sum_{i=1}^k a_i$ parameterized by dimension $n$. -/
noncomputable def cumStepSeq (n k : ℕ) : ℝ := (stepPair n k).2

theorem stepSeq_def (n k : ℕ) : stepSeq n k = (stepPair n k).1 := by rfl

theorem cumStepSeq_def (n k : ℕ) : cumStepSeq n k = (stepPair n k).2 := by rfl

@[simp, grind =]
theorem stepPair_zero (n : ℕ) : stepPair n 0 = (0, 0) := by rfl

@[simp, grind =]
theorem stepSeq_zero (n : ℕ) : stepSeq n 0 = 0 := by rfl

@[simp, grind =]
theorem cumStepSeq_zero (n : ℕ) : cumStepSeq n 0 = 0 := by rfl

@[simp, grind =]
theorem stepSeq_one (n : ℕ) : stepSeq n 1 = 1 / (Real.sqrt 2 * (n : ℝ) ^ (1.5 : ℝ)) := by rfl

@[simp, grind =]
theorem cumStepSeq_one (n : ℕ) : cumStepSeq n 1 = 1 / (Real.sqrt 2 * (n : ℝ) ^ (1.5 : ℝ)) := by rfl

/-- Initial step size $a_1$ expressed in terms of $n \sqrt{n}$ rather than $n^{1.5}$. -/
theorem stepSeq_one_eq (n : ℕ) :
    stepSeq n 1 = 1 / (Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h15 : (1.5 : ℝ) ≠ 0 := by norm_num
    simp [stepSeq_one, Real.zero_rpow h15]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : (n : ℝ) ^ (1.5 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      have h15 : (1.5 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h15, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [stepSeq_one, hpow, mul_assoc]

/-- Exact normalization identity $n^3 a_1^2 = 1/2$ for $n \ge 1$. -/
theorem pow_three_mul_sq_stepSeq_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 * (stepSeq n 1) ^ 2 = 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [stepSeq_one_eq]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrtn_ne : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hn_pos.le]
  ring

/-- Recurrence $a_2 = a_1 / (n - 1)$ for the second step size. -/
@[grind =]
theorem stepSeq_two (n : ℕ) : stepSeq n 2 = stepSeq n 1 / ((n : ℝ) - 1) := by rfl

/-- Explicit formula $A_2 = a_1 + a_2$ for the second cumulative step sum. -/
theorem cumStepSeq_two (n : ℕ) : cumStepSeq n 2 = stepSeq n 1 + stepSeq n 2 := by rfl

/-- Step-size recurrence $a_{k+1} = \min(n a_k / (n - 1), \sqrt{A_k} / (2n))$ for $k \ge 2$. -/
theorem stepSeq_succ_of_two_le {n k : ℕ} (hk : 2 ≤ k) :
    stepSeq n (k + 1) =
      min ((n : ℝ) * stepSeq n k / ((n : ℝ) - 1)) (Real.sqrt (cumStepSeq n k) / (2 * (n : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm3 : 2 + m + 1 = m + 3 := by omega
  have hm2 : 2 + m = m + 2 := by omega
  rw [hm3, hm2]
  rfl

/-- Indexed form of the step-size recurrence for $k \ge 3$. -/
theorem stepSeq_of_three_le {n k : ℕ} (hk : 3 ≤ k) :
    stepSeq n k =
      min ((n : ℝ) * stepSeq n (k - 1) / ((n : ℝ) - 1))
        (Real.sqrt (cumStepSeq n (k - 1)) / (2 * (n : ℝ))) := by
  have h := stepSeq_succ_of_two_le (n := n) (k := k - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- Cumulative step-size recurrence $A_{k+1} = A_k + a_{k+1}$ for all $k \in \mathbb{N}$. -/
@[grind =]
theorem cumStepSeq_succ (n k : ℕ) :
    cumStepSeq n (k + 1) = cumStepSeq n k + stepSeq n (k + 1) := by
  match k with
  | 0 => simp [cumStepSeq, stepSeq, stepPair]
  | 1 => simp [cumStepSeq, stepSeq, stepPair]
  | m + 2 => rfl

/-- Indexed cumulative step-size recurrence $A_k = A_{k-1} + a_k$ for $k \ge 1$. -/
theorem cumStepSeq_eq_add_stepSeq {n k : ℕ} (hk : 1 ≤ k) :
    cumStepSeq n k = cumStepSeq n (k - 1) + stepSeq n k := by
  have h := cumStepSeq_succ n (k - 1)
  rwa [Nat.sub_add_cancel hk] at h

/-- The cumulative step sum $A_k$ equals $\sum_{i=1}^k a_i$. -/
@[simp, grind =]
theorem sum_stepSeq_Icc (n k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, stepSeq n i = cumStepSeq n k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, cumStepSeq_succ]

private lemma stepSeq_and_cumStepSeq_pos {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → 0 < stepSeq n k ∧ 0 < cumStepSeq n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | _ | m
    · have ha1 : 0 < stepSeq n 1 := by rw [stepSeq_one]; positivity
      exact ⟨ha1, ha1⟩
    · obtain ⟨ha1, _⟩ := ih (by omega)
      have ha2 : 0 < stepSeq n 2 := by rw [stepSeq_two]; exact div_pos ha1 hn1_pos
      exact ⟨ha2, by rw [cumStepSeq_two]; linarith⟩
    · obtain ⟨ham, hAm⟩ := ih (by omega)
      have ha_succ : 0 < stepSeq n (m + 3) := by
        rw [stepSeq_succ_of_two_le (k := m + 2) (by omega)]
        exact lt_min (div_pos (mul_pos hn_pos ham) hn1_pos)
          (div_pos (Real.sqrt_pos.mpr hAm) (by positivity))
      exact ⟨ha_succ, by rw [cumStepSeq_succ]; linarith⟩

/-- Every step size $a_k$ is strictly positive for $n \ge 2$ and $k \ge 1$. -/
theorem stepSeq_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : 0 < stepSeq n k :=
  (stepSeq_and_cumStepSeq_pos hn k hk).1

/-- Every cumulative step sum $A_k$ is strictly positive for $n \ge 2$ and $k \ge 1$. -/
theorem cumStepSeq_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : 0 < cumStepSeq n k :=
  (stepSeq_and_cumStepSeq_pos hn k hk).2

/-- Every step size $a_k$ is non-negative for $n \ge 2$ and all $k \in \mathbb{N}$. -/
theorem stepSeq_nonneg {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 ≤ stepSeq n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (stepSeq_pos hn hk).le

/-- Every cumulative step sum $A_k$ is non-negative for $n \ge 2$ and all $k \in \mathbb{N}$. -/
theorem cumStepSeq_nonneg {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 ≤ cumStepSeq n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (cumStepSeq_pos hn hk).le

theorem stepSeq_ne_zero {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : stepSeq n k ≠ 0 :=
  (stepSeq_pos hn hk).ne'

theorem cumStepSeq_ne_zero {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : cumStepSeq n k ≠ 0 :=
  (cumStepSeq_pos hn hk).ne'

/-- Strict monotonicity $A_k < A_{k+1}$ of cumulative step sums for $n \ge 2$ and
$k \in \mathbb{N}$. -/
theorem cumStepSeq_lt_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    cumStepSeq n k < cumStepSeq n (k + 1) := by
  rw [cumStepSeq_succ]
  linarith [stepSeq_pos hn (k := k + 1) (by omega)]

/-- Strict monotonicity of `cumStepSeq n` for $n \ge 2$. -/
theorem cumStepSeq_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (cumStepSeq n) :=
  strictMono_nat_of_lt_succ (cumStepSeq_lt_succ hn)

/-- Monotonicity of `cumStepSeq n` for $n \ge 2$. -/
theorem cumStepSeq_mono {n : ℕ} (hn : 2 ≤ n) : Monotone (cumStepSeq n) :=
  (cumStepSeq_strictMono hn).monotone

/-! ### Step-size ratio and quadratic inequalities -/

/-- Exact relation $(n - 1) a_2 = a_1$ for $n \ge 2$. -/
theorem mul_stepSeq_two {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 1) * stepSeq n 2 = stepSeq n 1 := by
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [stepSeq_two, mul_div_cancel₀ _ hn1_ne]

/-- Cancellation $a_1 - (n - 1) a_2 = 0$ for $n \ge 2$. -/
theorem stepSeq_one_sub_mul_stepSeq_two {n : ℕ} (hn : 2 ≤ n) :
    stepSeq n 1 - ((n : ℝ) - 1) * stepSeq n 2 = 0 := by
  rw [mul_stepSeq_two hn, sub_self]

/-- Ratio $a_1 / a_2 = n - 1$ for $n \ge 2$. -/
theorem stepSeq_one_div_stepSeq_two {n : ℕ} (hn : 2 ≤ n) :
    stepSeq n 1 / stepSeq n 2 = (n : ℝ) - 1 := by
  have ha2_ne : stepSeq n 2 ≠ 0 := stepSeq_ne_zero hn (by omega)
  rw [← mul_stepSeq_two hn, mul_div_cancel_right₀ _ ha2_ne]

/-- Step-size growth bound $(n - 1) a_{k+1} \le n a_k$ for $n \ge 2$ and $k \ge 2$. -/
theorem mul_stepSeq_succ_le {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((n : ℝ) - 1) * stepSeq n (k + 1) ≤ (n : ℝ) * stepSeq n k := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hle : stepSeq n (k + 1) ≤ (n : ℝ) * stepSeq n k / ((n : ℝ) - 1) := by
    rw [stepSeq_succ_of_two_le hk]
    exact min_le_left _ _
  calc
    ((n : ℝ) - 1) * stepSeq n (k + 1)
      ≤ ((n : ℝ) - 1) * ((n : ℝ) * stepSeq n k / ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hle hn1_pos.le
    _ = (n : ℝ) * stepSeq n k := mul_div_cancel₀ _ hn1_pos.ne'

/-- Step-size growth bound $(n - 1) a_k \le n a_{k-1}$ for $n \ge 2$ and $k \ge 3$. -/
theorem mul_stepSeq_le_of_three_le {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    ((n : ℝ) - 1) * stepSeq n k ≤ (n : ℝ) * stepSeq n (k - 1) := by
  have h := mul_stepSeq_succ_le hn (k := k - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- Step-size growth bound $(n - 1) a_k \le n a_{k-1}$ for $n \ge 2$ and all $k \ge 2$. -/
theorem mul_stepSeq_le_of_two_le {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((n : ℝ) - 1) * stepSeq n k ≤ (n : ℝ) * stepSeq n (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [mul_stepSeq_two hn]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    simpa using mul_le_mul_of_nonneg_right hn1 (stepSeq_nonneg hn 1)
  · exact mul_stepSeq_le_of_three_le hn hk3

/-- Upper bound $a_k \le \sqrt{A_{k-1}} / (2n)$ for $k \ge 3$. -/
theorem stepSeq_le_sqrt_cumStepSeq_div_of_three_le {n k : ℕ} (hk : 3 ≤ k) :
    stepSeq n k ≤ Real.sqrt (cumStepSeq n (k - 1)) / (2 * (n : ℝ)) := by
  rw [stepSeq_of_three_le hk]
  exact min_le_right _ _

/-- At $k = 2$, the bound $a_2 \le \sqrt{A_1} / (2n)$ also holds whenever $n \ge 4$. -/
theorem stepSeq_two_le_sqrt_cumStepSeq_one_div {n : ℕ} (hn : 4 ≤ n) :
    stepSeq n 2 ≤ Real.sqrt (cumStepSeq n 1) / (2 * (n : ℝ)) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha1_pos : 0 < stepSeq n 1 := stepSeq_pos (by omega) (by omega)
  have hsq_bound : 4 * (n : ℝ) ^ 2 * stepSeq n 1 ≤ ((n : ℝ) - 1) ^ 2 := by
    rw [stepSeq_one_eq]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [show 4 * (n : ℝ) ^ 2 * (1 / (Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ))) =
        4 * (n : ℝ) ^ 2 / (Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ)) by ring]
    rw [div_le_iff₀ (by positivity)]
    have h_lhs : 4 * (n : ℝ) ^ 2 =
        (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) * (Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      calc
        4 * (n : ℝ) ^ 2 = 2 * 2 * (n : ℝ) * (n : ℝ) := by ring
        _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * (n : ℝ) *
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [h2, hn_sq]
        _ = (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) *
              (Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    rw [h_lhs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h_poly : (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (((n : ℝ) - 1) ^ 2) ^ 2 := by
      have hsq_lhs : (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 = 8 * (n : ℝ) := by
        calc
          (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2
            = 4 * (Real.sqrt 2) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
          _ = 8 * (n : ℝ) := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hn_pos.le]; ring
      rw [hsq_lhs]
      nlinarith [sq_nonneg ((n : ℝ) - 4), sq_nonneg (((n : ℝ) - 4) ^ 2)]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using h_poly)
  have hsq_a2 : (2 * (n : ℝ) * stepSeq n 2) ^ 2 ≤ cumStepSeq n 1 := by
    have hcum : cumStepSeq n 1 = stepSeq n 1 := by rfl
    rw [hcum, stepSeq_two]
    have h_eq : (2 * (n : ℝ) * (stepSeq n 1 / ((n : ℝ) - 1))) ^ 2 =
        (4 * (n : ℝ) ^ 2 * stepSeq n 1) * stepSeq n 1 / ((n : ℝ) - 1) ^ 2 := by
      rw [mul_div_assoc', div_pow]
      ring
    rw [h_eq, div_le_iff₀ (sq_pos_of_pos hn1_pos)]
    calc
      4 * (n : ℝ) ^ 2 * stepSeq n 1 * stepSeq n 1
        ≤ ((n : ℝ) - 1) ^ 2 * stepSeq n 1 :=
          mul_le_mul_of_nonneg_right hsq_bound ha1_pos.le
      _ = stepSeq n 1 * ((n : ℝ) - 1) ^ 2 := by ring
  have h_le_sqrt : 2 * (n : ℝ) * stepSeq n 2 ≤ Real.sqrt (cumStepSeq n 1) := by
    rw [← Real.sqrt_sq (mul_nonneg (by positivity) (stepSeq_nonneg (by omega) 2))]
    exact Real.sqrt_le_sqrt hsq_a2
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Uniform upper bound $a_k \le \sqrt{A_{k-1}} / (2n)$ for all $n \ge 4$ and $k \ge 2$. -/
theorem stepSeq_le_sqrt_cumStepSeq_div {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    stepSeq n k ≤ Real.sqrt (cumStepSeq n (k - 1)) / (2 * (n : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact stepSeq_two_le_sqrt_cumStepSeq_one_div hn
  · exact stepSeq_le_sqrt_cumStepSeq_div_of_three_le hk3

/-- Quadratic bound $n^2 a_m^2 \le A_{m-1} / 4$ for $n \ge 2$ and $m \ge 3$. -/
theorem sq_mul_sq_stepSeq_le_of_three_le {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    (n : ℝ) ^ 2 * (stepSeq n m) ^ 2 ≤ cumStepSeq n (m - 1) / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle := stepSeq_le_sqrt_cumStepSeq_div_of_three_le (n := n) hm
  have hmul : 2 * (n : ℝ) * stepSeq n m ≤ Real.sqrt (cumStepSeq n (m - 1)) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hle
    linarith
  have hsq : (2 * (n : ℝ) * stepSeq n m) ^ 2 ≤ (Real.sqrt (cumStepSeq n (m - 1))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (stepSeq_nonneg hn m)) hmul 2
  rw [Real.sq_sqrt (cumStepSeq_nonneg hn (m - 1))] at hsq
  linarith

/-- Quadratic bound $n^2 a_{k-1}^2 \le A_{k-2} / 4$ for $n \ge 4$ and all $k \ge 3$. -/
theorem sq_mul_sq_stepSeq_le_cumStepSeq_div_four {n k : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k) :
    (n : ℝ) ^ 2 * (stepSeq n (k - 1)) ^ 2 ≤ cumStepSeq n (k - 2) / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle := stepSeq_le_sqrt_cumStepSeq_div hn (k := k - 1) (by omega)
  have hmul : 2 * (n : ℝ) * stepSeq n (k - 1) ≤ Real.sqrt (cumStepSeq n (k - 2)) := by
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at hle
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hle
    linarith
  have hsq : (2 * (n : ℝ) * stepSeq n (k - 1)) ^ 2 ≤ (Real.sqrt (cumStepSeq n (k - 2))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (stepSeq_nonneg (by omega) (k - 1))) hmul 2
  rw [Real.sq_sqrt (cumStepSeq_nonneg (by omega) (k - 2))] at hsq
  linarith

/-- Quadratic bound $n a_K^2 \le A_{K-1} / 4$ for $n \ge 4$ and all $K \ge 2$. -/
theorem mul_sq_stepSeq_le_cumStepSeq_div_four {n K : ℕ} (hn : 4 ≤ n) (hK : 2 ≤ K) :
    (n : ℝ) * (stepSeq n K) ^ 2 ≤ cumStepSeq n (K - 1) / 4 := by
  have hsq := sq_mul_sq_stepSeq_le_cumStepSeq_div_four hn (k := K + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hsq
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    nlinarith
  exact (mul_le_mul_of_nonneg_right hn_le_sq (sq_nonneg _)).trans hsq

/-! ### Primal averaging weights `{a_i^k}` and telescoping identities -/

/-- Primal averaging weights $a_i^k$ summing to $A_k$ across $1 \le i \le k$. -/
noncomputable def primalWeight (n k i : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then
    if i = 1 then stepSeq n 1 else 0
  else
    if i = 1 then stepSeq n 1 - ((n : ℝ) - 1) * stepSeq n 2
    else if 2 ≤ i ∧ i ≤ k - 1 then
      (n : ℝ) * stepSeq n i - ((n : ℝ) - 1) * stepSeq n (i + 1)
    else if i = k then (n : ℝ) * stepSeq n k
    else 0

theorem primalWeight_def (n k i : ℕ) :
    primalWeight n k i =
      if k = 0 then 0
      else if k = 1 then
        if i = 1 then stepSeq n 1 else 0
      else
        if i = 1 then stepSeq n 1 - ((n : ℝ) - 1) * stepSeq n 2
        else if 2 ≤ i ∧ i ≤ k - 1 then
          (n : ℝ) * stepSeq n i - ((n : ℝ) - 1) * stepSeq n (i + 1)
        else if i = k then (n : ℝ) * stepSeq n k
        else 0 := by rfl

@[simp, grind =]
theorem primalWeight_zero_left (n i : ℕ) : primalWeight n 0 i = 0 := by rfl

@[simp, grind =]
theorem primalWeight_zero_right (n k : ℕ) : primalWeight n k 0 = 0 := by
  unfold primalWeight
  rcases k with _ | _ | k <;> simp

theorem primalWeight_one (n i : ℕ) :
    primalWeight n 1 i = if i = 1 then stepSeq n 1 else 0 := by rfl

@[simp, grind =]
theorem primalWeight_one_one (n : ℕ) : primalWeight n 1 1 = stepSeq n 1 := by rfl

theorem primalWeight_of_gt {n k i : ℕ} (h : k < i) : primalWeight n k i = 0 := by
  unfold primalWeight
  split_ifs <;> first | rfl | omega

theorem primalWeight_of_two_le {n k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    primalWeight n k i =
      if i = 1 then stepSeq n 1 - ((n : ℝ) - 1) * stepSeq n 2
      else if 2 ≤ i ∧ i ≤ k - 1 then
        (n : ℝ) * stepSeq n i - ((n : ℝ) - 1) * stepSeq n (i + 1)
      else if i = k then (n : ℝ) * stepSeq n k
      else 0 := by
  unfold primalWeight
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [hk0, hk1]

theorem primalWeight_one_right_of_two_le {n k : ℕ} (hk : 2 ≤ k) :
    primalWeight n k 1 = stepSeq n 1 - ((n : ℝ) - 1) * stepSeq n 2 := by
  rw [primalWeight_of_two_le hk]
  simp

theorem primalWeight_one_right_eq_zero {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    primalWeight n k 1 = 0 := by
  rw [primalWeight_one_right_of_two_le hk, stepSeq_one_sub_mul_stepSeq_two hn]

theorem primalWeight_mid_of_two_le {n k i : ℕ} (hk : 2 ≤ k) (hi₂ : 2 ≤ i) (hik : i ≤ k - 1) :
    primalWeight n k i = (n : ℝ) * stepSeq n i - ((n : ℝ) - 1) * stepSeq n (i + 1) := by
  rw [primalWeight_of_two_le hk]
  have hi1 : i ≠ 1 := by omega
  simp [hi1, hi₂, hik]

theorem primalWeight_self_of_two_le {n k : ℕ} (hk : 2 ≤ k) :
    primalWeight n k k = (n : ℝ) * stepSeq n k := by
  rw [primalWeight_of_two_le hk]
  have hk1 : k ≠ 1 := by omega
  have hnot : ¬ (2 ≤ k ∧ k ≤ k - 1) := by omega
  simp [hk1, hnot]

/-- Every primal weight $a_i^k$ is non-negative for $n \ge 2$. -/
theorem primalWeight_nonneg {n : ℕ} (hn : 2 ≤ n) (k i : ℕ) :
    0 ≤ primalWeight n k i := by
  unfold primalWeight
  split_ifs with hk0 hk1 hi1 hi1' hmid hik
  · exact le_rfl
  · exact stepSeq_nonneg hn 1
  · exact le_rfl
  · rw [stepSeq_one_sub_mul_stepSeq_two hn]
  · linarith [mul_stepSeq_succ_le hn hmid.1]
  · exact mul_nonneg (Nat.cast_nonneg n) (stepSeq_nonneg hn k)
  · exact le_rfl

/-- Incremental difference identity
$\sum_{i=1}^k a_i^k f_i - \sum_{i=1}^{k-1} a_i^{k-1} f_i = a_k (n f_k - (n - 1) f_{k-1})$
for $k \ge 2$ in any real module $E$. -/
theorem sum_primalWeight_smul_Icc_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) {k : ℕ} (hk : 2 ≤ k) (f : ℕ → E) :
    ∑ i ∈ Finset.Icc 1 k, primalWeight n k i • f i -
      ∑ i ∈ Finset.Icc 1 (k - 1), primalWeight n (k - 1) i • f i =
      stepSeq n k • ((n : ℝ) • f k - ((n : ℝ) - 1) • f (k - 1)) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hIcc2 : Finset.Icc 1 2 = {1, 2} := rfl
    have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := rfl
    rw [hIcc2, hIcc1, Finset.sum_pair (by decide), Finset.sum_singleton,
      primalWeight_one_right_of_two_le (by decide), primalWeight_self_of_two_le (by decide),
      primalWeight_one_one]
    have h1 : (stepSeq n 1 - ((n : ℝ) - 1) * stepSeq n 2) • f 1 +
        ((n : ℝ) * stepSeq n 2) • f 2 - stepSeq n 1 • f 1 =
        ((n : ℝ) * stepSeq n 2) • f 2 - (((n : ℝ) - 1) * stepSeq n 2) • f 1 := by
      rw [sub_smul]
      abel
    have h2 : stepSeq n 2 • ((n : ℝ) • f 2 - ((n : ℝ) - 1) • f 1) =
        (stepSeq n 2 * (n : ℝ)) • f 2 - (stepSeq n 2 * ((n : ℝ) - 1)) • f 1 := by
      rw [smul_sub, smul_smul, smul_smul]
    change (stepSeq n 1 - ((n : ℝ) - 1) * stepSeq n 2) • f 1 +
        ((n : ℝ) * stepSeq n 2) • f 2 - stepSeq n 1 • f 1 =
      stepSeq n 2 • ((n : ℝ) • f 2 - ((n : ℝ) - 1) • f 1)
    rw [h1, h2, mul_comm (stepSeq n 2) (n : ℝ), mul_comm (stepSeq n 2) ((n : ℝ) - 1)]
  · have hsplit0 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem0 : k ∉ Finset.Icc 1 (k - 1) := by simp [Finset.mem_Icc]; omega
    rw [hsplit0, Finset.sum_insert hnotMem0]
    have hsplit1 : Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : k - 1 ∉ Finset.Icc 1 (k - 2) := by simp [Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem]
    have hcongr :
        ∑ i ∈ Finset.Icc 1 (k - 2), primalWeight n k i • f i =
        ∑ i ∈ Finset.Icc 1 (k - 2), primalWeight n (k - 1) i • f i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · rw [primalWeight_one_right_of_two_le (by omega),
          primalWeight_one_right_of_two_le (by omega)]
      · rw [primalWeight_mid_of_two_le (by omega) hi2 (by omega),
          primalWeight_mid_of_two_le (by omega) hi2 (by omega)]
    have hsucc : k - 1 + 1 = k := by omega
    rw [hcongr,
      primalWeight_mid_of_two_le (k := k) (i := k - 1) (by omega) (by omega) (by omega),
      hsucc,
      primalWeight_self_of_two_le (k := k) (by omega),
      primalWeight_self_of_two_le (k := k - 1) (by omega)]
    have h1 : (((n : ℝ) * stepSeq n k) • f k +
        (((n : ℝ) * stepSeq n (k - 1) - ((n : ℝ) - 1) * stepSeq n k) • f (k - 1) +
        ∑ i ∈ Finset.Icc 1 (k - 2), primalWeight n (k - 1) i • f i)) -
        (((n : ℝ) * stepSeq n (k - 1)) • f (k - 1) +
        ∑ i ∈ Finset.Icc 1 (k - 2), primalWeight n (k - 1) i • f i) =
        ((n : ℝ) * stepSeq n k) • f k - (((n : ℝ) - 1) * stepSeq n k) • f (k - 1) := by
      rw [sub_smul]
      abel
    have h2 : stepSeq n k • ((n : ℝ) • f k - ((n : ℝ) - 1) • f (k - 1)) =
        (stepSeq n k * (n : ℝ)) • f k - (stepSeq n k * ((n : ℝ) - 1)) • f (k - 1) := by
      rw [smul_sub, smul_smul, smul_smul]
    rw [h1, h2, mul_comm (stepSeq n k) (n : ℝ), mul_comm (stepSeq n k) ((n : ℝ) - 1)]

/-- Module-valued Abel telescoping identity expressing $\sum_{i=1}^k a_i^k f_i$ solely in terms of
the step sizes $a_i$ for $k \ge 2$. -/
theorem sum_primalWeight_smul_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) {k : ℕ} (hk : 2 ≤ k) (f : ℕ → E) :
    ∑ i ∈ Finset.Icc 1 k, primalWeight n k i • f i =
      stepSeq n 1 • f 1 +
        ∑ i ∈ Finset.Icc 2 k, stepSeq n i • ((n : ℝ) • f i - ((n : ℝ) - 1) • f (i - 1)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with hm | hm
    · have hm1 : m = 1 := by omega
      subst hm1
      have hsub := sum_primalWeight_smul_Icc_sub n (k := 2) (by decide) f
      have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := rfl
      have hIcc2 : Finset.Icc 2 2 = {2} := rfl
      rw [hIcc1, Finset.sum_singleton] at hsub
      change ∑ i ∈ Finset.Icc 1 2, primalWeight n 2 i • f i - primalWeight n 1 1 • f 1 =
        stepSeq n 2 • ((n : ℝ) • f 2 - ((n : ℝ) - 1) • f (2 - 1)) at hsub
      rw [primalWeight_one_one] at hsub
      change ∑ i ∈ Finset.Icc 1 2, primalWeight n 2 i • f i =
        stepSeq n 1 • f 1 +
          ∑ i ∈ Finset.Icc 2 2, stepSeq n i • ((n : ℝ) • f i - ((n : ℝ) - 1) • f (i - 1))
      rw [hIcc2, Finset.sum_singleton]
      exact eq_add_of_sub_eq' hsub
    · have hm2 : 2 ≤ m := by omega
      have hsub := sum_primalWeight_smul_Icc_sub n (k := m + 1) (by omega) f
      simp only [Nat.add_sub_cancel] at hsub
      rw [ih hm2] at hsub
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ← add_assoc]
      exact eq_add_of_sub_eq' hsub

/-- Scalar telescoping identity for $\sum_{i=1}^k a_i^k f_i$ when $k \ge 2$. -/
theorem sum_primalWeight_mul_Icc (n : ℕ) {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 k, primalWeight n k i * f i =
      stepSeq n 1 * f 1 +
        ∑ i ∈ Finset.Icc 2 k, stepSeq n i * ((n : ℝ) * f i - ((n : ℝ) - 1) * f (i - 1)) := by
  simpa [smul_eq_mul] using sum_primalWeight_smul_Icc (E := ℝ) n hk f

/-- Scalar incremental identity
$a_k^k f_k + \sum_{i=1}^{k-1} (a_i^k - a_i^{k-1}) f_i = a_k (n f_k - (n - 1) f_{k-1})$
for $k \ge 2$. -/
theorem primalWeight_self_mul_add_sum_sub (n : ℕ) {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    primalWeight n k k * f k +
      ∑ i ∈ Finset.Icc 1 (k - 1), (primalWeight n k i - primalWeight n (k - 1) i) * f i =
      stepSeq n k * ((n : ℝ) * f k - ((n : ℝ) - 1) * f (k - 1)) := by
  have hsub := sum_primalWeight_smul_Icc_sub (E := ℝ) n hk f
  simp only [smul_eq_mul] at hsub
  have hsplit : ∑ i ∈ Finset.Icc 1 k, primalWeight n k i * f i =
      ∑ i ∈ Finset.Icc 1 (k - 1), primalWeight n k i * f i + primalWeight n k k * f k := by
    have h := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega)
      (fun i ↦ primalWeight n k i * f i)
    rwa [Nat.sub_add_cancel (by omega)] at h
  rw [hsplit] at hsub
  have hdiff : ∑ i ∈ Finset.Icc 1 (k - 1), (primalWeight n k i - primalWeight n (k - 1) i) * f i =
      ∑ i ∈ Finset.Icc 1 (k - 1), primalWeight n k i * f i -
        ∑ i ∈ Finset.Icc 1 (k - 1), primalWeight n (k - 1) i * f i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  linarith

/-- Primal averaging weights $a_i^k$ sum to $A_k$ over $1 \le i \le k$ for all
$n, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem sum_primalWeight_Icc (n k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, primalWeight n k i = cumStepSeq n k := by
  rcases k with _ | _ | m
  · simp
  · simp [Finset.Icc_self]
  · have h := sum_primalWeight_mul_Icc n (k := m + 2) (by omega) (fun _ ↦ 1)
    simp only [mul_one] at h
    have hring : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
    simp only [hring, mul_one] at h
    rw [h, ← sum_stepSeq_Icc]
    have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]

/-! ### Type I and Type II step-size updates and monotonicity -/

/-- Predicate indicating that at iteration $k$, the multiplicative branch
$n a_k / (n - 1) \le \sqrt{A_k} / (2n)$ is active in the step-size update. -/
def IsTypeIUpdate (n k : ℕ) : Prop :=
  (n : ℝ) * stepSeq n k / ((n : ℝ) - 1) ≤ Real.sqrt (cumStepSeq n k) / (2 * (n : ℝ))

/-- Classical decidability of `IsTypeIUpdate n` for finite-set filtering. -/
noncomputable instance instDecidablePredIsTypeIUpdate (n : ℕ) :
    DecidablePred (IsTypeIUpdate n) :=
  Classical.decPred _

/-- Predicate indicating that at iteration $k$, the step-size update attains the square-root branch
$a_{k+1} = \sqrt{A_k} / (2n)$. -/
def IsTypeIIUpdate (n k : ℕ) : Prop :=
  stepSeq n (k + 1) = Real.sqrt (cumStepSeq n k) / (2 * (n : ℝ))

theorem isTypeIUpdate_iff (n k : ℕ) :
    IsTypeIUpdate n k ↔
      (n : ℝ) * stepSeq n k / ((n : ℝ) - 1) ≤ Real.sqrt (cumStepSeq n k) / (2 * (n : ℝ)) := by
  rfl

theorem isTypeIIUpdate_iff (n k : ℕ) :
    IsTypeIIUpdate n k ↔ stepSeq n (k + 1) = Real.sqrt (cumStepSeq n k) / (2 * (n : ℝ)) := by
  rfl

/-- Under a Type I update at iteration $k \ge 2$, $a_{k+1} = n a_k / (n - 1)$. -/
theorem stepSeq_succ_of_isTypeIUpdate {n k : ℕ} (hk : 2 ≤ k) (h : IsTypeIUpdate n k) :
    stepSeq n (k + 1) = (n : ℝ) * stepSeq n k / ((n : ℝ) - 1) := by
  rw [stepSeq_succ_of_two_le hk]
  exact min_eq_left h

/-- Under a Type II update at iteration $k$, $a_{k+1} = \sqrt{A_k} / (2n)$. -/
theorem stepSeq_succ_of_isTypeIIUpdate {n k : ℕ} (h : IsTypeIIUpdate n k) :
    stepSeq n (k + 1) = Real.sqrt (cumStepSeq n k) / (2 * (n : ℝ)) := h

/-- Any iteration $k \ge 2$ that is not a Type I update performs a Type II update. -/
theorem isTypeIIUpdate_of_not_isTypeIUpdate {n k : ℕ} (hk : 2 ≤ k) (h : ¬ IsTypeIUpdate n k) :
    IsTypeIIUpdate n k := by
  rw [IsTypeIIUpdate, stepSeq_succ_of_two_le hk]
  rw [IsTypeIUpdate, not_le] at h
  exact min_eq_right h.le

/-- Every iteration $k \ge 2$ performs either a Type I update or a Type II update. -/
theorem isTypeIUpdate_or_isTypeIIUpdate {n k : ℕ} (hk : 2 ≤ k) :
    IsTypeIUpdate n k ∨ IsTypeIIUpdate n k := by
  by_cases h : IsTypeIUpdate n k
  · exact Or.inl h
  · exact Or.inr (isTypeIIUpdate_of_not_isTypeIUpdate hk h)

/-- Strict growth $a_k < a_{k+1}$ of the step-size sequence for $n \ge 4$ and $k \ge 2$. -/
theorem stepSeq_lt_succ {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    stepSeq n k < stepSeq n (k + 1) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hak_pos : 0 < stepSeq n k := stepSeq_pos (by omega) (by omega)
  rw [stepSeq_succ_of_two_le hk, lt_min_iff]
  refine ⟨(lt_div_iff₀ hn1_pos).mpr (by nlinarith), ?_⟩
  have hprev := stepSeq_le_sqrt_cumStepSeq_div hn hk
  have hmul : 2 * (n : ℝ) * stepSeq n k ≤ Real.sqrt (cumStepSeq n (k - 1)) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hprev
    linarith
  have hsq_le : (2 * (n : ℝ) * stepSeq n k) ^ 2 ≤ cumStepSeq n (k - 1) := by
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rwa [Real.sq_sqrt (cumStepSeq_nonneg (by omega) (k - 1))] at hsq
  have hsq_lt : (2 * (n : ℝ) * stepSeq n k) ^ 2 < cumStepSeq n k := by
    have hcum := cumStepSeq_eq_add_stepSeq (n := n) (k := k) (by omega)
    linarith
  have hlt_sqrt : 2 * (n : ℝ) * stepSeq n k < Real.sqrt (cumStepSeq n k) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (n : ℝ) * stepSeq n k)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith)

/-- Monotonicity $a_k \le a_{k+1}$ of the step-size sequence for $n \ge 4$ and $k \ge 2$. -/
theorem stepSeq_le_succ {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    stepSeq n k ≤ stepSeq n (k + 1) :=
  (stepSeq_lt_succ hn hk).le

/-- Combined monotonicity $a_k \le a_{k+1}$ and strict cumulative growth $A_k < A_{k+1}$ for
$n \ge 4$ and $k \ge 2$. -/
theorem stepSeq_le_succ_and_cumStepSeq_lt_succ {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    stepSeq n k ≤ stepSeq n (k + 1) ∧ cumStepSeq n k < cumStepSeq n (k + 1) :=
  ⟨stepSeq_le_succ hn hk, cumStepSeq_lt_succ (by omega) k⟩

/-- Monotonicity $a_i \le a_j$ of the step-size sequence on $2 \le i \le j$ for $n \ge 4$. -/
theorem stepSeq_mono_of_two_le {n i j : ℕ} (hn : 4 ≤ n) (hi : 2 ≤ i) (hij : i ≤ j) :
    stepSeq n i ≤ stepSeq n j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega)).trans (stepSeq_le_succ hn (by omega))

/-! ### Growth bounds along Type II updates -/

private lemma one_div_thirty_six_sq_le_cumStepSeq_one {n : ℕ} (hn : 4 ≤ n) :
    1 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n 1 := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcum : cumStepSeq n 1 = 1 / (Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [cumStepSeq_one, ← stepSeq_one, stepSeq_one_eq]
  rw [hcum]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtn_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]; nlinarith
    exact nonneg_le_nonneg_of_sq_le_sq hn_pos.le (by simpa [sq] using hsq)
  have hdenom_le : Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ) ≤ 36 * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul hsqrt2_lt.le le_rfl hn_pos.le (by norm_num)
    have h2 := mul_le_mul h1 hsqrtn_le (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) hdenom_le

/-- Along any sequence $s$ strictly increasing on $[1, \infty)$ such that every $s_j$ ($j \ge 1$)
satisfies $s_j \ge 2$ and performs a Type II update, the cumulative and step-size sequences obey
$A_{s_k} \ge k^2 / (36 n^2)$ and $a_{s_k} \ge (k - 1) / (12 n^2)$ for all $k \ge 1$. -/
theorem cumStepSeq_ge_and_stepSeq_ge_of_typeII_on {n : ℕ} (hn : 4 ≤ n) {s : ℕ → ℕ}
    (hs_mono : StrictMonoOn s (Set.Ici 1))
    (hs_typeII : ∀ j, 1 ≤ j → 2 ≤ s j ∧ IsTypeIIUpdate n (s j)) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n (s k) ∧
      ((k : ℝ) - 1) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n (s k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨?_, ?_⟩
      · have hs1 : 1 ≤ s 1 := by have := (hs_typeII 1 le_rfl).1; omega
        simpa using (one_div_thirty_six_sq_le_cumStepSeq_one hn).trans
          (cumStepSeq_mono (by omega) hs1)
      · norm_num
        exact stepSeq_nonneg (by omega) (s 1)
    · obtain ⟨hAm, _⟩ := ih (by omega)
      have hlt : s (m + 1) < s (m + 2) := hs_mono (by simp) (by simp) (by omega)
      obtain ⟨hs_ge2, hs_t2⟩ := hs_typeII (m + 1) (by omega)
      have ha_next : ((m + 1 : ℕ) : ℝ) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n (s (m + 2)) := by
        have hstep_mono : stepSeq n (s (m + 1) + 1) ≤ stepSeq n (s (m + 2)) :=
          stepSeq_mono_of_two_le hn (by omega) hlt
        rw [stepSeq_succ_of_isTypeIIUpdate hs_t2] at hstep_mono
        have hsqrt : ((m + 1 : ℕ) : ℝ) / (6 * (n : ℝ)) ≤ Real.sqrt (cumStepSeq n (s (m + 1))) := by
          have hsq : (((m + 1 : ℕ) : ℝ) / (6 * (n : ℝ))) ^ 2 =
              ((m + 1 : ℕ) : ℝ) ^ 2 / (36 * (n : ℝ) ^ 2) := by ring
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) / (6 * (n : ℝ))), hsq]
          exact Real.sqrt_le_sqrt hAm
        have hdiv := div_le_div_of_nonneg_right hsqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        exact (by ring_nf at hdiv ⊢; exact hdiv : ((m + 1 : ℕ) : ℝ) / (12 * (n : ℝ) ^ 2) ≤ _).trans
          hstep_mono
      have hA_next : ((m + 2 : ℕ) : ℝ) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n (s (m + 2)) := by
        have hcum_eq := cumStepSeq_eq_add_stepSeq (n := n) (k := s (m + 2)) (by omega)
        have hcum_mono : cumStepSeq n (s (m + 1)) ≤ cumStepSeq n (s (m + 2) - 1) :=
          cumStepSeq_mono (by omega) (by omega)
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hnum : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 + 3 * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        calc
          ((m + 2 : ℕ) : ℝ) ^ 2 / (36 * (n : ℝ) ^ 2)
            ≤ (((m + 1 : ℕ) : ℝ) ^ 2 + 3 * ((m + 1 : ℕ) : ℝ)) / (36 * (n : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) ^ 2 / (36 * (n : ℝ) ^ 2) +
                ((m + 1 : ℕ) : ℝ) / (12 * (n : ℝ) ^ 2) := by ring
          _ ≤ cumStepSeq n (s (m + 1)) + stepSeq n (s (m + 2)) := add_le_add hAm ha_next
          _ ≤ cumStepSeq n (s (m + 2) - 1) + stepSeq n (s (m + 2)) := by linarith
          _ = cumStepSeq n (s (m + 2)) := hcum_eq.symm
      refine ⟨hA_next, ?_⟩
      have hm_cast : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [hm_cast]

/-- Along any strictly increasing sequence $s : \mathbb{N} \to \mathbb{N}$ of Type II update
indices $s_j \ge 2$ ($j \ge 1$), $A_{s_k} \ge k^2 / (36 n^2)$ and $a_{s_k} \ge (k - 1) / (12 n^2)$
for all $n \ge 4$ and $k \ge 1$. -/
theorem cumStepSeq_ge_and_stepSeq_ge_of_typeII {n : ℕ} (hn : 4 ≤ n) {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs_typeII : ∀ j, 1 ≤ j → 2 ≤ s j ∧ IsTypeIIUpdate n (s j))
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n (s k) ∧
      ((k : ℝ) - 1) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n (s k) :=
  cumStepSeq_ge_and_stepSeq_ge_of_typeII_on hn (hs_mono.strictMonoOn (Set.Ici 1)) hs_typeII hk

/-- Cumulative lower bound $A_{s_k} \ge k^2 / (36 n^2)$ along a strictly increasing sequence of
Type II update indices $s_j \ge 2$ ($j \ge 1$) for $n \ge 4$ and $k \ge 1$. -/
theorem cumStepSeq_ge_of_typeII {n : ℕ} (hn : 4 ≤ n) {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs_typeII : ∀ j, 1 ≤ j → 2 ≤ s j ∧ IsTypeIIUpdate n (s j))
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n (s k) :=
  (cumStepSeq_ge_and_stepSeq_ge_of_typeII hn hs_mono hs_typeII hk).1

/-- Step-size lower bound $a_{s_k} \ge (k - 1) / (12 n^2)$ along a strictly increasing sequence of
Type II update indices $s_j \ge 2$ ($j \ge 1$) for $n \ge 4$ and $k \ge 1$. -/
theorem stepSeq_ge_of_typeII {n : ℕ} (hn : 4 ≤ n) {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs_typeII : ∀ j, 1 ≤ j → 2 ≤ s j ∧ IsTypeIIUpdate n (s j))
    {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - 1) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n (s k) :=
  (cumStepSeq_ge_and_stepSeq_ge_of_typeII hn hs_mono hs_typeII hk).2

/-! ### Fast-growth threshold, Type I count bound, and overall growth rate -/

/-- Fast-growth threshold condition $a_{k_0} > (n - 1) / (12 n^2)$ and $A_{k_0} \ge 1 / 36$. -/
def IsFastGrowthThreshold (n k₀ : ℕ) : Prop :=
  ((n : ℝ) - 1) / (12 * (n : ℝ) ^ 2) < stepSeq n k₀ ∧ (1 / 36 : ℝ) ≤ cumStepSeq n k₀

theorem isFastGrowthThreshold_iff (n k₀ : ℕ) :
    IsFastGrowthThreshold n k₀ ↔
      ((n : ℝ) - 1) / (12 * (n : ℝ) ^ 2) < stepSeq n k₀ ∧ (1 / 36 : ℝ) ≤ cumStepSeq n k₀ := by
  rfl

/-- Once `IsFastGrowthThreshold n k₀` holds at an iteration $k_0 \ge 2$, every subsequent iteration
$k \ge k_0$ satisfies $a_k \ge (k - 1 - k_0 + n) / (12 n^2)$ and
$A_k \ge (k - k_0 + n)^2 / (36 n^2)$ for $n \ge 4$. -/
theorem stepSeq_ge_and_cumStepSeq_ge_of_isFastGrowthThreshold {n k₀ : ℕ} (hn : 4 ≤ n)
    (hk₀ : 2 ≤ k₀) (h : IsFastGrowthThreshold n k₀) {k : ℕ} (hk : k₀ ≤ k) :
    ((k : ℝ) - 1 - (k₀ : ℝ) + (n : ℝ)) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n k ∧
      ((k : ℝ) - (k₀ : ℝ) + (n : ℝ)) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n k := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    refine ⟨?_, ?_⟩
    · rw [show ((k₀ : ℝ) - 1 - (k₀ : ℝ) + (n : ℝ)) / (12 * (n : ℝ) ^ 2) =
          ((n : ℝ) - 1) / (12 * (n : ℝ) ^ 2) by ring]
      exact h.1.le
    · rw [show ((k₀ : ℝ) - (k₀ : ℝ) + (n : ℝ)) ^ 2 / (36 * (n : ℝ) ^ 2) = 1 / 36 by
          field_simp; ring]
      exact h.2
  | succ d ih =>
    obtain ⟨ha_ih, hA_ih⟩ := ih (by omega)
    have hk_ge2 : 2 ≤ k₀ + d := by omega
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h_prev : ((k₀ + d : ℕ) : ℝ) - 1 - (k₀ : ℝ) + (n : ℝ) = (d : ℝ) + (n : ℝ) - 1 := by
      push_cast; ring
    have h_prevA : ((k₀ + d : ℕ) : ℝ) - (k₀ : ℝ) + (n : ℝ) = (d : ℝ) + (n : ℝ) := by
      push_cast; ring
    rw [h_prev] at ha_ih
    rw [h_prevA] at hA_ih
    have ha_next : ((d : ℝ) + (n : ℝ)) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n ((k₀ + d) + 1) := by
      rcases isTypeIUpdate_or_isTypeIIUpdate (n := n) hk_ge2 with hI | hII
      · rw [stepSeq_succ_of_isTypeIUpdate hk_ge2 hI]
        have hstep1 : (n : ℝ) * (((d : ℝ) + (n : ℝ) - 1) / (12 * (n : ℝ) ^ 2)) / ((n : ℝ) - 1) ≤
            (n : ℝ) * stepSeq n (k₀ + d) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ih hn_pos.le) hn1_pos.le
        have hstep0 : ((d : ℝ) + (n : ℝ)) / (12 * (n : ℝ) ^ 2) ≤
            (n : ℝ) * (((d : ℝ) + (n : ℝ) - 1) / (12 * (n : ℝ) ^ 2)) / ((n : ℝ) - 1) := by
          rw [le_div_iff₀ hn1_pos,
            show (n : ℝ) * (((d : ℝ) + (n : ℝ) - 1) / (12 * (n : ℝ) ^ 2)) =
              ((n : ℝ) * ((d : ℝ) + (n : ℝ) - 1)) / (12 * (n : ℝ) ^ 2) by ring,
            div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        exact hstep0.trans hstep1
      · rw [stepSeq_succ_of_isTypeIIUpdate hII]
        have hsqrt : ((d : ℝ) + (n : ℝ)) / (6 * (n : ℝ)) ≤
            Real.sqrt (cumStepSeq n (k₀ + d)) := by
          have hsq : (((d : ℝ) + (n : ℝ)) / (6 * (n : ℝ))) ^ 2 =
              ((d : ℝ) + (n : ℝ)) ^ 2 / (36 * (n : ℝ) ^ 2) := by ring
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ((d : ℝ) + (n : ℝ)) / (6 * (n : ℝ))), hsq]
          exact Real.sqrt_le_sqrt hA_ih
        calc
          ((d : ℝ) + (n : ℝ)) / (12 * (n : ℝ) ^ 2) =
              (((d : ℝ) + (n : ℝ)) / (6 * (n : ℝ))) / (2 * (n : ℝ)) := by ring
          _ ≤ Real.sqrt (cumStepSeq n (k₀ + d)) / (2 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hsqrt (by positivity)
    have h_assoc : k₀ + (d + 1) = (k₀ + d) + 1 := by omega
    have h_lhs : ((k₀ + (d + 1) : ℕ) : ℝ) - 1 - (k₀ : ℝ) + (n : ℝ) = (d : ℝ) + (n : ℝ) := by
      push_cast; ring
    have h_nextA : ((k₀ + (d + 1) : ℕ) : ℝ) - (k₀ : ℝ) + (n : ℝ) = (d : ℝ) + (n : ℝ) + 1 := by
      push_cast; ring
    refine ⟨by rwa [h_lhs, h_assoc], ?_⟩
    rw [h_nextA, h_assoc, cumStepSeq_succ]
    have hnum : ((d : ℝ) + (n : ℝ) + 1) ^ 2 ≤
        ((d : ℝ) + (n : ℝ)) ^ 2 + 3 * ((d : ℝ) + (n : ℝ)) := by nlinarith
    calc
      ((d : ℝ) + (n : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2)
        ≤ (((d : ℝ) + (n : ℝ)) ^ 2 + 3 * ((d : ℝ) + (n : ℝ))) / (36 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((d : ℝ) + (n : ℝ)) ^ 2 / (36 * (n : ℝ) ^ 2) +
            ((d : ℝ) + (n : ℝ)) / (12 * (n : ℝ) ^ 2) := by ring
      _ ≤ cumStepSeq n (k₀ + d) + stepSeq n ((k₀ + d) + 1) := add_le_add hA_ih ha_next

/-- Post-threshold linear lower bound on `stepSeq n k` for $k \ge k_0 \ge 2$ and $n \ge 4$. -/
theorem stepSeq_ge_of_isFastGrowthThreshold {n k₀ : ℕ} (hn : 4 ≤ n) (hk₀ : 2 ≤ k₀)
    (h : IsFastGrowthThreshold n k₀) {k : ℕ} (hk : k₀ ≤ k) :
    ((k : ℝ) - 1 - (k₀ : ℝ) + (n : ℝ)) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n k :=
  (stepSeq_ge_and_cumStepSeq_ge_of_isFastGrowthThreshold hn hk₀ h hk).1

/-- Post-threshold quadratic lower bound on `cumStepSeq n k` for $k \ge k_0 \ge 2$ and $n \ge 4$. -/
theorem cumStepSeq_ge_of_isFastGrowthThreshold {n k₀ : ℕ} (hn : 4 ≤ n) (hk₀ : 2 ≤ k₀)
    (h : IsFastGrowthThreshold n k₀) {k : ℕ} (hk : k₀ ≤ k) :
    ((k : ℝ) - (k₀ : ℝ) + (n : ℝ)) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n k :=
  (stepSeq_ge_and_cumStepSeq_ge_of_isFastGrowthThreshold hn hk₀ h hk).2

/-- Finset of iterations in $[2, k)$ at which a Type I update occurs. -/
noncomputable def typeIUpdateFinset (n k : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (IsTypeIUpdate n) (Classical.decPred _) (Finset.Ico 2 k)

@[simp, grind =]
theorem mem_typeIUpdateFinset {n k j : ℕ} :
    j ∈ typeIUpdateFinset n k ↔ 2 ≤ j ∧ j < k ∧ IsTypeIUpdate n j := by
  unfold typeIUpdateFinset
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Ico]
  tauto

theorem typeIUpdateFinset_eq_filter (n k : ℕ) [DecidablePred (IsTypeIUpdate n)] :
    typeIUpdateFinset n k = (Finset.Ico 2 k).filter (IsTypeIUpdate n) := by
  ext j
  simp [mem_typeIUpdateFinset, and_assoc]

private lemma typeIUpdateFinset_two (n : ℕ) : typeIUpdateFinset n 2 = ∅ := by
  ext j
  simp only [mem_typeIUpdateFinset, Finset.notMem_empty, iff_false]
  omega

private lemma card_typeIUpdateFinset_succ {n k : ℕ} (hk : 2 ≤ k) :
    (typeIUpdateFinset n (k + 1)).card =
      if @decide (IsTypeIUpdate n k) (Classical.propDecidable _) then
        (typeIUpdateFinset n k).card + 1
      else (typeIUpdateFinset n k).card := by
  classical
  have h1 := typeIUpdateFinset_eq_filter n (k + 1)
  have h2 := typeIUpdateFinset_eq_filter n k
  have hIco : Finset.Ico 2 (k + 1) = insert k (Finset.Ico 2 k) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h1, h2, hIco, Finset.filter_insert]
  split_ifs with hI hdec hdec
  · exact Finset.card_insert_of_notMem (by simp)
  · exfalso; exact hdec (decide_eq_true hI)
  · exfalso; exact hI (of_decide_eq_true hdec)
  · rfl

private noncomputable def nonTypeIUpdateFinset (n k : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun j ↦ ¬ IsTypeIUpdate n j) (Classical.decPred _) (Finset.Ico 2 k)

private lemma nonTypeIUpdateFinset_two (n : ℕ) : nonTypeIUpdateFinset n 2 = ∅ := by
  ext j
  unfold nonTypeIUpdateFinset
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Ico]
  simp only [Finset.notMem_empty, iff_false]
  omega

private lemma card_typeI_add_card_nonTypeI (n k : ℕ) :
    (typeIUpdateFinset n k).card + (nonTypeIUpdateFinset n k).card = k - 2 := by
  classical
  have h1 : typeIUpdateFinset n k = (Finset.Ico 2 k).filter (IsTypeIUpdate n) :=
    typeIUpdateFinset_eq_filter n k
  have h2 : nonTypeIUpdateFinset n k = (Finset.Ico 2 k).filter (fun j ↦ ¬ IsTypeIUpdate n j) := by
    ext j; unfold nonTypeIUpdateFinset
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
  rw [h1, h2, Finset.card_filter_add_card_filter_not, Nat.card_Ico]

private lemma card_nonTypeIUpdateFinset_succ {n k : ℕ} (hk : 2 ≤ k) :
    (nonTypeIUpdateFinset n (k + 1)).card =
      if @decide (IsTypeIUpdate n k) (Classical.propDecidable _) then
        (nonTypeIUpdateFinset n k).card
      else (nonTypeIUpdateFinset n k).card + 1 := by
  have hsum1 := card_typeI_add_card_nonTypeI n k
  have hsum2 := card_typeI_add_card_nonTypeI n (k + 1)
  have hc := card_typeIUpdateFinset_succ (n := n) hk
  split_ifs at hc ⊢ <;> omega

private lemma stepSeq_and_cumStepSeq_ge_pow_typeI {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    let r := (n : ℝ) / ((n : ℝ) - 1)
    let m := (typeIUpdateFinset n k).card
    stepSeq n 2 * r ^ m ≤ stepSeq n k ∧
      stepSeq n 1 * r ^ (m + 1) ≤ cumStepSeq n k := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha1_add_a2 : stepSeq n 1 + stepSeq n 2 = stepSeq n 1 * ((n : ℝ) / ((n : ℝ) - 1)) := by
    rw [stepSeq_two]; field_simp; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simp only [Nat.add_zero, typeIUpdateFinset_two, Finset.card_empty, pow_zero, zero_add, pow_one,
      mul_one, cumStepSeq_two]
    exact ⟨le_rfl, ha1_add_a2.symm.le⟩
  | succ d ih =>
    obtain ⟨ha_ih, hA_ih⟩ := ih (by omega)
    set r := (n : ℝ) / ((n : ℝ) - 1)
    have hr_pos : 0 < r := div_pos hn_pos hn1_pos
    have htop : 2 + (d + 1) = (2 + d) + 1 := by omega
    rw [htop, card_typeIUpdateFinset_succ (by omega)]
    split_ifs with hdec
    · have hI : IsTypeIUpdate n (2 + d) := @of_decide_eq_true _ (Classical.propDecidable _) hdec
      have ha_next : stepSeq n 2 * r ^ ((typeIUpdateFinset n (2 + d)).card + 1) ≤
          stepSeq n ((2 + d) + 1) := by
        rw [stepSeq_succ_of_isTypeIUpdate (by omega) hI]
        calc
          stepSeq n 2 * r ^ ((typeIUpdateFinset n (2 + d)).card + 1)
            = r * (stepSeq n 2 * r ^ (typeIUpdateFinset n (2 + d)).card) := by ring
          _ ≤ r * stepSeq n (2 + d) := mul_le_mul_of_nonneg_left ha_ih hr_pos.le
          _ = (n : ℝ) * stepSeq n (2 + d) / ((n : ℝ) - 1) := div_mul_eq_mul_div _ _ _
      refine ⟨ha_next, ?_⟩
      rw [cumStepSeq_succ]
      calc
        stepSeq n 1 * r ^ ((typeIUpdateFinset n (2 + d)).card + 1 + 1)
          = (stepSeq n 1 * r) * r ^ ((typeIUpdateFinset n (2 + d)).card + 1) := by ring
        _ = (stepSeq n 1 + stepSeq n 2) * r ^ ((typeIUpdateFinset n (2 + d)).card + 1) := by
          rw [ha1_add_a2]
        _ = stepSeq n 1 * r ^ ((typeIUpdateFinset n (2 + d)).card + 1) +
              stepSeq n 2 * r ^ ((typeIUpdateFinset n (2 + d)).card + 1) := by ring
        _ ≤ cumStepSeq n (2 + d) + stepSeq n ((2 + d) + 1) := add_le_add hA_ih ha_next
    · refine ⟨ha_ih.trans (stepSeq_le_succ hn (by omega)), ?_⟩
      rw [cumStepSeq_succ]
      linarith [stepSeq_pos (n := n) (by omega) (k := (2 + d) + 1) (by omega)]

private lemma stepSeq_and_cumStepSeq_ge_nonTypeI {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    let m := (nonTypeIUpdateFinset n k).card
    (m : ℝ) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n k ∧
      ((m : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2) ≤ cumStepSeq n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simp only [Nat.add_zero, nonTypeIUpdateFinset_two, Finset.card_empty, Nat.cast_zero, zero_div,
      zero_add, one_pow]
    exact ⟨stepSeq_nonneg (by omega) 2,
      (one_div_thirty_six_sq_le_cumStepSeq_one hn).trans (cumStepSeq_mono (by omega) (by omega))⟩
  | succ d ih =>
    obtain ⟨ha_ih, hA_ih⟩ := ih (by omega)
    have htop : 2 + (d + 1) = (2 + d) + 1 := by omega
    rw [htop, card_nonTypeIUpdateFinset_succ (by omega)]
    split_ifs with hdec
    · refine ⟨ha_ih.trans (stepSeq_le_succ hn (by omega)), ?_⟩
      rw [cumStepSeq_succ]
      linarith [stepSeq_pos (n := n) (by omega) (k := (2 + d) + 1) (by omega)]
    · have hnotI : ¬ IsTypeIUpdate n (2 + d) :=
        fun hI ↦ hdec (@decide_eq_true _ (Classical.propDecidable _) hI)
      have hII : IsTypeIIUpdate n (2 + d) := isTypeIIUpdate_of_not_isTypeIUpdate (by omega) hnotI
      set m := (nonTypeIUpdateFinset n (2 + d)).card
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have ha_next : ((m : ℝ) + 1) / (12 * (n : ℝ) ^ 2) ≤ stepSeq n ((2 + d) + 1) := by
        rw [stepSeq_succ_of_isTypeIIUpdate hII]
        have hsqrt : ((m : ℝ) + 1) / (6 * (n : ℝ)) ≤ Real.sqrt (cumStepSeq n (2 + d)) := by
          have hsq : (((m : ℝ) + 1) / (6 * (n : ℝ))) ^ 2 =
              ((m : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2) := by ring
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ((m : ℝ) + 1) / (6 * (n : ℝ))), hsq]
          exact Real.sqrt_le_sqrt hA_ih
        calc
          ((m : ℝ) + 1) / (12 * (n : ℝ) ^ 2) =
              (((m : ℝ) + 1) / (6 * (n : ℝ))) / (2 * (n : ℝ)) := by ring
          _ ≤ Real.sqrt (cumStepSeq n (2 + d)) / (2 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hsqrt (by positivity)
      dsimp only
      rw [hm1]
      refine ⟨ha_next, ?_⟩
      rw [cumStepSeq_succ]
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hnum : ((m : ℝ) + 1 + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 + 3 * ((m : ℝ) + 1) := by nlinarith
      calc
        ((m : ℝ) + 1 + 1) ^ 2 / (36 * (n : ℝ) ^ 2)
          ≤ (((m : ℝ) + 1) ^ 2 + 3 * ((m : ℝ) + 1)) / (36 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = ((m : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2) + ((m : ℝ) + 1) / (12 * (n : ℝ) ^ 2) := by ring
        _ ≤ cumStepSeq n (2 + d) + stepSeq n ((2 + d) + 1) := add_le_add hA_ih ha_next

private lemma exp_div_le_ratio {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (1 / (n : ℝ)) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hexp_le := Real.add_one_le_exp (-(1 / (n : ℝ)))
  have hsub : -(1 / (n : ℝ)) + 1 = ((n : ℝ) - 1) / (n : ℝ) := by field_simp; ring
  rw [hsub, Real.exp_neg, le_inv_comm₀ (div_pos hn1_pos hn_pos) (Real.exp_pos _), inv_div]
    at hexp_le
  exact hexp_le

private lemma exp_two_lt_six_sqrt_two : Real.exp 2 < 6 * Real.sqrt 2 := by
  have hexp1 : Real.exp 1 < 14 / 5 := by linarith [Real.exp_one_lt_d9]
  have hsq_exp : (Real.exp 2) ^ 2 < 72 := by
    have h4 : (Real.exp 2) ^ 2 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hpow := pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (n := 4) (by decide)
    linarith [show (14 / 5 : ℝ) ^ 4 < 72 by norm_num]
  have hsq_rhs : (6 * Real.sqrt 2) ^ 2 = 72 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← hsq_rhs] at hsq_exp
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_exp

private lemma isFastGrowthThreshold_of_typeI_gt {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hgt : (3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) <
      ((typeIUpdateFinset n k).card : ℝ)) :
    IsFastGrowthThreshold n k := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨ha_ge, hA_ge⟩ := stepSeq_and_cumStepSeq_ge_pow_typeI hn hk
  set m := (typeIUpdateFinset n k).card
  set r := (n : ℝ) / ((n : ℝ) - 1)
  have hexp_r : Real.exp ((m : ℝ) / (n : ℝ)) ≤ r ^ m := by
    have h1 := pow_le_pow_left₀ (Real.exp_nonneg _) (exp_div_le_ratio (n := n) (by omega)) m
    rwa [← Real.exp_nat_mul, show (m : ℝ) * (1 / (n : ℝ)) = (m : ℝ) / (n : ℝ) by ring] at h1
  have hdiv_gt : (3 / 2 : ℝ) * Real.log (n : ℝ) - 2 < (m : ℝ) / (n : ℝ) :=
    (lt_div_iff₀ hn_pos).mpr (by linarith)
  have hexp_gt : (n : ℝ) ^ (1.5 : ℝ) / (6 * Real.sqrt 2) < r ^ m := by
    have hexp_lt := Real.exp_lt_exp.mpr hdiv_gt
    have hexp_eq : Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ) - 2) =
        (n : ℝ) ^ (1.5 : ℝ) / Real.exp 2 := by
      rw [Real.exp_sub, Real.rpow_def_of_pos hn_pos]; congr 1; ring_nf
    rw [hexp_eq] at hexp_lt
    have hdiv_lt := div_lt_div_of_pos_left (Real.rpow_pos_of_pos hn_pos (1.5 : ℝ)) (Real.exp_pos 2)
      exp_two_lt_six_sqrt_two
    exact (hdiv_lt.trans hexp_lt).trans_le hexp_r
  have hn15_ne : (n : ℝ) ^ (1.5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · have ha2_pos : 0 < stepSeq n 2 := stepSeq_pos (by omega) (by omega)
    have ha_strict : stepSeq n 2 * ((n : ℝ) ^ (1.5 : ℝ) / (6 * Real.sqrt 2)) < stepSeq n k :=
      (mul_lt_mul_of_pos_left hexp_gt ha2_pos).trans_le ha_ge
    have ha_simp : stepSeq n 2 * ((n : ℝ) ^ (1.5 : ℝ) / (6 * Real.sqrt 2)) =
        1 / (12 * ((n : ℝ) - 1)) := by
      rw [stepSeq_two, stepSeq_one]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [ha_simp] at ha_strict
    have hbound : ((n : ℝ) - 1) / (12 * (n : ℝ) ^ 2) < 1 / (12 * ((n : ℝ) - 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hbound.trans ha_strict
  · have hr_ge1 : 1 ≤ r := (one_le_div hn1_pos).mpr (by linarith)
    have hr_succ : r ^ m ≤ r ^ (m + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by positivity) m) hr_ge1
    have ha1_pos : 0 < stepSeq n 1 := stepSeq_pos (by omega) (by omega)
    have hA_strict : stepSeq n 1 * ((n : ℝ) ^ (1.5 : ℝ) / (6 * Real.sqrt 2)) < cumStepSeq n k :=
      ((mul_lt_mul_of_pos_left hexp_gt ha1_pos).trans_le
        (mul_le_mul_of_nonneg_left hr_succ ha1_pos.le)).trans_le hA_ge
    have hA_simp : stepSeq n 1 * ((n : ℝ) ^ (1.5 : ℝ) / (6 * Real.sqrt 2)) = 1 / 12 := by
      rw [stepSeq_one]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hA_simp] at hA_strict
    linarith

private lemma isFastGrowthThreshold_of_nonTypeI_ge {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hge : n ≤ (nonTypeIUpdateFinset n k).card) :
    IsFastGrowthThreshold n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨ha_ge, hA_ge⟩ := stepSeq_and_cumStepSeq_ge_nonTypeI hn hk
  have hm_ge : (n : ℝ) ≤ ((nonTypeIUpdateFinset n k).card : ℝ) := Nat.cast_le.mpr hge
  refine ⟨?_, ?_⟩
  · have hlt : ((n : ℝ) - 1) / (12 * (n : ℝ) ^ 2) <
        ((nonTypeIUpdateFinset n k).card : ℝ) / (12 * (n : ℝ) ^ 2) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    exact hlt.trans_le ha_ge
  · have hle : 1 / 36 ≤
        (((nonTypeIUpdateFinset n k).card : ℝ) + 1) ^ 2 / (36 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact hle.trans hA_ge

/-- For every $n \ge 4$, there exists an iteration $k_0 \ge 2$ satisfying
`IsFastGrowthThreshold n k₀`. -/
theorem exists_isFastGrowthThreshold {n : ℕ} (hn : 4 ≤ n) :
    ∃ k₀, 2 ≤ k₀ ∧ IsFastGrowthThreshold n k₀ := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + (n : ℝ))
  refine ⟨M + 2, by omega, ?_⟩
  have hsum := card_typeI_add_card_nonTypeI n (M + 2)
  simp only [Nat.add_sub_cancel] at hsum
  by_cases h2 : n ≤ (nonTypeIUpdateFinset n (M + 2)).card
  · exact isFastGrowthThreshold_of_nonTypeI_ge hn (by omega) h2
  · have h2_lt : (nonTypeIUpdateFinset n (M + 2)).card < n := Nat.lt_of_not_ge h2
    have h1_gt : (3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) <
        ((typeIUpdateFinset n (M + 2)).card : ℝ) := by
      have hsum_cast : ((typeIUpdateFinset n (M + 2)).card : ℝ) +
          ((nonTypeIUpdateFinset n (M + 2)).card : ℝ) = (M : ℝ) := by exact_mod_cast hsum
      have h2_cast : ((nonTypeIUpdateFinset n (M + 2)).card : ℝ) < (n : ℝ) :=
        Nat.cast_lt.mpr h2_lt
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      linarith
    exact isFastGrowthThreshold_of_typeI_gt hn (by omega) h1_gt

/-- First iteration $k_0 \ge 2$ at which `IsFastGrowthThreshold n k₀` holds (for $n \ge 4$, and
defaulting to $2$ when $n < 4$). -/
noncomputable def firstFastGrowthIter (n : ℕ) : ℕ :=
  if hn : 4 ≤ n then
    @Nat.find (fun k₀ ↦ 2 ≤ k₀ ∧ IsFastGrowthThreshold n k₀) (Classical.decPred _)
      (exists_isFastGrowthThreshold hn)
  else 2

/-- For $n \ge 4$, `firstFastGrowthIter n` is at least $2$. -/
theorem two_le_firstFastGrowthIter {n : ℕ} (hn : 4 ≤ n) : 2 ≤ firstFastGrowthIter n := by
  simp only [firstFastGrowthIter, hn, ↓reduceDIte]
  exact (@Nat.find_spec (fun k₀ ↦ 2 ≤ k₀ ∧ IsFastGrowthThreshold n k₀) (Classical.decPred _)
    (exists_isFastGrowthThreshold hn)).1

/-- For $n \ge 4$, `firstFastGrowthIter n` satisfies `IsFastGrowthThreshold`. -/
theorem isFastGrowthThreshold_firstFastGrowthIter {n : ℕ} (hn : 4 ≤ n) :
    IsFastGrowthThreshold n (firstFastGrowthIter n) := by
  simp only [firstFastGrowthIter, hn, ↓reduceDIte]
  exact (@Nat.find_spec (fun k₀ ↦ 2 ≤ k₀ ∧ IsFastGrowthThreshold n k₀) (Classical.decPred _)
    (exists_isFastGrowthThreshold hn)).2

/-- No iteration $k \in [2, \mathrm{firstFastGrowthIter}(n))$ satisfies `IsFastGrowthThreshold`. -/
theorem not_isFastGrowthThreshold_of_lt_firstFastGrowthIter {n k : ℕ} (hn : 4 ≤ n)
    (hk₂ : 2 ≤ k) (hk : k < firstFastGrowthIter n) : ¬ IsFastGrowthThreshold n k := by
  simp only [firstFastGrowthIter, hn, ↓reduceDIte] at hk
  have hmin := @Nat.find_min (fun k₀ ↦ 2 ≤ k₀ ∧ IsFastGrowthThreshold n k₀) (Classical.decPred _)
    (exists_isFastGrowthThreshold hn) k hk
  exact fun h ↦ hmin ⟨hk₂, h⟩

private lemma one_lt_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp_lt

/-- The number of Type I updates in $[2, \mathrm{firstFastGrowthIter}(n))$ is at most
$\frac{3}{2} n \log n$ for $n \ge 4$. -/
theorem card_typeIUpdateFinset_le {n : ℕ} (hn : 4 ≤ n) :
    ((typeIUpdateFinset n (firstFastGrowthIter n)).card : ℝ) ≤
      (3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk0_ge2 := two_le_firstFastGrowthIter hn
  rcases eq_or_lt_of_le hk0_ge2 with h_eq | hk0_gt2
  · rw [← h_eq, typeIUpdateFinset_two, Finset.card_empty, Nat.cast_zero]
    have hlog_pos := one_lt_log_of_four_le hn
    nlinarith
  · set k' := firstFastGrowthIter n - 1
    have hk'_ge2 : 2 ≤ k' := by omega
    have hk'_lt : k' < firstFastGrowthIter n := by omega
    have hnot := not_isFastGrowthThreshold_of_lt_firstFastGrowthIter hn hk'_ge2 hk'_lt
    have hle_k' : ((typeIUpdateFinset n k').card : ℝ) ≤
        (3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact hnot (isFastGrowthThreshold_of_typeI_gt hn hk'_ge2 hgt)
    have hcard_succ : (typeIUpdateFinset n (firstFastGrowthIter n)).card ≤
        (typeIUpdateFinset n k').card + 1 := by
      have hsucc : firstFastGrowthIter n = k' + 1 := by omega
      rw [hsucc, card_typeIUpdateFinset_succ hk'_ge2]
      split_ifs <;> omega
    have hcard_cast : ((typeIUpdateFinset n (firstFastGrowthIter n)).card : ℝ) ≤
        ((typeIUpdateFinset n k').card : ℝ) + 1 := by exact_mod_cast hcard_succ
    linarith

/-- Filter-based statement that the number of Type I updates in
`Finset.Ico 2 (firstFastGrowthIter n)` is at most $\frac{3}{2} n \log n$ for $n \ge 4$. -/
theorem card_filter_isTypeIUpdate_le {n : ℕ} [DecidablePred (IsTypeIUpdate n)] (hn : 4 ≤ n) :
    (((Finset.Ico 2 (firstFastGrowthIter n)).filter (IsTypeIUpdate n)).card : ℝ) ≤
      (3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  rw [← typeIUpdateFinset_eq_filter]
  exact card_typeIUpdateFinset_le hn

/-- The threshold iteration `firstFastGrowthIter n` is bounded above by $\frac{5}{2} n \log n$
for $n \ge 4$. -/
theorem firstFastGrowthIter_le {n : ℕ} (hn : 4 ≤ n) :
    (firstFastGrowthIter n : ℝ) ≤ (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hk0_ge2 := two_le_firstFastGrowthIter hn
  rcases eq_or_lt_of_le hk0_ge2 with h_eq | hk0_gt2
  · rw [← h_eq]; nlinarith
  · set k' := firstFastGrowthIter n - 1
    have hk'_ge2 : 2 ≤ k' := by omega
    have hk'_lt : k' < firstFastGrowthIter n := by omega
    have hnot := not_isFastGrowthThreshold_of_lt_firstFastGrowthIter hn hk'_ge2 hk'_lt
    have h1_le : ((typeIUpdateFinset n k').card : ℝ) ≤
        (3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact hnot (isFastGrowthThreshold_of_typeI_gt hn hk'_ge2 hgt)
    have h2_lt : (nonTypeIUpdateFinset n k').card < n := by
      by_contra hge
      push Not at hge
      exact hnot (isFastGrowthThreshold_of_nonTypeI_ge hn hk'_ge2 hge)
    have hsum := card_typeI_add_card_nonTypeI n k'
    have hk'_sum : (k' : ℝ) - 2 =
        ((typeIUpdateFinset n k').card : ℝ) + ((nonTypeIUpdateFinset n k').card : ℝ) := by
      have hk'_eq : k' = (typeIUpdateFinset n k').card + (nonTypeIUpdateFinset n k').card + 2 := by
        omega
      have : (k' : ℝ) =
          ((typeIUpdateFinset n k').card : ℝ) + ((nonTypeIUpdateFinset n k').card : ℝ) + 2 := by
        exact_mod_cast hk'_eq
      linarith
    have h2_cast : ((nonTypeIUpdateFinset n k').card : ℝ) ≤ (n : ℝ) - 1 := by
      have hcast : ((nonTypeIUpdateFinset n k').card : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show (nonTypeIUpdateFinset n k').card + 1 ≤ n from h2_lt)
      linarith
    have hk0_eq : (firstFastGrowthIter n : ℝ) = (k' : ℝ) + 1 := by
      exact_mod_cast (show firstFastGrowthIter n = k' + 1 by omega)
    nlinarith

/-- Quadratic cumulative step-size growth rate
$A_k \ge (k - \frac{5}{2} n \log n)^2 / (36 n^2)$ for all $n \ge 4$ and
$k \ge \frac{5}{2} n \log n$. -/
theorem cumStepSeq_ge_of_log_bound {n k : ℕ} (hn : 4 ≤ n)
    (hk : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ)) :
    ((k : ℝ) - (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ 2 / (36 * (n : ℝ) ^ 2) ≤
      cumStepSeq n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk0_le : firstFastGrowthIter n ≤ k :=
    Nat.cast_le.mp ((firstFastGrowthIter_le hn).trans hk)
  have hA := cumStepSeq_ge_of_isFastGrowthThreshold hn (two_le_firstFastGrowthIter hn)
    (isFastGrowthThreshold_firstFastGrowthIter hn) hk0_le
  have hbase_le : (k : ℝ) - (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
      (k : ℝ) - (firstFastGrowthIter n : ℝ) + (n : ℝ) := by
    linarith [firstFastGrowthIter_le hn]
  have hsq : ((k : ℝ) - (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ 2 ≤
      ((k : ℝ) - (firstFastGrowthIter n : ℝ) + (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hbase_le 2
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans hA

/-! ### Iteration-complexity corollaries -/

/-- Any integer $k \ge \frac{5}{2} n \log n$ with $n \ge 4$ satisfies $k \ge 2$. -/
theorem two_le_of_log_bound {n k : ℕ} (hn : 4 ≤ n)
    (hk : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ)) : 2 ≤ k := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by nlinarith
  exact_mod_cast hk2

/-- Any integer $K \ge \frac{5}{2} n \log n + 6n / \sqrt{\varepsilon}$ with $n \ge 4$ and
$\varepsilon > 0$ satisfies $K \ge 2$. -/
theorem two_le_of_iteration_bound {n K : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε : 0 < ε)
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    2 ≤ K := by
  have hpos : 0 < 6 * (n : ℝ) / Real.sqrt ε := by positivity
  exact two_le_of_log_bound hn (by linarith)

/-- For $n \ge 4$, $\varepsilon > 0$, and $K \ge \frac{5}{2} n \log n + 6 n / \sqrt{\varepsilon}$,
the cumulative step sum satisfies $1 / (\sqrt{\varepsilon})^2 \le A_K$. -/
theorem one_div_sq_sqrt_le_cumStepSeq {n K : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε : 0 < ε)
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    1 / Real.sqrt ε ^ 2 ≤ cumStepSeq n K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hterm_pos : 0 < 6 * (n : ℝ) / Real.sqrt ε := by positivity
  have hA := cumStepSeq_ge_of_log_bound hn (k := K) (by linarith)
  have hsq : (6 * (n : ℝ) / Real.sqrt ε) ^ 2 ≤
      ((K : ℝ) - (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hterm_pos.le (by linarith) 2
  have hdiv : (6 * (n : ℝ) / Real.sqrt ε) ^ 2 / (36 * (n : ℝ) ^ 2) ≤
      ((K : ℝ) - (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ 2 / (36 * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right hsq (by positivity)
  have h_eq : (6 * (n : ℝ) / Real.sqrt ε) ^ 2 / (36 * (n : ℝ) ^ 2) = 1 / Real.sqrt ε ^ 2 := by
    field_simp; ring
  rw [h_eq] at hdiv
  exact hdiv.trans hA

/-- For $n \ge 4$, $\varepsilon > 0$, and $K \ge \frac{5}{2} n \log n + 6 n / \sqrt{\varepsilon}$,
the cumulative step sum satisfies $\varepsilon^{-1} \le A_K$. -/
theorem inv_le_cumStepSeq {n K : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε : 0 < ε)
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    ε⁻¹ ≤ cumStepSeq n K := by
  have h := one_div_sq_sqrt_le_cumStepSeq hn hε hK
  rwa [Real.sq_sqrt hε.le, one_div] at h

/-- For $n \ge 4$, $\varepsilon > 0$, and $K \ge \frac{5}{2} n \log n + 6 n / \sqrt{\varepsilon}$,
the cumulative step sum satisfies $1 \le \varepsilon A_K$. -/
theorem one_le_mul_cumStepSeq {n K : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε : 0 < ε)
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    1 ≤ ε * cumStepSeq n K := by
  have hmul := mul_le_mul_of_nonneg_left (inv_le_cumStepSeq hn hε hK) hε.le
  rwa [mul_inv_cancel₀ hε.ne'] at hmul

/-- For $n \ge 4$, $\varepsilon > 0$, and $K \ge \frac{5}{2} n \log n + 6 n / \sqrt{\varepsilon}$,
the reciprocal cumulative step sum satisfies $A_K^{-1} \le \varepsilon$. -/
theorem cumStepSeq_inv_le {n K : ℕ} {ε : ℝ} (hn : 4 ≤ n) (hε : 0 < ε)
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    (cumStepSeq n K)⁻¹ ≤ ε :=
  inv_le_of_inv_le₀ hε (inv_le_cumStepSeq hn hε hK)

/-- Scaling bound $M / A_K \le \varepsilon M$ for $M \ge 0$, $n \ge 4$, $\varepsilon > 0$, and
$K \ge \frac{5}{2} n \log n + 6 n / \sqrt{\varepsilon}$. -/
theorem div_cumStepSeq_le_mul {n K : ℕ} {ε M : ℝ} (hn : 4 ≤ n) (hε : 0 < ε) (hM : 0 ≤ M)
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    M / cumStepSeq n K ≤ ε * M := by
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (cumStepSeq_inv_le hn hε hK) hM

end Papers.arxiv_2203_03808

end
