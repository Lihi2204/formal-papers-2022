module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli and John Lygeros,
   "Scenario-based Stochastic MPC for systems with uncertain dynamics",
   arXiv:2207.12517 (v1), https://arxiv.org/abs/2207.12517. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.ScenarioOptimization.BinomialTail

/-!
# Section V Sample-Count Thresholds for `arXiv:2207.12517v1`

This module formalizes the exact two-sided binomial-tail sample-count thresholds from Section V of
Francesco Micheli and John Lygeros, *Scenario-based Stochastic MPC for systems with uncertain
dynamics* (`arXiv:2207.12517v1`).

For decision-variable dimension $d = 26$, confidence parameter $\beta = 10^{-5}$, and risk
parameters $\varepsilon_1 = 0.1$ and $\varepsilon_2 = 0.3$:
- Known-dynamics scenario MPC requires $N = 523$ scenarios (`scenarioBinomialTail 523 26 (1 / 10)
  ≤ 10⁻¹ ^ 5`), whereas $N = 522$ strictly exceeds $\beta = 10^{-5}$.
- Uncertain-dynamics scenario MPC (UD-SMPC) requires $N = 1776$ scenarios
  (`scenarioBinomialTail 1776 26 ((1 / 10) * (3 / 10)) ≤ 10⁻¹ ^ 5`), whereas $N = 1775$
  strictly exceeds $\beta = 10^{-5}$.

## Main declarations

- `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_known_523`
- `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_known_522_gt`
- `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_ud_1776`
- `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_ud_1775_gt`

## Source correspondence

In `arXiv:2207.12517v1`:
- Section V, sample-count bounds $N = 523$ ($\varepsilon_1 = 0.1$) and
  $N = 1776$ ($\varepsilon_1 = 0.1, \varepsilon_2 = 0.3$) with $d = 26$, $\beta = 10^{-5}$:
  `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_known_523`,
  `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_known_522_gt`,
  `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_ud_1776`,
  `Papers.arxiv_2207_12517.scenarioBinomialTail_benchmark_ud_1775_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517

open PaperLib
open scoped BigOperators

section SampleCountBounds

private lemma scenarioBinomialTail_factor_26 {N : ℕ} (hN : 25 ≤ N) (ε : ℝ) :
    ChanceConstrained.scenarioBinomialTail N 26 ε =
      (1 - ε) ^ (N - 25) *
        ∑ i ∈ Finset.range 26, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (25 - i) := by
  rw [ChanceConstrained.scenarioBinomialTail_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsplit : N - i = (N - 25) + (25 - i) := by omega
  rw [hsplit, pow_add]; ring

private lemma poly_523_eq :
    (∑ i ∈ Finset.range 26, ((523 : ℕ).choose i : ℝ) * (1 / 10 : ℝ) ^ i *
      (1 - (1 / 10 : ℝ)) ^ (25 - i)) =
      9164480182280794662357340657620997361343 / 15625000000000000000000 := by
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Finset.sum_range_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]

private lemma poly_522_eq :
    (∑ i ∈ Finset.range 26, ((522 : ℕ).choose i : ℝ) * (1 / 10 : ℝ) ^ i *
      (1 - (1 / 10 : ℝ)) ^ (25 - i)) =
      34957312691027551807443756791476953955347 / 62500000000000000000000 := by
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Finset.sum_range_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]

private lemma poly_1776_eq :
    (∑ i ∈ Finset.range 26, ((1776 : ℕ).choose i : ℝ) * ((1 / 10 : ℝ) * (3 / 10)) ^ i *
      (1 - ((1 / 10 : ℝ) * (3 / 10))) ^ (25 - i)) =
      71785336183538359626263547535006555626987988809666617896821110457089 /
        50000000000000000000000000000000000000000000000000 := by
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Finset.sum_range_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]

private lemma poly_1775_eq :
    (∑ i ∈ Finset.range 26, ((1775 : ℕ).choose i : ℝ) * ((1 / 10 : ℝ) * (3 / 10)) ^ i *
      (1 - ((1 / 10 : ℝ) * (3 / 10))) ^ (25 - i)) =
      7080584593819525692837602018450450108001066530889051580638056310863 /
        5000000000000000000000000000000000000000000000000 := by
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Finset.sum_range_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]

/-- **Section V known-dynamics upper sample threshold**: for $d = 26$, $\varepsilon_1 = 0.1$, and
$\beta = 10^{-5}$, $N = 523$ scenarios suffices to guarantee
`scenarioBinomialTail 523 26 (1 / 10) ≤ 10⁻¹ ^ 5`. -/
theorem scenarioBinomialTail_benchmark_known_523 :
    ChanceConstrained.scenarioBinomialTail 523 26 (1 / 10) ≤ (10 : ℝ)⁻¹ ^ 5 := by
  rw [scenarioBinomialTail_factor_26 (by decide), poly_523_eq]
  set r : ℝ := 1 - 1 / 10
  have hr_nonneg : 0 ≤ r := by dsimp [r]; norm_num
  have h10 : r ^ 10 ≤ 348679 / 10 ^ 6 := by dsimp [r]; norm_num
  have h100 : r ^ 100 ≤ 265619 / 10 ^ 10 := by
    have hpow : (r ^ 10) ^ 10 ≤ (348679 / 10 ^ 6 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by positivity) h10 10
    have hnum : (348679 / 10 ^ 6 : ℝ) ^ 10 ≤ 265619 / 10 ^ 10 := by norm_num
    rw [show (100 : ℕ) = 10 * 10 by decide, pow_mul]; exact hpow.trans hnum
  have h498 : r ^ (523 - 25) ≤
      (265619 / 10 ^ 10 : ℝ) ^ 4 * (348679 / 10 ^ 6) ^ 9 * r ^ 8 := by
    have h400 : r ^ 400 ≤ (265619 / 10 ^ 10 : ℝ) ^ 4 := by
      rw [show (400 : ℕ) = 100 * 4 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h100 4
    have h90 : r ^ 90 ≤ (348679 / 10 ^ 6 : ℝ) ^ 9 := by
      rw [show (90 : ℕ) = 10 * 9 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 9
    rw [show (523 - 25 : ℕ) = 400 + 90 + 8 by decide, pow_add, pow_add]
    gcongr
  have hmul := mul_le_mul_of_nonneg_right h498 (by norm_num :
    (0 : ℝ) ≤ 9164480182280794662357340657620997361343 / 15625000000000000000000)
  have hnum : (265619 / 10 ^ 10 : ℝ) ^ 4 * (348679 / 10 ^ 6) ^ 9 * r ^ 8 *
      (9164480182280794662357340657620997361343 / 15625000000000000000000) ≤
      (10 : ℝ)⁻¹ ^ 5 := by dsimp [r]; norm_num
  exact hmul.trans hnum

/-- **Sharpness of `523`**: with one fewer scenario (`N = 522`), the binomial tail strictly exceeds
$\beta = 10^{-5}$. -/
theorem scenarioBinomialTail_benchmark_known_522_gt :
    ¬ ChanceConstrained.scenarioBinomialTail 522 26 (1 / 10) ≤ (10 : ℝ)⁻¹ ^ 5 := by
  rw [scenarioBinomialTail_factor_26 (by decide), poly_522_eq]
  set r : ℝ := 1 - 1 / 10
  have hr_nonneg : 0 ≤ r := by dsimp [r]; norm_num
  have h10 : (348678 / 10 ^ 6 : ℝ) ≤ r ^ 10 := by dsimp [r]; norm_num
  have h100 : (265610 / 10 ^ 10 : ℝ) ≤ r ^ 100 := by
    have hpow : (348678 / 10 ^ 6 : ℝ) ^ 10 ≤ (r ^ 10) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h10 10
    have hnum : (265610 / 10 ^ 10 : ℝ) ≤ (348678 / 10 ^ 6 : ℝ) ^ 10 := by norm_num
    rw [show (100 : ℕ) = 10 * 10 by decide, pow_mul]; exact hnum.trans hpow
  have h497 : (265610 / 10 ^ 10 : ℝ) ^ 4 * (348678 / 10 ^ 6) ^ 9 * r ^ 7 ≤ r ^ (522 - 25) := by
    have h400 : (265610 / 10 ^ 10 : ℝ) ^ 4 ≤ r ^ 400 := by
      rw [show (400 : ℕ) = 100 * 4 by decide, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h100 4
    have h90 : (348678 / 10 ^ 6 : ℝ) ^ 9 ≤ r ^ 90 := by
      rw [show (90 : ℕ) = 10 * 9 by decide, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h10 9
    rw [show (522 - 25 : ℕ) = 400 + 90 + 7 by decide, pow_add, pow_add]
    gcongr
  have hmul := mul_le_mul_of_nonneg_right h497 (by norm_num :
    (0 : ℝ) ≤ 34957312691027551807443756791476953955347 / 62500000000000000000000)
  have hnum : (10 : ℝ)⁻¹ ^ 5 <
      (265610 / 10 ^ 10 : ℝ) ^ 4 * (348678 / 10 ^ 6) ^ 9 * r ^ 7 *
        (34957312691027551807443756791476953955347 / 62500000000000000000000) := by
    dsimp [r]; norm_num
  exact not_le.mpr (hnum.trans_le hmul)

/-- **Section V uncertain-dynamics (UD-SMPC) upper sample threshold**: for $d = 26$,
$\varepsilon_1 = 0.1$, $\varepsilon_2 = 0.3$, and $\beta = 10^{-5}$, $N = 1776$ scenarios suffices
to guarantee `scenarioBinomialTail 1776 26 ((1 / 10) * (3 / 10)) ≤ 10⁻¹ ^ 5`. -/
theorem scenarioBinomialTail_benchmark_ud_1776 :
    ChanceConstrained.scenarioBinomialTail 1776 26 ((1 / 10) * (3 / 10)) ≤ (10 : ℝ)⁻¹ ^ 5 := by
  rw [scenarioBinomialTail_factor_26 (by decide), poly_1776_eq]
  set r : ℝ := 1 - (1 / 10) * (3 / 10)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; norm_num
  have h10 : r ^ 10 ≤ 737425 / 10 ^ 6 := by dsimp [r]; norm_num
  have h100 : r ^ 100 ≤ 475531 / 10 ^ 7 := by
    have hpow : (r ^ 10) ^ 10 ≤ (737425 / 10 ^ 6 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by positivity) h10 10
    have hnum : (737425 / 10 ^ 6 : ℝ) ^ 10 ≤ 475531 / 10 ^ 7 := by norm_num
    rw [show (100 : ℕ) = 10 * 10 by decide, pow_mul]; exact hpow.trans hnum
  have h1700 : r ^ 1700 ≤ 3252 / 10 ^ 26 := by
    have hpow : (r ^ 100) ^ 17 ≤ (475531 / 10 ^ 7 : ℝ) ^ 17 :=
      pow_le_pow_left₀ (by positivity) h100 17
    have hnum : (475531 / 10 ^ 7 : ℝ) ^ 17 ≤ 3252 / 10 ^ 26 := by norm_num
    rw [show (1700 : ℕ) = 100 * 17 by decide, pow_mul]; exact hpow.trans hnum
  have h1751 : r ^ (1776 - 25) ≤ (3252 / 10 ^ 26 : ℝ) * (737425 / 10 ^ 6) ^ 5 * r := by
    have h50 : r ^ 50 ≤ (737425 / 10 ^ 6 : ℝ) ^ 5 := by
      rw [show (50 : ℕ) = 10 * 5 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 5
    rw [show (1776 - 25 : ℕ) = 1700 + 50 + 1 by decide, pow_add, pow_add, pow_one]
    gcongr
  have hmul := mul_le_mul_of_nonneg_right h1751 (by norm_num :
    (0 : ℝ) ≤
      71785336183538359626263547535006555626987988809666617896821110457089 /
        50000000000000000000000000000000000000000000000000)
  have hnum : (3252 / 10 ^ 26 : ℝ) * (737425 / 10 ^ 6) ^ 5 * r *
      (71785336183538359626263547535006555626987988809666617896821110457089 /
        50000000000000000000000000000000000000000000000000) ≤ (10 : ℝ)⁻¹ ^ 5 := by
    dsimp [r]; norm_num
  exact hmul.trans hnum

/-- **Sharpness of `1776`**: with one fewer scenario (`N = 1775`), the binomial tail strictly
exceeds $\beta = 10^{-5}$. -/
theorem scenarioBinomialTail_benchmark_ud_1775_gt :
    ¬ ChanceConstrained.scenarioBinomialTail 1775 26 ((1 / 10) * (3 / 10)) ≤ (10 : ℝ)⁻¹ ^ 5 := by
  rw [scenarioBinomialTail_factor_26 (by decide), poly_1775_eq]
  set r : ℝ := 1 - (1 / 10) * (3 / 10)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; norm_num
  have h10 : (737424 / 10 ^ 6 : ℝ) ≤ r ^ 10 := by dsimp [r]; norm_num
  have h100 : (475524 / 10 ^ 7 : ℝ) ≤ r ^ 100 := by
    have hpow : (737424 / 10 ^ 6 : ℝ) ^ 10 ≤ (r ^ 10) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h10 10
    have hnum : (475524 / 10 ^ 7 : ℝ) ≤ (737424 / 10 ^ 6 : ℝ) ^ 10 := by norm_num
    rw [show (100 : ℕ) = 10 * 10 by decide, pow_mul]; exact hnum.trans hpow
  have h1700 : (3250 / 10 ^ 26 : ℝ) ≤ r ^ 1700 := by
    have hpow : (475524 / 10 ^ 7 : ℝ) ^ 17 ≤ (r ^ 100) ^ 17 :=
      pow_le_pow_left₀ (by norm_num) h100 17
    have hnum : (3250 / 10 ^ 26 : ℝ) ≤ (475524 / 10 ^ 7 : ℝ) ^ 17 := by norm_num
    rw [show (1700 : ℕ) = 100 * 17 by decide, pow_mul]; exact hnum.trans hpow
  have h1750 : (3250 / 10 ^ 26 : ℝ) * (737424 / 10 ^ 6) ^ 5 ≤ r ^ (1775 - 25) := by
    have h50 : (737424 / 10 ^ 6 : ℝ) ^ 5 ≤ r ^ 50 := by
      rw [show (50 : ℕ) = 10 * 5 by decide, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h10 5
    rw [show (1775 - 25 : ℕ) = 1700 + 50 by decide, pow_add]
    gcongr
  have hmul := mul_le_mul_of_nonneg_right h1750 (by norm_num :
    (0 : ℝ) ≤
      7080584593819525692837602018450450108001066530889051580638056310863 /
        5000000000000000000000000000000000000000000000000)
  have hnum : (10 : ℝ)⁻¹ ^ 5 <
      (3250 / 10 ^ 26 : ℝ) * (737424 / 10 ^ 6) ^ 5 *
        (7080584593819525692837602018450450108001066530889051580638056310863 /
          5000000000000000000000000000000000000000000000000) := by norm_num
  exact not_le.mpr (hnum.trans_le hmul)

end SampleCountBounds

end Papers.arxiv_2207_12517
