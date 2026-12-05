module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00539.SquarePrecursors
import Papers.arxiv_2207_00539.SquareRenewal
import Papers.arxiv_2207_00539.GeneratingFunctions

/-!
# Unbiased Growing Self-Avoiding Walks on Infinite Square Ladders

Exact bivariate, length, and width ordinary generating functions, almost-sure termination, exact
means and variances, initial trapping-length probabilities, and erratum counterexamples for
unbiased (`C = 1`) growing self-avoiding walks (GSAWs) on `L*_∞` (`oneSidedSquareLadder`) and
`L_∞` (`twoSidedSquareLadder`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_00539.oneSidedSquare_bivariate_ogf`,
  `Papers.arxiv_2207_00539.oneSidedSquare_length_ogf`,
  `Papers.arxiv_2207_00539.oneSidedSquare_width_ogf`,
  `Papers.arxiv_2207_00539.oneSidedSquare_terminates_prob_one`,
  `Papers.arxiv_2207_00539.oneSidedSquare_expected_length`,
  `Papers.arxiv_2207_00539.oneSidedSquare_variance_length`,
  `Papers.arxiv_2207_00539.oneSidedSquare_expected_width`,
  `Papers.arxiv_2207_00539.oneSidedSquare_variance_width`:
  generating functions, termination, means (`13`, `7`), and variances (`98`, `40`) on `L*_∞`.
* `Papers.arxiv_2207_00539.twoSidedSquare_bivariate_ogf`,
  `Papers.arxiv_2207_00539.twoSidedSquare_length_ogf`,
  `Papers.arxiv_2207_00539.twoSidedSquare_width_ogf`,
  `Papers.arxiv_2207_00539.twoSidedSquare_terminates_prob_one`,
  `Papers.arxiv_2207_00539.twoSidedSquare_expected_length`,
  `Papers.arxiv_2207_00539.twoSidedSquare_variance_length`,
  `Papers.arxiv_2207_00539.twoSidedSquare_expected_width`,
  `Papers.arxiv_2207_00539.twoSidedSquare_variance_width`,
  `Papers.arxiv_2207_00539.twoSidedSquareProbL_init`:
  generating functions, termination, means (`17`, `28 / 3`), variances (`104`, `380 / 9`), and
  initial trapping-length values (`P_0, …, P_7`) on `L_∞`.
* `Papers.arxiv_2207_00539.twoSidedSquare_bivariate_ogf_printed_ne`,
  `Papers.arxiv_2207_00539.twoSidedSquare_width_ogf_printed_ne`,
  `Papers.arxiv_2207_00539.twoSidedSquare_variance_width_ne_printed`:
  counterexamples refuting the printed bivariate numerator, width OGF, and width variance
  (`740 / 9`) for `L_∞`.

## Source correspondence

Corresponds to Sections 2.2.2–2.2.3 (lines 594–870) and the initial square-ladder probabilities
in Section 3 (line 1791) of Klotz and Sullivan (`arXiv:2207.00539v1`).

## Formalization Notes

In Section 2.2.3 (`arXiv:2207.00539v1`), the theorem statement for `L_∞(x, y)` (line 820) prints
`4 - x^3 y` instead of `4 - x^3 y^2` (its proof at line 838 is exact), the width corollary (line
848) prints `4 - y` instead of `4 - y^2`, and the variance corollary (line 868) prints width
variance `740 / 9` instead of `380 / 9`. The true formulas and disproofs are provided below.
-/

public section

namespace Papers.arxiv_2207_00539

open Finset Polynomial Set
open scoped BigOperators

/-! ### 1. Basic Nonnegativity, Support, and Marginal Bridges -/

lemma oneSidedSquareProbLW_nonneg (ℓ w : ℕ) : 0 ≤ oneSidedSquareProbLW ℓ w := by
  rw [oneSidedSquareProbLW_def, biasedOneSidedProbLW_def]
  exact trappedProbLW_nonneg oneSidedSquareLadder one_pos ∅ (0, 0) oneSidedSquareXCoord ℓ w

lemma oneSidedSquareProbL_nonneg (ℓ : ℕ) : 0 ≤ oneSidedSquareProbL ℓ := by
  rw [oneSidedSquareProbL_def, biasedOneSidedProbL_def]
  exact trappedProb_nonneg oneSidedSquareLadder one_pos ∅ (0, 0) ℓ

lemma twoSidedSquareProbLW_nonneg (ℓ w : ℕ) : 0 ≤ twoSidedSquareProbLW ℓ w := by
  rw [twoSidedSquareProbLW_def, biasedDoubleProbLW_def]
  exact trappedProbLW_nonneg twoSidedSquareLadder one_pos ∅ (0, 0) twoSidedSquareXCoord ℓ w

lemma twoSidedSquareProbL_nonneg (ℓ : ℕ) : 0 ≤ twoSidedSquareProbL ℓ := by
  rw [twoSidedSquareProbL_def, biasedDoubleProbL_def]
  exact trappedProb_nonneg twoSidedSquareLadder one_pos ∅ (0, 0) ℓ

lemma oneSidedSquareProbLW_eq_zero_of_lt {ℓ w : ℕ} (hlt : ℓ < w) :
    oneSidedSquareProbLW ℓ w = 0 := by
  rw [oneSidedSquareProbLW_def, biasedOneSidedProbLW_def]
  exact trappedProbLW_eq_zero_of_lt oneSidedSquareLadder oneSidedSquareXCoord_lipschitz hlt

lemma twoSidedSquareProbLW_eq_zero_of_lt {ℓ w : ℕ} (hlt : ℓ < w) :
    twoSidedSquareProbLW ℓ w = 0 := by
  rw [twoSidedSquareProbLW_def, biasedDoubleProbLW_def]
  exact trappedProbLW_eq_zero_of_lt twoSidedSquareLadder twoSidedSquareXCoord_lipschitz hlt

lemma oneSidedSquareProbL_eq_sum_LW (ℓ : ℕ) :
    oneSidedSquareProbL ℓ = ∑ w ∈ Finset.range (ℓ + 1), oneSidedSquareProbLW ℓ w := by
  rw [oneSidedSquareProbL_def, biasedOneSidedProbL_def]
  simpa only [oneSidedSquareProbLW_def, biasedOneSidedProbLW_def] using
    (sum_trappedProbLW_eq_trappedProb oneSidedSquareLadder 1 ∅ (0, 0)
      oneSidedSquareXCoord_lipschitz ℓ).symm

lemma twoSidedSquareProbL_eq_sum_LW (ℓ : ℕ) :
    twoSidedSquareProbL ℓ = ∑ w ∈ Finset.range (ℓ + 1), twoSidedSquareProbLW ℓ w := by
  rw [twoSidedSquareProbL_def, biasedDoubleProbL_def]
  simpa only [twoSidedSquareProbLW_def, biasedDoubleProbLW_def] using
    (sum_trappedProbLW_eq_trappedProb twoSidedSquareLadder 1 ∅ (0, 0)
      twoSidedSquareXCoord_lipschitz ℓ).symm

lemma oneSidedSquareProbW_nonneg (w : ℕ) : 0 ≤ oneSidedSquareProbW w := by
  rw [oneSidedSquareProbW_def, biasedOneSidedProbW_def]
  exact tsum_nonneg fun ℓ ↦ by
    rw [← oneSidedSquareProbLW_def]; exact oneSidedSquareProbLW_nonneg ℓ w

lemma twoSidedSquareProbW_nonneg (w : ℕ) : 0 ≤ twoSidedSquareProbW w := by
  rw [twoSidedSquareProbW_def, biasedDoubleProbW_def]
  exact tsum_nonneg fun ℓ ↦ by
    rw [← twoSidedSquareProbLW_def]; exact twoSidedSquareProbLW_nonneg ℓ w

private lemma oneSidedHookProb_nonneg (ℓ w : ℕ) : 0 ≤ oneSidedHookProb ℓ w := by
  rw [oneSidedHookProb_eq]; split_ifs <;> positivity

private lemma oneSidedTwistProb_nonneg (ℓ w : ℕ) : 0 ≤ oneSidedTwistProb ℓ w := by
  rw [oneSidedTwistProb_eq]; split_ifs <;> positivity

private lemma oneSidedHookProb_eq_zero_of_lt {ℓ w : ℕ} (hlt : ℓ < w) :
    oneSidedHookProb ℓ w = 0 := by
  rw [oneSidedHookProb_eq]; split_ifs <;> first | rfl | omega

private lemma oneSidedTwistProb_eq_zero_of_lt {ℓ w : ℕ} (hlt : ℓ < w) :
    oneSidedTwistProb ℓ w = 0 := by
  rw [oneSidedTwistProb_eq]; split_ifs <;> first | rfl | omega

private lemma twoSidedHookProb_eq_zero_of_lt {ℓ w : ℕ} (hlt : ℓ < w) :
    twoSidedHookProb ℓ w = 0 := by
  rw [twoSidedHookProb_eq]; split_ifs <;> first | rfl | omega

private lemma twoSidedTwistProb_eq_zero_of_lt {ℓ w : ℕ} (hlt : ℓ < w) :
    twoSidedTwistProb ℓ w = 0 := by
  rw [twoSidedTwistProb_eq]; split_ifs <;> first | rfl | omega

private lemma tsum_width_eq_sum_range (p : ℕ → ℕ → ℝ) (hzero : ∀ ℓ w, ℓ < w → p ℓ w = 0)
    (y : ℝ) (ℓ : ℕ) :
    ∑' w : ℕ, p ℓ w * y ^ w = ∑ w ∈ Finset.range (ℓ + 1), p ℓ w * y ^ w :=
  tsum_eq_sum fun w hw ↦ by
    have hlt : ℓ < w := by simp only [Finset.mem_range, not_lt] at hw; omega
    simp [hzero ℓ w hlt]

/-! ### 2. One-Sided Square Ladder `L*_∞`: OGFs, Termination, and Moments -/

private lemma oneSided_abs_bound {x y : ℝ} (hx : |x| ≤ 105 / 100) (hy : |y| ≤ 105 / 100) :
    |x * y| < 2 ∧ |x ^ 2 * y| < 2 ∧
      |x| ^ 2 * |y| / 2 + |x| ^ 3 * |y| ^ 2 / (8 - 4 * (|x| * |y|)) < 1 := by
  have hx0 := abs_nonneg x; have hy0 := abs_nonneg y
  have hxy : |x| * |y| ≤ 11025 / 10000 := by
    calc |x| * |y| ≤ (105 / 100) * (105 / 100) := mul_le_mul hx hy hy0 (by positivity)
      _ = 11025 / 10000 := by norm_num
  have hx2y : |x| ^ 2 * |y| ≤ 1157625 / 1000000 := by
    calc |x| ^ 2 * |y| = |x| * (|x| * |y|) := by ring
      _ ≤ (105 / 100) * (11025 / 10000) := mul_le_mul hx hxy (by positivity) (by positivity)
      _ = 1157625 / 1000000 := by norm_num
  have hx3y2 : |x| ^ 3 * |y| ^ 2 ≤ 12762815625 / 10000000000 := by
    calc |x| ^ 3 * |y| ^ 2 = (|x| ^ 2 * |y|) * (|x| * |y|) := by ring
      _ ≤ (1157625 / 1000000) * (11025 / 10000) :=
          mul_le_mul hx2y hxy (by positivity) (by positivity)
      _ = 12762815625 / 10000000000 := by norm_num
  refine ⟨by rw [abs_mul]; linarith, by rw [abs_mul, abs_pow]; linarith, ?_⟩
  have hdiv : |x| ^ 3 * |y| ^ 2 / (8 - 4 * (|x| * |y|)) ≤
      (12762815625 / 10000000000 : ℝ) / (8 - 4 * (11025 / 10000)) :=
    div_le_div₀ (by positivity) hx3y2 (by norm_num) (by linarith)
  linarith

private lemma oneSided_width_abs_bound {y : ℝ} (hy : |y| ≤ 11 / 10) :
    |(1 : ℝ) * y| < 2 ∧ |(1 : ℝ) ^ 2 * y| < 2 ∧
      |(1 : ℝ)| ^ 2 * |y| / 2 + |(1 : ℝ)| ^ 3 * |y| ^ 2 / (8 - 4 * (|(1 : ℝ)| * |y|)) < 1 := by
  have hy0 := abs_nonneg y; have hy2 : |y| ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by nlinarith
  refine ⟨by simpa using by linarith, by simpa using by linarith, ?_⟩
  simp only [abs_one, one_pow, one_mul]
  have hdiv : |y| ^ 2 / (8 - 4 * |y|) ≤ (11 / 10 : ℝ) ^ 2 / (8 - 4 * (11 / 10)) :=
    div_le_div₀ (by positivity) hy2 (by norm_num) (by linarith)
  linarith

private lemma oneSided_bivariate_hasSum_of {x y : ℝ}
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2)
    (ht : |x| ^ 2 * |y| / 2 + |x| ^ 3 * |y| ^ 2 / (8 - 4 * (|x| * |y|)) < 1) :
    Summable (fun ℓ ↦ (∑ w ∈ Finset.range (ℓ + 1), oneSidedSquareProbLW ℓ w * |y| ^ w) *
      |x| ^ ℓ) ∧
      HasSum (fun ℓ ↦ (∑' w, oneSidedSquareProbLW ℓ w * y ^ w) * x ^ ℓ)
        (x ^ 3 * y * (x * y - 2) /
          ((x ^ 2 * y - 2) * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8))) := by
  set pAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), oneSidedSquareProbLW ℓ w * |y| ^ w
  set hAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), oneSidedHookProb ℓ w * |y| ^ w
  set tAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), oneSidedTwistProb ℓ w * |y| ^ w
  set pY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), oneSidedSquareProbLW ℓ w * y ^ w
  set hY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), oneSidedHookProb ℓ w * y ^ w
  set tY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), oneSidedTwistProb ℓ w * y ^ w
  have hp_nn : ∀ ℓ, 0 ≤ pAbs ℓ := fun ℓ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (oneSidedSquareProbLW_nonneg ℓ w) (by positivity)
  have hh_nn : ∀ ℓ, 0 ≤ hAbs ℓ := fun ℓ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (oneSidedHookProb_nonneg ℓ w) (by positivity)
  have ht_nn : ∀ ℓ, 0 ≤ tAbs ℓ := fun ℓ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (oneSidedTwistProb_nonneg ℓ w) (by positivity)
  have hrecAbs : ∀ ℓ, pAbs ℓ = hAbs ℓ + ∑ i ∈ Finset.range (ℓ + 1), tAbs i * pAbs (ℓ - i) := by
    intro ℓ
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), oneSidedSquareProbLW ℓ w * |y| ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (oneSidedHookProb ℓ w +
          ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
            oneSidedTwistProb i j * oneSidedSquareProbLW (ℓ - i) (w - j)) * |y| ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * |y| ^ w) (oneSidedSquareProbLW_rec ℓ w)
    simp_rw [add_mul, Finset.sum_add_distrib] at hsum
    simpa only [pAbs, hAbs, tAbs, sum_range_bivariate_conv oneSidedTwistProb oneSidedSquareProbLW
      (fun _ _ h ↦ oneSidedTwistProb_eq_zero_of_lt h)
      (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) |y| ℓ] using hsum
  have hx2y_abs : |(|x| ^ 2 * |y|)| < 2 := by
    rwa [abs_mul, abs_pow, abs_abs, abs_abs, ← abs_pow, ← abs_mul]
  have hxy_abs : |(|x| * |y|)| < 2 := by rwa [abs_mul, abs_abs, abs_abs, ← abs_mul]
  have hH_abs := hasSum_biasedOneSidedHook one_pos hx2y_abs
  have hT_abs := hasSum_biasedOneSidedTwist one_pos hxy_abs
  have hh_sum : Summable (fun ℓ ↦ hAbs ℓ * |x| ^ ℓ) := hH_abs.summable.congr fun ℓ ↦ by
    simp only [← oneSidedHookProb_def, hAbs,
      tsum_width_eq_sum_range oneSidedHookProb (fun _ _ h ↦ oneSidedHookProb_eq_zero_of_lt h) |y| ℓ]
  have ht_sum : Summable (fun ℓ ↦ tAbs ℓ * |x| ^ ℓ) := hT_abs.summable.congr fun ℓ ↦ by
    simp only [← oneSidedTwistProb_def, tAbs,
      tsum_width_eq_sum_range oneSidedTwistProb (fun _ _ h ↦ oneSidedTwistProb_eq_zero_of_lt h) |y|
        ℓ]
  have ht_val : ∑' ℓ, tAbs ℓ * |x| ^ ℓ =
      |x| ^ 2 * |y| / 2 + |x| ^ 3 * |y| ^ 2 / (8 - 4 * (|x| * |y|)) := by
    have hrow : ∀ ℓ, ∑' w, biasedOneSidedTwistProb 1 ℓ w * |y| ^ w = tAbs ℓ := fun ℓ ↦ by
      simp_rw [← oneSidedTwistProb_def]
      exact tsum_width_eq_sum_range oneSidedTwistProb
        (fun _ _ h ↦ oneSidedTwistProb_eq_zero_of_lt h) |y| ℓ
    rw [← tsum_congr fun ℓ ↦ congrArg (· * |x| ^ ℓ) (hrow ℓ), hT_abs.tsum_eq]
    have hlt2 : |x| * |y| < 2 := (abs_lt.mp hxy_abs).2
    have h4 : 4 - 2 * |x| * |y| ≠ 0 := by linarith
    have h8 : 8 - 4 * (|x| * |y|) ≠ 0 := by linarith
    congr 1
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by norm_num) h4) h8]; ring
  have hp_r : Summable (fun ℓ ↦ pAbs ℓ * |x| ^ ℓ) :=
    summable_of_renewal_eq (abs_nonneg x) hp_nn hh_nn ht_nn hrecAbs hh_sum ht_sum (ht_val ▸ ht)
  refine ⟨hp_r, ?_⟩
  have hp_abs : Summable (fun ℓ ↦ |pY ℓ| * |x| ^ ℓ) :=
    hp_r.of_nonneg_of_le (fun _ ↦ by positivity) fun ℓ ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (oneSidedSquareProbLW_nonneg ℓ w), abs_pow])) (by positivity)
  have ht_abs : Summable (fun ℓ ↦ |tY ℓ| * |x| ^ ℓ) :=
    ht_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun ℓ ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (oneSidedTwistProb_nonneg ℓ w), abs_pow])) (by positivity)
  have hh_x : HasSum (fun ℓ ↦ hY ℓ * x ^ ℓ) (x ^ 3 * y / (8 - 4 * x ^ 2 * y)) := by
    have hH := hasSum_biasedOneSidedHook one_pos hx2y
    have h2 : 4 - 2 * x ^ 2 * y ≠ 0 := by have := (abs_lt.mp hx2y).2; linarith
    have h8 : 8 - 4 * x ^ 2 * y ≠ 0 := by have := (abs_lt.mp hx2y).2; linarith
    have h11 : (1 + 1 : ℝ) * (4 - 2 * x ^ 2 * y) ≠ 0 := mul_ne_zero (by norm_num) h2
    have heq : 1 / (1 + 1) * (x ^ 3 * y / (4 - 2 * x ^ 2 * y)) =
        x ^ 3 * y / (8 - 4 * x ^ 2 * y) := by
      rw [div_mul_div_comm, div_eq_div_iff h11 h8]; ring
    exact (heq ▸ hH).congr_fun fun ℓ ↦ by
      simp only [← oneSidedHookProb_def, hY,
        tsum_width_eq_sum_range oneSidedHookProb (fun _ _ h ↦ oneSidedHookProb_eq_zero_of_lt h) y ℓ]
  have ht_x : HasSum (fun ℓ ↦ tY ℓ * x ^ ℓ) (x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y)) := by
    have hT := hasSum_biasedOneSidedTwist one_pos hxy
    have h2 : 4 - 2 * x * y ≠ 0 := by have := (abs_lt.mp hxy).2; linarith
    have h8 : 8 - 4 * x * y ≠ 0 := by have := (abs_lt.mp hxy).2; linarith
    have h11 : (1 + 1 : ℝ) * (4 - 2 * x * y) ≠ 0 := mul_ne_zero (by norm_num) h2
    have heq : x ^ 2 * y / 2 + 1 / (1 + 1) * (x ^ 3 * y ^ 2 / (4 - 2 * x * y)) =
        x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y) := by
      congr 1; rw [div_mul_div_comm, div_eq_div_iff h11 h8]; ring
    exact (heq ▸ hT).congr_fun fun ℓ ↦ by
      simp only [← oneSidedTwistProb_def, tY,
        tsum_width_eq_sum_range oneSidedTwistProb (fun _ _ h ↦ oneSidedTwistProb_eq_zero_of_lt h) y
          ℓ]
  have hcauchy := hasSum_cauchy_mul ht_abs hp_abs
  have hp_x : Summable (fun ℓ ↦ pY ℓ * x ^ ℓ) :=
    (hp_abs.congr fun ℓ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]).of_norm
  have hrecY : ∀ ℓ, pY ℓ = hY ℓ + ∑ i ∈ Finset.range (ℓ + 1), tY i * pY (ℓ - i) := by
    intro ℓ
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), oneSidedSquareProbLW ℓ w * y ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (oneSidedHookProb ℓ w +
          ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
            oneSidedTwistProb i j * oneSidedSquareProbLW (ℓ - i) (w - j)) * y ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * y ^ w) (oneSidedSquareProbLW_rec ℓ w)
    simp_rw [add_mul, Finset.sum_add_distrib] at hsum
    simpa only [pY, hY, tY, sum_range_bivariate_conv oneSidedTwistProb oneSidedSquareProbLW
      (fun _ _ h ↦ oneSidedTwistProb_eq_zero_of_lt h)
      (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) y ℓ] using hsum
  have hlin : ∑' ℓ, pY ℓ * x ^ ℓ =
      (∑' ℓ, hY ℓ * x ^ ℓ) + (∑' ℓ, tY ℓ * x ^ ℓ) * (∑' ℓ, pY ℓ * x ^ ℓ) :=
    ((hh_x.summable.hasSum.add hcauchy).congr_fun fun ℓ ↦ by rw [hrecY ℓ, add_mul]).tsum_eq
  rw [hh_x.tsum_eq, ht_x.tsum_eq] at hlin
  have ht_bound : ∑' ℓ, tY ℓ * x ^ ℓ < 1 := by
    refine lt_of_le_of_lt ?_ (ht_val ▸ ht)
    refine (ht_abs.congr fun ℓ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]).of_norm.tsum_le_tsum
      (fun ℓ ↦ ?_) ht_sum
    calc tY ℓ * x ^ ℓ ≤ |tY ℓ * x ^ ℓ| := le_abs_self _
      _ = |tY ℓ| * |x| ^ ℓ := by rw [abs_mul, abs_pow]
      _ ≤ tAbs ℓ * |x| ^ ℓ := mul_le_mul_of_nonneg_right
          ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by
            rw [abs_mul, abs_of_nonneg (oneSidedTwistProb_nonneg ℓ w), abs_pow])) (by positivity)
  have h1T : 1 - (x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y)) ≠ 0 := by
    linarith [ht_x.tsum_eq ▸ ht_bound]
  have hden2 : x ^ 2 * y - 2 ≠ 0 := by linarith [(abs_lt.mp hx2y).1, (abs_lt.mp hx2y).2]
  have hden1 : 8 - 4 * x * y ≠ 0 := by linarith [(abs_lt.mp hxy).1, (abs_lt.mp hxy).2]
  have hden3 : x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8 ≠ 0 := by
    intro h0; apply h1T
    rw [sub_eq_zero, eq_comm, div_add_div _ _ two_ne_zero hden1,
      div_eq_one_iff_eq (mul_ne_zero two_ne_zero hden1)]
    linear_combination -2 * h0
  have hval : ∑' ℓ, pY ℓ * x ^ ℓ = x ^ 3 * y * (x * y - 2) /
      ((x ^ 2 * y - 2) * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8)) := by
    have hmul : (∑' ℓ, pY ℓ * x ^ ℓ) *
        (1 - (x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y))) =
        x ^ 3 * y / (8 - 4 * x ^ 2 * y) := by linarith
    have hden4 : 8 - 4 * x ^ 2 * y ≠ 0 := by linarith [(abs_lt.mp hx2y).1, (abs_lt.mp hx2y).2]
    have hR : (x ^ 3 * y * (x * y - 2) /
          ((x ^ 2 * y - 2) * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8))) *
        (1 - (x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y))) =
        x ^ 3 * y / (8 - 4 * x ^ 2 * y) := by
      rw [div_add_div _ _ two_ne_zero hden1, one_sub_div (mul_ne_zero two_ne_zero hden1),
        div_mul_div_comm, div_eq_div_iff
          (mul_ne_zero (mul_ne_zero hden2 hden3) (mul_ne_zero two_ne_zero hden1)) hden4]
      ring
    exact mul_right_cancel₀ h1T (hmul.trans hR.symm)
  rw [← hval]
  exact hp_x.hasSum.congr_fun fun ℓ ↦ by
    simp only [pY, tsum_width_eq_sum_range oneSidedSquareProbLW
      (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) y ℓ]

/-- Bivariate ordinary generating function `L*_∞(x, y)` for an unbiased GSAW on `L*_∞`, valid on
`|x| ≤ 105 / 100`, `|y| ≤ 105 / 100`. -/
theorem oneSidedSquare_bivariate_ogf {x y : ℝ} (hx : |x| ≤ 105 / 100) (hy : |y| ≤ 105 / 100) :
    HasSum (fun ℓ ↦ (∑' w, oneSidedSquareProbLW ℓ w * y ^ w) * x ^ ℓ)
      (x ^ 3 * y * (x * y - 2) /
        ((x ^ 2 * y - 2) * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8))) ∧
      ∑' ℓ, (∑' w, oneSidedSquareProbLW ℓ w * y ^ w) * x ^ ℓ =
        x ^ 3 * y * (x * y - 2) /
          ((x ^ 2 * y - 2) * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8)) := by
  have hb := oneSided_abs_bound hx hy
  have hs := (oneSided_bivariate_hasSum_of hb.1 hb.2.1 hb.2.2).2
  exact ⟨hs, hs.tsum_eq⟩

/-- Ordinary generating function `L*_∞(x, 1)` for the trapping length of an unbiased GSAW on `L*_∞`,
valid for `|x| ≤ 105 / 100`. -/
theorem oneSidedSquare_length_ogf {x : ℝ} (hx : |x| ≤ 105 / 100) :
    HasSum (fun ℓ ↦ oneSidedSquareProbL ℓ * x ^ ℓ)
      (x ^ 3 * (x - 2) / ((x ^ 2 - 2) * (x ^ 3 - 4 * x ^ 2 - 4 * x + 8))) ∧
      ∑' ℓ, oneSidedSquareProbL ℓ * x ^ ℓ =
        x ^ 3 * (x - 2) / ((x ^ 2 - 2) * (x ^ 3 - 4 * x ^ 2 - 4 * x + 8)) := by
  have h := (oneSidedSquare_bivariate_ogf hx (by norm_num : |(1 : ℝ)| ≤ 105 / 100)).1
  have h' : HasSum (fun ℓ ↦ oneSidedSquareProbL ℓ * x ^ ℓ)
      (x ^ 3 * (x - 2) / ((x ^ 2 - 2) * (x ^ 3 - 4 * x ^ 2 - 4 * x + 8))) := by
    refine h.congr_fun (fun ℓ ↦ ?_) |>.trans_eq (by ring)
    rw [tsum_width_eq_sum_range oneSidedSquareProbLW
      (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) 1 ℓ]
    simp_rw [one_pow, mul_one, ← oneSidedSquareProbL_eq_sum_LW]
  exact ⟨h', h'.tsum_eq⟩

/-- Ordinary generating function `L*_∞(1, y)` for the trapping width of an unbiased GSAW on `L*_∞`,
valid for `|y| ≤ 11 / 10`. -/
theorem oneSidedSquare_width_ogf {y : ℝ} (hy : |y| ≤ 11 / 10) :
    HasSum (fun w ↦ oneSidedSquareProbW w * y ^ w)
      (y * (y - 2) / ((y - 2) * (y ^ 2 - 8 * y + 8))) ∧
      ∑' w, oneSidedSquareProbW w * y ^ w =
        y * (y - 2) / ((y - 2) * (y ^ 2 - 8 * y + 8)) := by
  have hb := oneSided_width_abs_bound hy
  obtain ⟨habs, hsum⟩ := oneSided_bivariate_hasSum_of hb.1 hb.2.1 hb.2.2
  have hsum' : HasSum (fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), oneSidedSquareProbLW ℓ w * y ^ w)
      (y * (y - 2) / ((y - 2) * (y ^ 2 - 8 * y + 8))) := by
    refine hsum.congr_fun (fun ℓ ↦ ?_) |>.trans_eq ?_
    · rw [tsum_width_eq_sum_range oneSidedSquareProbLW
        (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) y ℓ, one_pow, mul_one]
    · simp only [one_pow, one_mul, mul_one]; ring
  obtain ⟨hw_sum, hw_tsum⟩ := hasSum_width_ogf_of_bivariate oneSidedSquareProbLW_nonneg
    (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) (by simpa using habs) hsum'
  simp_rw [oneSidedSquareProbLW_def, ← biasedOneSidedProbW_def, ← oneSidedSquareProbW_def]
    at hw_sum hw_tsum
  exact ⟨hw_tsum ▸ hw_sum.hasSum, hw_tsum⟩

private lemma oneSidedSquare_length_moments :
    (∑' ℓ, oneSidedSquareProbL ℓ = 1) ∧
      (∑' ℓ : ℕ, (ℓ : ℝ) * oneSidedSquareProbL ℓ = 13) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) - 13) ^ 2 * oneSidedSquareProbL ℓ = 98) := by
  let A : ℝ[X] := X ^ 3 * (X - C 2)
  let B : ℝ[X] := (X ^ 2 - C 2) * (X ^ 3 - C 4 * X ^ 2 - C 4 * X + C 8)
  have hM := moments_of_poly_ogf A B (r := 105 / 100) (ε := 5 / 100) (by norm_num) (by norm_num)
    oneSidedSquareProbL_nonneg (oneSidedSquare_length_ogf (by norm_num)).1.summable
    (by simp [B]; norm_num) (by simp [A, B]; norm_num) fun x hx ↦ by
      rw [(oneSidedSquare_length_ogf (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2]
      simp [A, B]
  dsimp only at hM
  have hμ : (A.derivative.eval 1 - B.derivative.eval 1) / B.eval 1 = 13 := by
    simp [A, B]; norm_num
  have hσ2 : (A.derivative.derivative.eval 1 - B.derivative.derivative.eval 1 -
      2 * 13 * B.derivative.eval 1) / B.eval 1 + 13 - 13 ^ 2 = 98 := by
    simp [A, B]; norm_num
  rw [hμ] at hM; rw [hσ2] at hM; exact hM

private lemma oneSidedSquare_width_moments :
    (∑' w, oneSidedSquareProbW w = 1) ∧
      (∑' w : ℕ, (w : ℝ) * oneSidedSquareProbW w = 7) ∧
      (∑' w : ℕ, ((w : ℝ) - 7) ^ 2 * oneSidedSquareProbW w = 40) := by
  let A : ℝ[X] := X * (X - C 2)
  let B : ℝ[X] := (X - C 2) * (X ^ 2 - C 8 * X + C 8)
  have hM := moments_of_poly_ogf A B (r := 11 / 10) (ε := 1 / 10) (by norm_num) (by norm_num)
    oneSidedSquareProbW_nonneg (oneSidedSquare_width_ogf (by norm_num)).1.summable
    (by simp [B]; norm_num) (by simp [A, B]) fun y hy ↦ by
      rw [(oneSidedSquare_width_ogf (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2]
      simp [A, B]
  dsimp only at hM
  have hμ : (A.derivative.eval 1 - B.derivative.eval 1) / B.eval 1 = 7 := by
    simp [A, B]; norm_num
  have hσ2 : (A.derivative.derivative.eval 1 - B.derivative.derivative.eval 1 -
      2 * 7 * B.derivative.eval 1) / B.eval 1 + 7 - 7 ^ 2 = 40 := by
    simp [A, B]; norm_num
  rw [hμ] at hM; rw [hσ2] at hM; exact hM

/-- An unbiased GSAW on the one-sided square ladder `L*_∞` terminates with probability `1`. -/
theorem oneSidedSquare_terminates_prob_one : ∑' ℓ, oneSidedSquareProbL ℓ = 1 :=
  oneSidedSquare_length_moments.1

/-- The expected trapping length of an unbiased GSAW on `L*_∞` is `13`. -/
theorem oneSidedSquare_expected_length : ∑' ℓ : ℕ, (ℓ : ℝ) * oneSidedSquareProbL ℓ = 13 :=
  oneSidedSquare_length_moments.2.1

/-- The variance of the trapping length of an unbiased GSAW on `L*_∞` is `98`. -/
theorem oneSidedSquare_variance_length :
    ∑' ℓ : ℕ, ((ℓ : ℝ) - 13) ^ 2 * oneSidedSquareProbL ℓ = 98 :=
  oneSidedSquare_length_moments.2.2

/-- The expected trapping width of an unbiased GSAW on `L*_∞` is `7`. -/
theorem oneSidedSquare_expected_width : ∑' w : ℕ, (w : ℝ) * oneSidedSquareProbW w = 7 :=
  oneSidedSquare_width_moments.2.1

/-- The variance of the trapping width of an unbiased GSAW on `L*_∞` is `40`. -/
theorem oneSidedSquare_variance_width :
    ∑' w : ℕ, ((w : ℝ) - 7) ^ 2 * oneSidedSquareProbW w = 40 :=
  oneSidedSquare_width_moments.2.2

/-! ### 3. Double-Sided Square Ladder `L_∞`: OGFs, Termination, Moments, and Errata -/

private lemma twoSided_bivariate_hasSum_of {x y : ℝ}
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2)
    (ht : |x| ^ 2 * |y| / 2 + |x| ^ 3 * |y| ^ 2 / (8 - 4 * (|x| * |y|)) < 1) :
    Summable (fun ℓ ↦ (∑ w ∈ Finset.range (ℓ + 1), twoSidedSquareProbLW ℓ w * |y| ^ w) *
      |x| ^ ℓ) ∧
      HasSum (fun ℓ ↦ (∑' w, twoSidedSquareProbLW ℓ w * y ^ w) * x ^ ℓ)
        (x ^ 5 * y ^ 2 * (4 - x ^ 3 * y ^ 2) /
          (3 * (x ^ 2 * y - 2) ^ 2 * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8))) := by
  obtain ⟨hp1_abs_r, hp1_has⟩ := oneSided_bivariate_hasSum_of hxy hx2y ht
  set kY : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range (i + 1), (twoSidedHookProb i j + twoSidedTwistProb i j) * y ^ j
  set kAbs : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range (i + 1), (twoSidedHookProb i j + twoSidedTwistProb i j) * |y| ^ j
  set p1Y : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 1), oneSidedSquareProbLW i j * y ^ j
  set p1Abs : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 1), oneSidedSquareProbLW i j * |y| ^ j
  set p2Y : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), twoSidedSquareProbLW ℓ w * y ^ w
  set p2Abs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), twoSidedSquareProbLW ℓ w * |y| ^ w
  have hx2y_abs : |(|x| ^ 2 * |y|)| < 2 := by
    rwa [abs_mul, abs_pow, abs_abs, abs_abs, ← abs_pow, ← abs_mul]
  have hxy_abs : |(|x| * |y|)| < 2 := by rwa [abs_mul, abs_abs, abs_abs, ← abs_mul]
  have hk_nonneg : ∀ i j, 0 ≤ twoSidedHookProb i j + twoSidedTwistProb i j := fun i j ↦ by
    rw [twoSidedHookProb_eq, twoSidedTwistProb_eq]; positivity
  have hk_zero : ∀ i j, i < j → twoSidedHookProb i j + twoSidedTwistProb i j = 0 := fun i j h ↦ by
    rw [twoSidedHookProb_eq_zero_of_lt h, twoSidedTwistProb_eq_zero_of_lt h, add_zero]
  have hk_abs_sum : Summable (fun i ↦ kAbs i * |x| ^ i) := by
    have hH := (hasSum_biasedDoubleHook one_pos hx2y_abs).summable
    have hT := (hasSum_biasedDoubleTwist one_pos hxy_abs).summable
    refine (hH.add hT).congr fun i ↦ ?_
    simp_rw [← twoSidedHookProb_def, ← twoSidedTwistProb_def,
      tsum_width_eq_sum_range twoSidedHookProb (fun _ _ h ↦ twoSidedHookProb_eq_zero_of_lt h) |y|
        i,
      tsum_width_eq_sum_range twoSidedTwistProb (fun _ _ h ↦ twoSidedTwistProb_eq_zero_of_lt h)
        |y| i]
    dsimp [kAbs]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hk_x : HasSum (fun i ↦ kY i * x ^ i)
      (2 * x ^ 2 * y / (6 - 3 * x ^ 2 * y) + x ^ 3 * y ^ 2 / (6 - 3 * x * y)) := by
    have hH := hasSum_biasedDoubleHook one_pos hx2y
    have hT := hasSum_biasedDoubleTwist one_pos hxy
    have h2a : 2 - x ^ 2 * y ≠ 0 := by have := (abs_lt.mp hx2y).2; linarith
    have h2b : 2 - x * y ≠ 0 := by have := (abs_lt.mp hxy).2; linarith
    have h6a : 6 - 3 * x ^ 2 * y ≠ 0 := by have := (abs_lt.mp hx2y).2; linarith
    have h6b : 6 - 3 * x * y ≠ 0 := by have := (abs_lt.mp hxy).2; linarith
    have hd0 : (3 : ℝ) * (1 + 1) * (2 - x ^ 2 * y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) h2a
    have hd1 : (3 : ℝ) * (3 * (1 + 1) * (2 - x ^ 2 * y)) ≠ 0 := mul_ne_zero (by norm_num) hd0
    have hd2 : (3 : ℝ) * (1 + 1) * (2 - x * y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) h2b
    have heq1 : x ^ 2 * y / 3 + 2 * 1 * x ^ 4 * y ^ 2 / (3 * (1 + 1) * (2 - x ^ 2 * y)) =
        2 * x ^ 2 * y / (6 - 3 * x ^ 2 * y) := by
      rw [div_add_div _ _ (by norm_num : (3 : ℝ) ≠ 0) hd0, div_eq_div_iff hd1 h6a]; ring
    have heq2 : 2 * x ^ 3 * y ^ 2 / (3 * (1 + 1) * (2 - x * y)) =
        x ^ 3 * y ^ 2 / (6 - 3 * x * y) := by
      rw [div_eq_div_iff hd2 h6b]; ring
    exact (heq1 ▸ heq2 ▸ (hH.add hT)).congr_fun fun i ↦ by
      simp_rw [← twoSidedHookProb_def, ← twoSidedTwistProb_def,
        tsum_width_eq_sum_range twoSidedHookProb (fun _ _ h ↦ twoSidedHookProb_eq_zero_of_lt h) y
          i,
        tsum_width_eq_sum_range twoSidedTwistProb (fun _ _ h ↦ twoSidedTwistProb_eq_zero_of_lt h)
          y i]
      dsimp [kY]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hk_abs : Summable (fun i ↦ |kY i| * |x| ^ i) :=
    hk_abs_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hk_nonneg i j), abs_pow])) (by positivity)
  have hp1_abs : Summable (fun i ↦ |p1Y i| * |x| ^ i) :=
    hp1_abs_r.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (oneSidedSquareProbLW_nonneg i j), abs_pow])) (by positivity)
  have hconv_abs : ∀ ℓ, p2Abs ℓ = ∑ i ∈ Finset.range (ℓ + 1), kAbs i * p1Abs (ℓ - i) := fun ℓ ↦ by
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), twoSidedSquareProbLW ℓ w * |y| ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
          (twoSidedHookProb i j + twoSidedTwistProb i j) *
            oneSidedSquareProbLW (ℓ - i) (w - j)) * |y| ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * |y| ^ w) (twoSidedSquareProbLW_rec ℓ w)
    simpa only [p2Abs, kAbs, p1Abs, sum_range_bivariate_conv _ oneSidedSquareProbLW hk_zero
      (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) |y| ℓ] using hsum
  have hconv_y : ∀ ℓ, p2Y ℓ = ∑ i ∈ Finset.range (ℓ + 1), kY i * p1Y (ℓ - i) := fun ℓ ↦ by
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), twoSidedSquareProbLW ℓ w * y ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
          (twoSidedHookProb i j + twoSidedTwistProb i j) *
            oneSidedSquareProbLW (ℓ - i) (w - j)) * y ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * y ^ w) (twoSidedSquareProbLW_rec ℓ w)
    simpa only [p2Y, kY, p1Y, sum_range_bivariate_conv _ oneSidedSquareProbLW hk_zero
      (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) y ℓ] using hsum
  have hp2_r : Summable (fun ℓ ↦ p2Abs ℓ * |x| ^ ℓ) :=
    (hasSum_cauchy_mul (a := kAbs) (b := p1Abs) (x := |x|)
      (hk_abs_sum.congr fun i ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hk_nonneg i j) (by positivity)),
          abs_abs])
      (hp1_abs_r.congr fun i ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (oneSidedSquareProbLW_nonneg i j) (by positivity)), abs_abs])).summable.congr
      fun ℓ ↦ by rw [hconv_abs ℓ]
  refine ⟨hp2_r, ?_⟩
  have hprod := (hasSum_cauchy_mul hk_abs hp1_abs).congr_fun fun ℓ ↦ by rw [← hconv_y ℓ]
  rw [hk_x.tsum_eq] at hprod
  have hp1_tsum : ∑' i, p1Y i * x ^ i = x ^ 3 * y * (x * y - 2) /
      ((x ^ 2 * y - 2) * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8)) := by
    rw [← hp1_has.tsum_eq]
    exact tsum_congr fun i ↦ congrArg (· * x ^ i)
      (tsum_width_eq_sum_range oneSidedSquareProbLW
        (fun _ _ h ↦ oneSidedSquareProbLW_eq_zero_of_lt h) y i).symm
  rw [hp1_tsum] at hprod
  have hval : (2 * x ^ 2 * y / (6 - 3 * x ^ 2 * y) + x ^ 3 * y ^ 2 / (6 - 3 * x * y)) *
      (x ^ 3 * y * (x * y - 2) /
        ((x ^ 2 * y - 2) * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8))) =
      x ^ 5 * y ^ 2 * (4 - x ^ 3 * y ^ 2) /
        (3 * (x ^ 2 * y - 2) ^ 2 * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8)) := by
    have h6a : 6 - 3 * x ^ 2 * y ≠ 0 := by linarith [(abs_lt.mp hx2y).2]
    have h6b : 6 - 3 * x * y ≠ 0 := by linarith [(abs_lt.mp hxy).2]
    have h2a : x ^ 2 * y - 2 ≠ 0 := by linarith [(abs_lt.mp hx2y).2]
    have h2b : x * y - 2 ≠ 0 := by linarith [(abs_lt.mp hxy).2]
    have hcub : x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8 ≠ 0 := by
      have h1T : |x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y)| < 1 := by
        have h1 : |x ^ 2 * y / 2| ≤ |x| ^ 2 * |y| / 2 := by
          rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : |x ^ 3 * y ^ 2 / (8 - 4 * x * y)| ≤
            |x| ^ 3 * |y| ^ 2 / (8 - 4 * (|x| * |y|)) := by
          rw [abs_div, abs_mul, abs_pow, abs_pow]
          have hden_le : 8 - 4 * (|x| * |y|) ≤ |8 - 4 * x * y| := by
            have := (abs_lt.mp hxy).2
            rw [abs_of_pos (show 0 < 8 - 4 * x * y by linarith)]
            have hle : x * y ≤ |x| * |y| := by
              rw [← abs_mul]; exact le_abs_self (x * y)
            linarith
          exact div_le_div₀ (by positivity) le_rfl (by linarith [(abs_lt.mp hxy_abs).2]) hden_le
        exact (abs_add_le _ _).trans_lt (by linarith)
      intro h0
      have hden8 : 8 - 4 * x * y ≠ 0 := by linarith [(abs_lt.mp hxy).2]
      have hdiff : x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y) = 1 := by
        rw [div_add_div _ _ two_ne_zero hden8, div_eq_one_iff_eq (mul_ne_zero two_ne_zero hden8)]
        linear_combination -2 * h0
      linarith [abs_lt.mp h1T]
    have h6a' : 6 - 3 * x ^ 2 * y = (-3) * (x ^ 2 * y - 2) := by ring
    have h6b' : 6 - 3 * x * y = (-3) * (x * y - 2) := by ring
    rw [h6a', h6b', div_add_div _ _ (mul_ne_zero (by norm_num) h2a) (mul_ne_zero (by norm_num) h2b),
      div_mul_div_comm, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2a) (mul_ne_zero (by norm_num) h2b))
          (mul_ne_zero h2a hcub))
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2a)) hcub)]
    ring
  rw [hval] at hprod
  exact hprod.congr_fun fun ℓ ↦ congrArg (· * x ^ ℓ)
    (tsum_width_eq_sum_range twoSidedSquareProbLW
      (fun _ _ h ↦ twoSidedSquareProbLW_eq_zero_of_lt h) y ℓ)

/-- True bivariate ordinary generating function `L_∞(x, y)` for an unbiased GSAW on `L_∞`, valid on
`|x| ≤ 105 / 100`, `|y| ≤ 105 / 100`. -/
theorem twoSidedSquare_bivariate_ogf {x y : ℝ} (hx : |x| ≤ 105 / 100) (hy : |y| ≤ 105 / 100) :
    HasSum (fun ℓ ↦ (∑' w, twoSidedSquareProbLW ℓ w * y ^ w) * x ^ ℓ)
      (x ^ 5 * y ^ 2 * (4 - x ^ 3 * y ^ 2) /
        (3 * (x ^ 2 * y - 2) ^ 2 * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8))) ∧
      ∑' ℓ, (∑' w, twoSidedSquareProbLW ℓ w * y ^ w) * x ^ ℓ =
        x ^ 5 * y ^ 2 * (4 - x ^ 3 * y ^ 2) /
          (3 * (x ^ 2 * y - 2) ^ 2 * (x ^ 3 * y ^ 2 - 4 * x ^ 2 * y - 4 * x * y + 8)) := by
  have hb := oneSided_abs_bound hx hy
  have hs := (twoSided_bivariate_hasSum_of hb.1 hb.2.1 hb.2.2).2
  exact ⟨hs, hs.tsum_eq⟩

/-- Ordinary generating function `L_∞(x, 1)` for the trapping length of an unbiased GSAW on `L_∞`,
valid for `|x| ≤ 105 / 100`. -/
theorem twoSidedSquare_length_ogf {x : ℝ} (hx : |x| ≤ 105 / 100) :
    HasSum (fun ℓ ↦ twoSidedSquareProbL ℓ * x ^ ℓ)
      (x ^ 5 * (4 - x ^ 3) / (3 * (x ^ 2 - 2) ^ 2 * (x ^ 3 - 4 * x ^ 2 - 4 * x + 8))) ∧
      ∑' ℓ, twoSidedSquareProbL ℓ * x ^ ℓ =
        x ^ 5 * (4 - x ^ 3) / (3 * (x ^ 2 - 2) ^ 2 * (x ^ 3 - 4 * x ^ 2 - 4 * x + 8)) := by
  have h := (twoSidedSquare_bivariate_ogf hx (by norm_num : |(1 : ℝ)| ≤ 105 / 100)).1
  have h' : HasSum (fun ℓ ↦ twoSidedSquareProbL ℓ * x ^ ℓ)
      (x ^ 5 * (4 - x ^ 3) / (3 * (x ^ 2 - 2) ^ 2 * (x ^ 3 - 4 * x ^ 2 - 4 * x + 8))) := by
    refine h.congr_fun (fun ℓ ↦ ?_) |>.trans_eq (by ring)
    rw [tsum_width_eq_sum_range twoSidedSquareProbLW
      (fun _ _ h ↦ twoSidedSquareProbLW_eq_zero_of_lt h) 1 ℓ]
    simp_rw [one_pow, mul_one, ← twoSidedSquareProbL_eq_sum_LW]
  exact ⟨h', h'.tsum_eq⟩

/-- True ordinary generating function `L_∞(1, y)` for the trapping width of an unbiased GSAW on
`L_∞`, valid for `|y| ≤ 11 / 10`. -/
theorem twoSidedSquare_width_ogf {y : ℝ} (hy : |y| ≤ 11 / 10) :
    HasSum (fun w ↦ twoSidedSquareProbW w * y ^ w)
      (y ^ 2 * (4 - y ^ 2) / (3 * (y - 2) ^ 2 * (y ^ 2 - 8 * y + 8))) ∧
      ∑' w, twoSidedSquareProbW w * y ^ w =
        y ^ 2 * (4 - y ^ 2) / (3 * (y - 2) ^ 2 * (y ^ 2 - 8 * y + 8)) := by
  have hb := oneSided_width_abs_bound hy
  obtain ⟨habs, hsum⟩ := twoSided_bivariate_hasSum_of hb.1 hb.2.1 hb.2.2
  have hsum' : HasSum (fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), twoSidedSquareProbLW ℓ w * y ^ w)
      (y ^ 2 * (4 - y ^ 2) / (3 * (y - 2) ^ 2 * (y ^ 2 - 8 * y + 8))) := by
    refine hsum.congr_fun (fun ℓ ↦ ?_) |>.trans_eq ?_
    · rw [tsum_width_eq_sum_range twoSidedSquareProbLW
        (fun _ _ h ↦ twoSidedSquareProbLW_eq_zero_of_lt h) y ℓ, one_pow, mul_one]
    · simp only [one_pow, one_mul, mul_one]; ring
  obtain ⟨hw_sum, hw_tsum⟩ := hasSum_width_ogf_of_bivariate twoSidedSquareProbLW_nonneg
    (fun _ _ h ↦ twoSidedSquareProbLW_eq_zero_of_lt h) (by simpa using habs) hsum'
  simp_rw [twoSidedSquareProbLW_def, ← biasedDoubleProbW_def, ← twoSidedSquareProbW_def]
    at hw_sum hw_tsum
  exact ⟨hw_tsum ▸ hw_sum.hasSum, hw_tsum⟩

private lemma twoSidedSquare_length_moments :
    (∑' ℓ, twoSidedSquareProbL ℓ = 1) ∧
      (∑' ℓ : ℕ, (ℓ : ℝ) * twoSidedSquareProbL ℓ = 17) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) - 17) ^ 2 * twoSidedSquareProbL ℓ = 104) := by
  let A : ℝ[X] := X ^ 5 * (C 4 - X ^ 3)
  let B : ℝ[X] := C 3 * ((X ^ 2 - C 2) * (X ^ 2 - C 2)) *
    (X ^ 3 - C 4 * X ^ 2 - C 4 * X + C 8)
  have hM := moments_of_poly_ogf A B (r := 105 / 100) (ε := 5 / 100) (by norm_num) (by norm_num)
    twoSidedSquareProbL_nonneg (twoSidedSquare_length_ogf (by norm_num)).1.summable
    (by simp [B]; norm_num) (by simp [A, B]; norm_num) fun x hx ↦ by
      rw [(twoSidedSquare_length_ogf (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2]
      simp [A, B]; ring
  dsimp only at hM
  have hμ : (A.derivative.eval 1 - B.derivative.eval 1) / B.eval 1 = 17 := by
    simp [A, B]; norm_num
  have hσ2 : (A.derivative.derivative.eval 1 - B.derivative.derivative.eval 1 -
      2 * 17 * B.derivative.eval 1) / B.eval 1 + 17 - 17 ^ 2 = 104 := by
    simp [A, B]; norm_num
  rw [hμ] at hM; rw [hσ2] at hM; exact hM

private lemma twoSidedSquare_width_moments :
    (∑' w, twoSidedSquareProbW w = 1) ∧
      (∑' w : ℕ, (w : ℝ) * twoSidedSquareProbW w = 28 / 3) ∧
      (∑' w : ℕ, ((w : ℝ) - 28 / 3) ^ 2 * twoSidedSquareProbW w = 380 / 9) := by
  let A : ℝ[X] := X ^ 2 * (C 4 - X ^ 2)
  let B : ℝ[X] := C 3 * ((X - C 2) * (X - C 2)) * (X ^ 2 - C 8 * X + C 8)
  have hM := moments_of_poly_ogf A B (r := 11 / 10) (ε := 1 / 10) (by norm_num) (by norm_num)
    twoSidedSquareProbW_nonneg (twoSidedSquare_width_ogf (by norm_num)).1.summable
    (by simp [B]; norm_num) (by simp [A, B]; norm_num) fun y hy ↦ by
      rw [(twoSidedSquare_width_ogf (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2]
      simp [A, B]; ring
  dsimp only at hM
  have hμ : (A.derivative.eval 1 - B.derivative.eval 1) / B.eval 1 = 28 / 3 := by
    simp [A, B]; norm_num
  have hσ2 : (A.derivative.derivative.eval 1 - B.derivative.derivative.eval 1 -
      2 * (28 / 3) * B.derivative.eval 1) / B.eval 1 + 28 / 3 - (28 / 3) ^ 2 = 380 / 9 := by
    simp [A, B]; norm_num
  rw [hμ] at hM; rw [hσ2] at hM; exact hM

/-- An unbiased GSAW on the double-sided square ladder `L_∞` terminates with probability `1`. -/
theorem twoSidedSquare_terminates_prob_one : ∑' ℓ, twoSidedSquareProbL ℓ = 1 :=
  twoSidedSquare_length_moments.1

/-- The expected trapping length of an unbiased GSAW on `L_∞` is `17`. -/
theorem twoSidedSquare_expected_length : ∑' ℓ : ℕ, (ℓ : ℝ) * twoSidedSquareProbL ℓ = 17 :=
  twoSidedSquare_length_moments.2.1

/-- The variance of the trapping length of an unbiased GSAW on `L_∞` is `104`. -/
theorem twoSidedSquare_variance_length :
    ∑' ℓ : ℕ, ((ℓ : ℝ) - 17) ^ 2 * twoSidedSquareProbL ℓ = 104 :=
  twoSidedSquare_length_moments.2.2

/-- The expected trapping width of an unbiased GSAW on `L_∞` is `28 / 3`. -/
theorem twoSidedSquare_expected_width : ∑' w : ℕ, (w : ℝ) * twoSidedSquareProbW w = 28 / 3 :=
  twoSidedSquare_width_moments.2.1

/-- The true variance of the trapping width of an unbiased GSAW on `L_∞` is `380 / 9`. -/
theorem twoSidedSquare_variance_width :
    ∑' w : ℕ, ((w : ℝ) - 28 / 3) ^ 2 * twoSidedSquareProbW w = 380 / 9 :=
  twoSidedSquare_width_moments.2.2

/-- Initial double-sided square-ladder trapping-length probabilities `P_0, …, P_7`:
`0, 0, 0, 0, 0, 1/24, 1/48, 7/96`. -/
theorem twoSidedSquareProbL_init :
    twoSidedSquareProbL 0 = 0 ∧ twoSidedSquareProbL 1 = 0 ∧ twoSidedSquareProbL 2 = 0 ∧
      twoSidedSquareProbL 3 = 0 ∧ twoSidedSquareProbL 4 = 0 ∧
      twoSidedSquareProbL 5 = 1 / 24 ∧ twoSidedSquareProbL 6 = 1 / 48 ∧
      twoSidedSquareProbL 7 = 7 / 96 := by
  have h1 := fun ℓ w ↦ by
    have h := oneSidedSquareProbLW_rec ℓ w
    simp only [oneSidedHookProb_eq, oneSidedTwistProb_eq] at h; exact h
  have h1_0 : ∀ w, oneSidedSquareProbLW 0 w = 0 := fun w ↦ by rw [h1 0 w]; simp
  have h1_1 : ∀ w, oneSidedSquareProbLW 1 w = 0 := fun w ↦ by
    rw [h1 1 w]; simp [Finset.sum_range_succ, h1_0]
  have h1_2 : ∀ w, oneSidedSquareProbLW 2 w = 0 := fun w ↦ by
    rw [h1 2 w]; simp [Finset.sum_range_succ, h1_0, h1_1]
  have h1_3 : ∀ w, oneSidedSquareProbLW 3 w = if w = 1 then 1 / 8 else 0 := fun w ↦ by
    rcases w with _ | _ | _ | _ | w
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_1]; norm_num
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_0, h1_1]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_0, h1_1]; simp
    · rw [oneSidedSquareProbLW_eq_zero_of_lt (by omega), ite_eq_right_iff.mpr fun _ ↦ by omega]
  have h1_4 : ∀ w, oneSidedSquareProbLW 4 w = 0 := fun w ↦ by
    rcases w with _ | _ | _ | _ | _ | w
    · rw [h1]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_2]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_1, h1_2]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_0, h1_1, h1_2]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_0, h1_1, h1_2]; simp
    · exact oneSidedSquareProbLW_eq_zero_of_lt (by omega)
  have h1_5 : ∀ w, oneSidedSquareProbLW 5 w = if w = 2 then 1 / 8 else 0 := fun w ↦ by
    rcases w with _ | _ | _ | _ | _ | _ | w
    · rw [h1]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_3]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_2, h1_3]; norm_num
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_1, h1_2, h1_3]; simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_0, h1_1, h1_2, h1_3]
      simp
    · rw [h1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1_0, h1_1, h1_2, h1_3]
      simp
    · rw [oneSidedSquareProbLW_eq_zero_of_lt (by omega), ite_eq_right_iff.mpr fun _ ↦ by omega]
  have h2 := fun ℓ ↦ by
    have hr := twoSidedSquareProbL_eq_sum_LW ℓ
    simp_rw [twoSidedSquareProbLW_rec, twoSidedHookProb_eq, twoSidedTwistProb_eq] at hr
    exact hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h1_0, h1_1, h1_2,
      h1_3, h1_4, h1_5] <;> norm_num

/-- Erratum counterexample: the literal printed bivariate OGF numerator `4 - x^3 y` (Section 2.2.3,
line 820) differs from `twoSidedSquare_bivariate_ogf` at `(x, y) = (1, 1 / 2)`. -/
theorem twoSidedSquare_bivariate_ogf_printed_ne :
    ∑' ℓ, (∑' w, twoSidedSquareProbLW ℓ w * (1 / 2 : ℝ) ^ w) * (1 : ℝ) ^ ℓ ≠
      ((1 : ℝ) ^ 5 * (1 / 2) ^ 2 * (4 - 1 ^ 3 * (1 / 2))) /
        (3 * (1 ^ 2 * (1 / 2) - 2) ^ 2 *
          (1 ^ 3 * (1 / 2) ^ 2 - 4 * 1 ^ 2 * (1 / 2) - 4 * 1 * (1 / 2) + 8)) := by
  rw [(twoSidedSquare_bivariate_ogf (by norm_num) (by norm_num)).2]; norm_num

/-- Erratum counterexample: the literal printed width OGF numerator `4 - y` (Section 2.2.3,
line 848) differs from `twoSidedSquare_width_ogf` at `y = 1 / 2`. -/
theorem twoSidedSquare_width_ogf_printed_ne :
    ∑' w, twoSidedSquareProbW w * (1 / 2 : ℝ) ^ w ≠
      ((1 / 2 : ℝ) ^ 2 * (4 - 1 / 2)) /
        (3 * ((1 / 2 : ℝ) - 2) ^ 2 * ((1 / 2 : ℝ) ^ 2 - 8 * (1 / 2) + 8)) := by
  rw [(twoSidedSquare_width_ogf (by norm_num)).2]; norm_num

/-- Erratum counterexample: the printed width variance `740 / 9` (Section 2.2.3, line 868)
differs from the true width variance `380 / 9` (`twoSidedSquare_variance_width`). -/
theorem twoSidedSquare_variance_width_ne_printed :
    ∑' w : ℕ, ((w : ℝ) - 28 / 3) ^ 2 * twoSidedSquareProbW w ≠ 740 / 9 := by
  rw [twoSidedSquare_variance_width]; norm_num

end Papers.arxiv_2207_00539
