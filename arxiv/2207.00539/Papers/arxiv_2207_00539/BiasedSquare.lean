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
# Biased Nearest-Neighbor Self-Attraction GSAWs on Square Ladders

Exact bivariate, length, and width ordinary generating functions, almost-sure termination, and
all twelve exact rational expected-value and variance formulas for biased nearest-neighbor
self-attraction growing self-avoiding walks (`C > 0`) on `\underline{L}*_∞`, `L*_∞`, and `L_∞`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_00539.biasedSquareQuartic`: quartic denominator polynomial `P_C(x)` of
  `1 - \underline{T}^*(x, 1; C)`.
* `Papers.arxiv_2207_00539.biasedUnder_bivariate_ogf`,
  `Papers.arxiv_2207_00539.biasedOneSided_bivariate_ogf`,
  `Papers.arxiv_2207_00539.biasedDouble_bivariate_ogf`:
  exact bivariate generating functions on `\underline{L}*_∞`, `L*_∞`, and `L_∞`.
* `Papers.arxiv_2207_00539.biasedUnder_terminates_prob_one`,
  `Papers.arxiv_2207_00539.biasedOneSided_terminates_prob_one`,
  `Papers.arxiv_2207_00539.biasedDouble_terminates_prob_one`:
  termination with probability `1` for every `C > 0`.
* `Papers.arxiv_2207_00539.biasedOneSided_expected_length`,
  `Papers.arxiv_2207_00539.biasedOneSided_variance_length`,
  `Papers.arxiv_2207_00539.biasedOneSided_expected_width`,
  `Papers.arxiv_2207_00539.biasedOneSided_variance_width`,
  `Papers.arxiv_2207_00539.biasedUnder_expected_length`,
  `Papers.arxiv_2207_00539.biasedUnder_variance_length`,
  `Papers.arxiv_2207_00539.biasedUnder_expected_width`,
  `Papers.arxiv_2207_00539.biasedUnder_variance_width`,
  `Papers.arxiv_2207_00539.biasedDouble_expected_length`,
  `Papers.arxiv_2207_00539.biasedDouble_variance_length`,
  `Papers.arxiv_2207_00539.biasedDouble_expected_width`,
  `Papers.arxiv_2207_00539.biasedDouble_variance_width`:
  exact rational formulas for means and variances of trapping length and width (`C > 0`).

## Source correspondence

Corresponds to Sections 2.4.3–2.4.4 (`arXiv:2207.00539v1`, lines 1613–1754) of Klotz and
Sullivan.

## Formalization Notes

None in Sections 2.4.3–2.4.4 (see `SquarePrecursors.lean` regarding the Section 2.4.2 proof
display at line 1600).
-/

public section

namespace Papers.arxiv_2207_00539

open Finset Polynomial Set Topology
open scoped BigOperators

/-! ### 1. Basic Nonnegativity, Support, and Closed-Form Rational Helpers -/

lemma biasedOneSidedProbLW_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedOneSidedProbLW C ℓ w := by
  rw [biasedOneSidedProbLW_def]
  exact trappedProbLW_nonneg oneSidedSquareLadder hC ∅ (0, 0) oneSidedSquareXCoord ℓ w

lemma biasedOneSidedProbL_nonneg {C : ℝ} (hC : 0 < C) (ℓ : ℕ) :
    0 ≤ biasedOneSidedProbL C ℓ := by
  rw [biasedOneSidedProbL_def]
  exact trappedProb_nonneg oneSidedSquareLadder hC ∅ (0, 0) ℓ

lemma biasedUnderProbLW_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedUnderProbLW C ℓ w := by
  rw [biasedUnderProbLW_def]
  exact trappedProbLW_nonneg oneSidedSquareLadder hC biasedWall (0, 1) oneSidedSquareXCoord ℓ w

lemma biasedUnderProbL_nonneg {C : ℝ} (hC : 0 < C) (ℓ : ℕ) :
    0 ≤ biasedUnderProbL C ℓ := by
  rw [biasedUnderProbL_def]
  exact trappedProb_nonneg oneSidedSquareLadder hC biasedWall (0, 1) ℓ

lemma biasedDoubleProbLW_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedDoubleProbLW C ℓ w := by
  rw [biasedDoubleProbLW_def]
  exact trappedProbLW_nonneg twoSidedSquareLadder hC ∅ (0, 0) twoSidedSquareXCoord ℓ w

lemma biasedDoubleProbL_nonneg {C : ℝ} (hC : 0 < C) (ℓ : ℕ) :
    0 ≤ biasedDoubleProbL C ℓ := by
  rw [biasedDoubleProbL_def]
  exact trappedProb_nonneg twoSidedSquareLadder hC ∅ (0, 0) ℓ

lemma biasedOneSidedProbLW_eq_zero_of_lt {C : ℝ} {ℓ w : ℕ} (hlt : ℓ < w) :
    biasedOneSidedProbLW C ℓ w = 0 := by
  rw [biasedOneSidedProbLW_def]
  exact trappedProbLW_eq_zero_of_lt oneSidedSquareLadder oneSidedSquareXCoord_lipschitz hlt

lemma biasedUnderProbLW_eq_zero_of_lt {C : ℝ} {ℓ w : ℕ} (hlt : ℓ < w) :
    biasedUnderProbLW C ℓ w = 0 := by
  rw [biasedUnderProbLW_def]
  exact trappedProbLW_eq_zero_of_lt oneSidedSquareLadder oneSidedSquareXCoord_lipschitz hlt

lemma biasedDoubleProbLW_eq_zero_of_lt {C : ℝ} {ℓ w : ℕ} (hlt : ℓ < w) :
    biasedDoubleProbLW C ℓ w = 0 := by
  rw [biasedDoubleProbLW_def]
  exact trappedProbLW_eq_zero_of_lt twoSidedSquareLadder twoSidedSquareXCoord_lipschitz hlt

lemma biasedOneSidedProbL_eq_sum_LW (C : ℝ) (ℓ : ℕ) :
    biasedOneSidedProbL C ℓ = ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedProbLW C ℓ w := by
  rw [biasedOneSidedProbL_def]
  simpa only [biasedOneSidedProbLW_def] using
    (sum_trappedProbLW_eq_trappedProb oneSidedSquareLadder C ∅ (0, 0)
      oneSidedSquareXCoord_lipschitz ℓ).symm

lemma biasedUnderProbL_eq_sum_LW (C : ℝ) (ℓ : ℕ) :
    biasedUnderProbL C ℓ = ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w := by
  rw [biasedUnderProbL_def]
  simpa only [biasedUnderProbLW_def] using
    (sum_trappedProbLW_eq_trappedProb oneSidedSquareLadder C biasedWall (0, 1)
      oneSidedSquareXCoord_lipschitz ℓ).symm

lemma biasedDoubleProbL_eq_sum_LW (C : ℝ) (ℓ : ℕ) :
    biasedDoubleProbL C ℓ = ∑ w ∈ Finset.range (ℓ + 1), biasedDoubleProbLW C ℓ w := by
  rw [biasedDoubleProbL_def]
  simpa only [biasedDoubleProbLW_def] using
    (sum_trappedProbLW_eq_trappedProb twoSidedSquareLadder C ∅ (0, 0)
      twoSidedSquareXCoord_lipschitz ℓ).symm

lemma biasedOneSidedProbW_nonneg {C : ℝ} (hC : 0 < C) (w : ℕ) :
    0 ≤ biasedOneSidedProbW C w := by
  rw [biasedOneSidedProbW_def]
  exact tsum_nonneg fun ℓ ↦ biasedOneSidedProbLW_nonneg hC ℓ w

lemma biasedUnderProbW_nonneg {C : ℝ} (hC : 0 < C) (w : ℕ) :
    0 ≤ biasedUnderProbW C w := by
  rw [biasedUnderProbW_def]
  exact tsum_nonneg fun ℓ ↦ biasedUnderProbLW_nonneg hC ℓ w

lemma biasedDoubleProbW_nonneg {C : ℝ} (hC : 0 < C) (w : ℕ) :
    0 ≤ biasedDoubleProbW C w := by
  rw [biasedDoubleProbW_def]
  exact tsum_nonneg fun ℓ ↦ biasedDoubleProbLW_nonneg hC ℓ w

private lemma biasedOneSidedHookProb_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedOneSidedHookProb C ℓ w := by
  rw [biasedOneSidedHookProb_eq hC]; split_ifs <;> positivity

private lemma biasedOneSidedTwistProb_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedOneSidedTwistProb C ℓ w := by
  rw [biasedOneSidedTwistProb_eq hC]; split_ifs <;> positivity

private lemma biasedUnderHookProb_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedUnderHookProb C ℓ w := by
  rw [biasedUnderHookProb_eq hC]; split_ifs <;> positivity

private lemma biasedUnderTwistProb_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedUnderTwistProb C ℓ w := by
  rw [biasedUnderTwistProb_eq hC]; split_ifs <;> positivity

private lemma biasedDoubleHookProb_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedDoubleHookProb C ℓ w := by
  rw [biasedDoubleHookProb_eq hC]; split_ifs <;> positivity

private lemma biasedDoubleTwistProb_nonneg {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    0 ≤ biasedDoubleTwistProb C ℓ w := by
  rw [biasedDoubleTwistProb_eq hC]; split_ifs <;> positivity

private lemma biasedOneSidedHookProb_eq_zero_of_lt {C : ℝ} (hC : 0 < C) {ℓ w : ℕ}
    (hlt : ℓ < w) : biasedOneSidedHookProb C ℓ w = 0 := by
  rw [biasedOneSidedHookProb_eq hC]; split_ifs <;> first | rfl | omega

private lemma biasedOneSidedTwistProb_eq_zero_of_lt {C : ℝ} (hC : 0 < C) {ℓ w : ℕ}
    (hlt : ℓ < w) : biasedOneSidedTwistProb C ℓ w = 0 := by
  rw [biasedOneSidedTwistProb_eq hC]; split_ifs <;> first | rfl | omega

private lemma biasedUnderHookProb_eq_zero_of_lt {C : ℝ} (hC : 0 < C) {ℓ w : ℕ}
    (hlt : ℓ < w) : biasedUnderHookProb C ℓ w = 0 := by
  rw [biasedUnderHookProb_eq hC]; split_ifs <;> first | rfl | omega

private lemma biasedUnderTwistProb_eq_zero_of_lt {C : ℝ} (hC : 0 < C) {ℓ w : ℕ}
    (hlt : ℓ < w) : biasedUnderTwistProb C ℓ w = 0 := by
  rw [biasedUnderTwistProb_eq hC]; split_ifs <;> first | rfl | omega

private lemma biasedDoubleHookProb_eq_zero_of_lt {C : ℝ} (hC : 0 < C) {ℓ w : ℕ}
    (hlt : ℓ < w) : biasedDoubleHookProb C ℓ w = 0 := by
  rw [biasedDoubleHookProb_eq hC]; split_ifs <;> first | rfl | omega

private lemma biasedDoubleTwistProb_eq_zero_of_lt {C : ℝ} (hC : 0 < C) {ℓ w : ℕ}
    (hlt : ℓ < w) : biasedDoubleTwistProb C ℓ w = 0 := by
  rw [biasedDoubleTwistProb_eq hC]; split_ifs <;> first | rfl | omega

private lemma tsum_width_eq_sum_range (p : ℕ → ℕ → ℝ) (hzero : ∀ ℓ w, ℓ < w → p ℓ w = 0)
    (y : ℝ) (ℓ : ℕ) :
    ∑' w : ℕ, p ℓ w * y ^ w = ∑ w ∈ Finset.range (ℓ + 1), p ℓ w * y ^ w :=
  tsum_eq_sum fun w hw ↦ by
    have hlt : ℓ < w := by simp only [Finset.mem_range, not_lt] at hw; omega
    simp [hzero ℓ w hlt]

/-- Closed-form bivariate twist generating function `\underline{T}^*(x, y; C)` on
`\underline{L}*_∞`. -/
noncomputable def biasedUnderTwistOGF (C x y : ℝ) : ℝ :=
  C * x ^ 2 * y / (C + 1) + x ^ 3 * y ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) +
    x ^ 4 * y ^ 3 / (2 * (1 + C) ^ 2 * (2 - x * y))

theorem biasedUnderTwistOGF_def (C x y : ℝ) : biasedUnderTwistOGF C x y =
    C * x ^ 2 * y / (C + 1) + x ^ 3 * y ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) +
      x ^ 4 * y ^ 3 / (2 * (1 + C) ^ 2 * (2 - x * y)) := by rfl

/-- Closed-form bivariate hook generating function `\underline{H}^*(x, y; C)` on
`\underline{L}*_∞`. -/
noncomputable def biasedUnderHookOGF (C x y : ℝ) : ℝ :=
  C ^ 2 * x ^ 3 * y / (2 * (1 + C) * (1 + C ^ 2)) +
    C * x ^ 5 * y ^ 2 / (2 * (1 + C) ^ 2 * (2 - x ^ 2 * y))

theorem biasedUnderHookOGF_def (C x y : ℝ) : biasedUnderHookOGF C x y =
    C ^ 2 * x ^ 3 * y / (2 * (1 + C) * (1 + C ^ 2)) +
      C * x ^ 5 * y ^ 2 / (2 * (1 + C) ^ 2 * (2 - x ^ 2 * y)) := by rfl

/-- Quartic polynomial `P_C(x)` appearing in the denominator of `1 - \underline{T}^*(x, 1; C)`. -/
def biasedSquareQuartic (C x : ℝ) : ℝ :=
  (C ^ 2 - C) * x ^ 4 - 2 * (C ^ 4 + C ^ 3 + C ^ 2 - 1) * x ^ 3 +
    4 * C * (C ^ 3 + C ^ 2 + C + 1) * x ^ 2 + 2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (x - 2)

theorem biasedSquareQuartic_def (C x : ℝ) : biasedSquareQuartic C x =
    (C ^ 2 - C) * x ^ 4 - 2 * (C ^ 4 + C ^ 3 + C ^ 2 - 1) * x ^ 3 +
      4 * C * (C ^ 3 + C ^ 2 + C + 1) * x ^ 2 + 2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (x - 2) := by
  rfl

private lemma biasedUnderTwistOGF_at_one {C : ℝ} (hC : 0 < C) :
    1 - biasedUnderTwistOGF C 1 1 =
      C * (2 * C ^ 2 + C + 1) / (2 * (1 + C) ^ 2 * (1 + C ^ 2)) := by
  rw [biasedUnderTwistOGF_def]
  have h1 : C + 1 ≠ 0 := by linarith
  have h2 : 1 + C ≠ 0 := by linarith
  have h3 : 1 + C ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2, h3]; ring

private lemma biasedUnderTwistOGF_lt_one_at_one {C : ℝ} (hC : 0 < C) :
    biasedUnderTwistOGF C 1 1 < 1 := by
  have hpos : 0 < C * (2 * C ^ 2 + C + 1) / (2 * (1 + C) ^ 2 * (1 + C ^ 2)) := by positivity
  linarith [biasedUnderTwistOGF_at_one hC]

private lemma biasedUnderTwistOGF_mono {C x₁ x₂ y₁ y₂ : ℝ} (hC : 0 < C)
    (hx0 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy0 : 0 ≤ y₁) (hy : y₁ ≤ y₂) (h2 : x₂ * y₂ < 2) :
    biasedUnderTwistOGF C x₁ y₁ ≤ biasedUnderTwistOGF C x₂ y₂ := by
  have hx2 : 0 ≤ x₂ := hx0.trans hx
  have hy2 : 0 ≤ y₂ := hy0.trans hy
  have hden1 : 0 < 2 - x₂ * y₂ := by linarith
  have hden2 : 2 - x₂ * y₂ ≤ 2 - x₁ * y₁ := by nlinarith
  have ht1 : C * x₁ ^ 2 * y₁ / (C + 1) ≤ C * x₂ ^ 2 * y₂ / (C + 1) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx 2) hC.le)
      hy hy0 (by positivity)
  have ht2 : x₁ ^ 3 * y₁ ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) ≤
      x₂ ^ 3 * y₂ ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ hx0 hx 3) (pow_le_pow_left₀ hy0 hy 2)
      (by positivity) (by positivity)
  have ht3 : x₁ ^ 4 * y₁ ^ 3 / (2 * (1 + C) ^ 2 * (2 - x₁ * y₁)) ≤
      x₂ ^ 4 * y₂ ^ 3 / (2 * (1 + C) ^ 2 * (2 - x₂ * y₂)) := by
    exact (div_le_div₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hx0 hx 4) (pow_le_pow_left₀ hy0 hy 3)
        (by positivity) (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left hden2 (by positivity)))
  exact add_le_add (add_le_add ht1 ht2) ht3

private lemma abs_biasedUnderTwistOGF_lt_one {C x y : ℝ} (hC : 0 < C)
    (hxy : |x * y| < 2) (ht : biasedUnderTwistOGF C |x| |y| < 1) :
    |biasedUnderTwistOGF C x y| < 1 := by
  have h2 : 0 < 2 - |x| * |y| := by rw [← abs_mul]; linarith [(abs_lt.mp hxy).2]
  have h2' : 0 < 2 - x * y := by linarith [(abs_lt.mp hxy).2]
  have hden : 2 - |x| * |y| ≤ |2 - x * y| := by
    rw [abs_of_pos h2']; linarith [le_abs_self (x * y), show |x * y| = |x| * |y| from abs_mul x y]
  have h1 : |C * x ^ 2 * y / (C + 1)| ≤ C * |x| ^ 2 * |y| / (C + 1) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < C + 1), abs_mul, abs_mul, abs_of_pos hC, abs_pow]
  have h2t : |x ^ 3 * y ^ 2 / (2 * (1 + C) * (1 + C ^ 2))| ≤
      |x| ^ 3 * |y| ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + C) * (1 + C ^ 2)), abs_mul, abs_pow,
      abs_pow]
  have h3t : |x ^ 4 * y ^ 3 / (2 * (1 + C) ^ 2 * (2 - x * y))| ≤
      |x| ^ 4 * |y| ^ 3 / (2 * (1 + C) ^ 2 * (2 - |x| * |y|)) := by
    rw [abs_div, abs_mul (x ^ 4), abs_pow, abs_pow, abs_mul (2 * (1 + C) ^ 2),
      abs_of_pos (by positivity : 0 < 2 * (1 + C) ^ 2)]
    exact div_le_div₀ (by positivity) le_rfl (by positivity)
      (mul_le_mul_of_nonneg_left hden (by positivity))
  have htri : |biasedUnderTwistOGF C x y| ≤
      |C * x ^ 2 * y / (C + 1)| + |x ^ 3 * y ^ 2 / (2 * (1 + C) * (1 + C ^ 2))| +
        |x ^ 4 * y ^ 3 / (2 * (1 + C) ^ 2 * (2 - x * y))| := by
    rw [biasedUnderTwistOGF_def]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [biasedUnderTwistOGF_def] at ht
  linarith

/-- For every `C > 0`, there exists a convergence radius `r > 1` (`r ^ 3 < 2`) on which
`\underline{T}^*(r, r; C) < 1`. -/
lemma biased_radius_exists {C : ℝ} (hC : 0 < C) :
    ∃ r : ℝ, 1 < r ∧ r ^ 3 < 2 ∧ biasedUnderTwistOGF C r r < 1 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ biasedUnderTwistOGF C t t) 1 := by
    unfold biasedUnderTwistOGF
    have h1 : C + 1 ≠ 0 := by linarith
    have h2 : 2 * (1 + C) * (1 + C ^ 2) ≠ 0 := by positivity
    have h3 : 2 * (1 + C) ^ 2 * (2 - (1 : ℝ) * 1) ≠ 0 := by positivity
    fun_prop (disch := first | exact h1 | exact h2 | exact h3)
  obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp hcont
    ((1 - biasedUnderTwistOGF C 1 1) / 2)
    (half_pos (sub_pos.mpr (biasedUnderTwistOGF_lt_one_at_one hC)))
  set r := 1 + min (δ / 2) (1 / 10)
  have hr1 : 1 < r := by
    have : 0 < min (δ / 2) (1 / 10) := lt_min (half_pos hδ) (by norm_num)
    linarith
  have hr_le : r ≤ 11 / 10 := by
    have : min (δ / 2) (1 / 10) ≤ 1 / 10 := min_le_right _ _
    linarith
  have hr3 : r ^ 3 < 2 := by
    have hle : r ^ 3 ≤ (11 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hr_le 3
    linarith [show ((11 / 10 : ℝ) ^ 3) < 2 by norm_num]
  have hdist : dist r 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have : min (δ / 2) (1 / 10) ≤ δ / 2 := min_le_left _ _
    linarith
  have hval : biasedUnderTwistOGF C r r < 1 := by
    have hB := hBall hdist
    rw [Real.dist_eq, abs_lt] at hB
    linarith
  exact ⟨r, hr1, hr3, hval⟩

/-! ### 2. Bivariate Renewal OGFs on `\underline{L}*_∞`, `L*_∞`, and `L_∞` -/

private lemma biasedUnder_bivariate_hasSum_of {C x y : ℝ} (hC : 0 < C)
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2) (ht : biasedUnderTwistOGF C |x| |y| < 1) :
    Summable (fun ℓ ↦ (∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * |y| ^ w) *
      |x| ^ ℓ) ∧
      HasSum (fun ℓ ↦ (∑' w, biasedUnderProbLW C ℓ w * y ^ w) * x ^ ℓ)
        (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y)) := by
  set pAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * |y| ^ w
  set hAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderHookProb C ℓ w * |y| ^ w
  set tAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderTwistProb C ℓ w * |y| ^ w
  set pY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * y ^ w
  set hY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderHookProb C ℓ w * y ^ w
  set tY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderTwistProb C ℓ w * y ^ w
  have hp_nn : ∀ ℓ, 0 ≤ pAbs ℓ := fun ℓ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (biasedUnderProbLW_nonneg hC ℓ w) (by positivity)
  have hh_nn : ∀ ℓ, 0 ≤ hAbs ℓ := fun ℓ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (biasedUnderHookProb_nonneg hC ℓ w) (by positivity)
  have ht_nn : ∀ ℓ, 0 ≤ tAbs ℓ := fun ℓ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (biasedUnderTwistProb_nonneg hC ℓ w) (by positivity)
  have hrecAbs : ∀ ℓ, pAbs ℓ = hAbs ℓ + ∑ i ∈ Finset.range (ℓ + 1), tAbs i * pAbs (ℓ - i) := by
    intro ℓ
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * |y| ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (biasedUnderHookProb C ℓ w +
          ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
            biasedUnderTwistProb C i j * biasedUnderProbLW C (ℓ - i) (w - j)) * |y| ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * |y| ^ w) (biasedUnderProbLW_rec hC ℓ w)
    simp_rw [add_mul, Finset.sum_add_distrib] at hsum
    simpa only [pAbs, hAbs, tAbs, sum_range_bivariate_conv (biasedUnderTwistProb C)
      (biasedUnderProbLW C) (fun _ _ h ↦ biasedUnderTwistProb_eq_zero_of_lt hC h)
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) |y| ℓ] using hsum
  have hx2y_abs : |(|x| ^ 2 * |y|)| < 2 := by
    rwa [abs_mul, abs_pow, abs_abs, abs_abs, ← abs_pow, ← abs_mul]
  have hxy_abs : |(|x| * |y|)| < 2 := by rwa [abs_mul, abs_abs, abs_abs, ← abs_mul]
  have hH_abs := hasSum_biasedUnderHook hC hx2y_abs
  have hT_abs := hasSum_biasedUnderTwist hC hxy_abs
  have hh_sum : Summable (fun ℓ ↦ hAbs ℓ * |x| ^ ℓ) := hH_abs.summable.congr fun ℓ ↦ by
    simp only [hAbs, tsum_width_eq_sum_range (biasedUnderHookProb C)
      (fun _ _ h ↦ biasedUnderHookProb_eq_zero_of_lt hC h) |y| ℓ]
  have ht_sum : Summable (fun ℓ ↦ tAbs ℓ * |x| ^ ℓ) := hT_abs.summable.congr fun ℓ ↦ by
    simp only [tAbs, tsum_width_eq_sum_range (biasedUnderTwistProb C)
      (fun _ _ h ↦ biasedUnderTwistProb_eq_zero_of_lt hC h) |y| ℓ]
  have ht_val : ∑' ℓ, tAbs ℓ * |x| ^ ℓ = biasedUnderTwistOGF C |x| |y| := by
    have hrow : ∀ ℓ, ∑' w, biasedUnderTwistProb C ℓ w * |y| ^ w = tAbs ℓ := fun ℓ ↦
      tsum_width_eq_sum_range (biasedUnderTwistProb C)
        (fun _ _ h ↦ biasedUnderTwistProb_eq_zero_of_lt hC h) |y| ℓ
    rw [← tsum_congr fun ℓ ↦ congrArg (· * |x| ^ ℓ) (hrow ℓ), hT_abs.tsum_eq,
      biasedUnderTwistOGF_def]
  have hp_r : Summable (fun ℓ ↦ pAbs ℓ * |x| ^ ℓ) :=
    summable_of_renewal_eq (abs_nonneg x) hp_nn hh_nn ht_nn hrecAbs hh_sum ht_sum (ht_val ▸ ht)
  refine ⟨hp_r, ?_⟩
  have hp_abs : Summable (fun ℓ ↦ |pY ℓ| * |x| ^ ℓ) :=
    hp_r.of_nonneg_of_le (fun _ ↦ by positivity) fun ℓ ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (biasedUnderProbLW_nonneg hC ℓ w), abs_pow])) (by positivity)
  have ht_abs : Summable (fun ℓ ↦ |tY ℓ| * |x| ^ ℓ) :=
    ht_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun ℓ ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (biasedUnderTwistProb_nonneg hC ℓ w), abs_pow])) (by positivity)
  have hh_x : HasSum (fun ℓ ↦ hY ℓ * x ^ ℓ) (biasedUnderHookOGF C x y) :=
    (hasSum_biasedUnderHook hC hx2y).congr_fun fun ℓ ↦ by
      simp only [hY, tsum_width_eq_sum_range (biasedUnderHookProb C)
        (fun _ _ h ↦ biasedUnderHookProb_eq_zero_of_lt hC h) y ℓ]
  have ht_x : HasSum (fun ℓ ↦ tY ℓ * x ^ ℓ) (biasedUnderTwistOGF C x y) :=
    (hasSum_biasedUnderTwist hC hxy).congr_fun fun ℓ ↦ by
      simp only [tY, tsum_width_eq_sum_range (biasedUnderTwistProb C)
        (fun _ _ h ↦ biasedUnderTwistProb_eq_zero_of_lt hC h) y ℓ]
  have hcauchy := hasSum_cauchy_mul ht_abs hp_abs
  have hp_x : Summable (fun ℓ ↦ pY ℓ * x ^ ℓ) :=
    (hp_abs.congr fun ℓ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]).of_norm
  have hrecY : ∀ ℓ, pY ℓ = hY ℓ + ∑ i ∈ Finset.range (ℓ + 1), tY i * pY (ℓ - i) := by
    intro ℓ
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * y ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (biasedUnderHookProb C ℓ w +
          ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
            biasedUnderTwistProb C i j * biasedUnderProbLW C (ℓ - i) (w - j)) * y ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * y ^ w) (biasedUnderProbLW_rec hC ℓ w)
    simp_rw [add_mul, Finset.sum_add_distrib] at hsum
    simpa only [pY, hY, tY, sum_range_bivariate_conv (biasedUnderTwistProb C)
      (biasedUnderProbLW C) (fun _ _ h ↦ biasedUnderTwistProb_eq_zero_of_lt hC h)
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) y ℓ] using hsum
  have hlin : ∑' ℓ, pY ℓ * x ^ ℓ =
      (∑' ℓ, hY ℓ * x ^ ℓ) + (∑' ℓ, tY ℓ * x ^ ℓ) * (∑' ℓ, pY ℓ * x ^ ℓ) :=
    ((hh_x.summable.hasSum.add hcauchy).congr_fun fun ℓ ↦ by rw [hrecY ℓ, add_mul]).tsum_eq
  rw [hh_x.tsum_eq, ht_x.tsum_eq] at hlin
  have h1T : 1 - biasedUnderTwistOGF C x y ≠ 0 := by
    have hlt1 := (abs_lt.mp (abs_biasedUnderTwistOGF_lt_one hC hxy ht)).2
    linarith
  have hval : ∑' ℓ, pY ℓ * x ^ ℓ =
      biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y) := by
    rw [eq_div_iff h1T]; linarith
  rw [← hval]
  exact hp_x.hasSum.congr_fun fun ℓ ↦ by
    simp only [pY, tsum_width_eq_sum_range (biasedUnderProbLW C)
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) y ℓ]

private lemma biasedOneSided_bivariate_hasSum_of {C x y : ℝ} (hC : 0 < C)
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2) (ht : biasedUnderTwistOGF C |x| |y| < 1) :
    Summable (fun ℓ ↦ (∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedProbLW C ℓ w * |y| ^ w) *
      |x| ^ ℓ) ∧
      HasSum (fun ℓ ↦ (∑' w, biasedOneSidedProbLW C ℓ w * y ^ w) * x ^ ℓ)
        ((x ^ 2 * y / 2 + 1 / (1 + C) * (x ^ 3 * y ^ 2 / (4 - 2 * x * y))) *
          (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y)) +
          C / (1 + C) * (x ^ 3 * y / (4 - 2 * x ^ 2 * y))) := by
  obtain ⟨hpU_r, hpU_x⟩ := biasedUnder_bivariate_hasSum_of hC hxy hx2y ht
  set hAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedHookProb C ℓ w * |y| ^ w
  set tAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedTwistProb C ℓ w * |y| ^ w
  set pUAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * |y| ^ w
  set pAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedProbLW C ℓ w * |y| ^ w
  set hY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedHookProb C ℓ w * y ^ w
  set tY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedTwistProb C ℓ w * y ^ w
  set pUY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * y ^ w
  set pY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedProbLW C ℓ w * y ^ w
  have hx2y_abs : |(|x| ^ 2 * |y|)| < 2 := by
    rwa [abs_mul, abs_pow, abs_abs, abs_abs, ← abs_pow, ← abs_mul]
  have hxy_abs : |(|x| * |y|)| < 2 := by rwa [abs_mul, abs_abs, abs_abs, ← abs_mul]
  have hh_r : Summable (fun ℓ ↦ hAbs ℓ * |x| ^ ℓ) :=
    (hasSum_biasedOneSidedHook hC hx2y_abs).summable.congr fun ℓ ↦ by
      simp only [hAbs, tsum_width_eq_sum_range (biasedOneSidedHookProb C)
        (fun _ _ h ↦ biasedOneSidedHookProb_eq_zero_of_lt hC h) |y| ℓ]
  have ht_r : Summable (fun ℓ ↦ tAbs ℓ * |x| ^ ℓ) :=
    (hasSum_biasedOneSidedTwist hC hxy_abs).summable.congr fun ℓ ↦ by
      simp only [tAbs, tsum_width_eq_sum_range (biasedOneSidedTwistProb C)
        (fun _ _ h ↦ biasedOneSidedTwistProb_eq_zero_of_lt hC h) |y| ℓ]
  have hconv_r : ∀ ℓ, pAbs ℓ = hAbs ℓ + ∑ i ∈ Finset.range (ℓ + 1), tAbs i * pUAbs (ℓ - i) := by
    intro ℓ
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedProbLW C ℓ w * |y| ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (biasedOneSidedHookProb C ℓ w +
          ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
            biasedOneSidedTwistProb C i j * biasedUnderProbLW C (ℓ - i) (w - j)) * |y| ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * |y| ^ w) (biasedOneSidedProbLW_rec hC ℓ w)
    simp_rw [add_mul, Finset.sum_add_distrib] at hsum
    simpa only [pAbs, hAbs, tAbs, pUAbs, sum_range_bivariate_conv (biasedOneSidedTwistProb C)
      (biasedUnderProbLW C) (fun _ _ h ↦ biasedOneSidedTwistProb_eq_zero_of_lt hC h)
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) |y| ℓ] using hsum
  have hcauchy_r := hasSum_cauchy_mul (a := tAbs) (b := pUAbs) (x := |x|)
    (ht_r.congr fun i ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (biasedOneSidedTwistProb_nonneg hC i j) (by positivity)), abs_abs])
    (hpU_r.congr fun i ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (biasedUnderProbLW_nonneg hC i j) (by positivity)), abs_abs])
  have hp_r : Summable (fun ℓ ↦ pAbs ℓ * |x| ^ ℓ) :=
    (hh_r.add hcauchy_r.summable).congr fun ℓ ↦ by rw [hconv_r ℓ, add_mul]
  refine ⟨hp_r, ?_⟩
  have ht_abs : Summable (fun ℓ ↦ |tY ℓ| * |x| ^ ℓ) :=
    ht_r.of_nonneg_of_le (fun _ ↦ by positivity) fun ℓ ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (biasedOneSidedTwistProb_nonneg hC ℓ w), abs_pow]))
      (by positivity)
  have hpU_abs : Summable (fun ℓ ↦ |pUY ℓ| * |x| ^ ℓ) :=
    hpU_r.of_nonneg_of_le (fun _ ↦ by positivity) fun ℓ ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (biasedUnderProbLW_nonneg hC ℓ w), abs_pow])) (by positivity)
  have hh_x : HasSum (fun ℓ ↦ hY ℓ * x ^ ℓ) (C / (1 + C) * (x ^ 3 * y / (4 - 2 * x ^ 2 * y))) :=
    (hasSum_biasedOneSidedHook hC hx2y).congr_fun fun ℓ ↦ by
      simp only [hY, tsum_width_eq_sum_range (biasedOneSidedHookProb C)
        (fun _ _ h ↦ biasedOneSidedHookProb_eq_zero_of_lt hC h) y ℓ]
  have ht_x : HasSum (fun ℓ ↦ tY ℓ * x ^ ℓ)
      (x ^ 2 * y / 2 + 1 / (1 + C) * (x ^ 3 * y ^ 2 / (4 - 2 * x * y))) :=
    (hasSum_biasedOneSidedTwist hC hxy).congr_fun fun ℓ ↦ by
      simp only [tY, tsum_width_eq_sum_range (biasedOneSidedTwistProb C)
        (fun _ _ h ↦ biasedOneSidedTwistProb_eq_zero_of_lt hC h) y ℓ]
  have hpU_tsum : ∑' ℓ, pUY ℓ * x ^ ℓ =
      biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y) := by
    rw [← hpU_x.tsum_eq]
    exact tsum_congr fun ℓ ↦ congrArg (· * x ^ ℓ)
      (tsum_width_eq_sum_range (biasedUnderProbLW C)
        (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) y ℓ).symm
  have hconv_y : ∀ ℓ, pY ℓ = hY ℓ + ∑ i ∈ Finset.range (ℓ + 1), tY i * pUY (ℓ - i) := by
    intro ℓ
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedProbLW C ℓ w * y ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (biasedOneSidedHookProb C ℓ w +
          ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
            biasedOneSidedTwistProb C i j * biasedUnderProbLW C (ℓ - i) (w - j)) * y ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * y ^ w) (biasedOneSidedProbLW_rec hC ℓ w)
    simp_rw [add_mul, Finset.sum_add_distrib] at hsum
    simpa only [pY, hY, tY, pUY, sum_range_bivariate_conv (biasedOneSidedTwistProb C)
      (biasedUnderProbLW C) (fun _ _ h ↦ biasedOneSidedTwistProb_eq_zero_of_lt hC h)
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) y ℓ] using hsum
  have hprod := (hasSum_cauchy_mul ht_abs hpU_abs).add hh_x
  rw [ht_x.tsum_eq, hpU_tsum] at hprod
  exact hprod.congr_fun fun ℓ ↦ by
    rw [add_comm, ← add_mul, ← hconv_y ℓ]
    simp only [pY, tsum_width_eq_sum_range (biasedOneSidedProbLW C)
      (fun _ _ h ↦ biasedOneSidedProbLW_eq_zero_of_lt h) y ℓ]

private lemma biasedDouble_bivariate_hasSum_of {C x y : ℝ} (hC : 0 < C)
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2) (ht : biasedUnderTwistOGF C |x| |y| < 1) :
    Summable (fun ℓ ↦ (∑ w ∈ Finset.range (ℓ + 1), biasedDoubleProbLW C ℓ w * |y| ^ w) *
      |x| ^ ℓ) ∧
      HasSum (fun ℓ ↦ (∑' w, biasedDoubleProbLW C ℓ w * y ^ w) * x ^ ℓ)
        (((x ^ 2 * y / 3 + 2 * C * x ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - x ^ 2 * y))) +
          2 * x ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - x * y))) *
          (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y))) := by
  obtain ⟨hpU_r, hpU_x⟩ := biasedUnder_bivariate_hasSum_of hC hxy hx2y ht
  set kAbs : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range (i + 1), (biasedDoubleHookProb C i j + biasedDoubleTwistProb C i j) * |y| ^ j
  set pUAbs : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 1), biasedUnderProbLW C i j * |y| ^ j
  set pAbs : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedDoubleProbLW C ℓ w * |y| ^ w
  set kY : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range (i + 1), (biasedDoubleHookProb C i j + biasedDoubleTwistProb C i j) * y ^ j
  set pUY : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 1), biasedUnderProbLW C i j * y ^ j
  set pY : ℕ → ℝ := fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedDoubleProbLW C ℓ w * y ^ w
  have hx2y_abs : |(|x| ^ 2 * |y|)| < 2 := by
    rwa [abs_mul, abs_pow, abs_abs, abs_abs, ← abs_pow, ← abs_mul]
  have hxy_abs : |(|x| * |y|)| < 2 := by rwa [abs_mul, abs_abs, abs_abs, ← abs_mul]
  have hk_nn : ∀ i j, 0 ≤ biasedDoubleHookProb C i j + biasedDoubleTwistProb C i j := fun i j ↦
    add_nonneg (biasedDoubleHookProb_nonneg hC i j) (biasedDoubleTwistProb_nonneg hC i j)
  have hk_zero : ∀ i j, i < j → biasedDoubleHookProb C i j + biasedDoubleTwistProb C i j = 0 :=
    fun i j h ↦ by
      rw [biasedDoubleHookProb_eq_zero_of_lt hC h, biasedDoubleTwistProb_eq_zero_of_lt hC h,
        add_zero]
  have hk_r : Summable (fun i ↦ kAbs i * |x| ^ i) := by
    have hH := (hasSum_biasedDoubleHook hC hx2y_abs).summable
    have hT := (hasSum_biasedDoubleTwist hC hxy_abs).summable
    refine (hH.add hT).congr fun i ↦ ?_
    simp_rw [tsum_width_eq_sum_range (biasedDoubleHookProb C)
        (fun _ _ h ↦ biasedDoubleHookProb_eq_zero_of_lt hC h) |y| i,
      tsum_width_eq_sum_range (biasedDoubleTwistProb C)
        (fun _ _ h ↦ biasedDoubleTwistProb_eq_zero_of_lt hC h) |y| i]
    dsimp [kAbs]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hk_x : HasSum (fun i ↦ kY i * x ^ i)
      ((x ^ 2 * y / 3 + 2 * C * x ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - x ^ 2 * y))) +
        2 * x ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - x * y))) := by
    have hH := hasSum_biasedDoubleHook hC hx2y
    have hT := hasSum_biasedDoubleTwist hC hxy
    exact (hH.add hT).congr_fun fun i ↦ by
      simp_rw [tsum_width_eq_sum_range (biasedDoubleHookProb C)
          (fun _ _ h ↦ biasedDoubleHookProb_eq_zero_of_lt hC h) y i,
        tsum_width_eq_sum_range (biasedDoubleTwistProb C)
          (fun _ _ h ↦ biasedDoubleTwistProb_eq_zero_of_lt hC h) y i]
      dsimp [kY]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hconv_r : ∀ ℓ, pAbs ℓ = ∑ i ∈ Finset.range (ℓ + 1), kAbs i * pUAbs (ℓ - i) := fun ℓ ↦ by
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), biasedDoubleProbLW C ℓ w * |y| ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
          (biasedDoubleHookProb C i j + biasedDoubleTwistProb C i j) *
            biasedUnderProbLW C (ℓ - i) (w - j)) * |y| ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * |y| ^ w) (biasedDoubleProbLW_rec hC ℓ w)
    simpa only [pAbs, kAbs, pUAbs, sum_range_bivariate_conv _ (biasedUnderProbLW C) hk_zero
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) |y| ℓ] using hsum
  have hp_r : Summable (fun ℓ ↦ pAbs ℓ * |x| ^ ℓ) :=
    (hasSum_cauchy_mul (a := kAbs) (b := pUAbs) (x := |x|)
      (hk_r.congr fun i ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hk_nn i j) (by positivity)),
          abs_abs])
      (hpU_r.congr fun i ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (biasedUnderProbLW_nonneg hC i j) (by positivity)), abs_abs])).summable.congr
      fun ℓ ↦ by rw [hconv_r ℓ]
  refine ⟨hp_r, ?_⟩
  have hk_abs : Summable (fun i ↦ |kY i| * |x| ^ i) :=
    hk_r.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hk_nn i j), abs_pow])) (by positivity)
  have hpU_abs : Summable (fun i ↦ |pUY i| * |x| ^ i) :=
    hpU_r.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (biasedUnderProbLW_nonneg hC i j), abs_pow])) (by positivity)
  have hconv_y : ∀ ℓ, pY ℓ = ∑ i ∈ Finset.range (ℓ + 1), kY i * pUY (ℓ - i) := fun ℓ ↦ by
    have hsum : ∑ w ∈ Finset.range (ℓ + 1), biasedDoubleProbLW C ℓ w * y ^ w =
        ∑ w ∈ Finset.range (ℓ + 1), (∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
          (biasedDoubleHookProb C i j + biasedDoubleTwistProb C i j) *
            biasedUnderProbLW C (ℓ - i) (w - j)) * y ^ w :=
      Finset.sum_congr rfl fun w _ ↦
        congrArg (fun t ↦ t * y ^ w) (biasedDoubleProbLW_rec hC ℓ w)
    simpa only [pY, kY, pUY, sum_range_bivariate_conv _ (biasedUnderProbLW C) hk_zero
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) y ℓ] using hsum
  have hpU_tsum : ∑' i, pUY i * x ^ i =
      biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y) := by
    rw [← hpU_x.tsum_eq]
    exact tsum_congr fun i ↦ congrArg (· * x ^ i)
      (tsum_width_eq_sum_range (biasedUnderProbLW C)
        (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) y i).symm
  have hprod := (hasSum_cauchy_mul hk_abs hpU_abs).congr_fun fun ℓ ↦ by rw [← hconv_y ℓ]
  rw [hk_x.tsum_eq, hpU_tsum] at hprod
  exact hprod.congr_fun fun ℓ ↦ congrArg (· * x ^ ℓ)
    (tsum_width_eq_sum_range (biasedDoubleProbLW C)
      (fun _ _ h ↦ biasedDoubleProbLW_eq_zero_of_lt h) y ℓ)

/-- Bivariate ordinary generating function `\underline{L}^*_∞(x, y; C)` on `\underline{L}*_∞`,
matching Section 2.4.3 of the paper whenever `|x * y| < 2`, `|x ^ 2 * y| < 2`, and
`\underline{T}^*(|x|, |y|; C) < 1`. -/
theorem biasedUnder_bivariate_ogf {C x y : ℝ} (hC : 0 < C)
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2) (ht : biasedUnderTwistOGF C |x| |y| < 1) :
    HasSum (fun ℓ ↦ (∑' w, biasedUnderProbLW C ℓ w * y ^ w) * x ^ ℓ)
      (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y)) ∧
      ∑' ℓ, (∑' w, biasedUnderProbLW C ℓ w * y ^ w) * x ^ ℓ =
        biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y) :=
  have hs := (biasedUnder_bivariate_hasSum_of hC hxy hx2y ht).2
  ⟨hs, hs.tsum_eq⟩

/-- Bivariate ordinary generating function `L^*_∞(x, y; C)` on `L*_∞`, matching Section 2.4.3. -/
theorem biasedOneSided_bivariate_ogf {C x y : ℝ} (hC : 0 < C)
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2) (ht : biasedUnderTwistOGF C |x| |y| < 1) :
    HasSum (fun ℓ ↦ (∑' w, biasedOneSidedProbLW C ℓ w * y ^ w) * x ^ ℓ)
      ((x ^ 2 * y / 2 + 1 / (1 + C) * (x ^ 3 * y ^ 2 / (4 - 2 * x * y))) *
        (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y)) +
        C / (1 + C) * (x ^ 3 * y / (4 - 2 * x ^ 2 * y))) ∧
      ∑' ℓ, (∑' w, biasedOneSidedProbLW C ℓ w * y ^ w) * x ^ ℓ =
        (x ^ 2 * y / 2 + 1 / (1 + C) * (x ^ 3 * y ^ 2 / (4 - 2 * x * y))) *
          (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y)) +
          C / (1 + C) * (x ^ 3 * y / (4 - 2 * x ^ 2 * y)) :=
  have hs := (biasedOneSided_bivariate_hasSum_of hC hxy hx2y ht).2
  ⟨hs, hs.tsum_eq⟩

/-- Bivariate ordinary generating function `L_∞(x, y; C)` on `L_∞`, matching Section 2.4.4. -/
theorem biasedDouble_bivariate_ogf {C x y : ℝ} (hC : 0 < C)
    (hxy : |x * y| < 2) (hx2y : |x ^ 2 * y| < 2) (ht : biasedUnderTwistOGF C |x| |y| < 1) :
    HasSum (fun ℓ ↦ (∑' w, biasedDoubleProbLW C ℓ w * y ^ w) * x ^ ℓ)
      (((x ^ 2 * y / 3 + 2 * C * x ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - x ^ 2 * y))) +
        2 * x ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - x * y))) *
        (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y))) ∧
      ∑' ℓ, (∑' w, biasedDoubleProbLW C ℓ w * y ^ w) * x ^ ℓ =
        ((x ^ 2 * y / 3 + 2 * C * x ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - x ^ 2 * y))) +
          2 * x ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - x * y))) *
          (biasedUnderHookOGF C x y / (1 - biasedUnderTwistOGF C x y)) :=
  have hs := (biasedDouble_bivariate_hasSum_of hC hxy hx2y ht).2
  ⟨hs, hs.tsum_eq⟩

/-! ### 3. Factored Univariate Generating Functions (`y = 1` and `x = 1`) -/

private lemma biasedUnderHookOGF_sub_den {C x y : ℝ} (hC : 0 < C)
    (hx2y : |x ^ 2 * y| < 2) :
    2 * (1 + C) ^ 2 * (1 + C ^ 2) * (x ^ 2 * y - 2) ≠ 0 := by
  have : x ^ 2 * y - 2 ≠ 0 := by linarith [(abs_lt.mp hx2y).2]
  positivity [this]

private lemma one_sub_biasedUnderTwistOGF_eq_x {C x : ℝ} (hC : 0 < C) (hx : |x| < 2) :
    1 - biasedUnderTwistOGF C x 1 =
      biasedSquareQuartic C x / (2 * (C + 1) ^ 2 * (C ^ 2 + 1) * (x - 2)) := by
  rw [biasedUnderTwistOGF_def, biasedSquareQuartic_def]
  simp only [one_pow, mul_one]
  have h1 : C + 1 ≠ 0 := by linarith
  have h2 : 1 + C ≠ 0 := by linarith
  have h3 : 1 + C ^ 2 ≠ 0 := by positivity
  have h4 : 2 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have h5 : x - 2 ≠ 0 := by linarith [(abs_lt.mp hx).2]
  field_simp [h1, h2, h3, h4, h5]; ring

private lemma biasedSquareQuartic_ne_zero_of_box {C x : ℝ} (hC : 0 < C)
    (hx1 : |x * 1| < 2) (ht : biasedUnderTwistOGF C |x| |(1 : ℝ)| < 1) :
    biasedSquareQuartic C x ≠ 0 := by
  have h1T : 1 - biasedUnderTwistOGF C x 1 ≠ 0 := by
    have := (abs_lt.mp (abs_biasedUnderTwistOGF_lt_one hC hx1 ht)).2; linarith
  rw [one_sub_biasedUnderTwistOGF_eq_x hC (by simpa using hx1)] at h1T
  exact (div_ne_zero_iff.mp h1T).1

private lemma sq_len_ne_zero {C x : ℝ} (hC : 0 < C) (hx : |x| < 2) (hx2 : |x ^ 2| < 2) :
    C + 1 ≠ 0 ∧ 1 + C ≠ 0 ∧ C ^ 2 + 1 ≠ 0 ∧ 1 + C ^ 2 ≠ 0 ∧
      2 - x ^ 2 ≠ 0 ∧ 2 - x ≠ 0 ∧ x - 2 ≠ 0 :=
  ⟨by linarith, by linarith, by positivity, by positivity,
    by linarith [(abs_lt.mp hx2).2], by linarith [(abs_lt.mp hx).2],
    by linarith [(abs_lt.mp hx).2]⟩

/-- Closed-form rational expression for `L_∞(x, 1; C)` with explicit quartic denominator
`biasedSquareQuartic C x` (`C > 0`, `|x| < 2`, `x ^ 2 < 2`, `biasedSquareQuartic C x ≠ 0`). -/
theorem biasedDouble_length_rational {C x : ℝ} (hC : 0 < C) (hx : |x| < 2) (hx2 : |x ^ 2| < 2)
    (hq : biasedSquareQuartic C x ≠ 0) :
    ((x ^ 2 * 1 / 3 + 2 * C * x ^ 4 * 1 ^ 2 / (3 * (1 + C) * (2 - x ^ 2 * 1))) +
        2 * x ^ 3 * 1 ^ 2 / (3 * (1 + C) * (2 - x * 1))) *
        (biasedUnderHookOGF C x 1 / (1 - biasedUnderTwistOGF C x 1)) =
      C * x ^ 5 * (-2 * C ^ 2 + C * x ^ 2 - 2 * C - x ^ 2) *
          (C * x ^ 3 - 2 * C * x ^ 2 + 2 * C * x - 4 * C + x ^ 3 + 2 * x ^ 2 - 2 * x - 4) /
        (-3 * (C + 1) * (x ^ 2 - 2) ^ 2 * biasedSquareQuartic C x) := by
  have hx2' : x ^ 2 - 2 ≠ 0 := by linarith [(abs_lt.mp hx2).2]
  have hden : (-3 : ℝ) * (C + 1) * (x ^ 2 - 2) ^ 2 * biasedSquareQuartic C x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (pow_ne_zero 2 hx2')) hq
  rw [eq_div_iff hden, one_sub_biasedUnderTwistOGF_eq_x hC hx, biasedUnderHookOGF_def]
  simp only [one_pow, mul_one]
  obtain ⟨h1, h2, h3, h4, hx2'', hx1', hx1''⟩ := sq_len_ne_zero hC hx hx2
  field_simp [h1, h2, h3, h4, hx2', hx2'', hx1', hx1'']; ring

/-! ### 4. Taylor-3 Rational Moment Extractor and Exact Moments -/

private theorem moments_of_taylor3_ogf {p : ℕ → ℝ} {r ε : ℝ}
    (a0 a1 a2 b0 b1 b2 : ℝ) (QA QB : ℝ[X])
    (hr : 1 < r) (hε : 0 < ε) (hp : ∀ n, 0 ≤ p n) (hsum : Summable (fun n ↦ p n * r ^ n))
    (hab0 : a0 = b0)
    (hB : ∀ x ∈ Ioo (1 - ε) (1 + ε),
      let B := b0 + b1 * (x - 1) + (b2 / 2) * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x
      let A := a0 + a1 * (x - 1) + (a2 / 2) * (x - 1) ^ 2 + (x - 1) ^ 3 * QA.eval x
      B ≠ 0 ∧ (∑' n, p n * x ^ n) = A / B) :
    let μ := (a1 - b1) / b0
    let d2 := (a2 - b2 - 2 * μ * b1) / b0
    (∑' n, p n = 1) ∧ (∑' n : ℕ, (n : ℝ) * p n = μ) ∧
      (∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * p n = d2 + μ - μ ^ 2) := by
  let A : ℝ → ℝ := fun x ↦ a0 + a1 * (x - 1) + (a2 / 2) * (x - 1) ^ 2 + (x - 1) ^ 3 * QA.eval x
  let B : ℝ → ℝ := fun x ↦ b0 + b1 * (x - 1) + (b2 / 2) * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x
  let A' : ℝ → ℝ := fun x ↦ a1 + a2 * (x - 1) +
    (x - 1) ^ 2 * (3 * QA.eval x + (x - 1) * QA.derivative.eval x)
  let B' : ℝ → ℝ := fun x ↦ b1 + b2 * (x - 1) +
    (x - 1) ^ 2 * (3 * QB.eval x + (x - 1) * QB.derivative.eval x)
  let A'' : ℝ → ℝ := fun _ ↦ a2
  let B'' : ℝ → ℝ := fun _ ↦ b2
  have hDeriv1 : ∀ (c0 c1 c2 : ℝ) (Q : ℝ[X]) (x : ℝ),
      HasDerivAt (fun z ↦ c0 + c1 * (z - 1) + (c2 / 2) * (z - 1) ^ 2 + (z - 1) ^ 3 * Q.eval z)
        (c1 + c2 * (x - 1) + (x - 1) ^ 2 * (3 * Q.eval x + (x - 1) * Q.derivative.eval x)) x := by
    intro c0 c1 c2 Q x
    have hx1 : HasDerivAt (fun z : ℝ ↦ z - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hpow2 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x := by
      simpa using hx1.fun_pow 2
    have hpow3 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 3) (3 * (x - 1) ^ 2 * 1) x := by
      simpa using hx1.fun_pow 3
    have hQ : HasDerivAt (fun z : ℝ ↦ Q.eval z) (Q.derivative.eval x) x := Q.hasDerivAt x
    have hsum := (((hasDerivAt_const x c0).add (hx1.const_mul c1)).add
      (hpow2.const_mul (c2 / 2))).add (hpow3.mul hQ)
    convert hsum using 1; ring
  have hDeriv2 : ∀ (c1 c2 : ℝ) (Q : ℝ[X]),
      HasDerivAt (fun z ↦ c1 + c2 * (z - 1) +
        (z - 1) ^ 2 * (3 * Q.eval z + (z - 1) * Q.derivative.eval z)) c2 1 := by
    intro c1 c2 Q
    have hx1 : HasDerivAt (fun z : ℝ ↦ z - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
    have hpow2 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * ((1 : ℝ) - 1) ^ 1 * 1) 1 := by
      simpa using hx1.fun_pow 2
    have hQ2 : HasDerivAt (fun z : ℝ ↦ 3 * Q.eval z + (z - 1) * Q.derivative.eval z)
        (3 * Q.derivative.eval 1 +
          (1 * Q.derivative.eval 1 + ((1 : ℝ) - 1) * Q.derivative.derivative.eval 1)) 1 :=
      ((Q.hasDerivAt 1).const_mul 3).add (hx1.mul (Q.derivative.hasDerivAt 1))
    have hsum := ((hasDerivAt_const 1 c1).add (hx1.const_mul c2)).add (hpow2.mul hQ2)
    convert hsum using 1; ring
  have hAB1 : A 1 = B 1 := by simp [A, B, hab0]
  have hM := moments_of_rational_ogf (p := p) (A := A) (A' := A') (A'' := A'')
    (B := B) (B' := B') (B'' := B'') hr hε hp hsum hB
    (fun x _ ↦ ⟨hDeriv1 a0 a1 a2 QA x, hDeriv1 b0 b1 b2 QB x⟩)
    ⟨hDeriv2 a1 a2 QA, hDeriv2 b1 b2 QB⟩ hAB1
  have hA'1 : A' 1 = a1 := by simp [A']
  have hB'1 : B' 1 = b1 := by simp [B']
  have hB1 : B 1 = b0 := by simp [B]
  rw [hA'1, hB'1, hB1] at hM
  exact hM

private lemma pack_taylor_moments {p : ℕ → ℝ} {a1 a2 b0 b1 b2 μ σ2 : ℝ}
    (hM : (∑' n, p n = 1) ∧ (∑' n : ℕ, (n : ℝ) * p n = (a1 - b1) / b0) ∧
      (∑' n : ℕ, ((n : ℝ) - (a1 - b1) / b0) ^ 2 * p n =
        (a2 - b2 - 2 * ((a1 - b1) / b0) * b1) / b0 + (a1 - b1) / b0 - ((a1 - b1) / b0) ^ 2))
    (hμ : (a1 - b1) / b0 = μ) (hσ : (a2 - b2 - 2 * μ * b1) / b0 + μ - μ ^ 2 = σ2) :
    (∑' n, p n = 1) ∧ (∑' n : ℕ, (n : ℝ) * p n = μ) ∧
      (∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * p n = σ2) := by
  have h2 := hM.2.2; rw [hμ] at h2; exact ⟨hM.1, hM.2.1.trans hμ, h2.trans hσ⟩

private lemma biased_box_radius {C : ℝ} (hC : 0 < C) :
    ∃ r : ℝ, 1 < r ∧ r ^ 3 < 2 ∧ biasedUnderTwistOGF C r r < 1 ∧
      ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
        |x * y| < 2 ∧ |x ^ 2 * y| < 2 ∧ biasedUnderTwistOGF C |x| |y| < 1 := by
  obtain ⟨r, hr1, hr3, hrt⟩ := biased_radius_exists hC
  refine ⟨r, hr1, hr3, hrt, fun x y hx hy ↦ ?_⟩
  have hrr : r * r < 2 := by nlinarith
  have hxy : |x * y| < 2 := by
    rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg y) (by linarith)).trans_lt hrr
  have hx2y : |x ^ 2 * y| < 2 := by
    rw [abs_mul, abs_pow]
    calc |x| ^ 2 * |y| ≤ r ^ 2 * r :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx 2) hy (abs_nonneg y) (by positivity)
      _ = r ^ 3 := by ring
      _ < 2 := hr3
  have ht : biasedUnderTwistOGF C |x| |y| < 1 :=
    (biasedUnderTwistOGF_mono hC (abs_nonneg x) hx (abs_nonneg y) hy hrr).trans_lt hrt
  exact ⟨hxy, hx2y, ht⟩

private lemma biasedUnder_length_moments {C : ℝ} (hC : 0 < C) :
    (∑' ℓ, biasedUnderProbL C ℓ = 1) ∧
      (∑' ℓ : ℕ, (ℓ : ℝ) * biasedUnderProbL C ℓ =
        (4 * C ^ 4 + 14 * C ^ 3 + 12 * C ^ 2 + 14 * C + 8) / (2 * C ^ 3 + C ^ 2 + C)) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) -
          (4 * C ^ 4 + 14 * C ^ 3 + 12 * C ^ 2 + 14 * C + 8) / (2 * C ^ 3 + C ^ 2 + C)) ^ 2 *
          biasedUnderProbL C ℓ =
        2 * (8 * C ^ 8 + 24 * C ^ 7 + 72 * C ^ 6 + 119 * C ^ 5 + 159 * C ^ 4 + 169 * C ^ 3 +
          127 * C ^ 2 + 74 * C + 32) / (C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2)) := by
  obtain ⟨r, hr1, hr3, hrt, hbox⟩ := biased_box_radius hC
  have hsum : Summable (fun ℓ ↦ biasedUnderProbL C ℓ * r ^ ℓ) := by
    have hb := hbox r 1 (abs_of_pos (by linarith) |>.le) (by rw [abs_one]; exact hr1.le)
    refine (biasedUnder_bivariate_ogf hC hb.1 hb.2.1 hb.2.2).1.summable.congr fun ℓ ↦ ?_
    rw [tsum_width_eq_sum_range (biasedUnderProbLW C)
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) 1 ℓ]
    simp_rw [one_pow, mul_one, ← biasedUnderProbL_eq_sum_LW]
  set a0 := -C * (2 * C ^ 2 + C + 1)
  set a1 := -4 * C * (C ^ 2 + 1)
  set a2 := 10 * C * (C - 1)
  set b0 := -C * (2 * C ^ 2 + C + 1)
  set b1 := 2 * (C ^ 2 + 1) * (2 * C ^ 2 + 5 * C + 4)
  set b2 := -2 * (10 * C ^ 4 + 12 * C ^ 3 + 15 * C ^ 2 + 17 * C + 10)
  let QA : ℝ[X] := Polynomial.C (2 * C ^ 3 + 4 * C ^ 2 - 2 * C) +
    Polynomial.C (2 * C ^ 3 + 2 * C ^ 2) * X +
    Polynomial.C (-C ^ 2 + C) * X ^ 2 + Polynomial.C (-C ^ 2 + C) * X ^ 3
  let QB : ℝ[X] := Polynomial.C (-6 * C ^ 4 - 8 * C ^ 3 - 12 * C ^ 2 - 12 * C - 10) +
    Polynomial.C (2 * C ^ 4 + 2 * C ^ 3 - 2 * C ^ 2 - 6) * X +
    Polynomial.C (2 * C ^ 4 + 2 * C ^ 3 - C ^ 2 + 3 * C - 2) * X ^ 2 +
    Polynomial.C (-C ^ 2 + C) * X ^ 3
  have hb0 : b0 ≠ 0 := by
    have : 0 < C * (2 * C ^ 2 + C + 1) := by positivity
    dsimp only [b0]; linarith
  have hM := moments_of_taylor3_ogf a0 a1 a2 b0 b1 b2 QA QB hr1 (sub_pos.mpr hr1)
    (biasedUnderProbL_nonneg hC) hsum rfl (p := biasedUnderProbL C) fun x hx ↦ ?_
  · dsimp only at hM
    have hden1 : 2 * C ^ 3 + C ^ 2 + C ≠ 0 := by positivity
    have hden2 : C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2 ≠ 0 := by positivity
    set μ := (4 * C ^ 4 + 14 * C ^ 3 + 12 * C ^ 2 + 14 * C + 8) / (2 * C ^ 3 + C ^ 2 + C)
    exact pack_taylor_moments hM
      (by rw [div_eq_div_iff hb0 hden1]; dsimp only [a1, b1, b0]; ring)
      (by dsimp only [μ, a2, b2, b0, b1]; field_simp [hb0, hden1, hden2]; ring)
  · have hxr : |x| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb := hbox x 1 hxr (by rw [abs_one]; exact hr1.le)
    have hogf := (biasedUnder_bivariate_ogf hC hb.1 hb.2.1 hb.2.2).2
    have hsumL : ∑' ℓ, biasedUnderProbL C ℓ * x ^ ℓ =
        ∑' ℓ, (∑' w, biasedUnderProbLW C ℓ w * (1 : ℝ) ^ w) * x ^ ℓ := by
      refine tsum_congr fun ℓ ↦ congrArg (· * x ^ ℓ) ?_
      rw [tsum_width_eq_sum_range (biasedUnderProbLW C)
        (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) 1 ℓ]
      simp_rw [one_pow, mul_one, ← biasedUnderProbL_eq_sum_LW]
    have hA_eq : a0 + a1 * (x - 1) + a2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QA.eval x =
        -C * x ^ 3 * (x - 2) * (-2 * C ^ 2 + C * x ^ 2 - 2 * C - x ^ 2) := by
      simp [QA, a0, a1, a2]; ring
    have hB_eq : b0 + b1 * (x - 1) + b2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x =
        -(x ^ 2 - 2) * biasedSquareQuartic C x := by
      simp [QB, b0, b1, b2, biasedSquareQuartic_def]; ring
    have hx2_ne : x ^ 2 - 2 ≠ 0 := by linarith [(abs_lt.mp hb.2.1).2]
    have hq_ne := biasedSquareQuartic_ne_zero_of_box hC hb.1 hb.2.2
    have hBne : b0 + b1 * (x - 1) + b2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x ≠ 0 := by
      rw [hB_eq]; exact mul_ne_zero (neg_ne_zero.mpr hx2_ne) hq_ne
    refine ⟨hBne, ?_⟩
    rw [hsumL, hogf, hA_eq, hB_eq, one_sub_biasedUnderTwistOGF_eq_x hC (by simpa using hb.1),
      biasedUnderHookOGF_def]
    simp only [one_pow, mul_one]
    obtain ⟨h1, h2, h3, h4, hx2', hx1', hx1''⟩ :=
      sq_len_ne_zero hC (by simpa using hb.1) (by simpa using hb.2.1)
    field_simp [h1, h2, h3, h4, hx1', hx2', hx1'', hx2_ne, hq_ne]; ring

private lemma biasedUnder_width_moments {C : ℝ} (hC : 0 < C) :
    (∑' w, biasedUnderProbW C w = 1) ∧
      (∑' w : ℕ, (w : ℝ) * biasedUnderProbW C w =
        (2 * C ^ 4 + 6 * C ^ 3 + 7 * C ^ 2 + 7 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)) ∧
      (∑' w : ℕ, ((w : ℝ) -
          (2 * C ^ 4 + 6 * C ^ 3 + 7 * C ^ 2 + 7 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)) ^ 2 *
          biasedUnderProbW C w =
        2 * (2 * C ^ 8 + 6 * C ^ 7 + 21 * C ^ 6 + 45 * C ^ 5 + 60 * C ^ 4 + 74 * C ^ 3 +
          59 * C ^ 2 + 35 * C + 18) / (C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2)) := by
  obtain ⟨r, hr1, hr3, hrt, hbox⟩ := biased_box_radius hC
  have hw_of : ∀ y : ℝ, |y| ≤ r →
      Summable (fun w ↦ biasedUnderProbW C w * y ^ w) ∧
      ∑' w, biasedUnderProbW C w * y ^ w =
        biasedUnderHookOGF C 1 y / (1 - biasedUnderTwistOGF C 1 y) := by
    intro y hy
    have hb := hbox 1 y (by rw [abs_one]; exact hr1.le) hy
    obtain ⟨habs, hsum⟩ := biasedUnder_bivariate_hasSum_of hC hb.1 hb.2.1 hb.2.2
    have hsum' : HasSum (fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedUnderProbLW C ℓ w * y ^ w)
        (biasedUnderHookOGF C 1 y / (1 - biasedUnderTwistOGF C 1 y)) := by
      refine hsum.congr_fun (fun ℓ ↦ ?_)
      rw [tsum_width_eq_sum_range (biasedUnderProbLW C)
        (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) y ℓ, one_pow, mul_one]
    obtain ⟨hw_sum, hw_tsum⟩ := hasSum_width_ogf_of_bivariate (biasedUnderProbLW_nonneg hC)
      (fun _ _ h ↦ biasedUnderProbLW_eq_zero_of_lt h) (by simpa using habs) hsum'
    simp_rw [← biasedUnderProbW_def] at hw_sum hw_tsum
    exact ⟨hw_sum, hw_tsum⟩
  have hsum : Summable (fun w ↦ biasedUnderProbW C w * r ^ w) :=
    (hw_of r (abs_of_pos (by linarith) |>.le)).1
  set a0 := C * (2 * C ^ 2 + C + 1)
  set a1 := 2 * C * (C ^ 2 + 1)
  set a2 := -2 * C * (C - 1)
  set b0 := C * (2 * C ^ 2 + C + 1)
  set b1 := -2 * C ^ 4 - 4 * C ^ 3 - 7 * C ^ 2 - 5 * C - 6
  set b2 := 2 * (2 * C ^ 4 + 2 * C ^ 3 - C ^ 2 + 3 * C - 2)
  let QA : ℝ[X] := 0
  let QB : ℝ[X] := Polynomial.C (-C ^ 2 + C)
  have hb0 : b0 ≠ 0 := by positivity
  have hM := moments_of_taylor3_ogf a0 a1 a2 b0 b1 b2 QA QB hr1 (sub_pos.mpr hr1)
    (biasedUnderProbW_nonneg hC) hsum rfl (p := biasedUnderProbW C) fun y hy ↦ ?_
  · dsimp only at hM
    have hden1 : 2 * C ^ 3 + C ^ 2 + C ≠ 0 := by positivity
    have hden2 : C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2 ≠ 0 := by positivity
    set μ := (2 * C ^ 4 + 6 * C ^ 3 + 7 * C ^ 2 + 7 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)
    exact pack_taylor_moments hM
      (by rw [div_eq_div_iff hb0 hden1]; dsimp only [a1, b1, b0]; ring)
      (by dsimp only [μ, a2, b2, b0, b1]; field_simp [hb0, hden1, hden2]; ring)
  · have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb := hbox 1 y (by rw [abs_one]; exact hr1.le) hyr
    have hB_eq : b0 + b1 * (y - 1) + b2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QB.eval y =
        2 * C ^ 4 * y ^ 2 - 6 * C ^ 4 * y + 4 * C ^ 4 + 2 * C ^ 3 * y ^ 2 - 8 * C ^ 3 * y +
          8 * C ^ 3 - C ^ 2 * y ^ 3 + 2 * C ^ 2 * y ^ 2 - 8 * C ^ 2 * y + 8 * C ^ 2 +
          C * y ^ 3 - 8 * C * y + 8 * C - 2 * y ^ 2 - 2 * y + 4 := by
      simp [QB, b0, b1, b2]; ring
    have hA_eq : a0 + a1 * (y - 1) + a2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QA.eval y =
        -C * y * (-2 * C ^ 2 + C * y - 2 * C - y) := by
      simp [QA, a0, a1, a2]; ring
    have h1T : 1 - biasedUnderTwistOGF C 1 y ≠ 0 := by
      have := (abs_lt.mp (abs_biasedUnderTwistOGF_lt_one hC hb.1 hb.2.2)).2; linarith
    have hy2 : 2 - y ≠ 0 := by
      have : |y| < 2 := by simpa using hb.1
      linarith [(abs_lt.mp this).2]
    have h1 : C + 1 ≠ 0 := by linarith
    have h2 : 1 + C ≠ 0 := by linarith
    have h3 : 1 + C ^ 2 ≠ 0 := by positivity
    have hden_id : 1 - biasedUnderTwistOGF C 1 y =
        (b0 + b1 * (y - 1) + b2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QB.eval y) /
          (2 * (1 + C) ^ 2 * (1 + C ^ 2) * (2 - y)) := by
      rw [hB_eq, biasedUnderTwistOGF_def]; simp only [one_pow, one_mul, mul_one]
      field_simp [h1, h2, h3, hy2]; ring
    have hBne : b0 + b1 * (y - 1) + b2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QB.eval y ≠ 0 := by
      rw [hden_id] at h1T; exact (div_ne_zero_iff.mp h1T).1
    refine ⟨hBne, ?_⟩
    rw [(hw_of y hyr).2, hA_eq, hden_id, biasedUnderHookOGF_def]
    simp only [one_pow, one_mul, mul_one]; field_simp [h1, h2, h3, hy2, hBne]; ring

private lemma biasedOneSided_length_moments {C : ℝ} (hC : 0 < C) :
    (∑' ℓ, biasedOneSidedProbL C ℓ = 1) ∧
      (∑' ℓ : ℕ, (ℓ : ℝ) * biasedOneSidedProbL C ℓ =
        (16 + 42 * C + 51 * C ^ 2 + 59 * C ^ 3 + 36 * C ^ 4 + 4 * C ^ 5) /
          (2 * C + 4 * C ^ 2 + 6 * C ^ 3 + 4 * C ^ 4)) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) -
          (16 + 42 * C + 51 * C ^ 2 + 59 * C ^ 3 + 36 * C ^ 4 + 4 * C ^ 5) /
            (2 * C + 4 * C ^ 2 + 6 * C ^ 3 + 4 * C ^ 4)) ^ 2 * biasedOneSidedProbL C ℓ =
        (256 + 1104 * C + 2488 * C ^ 2 + 3998 * C ^ 3 + 4981 * C ^ 4 + 4864 * C ^ 5 +
          3769 * C ^ 6 + 2292 * C ^ 7 + 1000 * C ^ 8 + 288 * C ^ 9 + 48 * C ^ 10) /
          (4 * C ^ 2 * (1 + C) ^ 2 * (1 + C + 2 * C ^ 2) ^ 2)) := by
  obtain ⟨r, hr1, hr3, hrt, hbox⟩ := biased_box_radius hC
  have hsum : Summable (fun ℓ ↦ biasedOneSidedProbL C ℓ * r ^ ℓ) := by
    have hb := hbox r 1 (abs_of_pos (by linarith) |>.le) (by rw [abs_one]; exact hr1.le)
    refine (biasedOneSided_bivariate_ogf hC hb.1 hb.2.1 hb.2.2).1.summable.congr fun ℓ ↦ ?_
    rw [tsum_width_eq_sum_range (biasedOneSidedProbLW C)
      (fun _ _ h ↦ biasedOneSidedProbLW_eq_zero_of_lt h) 1 ℓ]
    simp_rw [one_pow, mul_one, ← biasedOneSidedProbL_eq_sum_LW]
  set a0 := -2 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set a1 := C * (4 * C ^ 4 - 8 * C ^ 3 - 15 * C ^ 2 - 7 * C - 6)
  set a2 := 2 * C * (C - 1) * (10 * C ^ 3 + 10 * C ^ 2 + 5 * C + 12)
  set b0 := -2 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set b1 := 4 * (C + 1) * (C ^ 2 + 1) * (2 * C ^ 2 + 5 * C + 4)
  set b2 := -4 * (C + 1) * (10 * C ^ 4 + 12 * C ^ 3 + 15 * C ^ 2 + 17 * C + 10)
  let QA : ℝ[X] := Polynomial.C (6 * C ^ 5 + 4 * C ^ 4 + 4 * C ^ 3 + 10 * C ^ 2 - 8 * C) +
    Polynomial.C (2 * C ^ 5 + 4 * C ^ 4 + 7 * C ^ 3 + 9 * C ^ 2 - 6 * C) * X +
    Polynomial.C (-2 * C ^ 5 + 4 * C ^ 3 + 4 * C ^ 2 - 6 * C) * X ^ 2 +
    Polynomial.C (-2 * C ^ 5 + 3 * C ^ 3 + 3 * C ^ 2 - 4 * C) * X ^ 3 +
    Polynomial.C (2 * C ^ 2 - 2 * C) * X ^ 4 + Polynomial.C (-C ^ 3 + C ^ 2) * X ^ 5
  let QB : ℝ[X] :=
    Polynomial.C (-12 * C ^ 5 - 28 * C ^ 4 - 40 * C ^ 3 - 48 * C ^ 2 - 44 * C - 20) +
    Polynomial.C (4 * C ^ 5 + 8 * C ^ 4 - 4 * C ^ 2 - 12 * C - 12) * X +
    Polynomial.C (4 * C ^ 5 + 8 * C ^ 4 + 2 * C ^ 3 + 4 * C ^ 2 + 2 * C - 4) * X ^ 2 +
    Polynomial.C (-2 * C ^ 3 + 2 * C) * X ^ 3
  have hb0 : b0 ≠ 0 := by
    have : 0 < 2 * C * (C + 1) * (2 * C ^ 2 + C + 1) := by positivity
    linarith
  have hM := moments_of_taylor3_ogf a0 a1 a2 b0 b1 b2 QA QB hr1 (sub_pos.mpr hr1)
    (biasedOneSidedProbL_nonneg hC) hsum rfl (p := biasedOneSidedProbL C) fun x hx ↦ ?_
  · dsimp only at hM
    have hden1 : 2 * C + 4 * C ^ 2 + 6 * C ^ 3 + 4 * C ^ 4 ≠ 0 := by positivity
    have hden2 : 4 * C ^ 2 * (1 + C) ^ 2 * (1 + C + 2 * C ^ 2) ^ 2 ≠ 0 := by positivity
    set μ := (16 + 42 * C + 51 * C ^ 2 + 59 * C ^ 3 + 36 * C ^ 4 + 4 * C ^ 5) /
      (2 * C + 4 * C ^ 2 + 6 * C ^ 3 + 4 * C ^ 4)
    exact pack_taylor_moments hM
      (by rw [div_eq_div_iff hb0 hden1]; dsimp only [a1, b1, b0]; ring)
      (by dsimp only [μ, a2, b2, b0, b1]; field_simp [hb0, hden1, hden2]; ring)
  · have hxr : |x| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb := hbox x 1 hxr (by rw [abs_one]; exact hr1.le)
    have hogf := (biasedOneSided_bivariate_ogf hC hb.1 hb.2.1 hb.2.2).2
    have hsumL : ∑' ℓ, biasedOneSidedProbL C ℓ * x ^ ℓ =
        ∑' ℓ, (∑' w, biasedOneSidedProbLW C ℓ w * (1 : ℝ) ^ w) * x ^ ℓ := by
      refine tsum_congr fun ℓ ↦ congrArg (· * x ^ ℓ) ?_
      rw [tsum_width_eq_sum_range (biasedOneSidedProbLW C)
        (fun _ _ h ↦ biasedOneSidedProbLW_eq_zero_of_lt h) 1 ℓ]
      simp_rw [one_pow, mul_one, ← biasedOneSidedProbL_eq_sum_LW]
    have hA_eq : a0 + a1 * (x - 1) + a2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QA.eval x =
        -C * x ^ 3 * (2 * C ^ 4 * x ^ 3 - 4 * C ^ 4 * x ^ 2 - 2 * C ^ 4 * x + 4 * C ^ 4 -
          4 * C ^ 3 * x + 8 * C ^ 3 + C ^ 2 * x ^ 5 - 3 * C ^ 2 * x ^ 4 + 4 * C ^ 2 * x ^ 2 -
          4 * C ^ 2 * x + 8 * C ^ 2 - C * x ^ 5 + C * x ^ 4 - 4 * C * x + 8 * C +
          2 * x ^ 4 - 2 * x ^ 3 - 2 * x + 4) := by
      simp [QA, a0, a1, a2]; ring
    have hB_eq : b0 + b1 * (x - 1) + b2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x =
        -2 * (C + 1) * (x ^ 2 - 2) * biasedSquareQuartic C x := by
      simp [QB, b0, b1, b2, biasedSquareQuartic_def]; ring
    have hx2_ne : x ^ 2 - 2 ≠ 0 := by linarith [(abs_lt.mp hb.2.1).2]
    have hq_ne := biasedSquareQuartic_ne_zero_of_box hC hb.1 hb.2.2
    have hBne : b0 + b1 * (x - 1) + b2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x ≠ 0 := by
      rw [hB_eq]; exact mul_ne_zero (mul_ne_zero (by linarith) hx2_ne) hq_ne
    refine ⟨hBne, ?_⟩
    rw [hsumL, hogf, hA_eq, hB_eq, one_sub_biasedUnderTwistOGF_eq_x hC (by simpa using hb.1),
      biasedUnderHookOGF_def]
    simp only [one_pow, mul_one]
    obtain ⟨h1, h2, h3, h4, hx2', hx1', hx1''⟩ :=
      sq_len_ne_zero hC (by simpa using hb.1) (by simpa using hb.2.1)
    rw [show (4 : ℝ) - 2 * x = 2 * (2 - x) by ring,
      show (4 : ℝ) - 2 * x ^ 2 = 2 * (2 - x ^ 2) by ring]
    field_simp [h1, h2, h3, h4, hx1', hx2', hx1'', hx2_ne]
    rw [biasedSquareQuartic_def]; ring

private lemma biasedOneSided_width_moments {C : ℝ} (hC : 0 < C) :
    (∑' w, biasedOneSidedProbW C w = 1) ∧
      (∑' w : ℕ, (w : ℝ) * biasedOneSidedProbW C w =
        (C ^ 4 + 7 * C ^ 3 + 8 * C ^ 2 + 6 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)) ∧
      (∑' w : ℕ, ((w : ℝ) -
          (C ^ 4 + 7 * C ^ 3 + 8 * C ^ 2 + 6 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)) ^ 2 *
          biasedOneSidedProbW C w =
        (C + 1) * (3 * C ^ 7 + 9 * C ^ 6 + 33 * C ^ 5 + 59 * C ^ 4 + 62 * C ^ 3 +
          84 * C ^ 2 + 34 * C + 36) / (C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2)) := by
  obtain ⟨r, hr1, hr3, hrt, hbox⟩ := biased_box_radius hC
  have hw_of : ∀ y : ℝ, |y| ≤ r →
      Summable (fun w ↦ biasedOneSidedProbW C w * y ^ w) ∧
      ∑' w, biasedOneSidedProbW C w * y ^ w =
        ((1 ^ 2 * y / 2 + 1 / (1 + C) * (1 ^ 3 * y ^ 2 / (4 - 2 * 1 * y))) *
          (biasedUnderHookOGF C 1 y / (1 - biasedUnderTwistOGF C 1 y)) +
          C / (1 + C) * (1 ^ 3 * y / (4 - 2 * 1 ^ 2 * y))) := by
    intro y hy
    have hb := hbox 1 y (by rw [abs_one]; exact hr1.le) hy
    obtain ⟨habs, hsum⟩ := biasedOneSided_bivariate_hasSum_of hC hb.1 hb.2.1 hb.2.2
    have hsum' : HasSum (fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedOneSidedProbLW C ℓ w * y ^ w)
        ((1 ^ 2 * y / 2 + 1 / (1 + C) * (1 ^ 3 * y ^ 2 / (4 - 2 * 1 * y))) *
          (biasedUnderHookOGF C 1 y / (1 - biasedUnderTwistOGF C 1 y)) +
          C / (1 + C) * (1 ^ 3 * y / (4 - 2 * 1 ^ 2 * y))) := by
      refine hsum.congr_fun (fun ℓ ↦ ?_)
      rw [tsum_width_eq_sum_range (biasedOneSidedProbLW C)
        (fun _ _ h ↦ biasedOneSidedProbLW_eq_zero_of_lt h) y ℓ, one_pow, mul_one]
    obtain ⟨hw_sum, hw_tsum⟩ := hasSum_width_ogf_of_bivariate (biasedOneSidedProbLW_nonneg hC)
      (fun _ _ h ↦ biasedOneSidedProbLW_eq_zero_of_lt h) (by simpa using habs) hsum'
    simp_rw [← biasedOneSidedProbW_def] at hw_sum hw_tsum
    exact ⟨hw_sum, hw_tsum⟩
  have hsum : Summable (fun w ↦ biasedOneSidedProbW C w * r ^ w) :=
    (hw_of r (abs_of_pos (by linarith) |>.le)).1
  set a0 := -2 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set a1 := 2 * C ^ 3 * (C - 1) * (C + 1)
  set a2 := 4 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set b0 := -2 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set b1 := 4 * (C + 1) * (C ^ 2 + 1) * (C ^ 2 + 3 * C + 3)
  set b2 := -8 * (C + 1) ^ 2 * (2 * C ^ 3 + C ^ 2 + 2 * C + 2)
  let QA : ℝ[X] := Polynomial.C (-2 * C ^ 5 + 2 * C ^ 3)
  let QB : ℝ[X] := Polynomial.C (4 * C ^ 5 + 8 * C ^ 4 + 6 * C ^ 3 + 4 * C ^ 2 - 2 * C - 4) +
    Polynomial.C (-2 * C ^ 3 + 2 * C) * X
  have hb0 : b0 ≠ 0 := by
    have : 0 < 2 * C * (C + 1) * (2 * C ^ 2 + C + 1) := by positivity
    linarith
  have hM := moments_of_taylor3_ogf a0 a1 a2 b0 b1 b2 QA QB hr1 (sub_pos.mpr hr1)
    (biasedOneSidedProbW_nonneg hC) hsum rfl (p := biasedOneSidedProbW C) fun y hy ↦ ?_
  · dsimp only at hM
    have hden1 : 2 * C ^ 3 + C ^ 2 + C ≠ 0 := by positivity
    have hden2 : C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2 ≠ 0 := by positivity
    set μ := (C ^ 4 + 7 * C ^ 3 + 8 * C ^ 2 + 6 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)
    exact pack_taylor_moments hM
      (by rw [div_eq_div_iff hb0 hden1]; dsimp only [a1, b1, b0]; ring)
      (by dsimp only [μ, a2, b2, b0, b1]; field_simp [hb0, hden1, hden2]; ring)
  · have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb := hbox 1 y (by rw [abs_one]; exact hr1.le) hyr
    set Q3 := 2 * C ^ 4 * y ^ 2 - 6 * C ^ 4 * y + 4 * C ^ 4 + 2 * C ^ 3 * y ^ 2 -
      8 * C ^ 3 * y + 8 * C ^ 3 - C ^ 2 * y ^ 3 + 2 * C ^ 2 * y ^ 2 - 8 * C ^ 2 * y +
      8 * C ^ 2 + C * y ^ 3 - 8 * C * y + 8 * C - 2 * y ^ 2 - 2 * y + 4
    have hB_eq : b0 + b1 * (y - 1) + b2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QB.eval y =
        2 * (C + 1) * (y - 2) * Q3 := by
      simp [QB, b0, b1, b2, Q3]; ring
    have hA_eq : a0 + a1 * (y - 1) + a2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QA.eval y =
        -2 * C * y * (C + 1) * (y - 2) * (C ^ 3 * y - C ^ 3 - C ^ 2 * y - C ^ 2 - C - 1) := by
      simp [QA, a0, a1, a2]; ring
    have h1T : 1 - biasedUnderTwistOGF C 1 y ≠ 0 := by
      have := (abs_lt.mp (abs_biasedUnderTwistOGF_lt_one hC hb.1 hb.2.2)).2; linarith
    have hy_lt : y < 2 := by
      have : |y| < 2 := by simpa using hb.1
      exact (abs_lt.mp this).2
    have hy2 : 2 - y ≠ 0 := by linarith
    have hy2'' : y - 2 ≠ 0 := by linarith
    have h1 : C + 1 ≠ 0 := by linarith
    have h2 : 1 + C ≠ 0 := by linarith
    have h3 : 1 + C ^ 2 ≠ 0 := by positivity
    have hden_id : 1 - biasedUnderTwistOGF C 1 y =
        Q3 / (2 * (1 + C) ^ 2 * (1 + C ^ 2) * (2 - y)) := by
      dsimp only [Q3]; rw [biasedUnderTwistOGF_def]
      simp only [one_pow, one_mul, mul_one]; field_simp [h1, h2, h3, hy2]; ring
    have hQ3_ne : Q3 ≠ 0 := by
      rw [hden_id] at h1T; exact (div_ne_zero_iff.mp h1T).1
    have hBne : b0 + b1 * (y - 1) + b2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QB.eval y ≠ 0 := by
      rw [hB_eq]; exact mul_ne_zero (mul_ne_zero (by linarith) hy2'') hQ3_ne
    refine ⟨hBne, ?_⟩
    rw [(hw_of y hyr).2, hA_eq, hB_eq, hden_id, biasedUnderHookOGF_def]
    simp only [one_pow, one_mul, mul_one]
    rw [show (4 : ℝ) - 2 * y = 2 * (2 - y) by ring]
    field_simp [h1, h2, h3, hy2, hy2'', hQ3_ne]; ring

private lemma biasedDouble_length_moments {C : ℝ} (hC : 0 < C) :
    (∑' ℓ, biasedDoubleProbL C ℓ = 1) ∧
      (∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ =
        2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
          (3 * C * (C + 1) * (2 * C ^ 2 + C + 1))) ∧
      (∑' ℓ : ℕ, ((ℓ : ℝ) -
          2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
            (3 * C * (C + 1) * (2 * C ^ 2 + C + 1))) ^ 2 * biasedDoubleProbL C ℓ =
        2 * (72 * C ^ 10 + 360 * C ^ 9 + 1312 * C ^ 8 + 2975 * C ^ 7 + 4693 * C ^ 6 +
          5864 * C ^ 5 + 5822 * C ^ 4 + 4551 * C ^ 3 + 2773 * C ^ 2 + 1242 * C + 288) /
          (9 * C ^ 2 * (C + 1) ^ 2 * (2 * C ^ 2 + C + 1) ^ 2)) := by
  obtain ⟨r, hr1, hr3, hrt, hbox⟩ := biased_box_radius hC
  have hsum : Summable (fun ℓ ↦ biasedDoubleProbL C ℓ * r ^ ℓ) := by
    have hb := hbox r 1 (abs_of_pos (by linarith) |>.le) (by rw [abs_one]; exact hr1.le)
    refine (biasedDouble_bivariate_ogf hC hb.1 hb.2.1 hb.2.2).1.summable.congr fun ℓ ↦ ?_
    rw [tsum_width_eq_sum_range (biasedDoubleProbLW C)
      (fun _ _ h ↦ biasedDoubleProbLW_eq_zero_of_lt h) 1 ℓ]
    simp_rw [one_pow, mul_one, ← biasedDoubleProbL_eq_sum_LW]
  set a0 := 3 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set a1 := 4 * C * (7 * C ^ 3 + 7 * C ^ 2 + 6 * C + 4)
  set a2 := 2 * C * (48 * C ^ 3 - 7 * C ^ 2 + 32 * C + 23)
  set b0 := 3 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set b1 := -6 * (C + 1) ^ 2 * (2 * C ^ 3 + 5 * C ^ 2 + 2 * C + 4)
  set b2 := 12 * (C + 1) * (9 * C ^ 4 + 15 * C ^ 3 + 19 * C ^ 2 + 18 * C + 13)
  let QA : ℝ[X] := Polynomial.C (26 * C ^ 4 - 26 * C ^ 3 + 14 * C ^ 2 + 10 * C) +
    Polynomial.C (10 * C ^ 4 - 36 * C ^ 3 + 2 * C ^ 2) * X +
    Polynomial.C (-37 * C ^ 3 - 4 * C ^ 2 - 7 * C) * X ^ 2 +
    Polynomial.C (-4 * C ^ 4 - 29 * C ^ 3 - 4 * C ^ 2 - 11 * C) * X ^ 3 +
    Polynomial.C (-2 * C ^ 4 - 12 * C ^ 3 + 2 * C ^ 2 - 12 * C) * X ^ 4 +
    Polynomial.C (-2 * C ^ 4 - 2 * C ^ 3 + 6 * C ^ 2 - 10 * C) * X ^ 5 +
    Polynomial.C (C ^ 3 + 4 * C ^ 2 - 5 * C) * X ^ 6 + Polynomial.C (C ^ 3 - C) * X ^ 7
  let QB : ℝ[X] :=
    Polynomial.C (18 * C ^ 5 + 60 * C ^ 4 + 105 * C ^ 3 + 114 * C ^ 2 + 105 * C + 54) +
    Polynomial.C (-42 * C ^ 5 - 90 * C ^ 4 - 81 * C ^ 3 - 84 * C ^ 2 - 45 * C + 6) * X +
    Polynomial.C (-30 * C ^ 5 - 66 * C ^ 4 - 66 * C ^ 3 - 84 * C ^ 2 - 72 * C - 18) * X ^ 2 +
    Polynomial.C (6 * C ^ 5 + 12 * C ^ 4 + 6 * C ^ 3 - 6 * C ^ 2 - 24 * C - 18) * X ^ 3 +
    Polynomial.C (6 * C ^ 5 + 12 * C ^ 4 + 3 * C ^ 3 + 6 * C ^ 2 + 3 * C - 6) * X ^ 4 +
    Polynomial.C (-3 * C ^ 3 + 3 * C) * X ^ 5
  have hb0 : b0 ≠ 0 := by positivity
  have hM := moments_of_taylor3_ogf a0 a1 a2 b0 b1 b2 QA QB hr1 (sub_pos.mpr hr1)
    (biasedDoubleProbL_nonneg hC) hsum rfl (p := biasedDoubleProbL C) fun x hx ↦ ?_
  · dsimp only at hM
    have hden1 : 3 * C * (C + 1) * (2 * C ^ 2 + C + 1) ≠ 0 := by positivity
    have hden2 : 9 * C ^ 2 * (C + 1) ^ 2 * (2 * C ^ 2 + C + 1) ^ 2 ≠ 0 := by positivity
    set μ := 2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
      (3 * C * (C + 1) * (2 * C ^ 2 + C + 1))
    exact pack_taylor_moments hM
      (by rw [div_eq_div_iff hb0 hden1]; dsimp only [a1, b1, b0]; ring)
      (by dsimp only [μ, a2, b2, b0, b1]; field_simp [hb0, hden1, hden2]; ring)
  · have hxr : |x| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb := hbox x 1 hxr (by rw [abs_one]; exact hr1.le)
    have hogf := (biasedDouble_bivariate_ogf hC hb.1 hb.2.1 hb.2.2).2
    have hsumL : ∑' ℓ, biasedDoubleProbL C ℓ * x ^ ℓ =
        ∑' ℓ, (∑' w, biasedDoubleProbLW C ℓ w * (1 : ℝ) ^ w) * x ^ ℓ := by
      refine tsum_congr fun ℓ ↦ congrArg (· * x ^ ℓ) ?_
      rw [tsum_width_eq_sum_range (biasedDoubleProbLW C)
        (fun _ _ h ↦ biasedDoubleProbLW_eq_zero_of_lt h) 1 ℓ]
      simp_rw [one_pow, mul_one, ← biasedDoubleProbL_eq_sum_LW]
    have hA_eq : a0 + a1 * (x - 1) + a2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QA.eval x =
        C * x ^ 5 * (-2 * C ^ 2 + C * x ^ 2 - 2 * C - x ^ 2) *
          (C * x ^ 3 - 2 * C * x ^ 2 + 2 * C * x - 4 * C + x ^ 3 + 2 * x ^ 2 - 2 * x - 4) := by
      simp [QA, a0, a1, a2]; ring
    have hB_eq : b0 + b1 * (x - 1) + b2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x =
        -3 * (C + 1) * (x ^ 2 - 2) ^ 2 * biasedSquareQuartic C x := by
      simp [QB, b0, b1, b2, biasedSquareQuartic_def]; ring
    have hx2_ne : x ^ 2 - 2 ≠ 0 := by linarith [(abs_lt.mp hb.2.1).2]
    have hq_ne := biasedSquareQuartic_ne_zero_of_box hC hb.1 hb.2.2
    have hBne : b0 + b1 * (x - 1) + b2 / 2 * (x - 1) ^ 2 + (x - 1) ^ 3 * QB.eval x ≠ 0 := by
      rw [hB_eq]; exact mul_ne_zero (mul_ne_zero (by linarith) (pow_ne_zero 2 hx2_ne)) hq_ne
    refine ⟨hBne, ?_⟩
    rw [hsumL, hogf, hA_eq, hB_eq,
      biasedDouble_length_rational hC (by simpa using hb.1) (by simpa using hb.2.1) hq_ne]

private lemma biasedDouble_width_moments {C : ℝ} (hC : 0 < C) :
    (∑' w, biasedDoubleProbW C w = 1) ∧
      (∑' w : ℕ, (w : ℝ) * biasedDoubleProbW C w =
        (6 * C ^ 4 + 32 * C ^ 3 + 28 * C ^ 2 + 28 * C + 18) / (6 * C ^ 3 + 3 * C ^ 2 + 3 * C)) ∧
      (∑' w : ℕ, ((w : ℝ) -
          (6 * C ^ 4 + 32 * C ^ 3 + 28 * C ^ 2 + 28 * C + 18) /
            (6 * C ^ 3 + 3 * C ^ 2 + 3 * C)) ^ 2 * biasedDoubleProbW C w =
        2 * (18 * C ^ 8 + 54 * C ^ 7 + 229 * C ^ 6 + 445 * C ^ 5 + 590 * C ^ 4 + 686 * C ^ 3 +
          541 * C ^ 2 + 315 * C + 162) / (9 * C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2)) := by
  obtain ⟨r, hr1, hr3, hrt, hbox⟩ := biased_box_radius hC
  have hw_of : ∀ y : ℝ, |y| ≤ r →
      Summable (fun w ↦ biasedDoubleProbW C w * y ^ w) ∧
      ∑' w, biasedDoubleProbW C w * y ^ w =
        ((1 ^ 2 * y / 3 + 2 * C * 1 ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - 1 ^ 2 * y))) +
          2 * 1 ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - 1 * y))) *
          (biasedUnderHookOGF C 1 y / (1 - biasedUnderTwistOGF C 1 y)) := by
    intro y hy
    have hb := hbox 1 y (by rw [abs_one]; exact hr1.le) hy
    obtain ⟨habs, hsum⟩ := biasedDouble_bivariate_hasSum_of hC hb.1 hb.2.1 hb.2.2
    have hsum' : HasSum (fun ℓ ↦ ∑ w ∈ Finset.range (ℓ + 1), biasedDoubleProbLW C ℓ w * y ^ w)
        (((1 ^ 2 * y / 3 + 2 * C * 1 ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - 1 ^ 2 * y))) +
          2 * 1 ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - 1 * y))) *
          (biasedUnderHookOGF C 1 y / (1 - biasedUnderTwistOGF C 1 y))) := by
      refine hsum.congr_fun (fun ℓ ↦ ?_)
      rw [tsum_width_eq_sum_range (biasedDoubleProbLW C)
        (fun _ _ h ↦ biasedDoubleProbLW_eq_zero_of_lt h) y ℓ, one_pow, mul_one]
    obtain ⟨hw_sum, hw_tsum⟩ := hasSum_width_ogf_of_bivariate (biasedDoubleProbLW_nonneg hC)
      (fun _ _ h ↦ biasedDoubleProbLW_eq_zero_of_lt h) (by simpa using habs) hsum'
    simp_rw [← biasedDoubleProbW_def] at hw_sum hw_tsum
    exact ⟨hw_sum, hw_tsum⟩
  have hsum : Summable (fun w ↦ biasedDoubleProbW C w * r ^ w) :=
    (hw_of r (abs_of_pos (by linarith) |>.le)).1
  set a0 := -3 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set a1 := -2 * C * (C + 1) * (7 * C ^ 2 + 2 * C + 5)
  set a2 := -4 * C * (C + 1) * (5 * C ^ 2 - C + 6)
  set b0 := -3 * C * (C + 1) * (2 * C ^ 2 + C + 1)
  set b1 := 6 * (C + 1) * (C ^ 2 + 1) * (C ^ 2 + 3 * C + 3)
  set b2 := -12 * (C + 1) ^ 2 * (2 * C ^ 3 + C ^ 2 + 2 * C + 2)
  let QA : ℝ[X] := Polynomial.C (-2 * C ^ 4 + C ^ 3 - 2 * C ^ 2 - 5 * C) +
    Polynomial.C (C ^ 3 - C) * X
  let QB : ℝ[X] := Polynomial.C (6 * C ^ 5 + 12 * C ^ 4 + 9 * C ^ 3 + 6 * C ^ 2 - 3 * C - 6) +
    Polynomial.C (-3 * C ^ 3 + 3 * C) * X
  have hb0 : b0 ≠ 0 := by
    have : 0 < 3 * C * (C + 1) * (2 * C ^ 2 + C + 1) := by positivity
    linarith
  have hM := moments_of_taylor3_ogf a0 a1 a2 b0 b1 b2 QA QB hr1 (sub_pos.mpr hr1)
    (biasedDoubleProbW_nonneg hC) hsum rfl (p := biasedDoubleProbW C) fun y hy ↦ ?_
  · dsimp only at hM
    have hden1 : 6 * C ^ 3 + 3 * C ^ 2 + 3 * C ≠ 0 := by positivity
    have hden2 : 9 * C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2 ≠ 0 := by positivity
    set μ := (6 * C ^ 4 + 32 * C ^ 3 + 28 * C ^ 2 + 28 * C + 18) /
      (6 * C ^ 3 + 3 * C ^ 2 + 3 * C)
    exact pack_taylor_moments hM
      (by rw [div_eq_div_iff hb0 hden1]; dsimp only [a1, b1, b0]; ring)
      (by dsimp only [μ, a2, b2, b0, b1]; field_simp [hb0, hden1, hden2]; ring)
  · have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hb := hbox 1 y (by rw [abs_one]; exact hr1.le) hyr
    set Q3 := 2 * C ^ 4 * y ^ 2 - 6 * C ^ 4 * y + 4 * C ^ 4 + 2 * C ^ 3 * y ^ 2 -
      8 * C ^ 3 * y + 8 * C ^ 3 - C ^ 2 * y ^ 3 + 2 * C ^ 2 * y ^ 2 - 8 * C ^ 2 * y +
      8 * C ^ 2 + C * y ^ 3 - 8 * C * y + 8 * C - 2 * y ^ 2 - 2 * y + 4
    have hB_eq : b0 + b1 * (y - 1) + b2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QB.eval y =
        3 * (C + 1) * (y - 2) * Q3 := by
      simp [QB, b0, b1, b2, Q3]; ring
    have hA_eq : a0 + a1 * (y - 1) + a2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QA.eval y =
        C * y ^ 2 * (C + 1) * (y + 2) * (-2 * C ^ 2 + C * y - 2 * C - y) := by
      simp [QA, a0, a1, a2]; ring
    have h1T : 1 - biasedUnderTwistOGF C 1 y ≠ 0 := by
      have := (abs_lt.mp (abs_biasedUnderTwistOGF_lt_one hC hb.1 hb.2.2)).2; linarith
    have hy_lt : y < 2 := by
      have : |y| < 2 := by simpa using hb.1
      exact (abs_lt.mp this).2
    have hy2 : 2 - y ≠ 0 := by linarith
    have hy2'' : y - 2 ≠ 0 := by linarith
    have h1 : C + 1 ≠ 0 := by linarith
    have h2 : 1 + C ≠ 0 := by linarith
    have h3 : 1 + C ^ 2 ≠ 0 := by positivity
    have hden_id : 1 - biasedUnderTwistOGF C 1 y =
        Q3 / (2 * (1 + C) ^ 2 * (1 + C ^ 2) * (2 - y)) := by
      dsimp only [Q3]; rw [biasedUnderTwistOGF_def]
      simp only [one_pow, one_mul, mul_one]; field_simp [h1, h2, h3, hy2]; ring
    have hQ3_ne : Q3 ≠ 0 := by
      rw [hden_id] at h1T; exact (div_ne_zero_iff.mp h1T).1
    have hBne : b0 + b1 * (y - 1) + b2 / 2 * (y - 1) ^ 2 + (y - 1) ^ 3 * QB.eval y ≠ 0 := by
      rw [hB_eq]; exact mul_ne_zero (mul_ne_zero (by linarith) hy2'') hQ3_ne
    refine ⟨hBne, ?_⟩
    rw [(hw_of y hyr).2, hA_eq, hB_eq, hden_id, biasedUnderHookOGF_def]
    simp only [one_pow, one_mul, mul_one]
    field_simp [h1, h2, h3, hy2, hy2'', hQ3_ne]; ring

/-- A biased GSAW (`C > 0`) on `\underline{L}*_∞` terminates with probability `1`. -/
theorem biasedUnder_terminates_prob_one {C : ℝ} (hC : 0 < C) :
    ∑' ℓ, biasedUnderProbL C ℓ = 1 :=
  (biasedUnder_length_moments hC).1

/-- A biased GSAW (`C > 0`) on `L*_∞` terminates with probability `1`. -/
theorem biasedOneSided_terminates_prob_one {C : ℝ} (hC : 0 < C) :
    ∑' ℓ, biasedOneSidedProbL C ℓ = 1 :=
  (biasedOneSided_length_moments hC).1

/-- A biased GSAW (`C > 0`) on `L_∞` terminates with probability `1`. -/
theorem biasedDouble_terminates_prob_one {C : ℝ} (hC : 0 < C) :
    ∑' ℓ, biasedDoubleProbL C ℓ = 1 :=
  (biasedDouble_length_moments hC).1

/-- Expected trapping length of a biased GSAW (`C > 0`) on `L*_∞`. -/
theorem biasedOneSided_expected_length {C : ℝ} (hC : 0 < C) :
    ∑' ℓ : ℕ, (ℓ : ℝ) * biasedOneSidedProbL C ℓ =
      (16 + 42 * C + 51 * C ^ 2 + 59 * C ^ 3 + 36 * C ^ 4 + 4 * C ^ 5) /
        (2 * C + 4 * C ^ 2 + 6 * C ^ 3 + 4 * C ^ 4) :=
  (biasedOneSided_length_moments hC).2.1

/-- Variance of the trapping length of a biased GSAW (`C > 0`) on `L*_∞`. -/
theorem biasedOneSided_variance_length {C : ℝ} (hC : 0 < C) :
    ∑' ℓ : ℕ, ((ℓ : ℝ) -
        (16 + 42 * C + 51 * C ^ 2 + 59 * C ^ 3 + 36 * C ^ 4 + 4 * C ^ 5) /
          (2 * C + 4 * C ^ 2 + 6 * C ^ 3 + 4 * C ^ 4)) ^ 2 * biasedOneSidedProbL C ℓ =
      (256 + 1104 * C + 2488 * C ^ 2 + 3998 * C ^ 3 + 4981 * C ^ 4 + 4864 * C ^ 5 +
        3769 * C ^ 6 + 2292 * C ^ 7 + 1000 * C ^ 8 + 288 * C ^ 9 + 48 * C ^ 10) /
        (4 * C ^ 2 * (1 + C) ^ 2 * (1 + C + 2 * C ^ 2) ^ 2) :=
  (biasedOneSided_length_moments hC).2.2

/-- Expected trapping width of a biased GSAW (`C > 0`) on `L*_∞`. -/
theorem biasedOneSided_expected_width {C : ℝ} (hC : 0 < C) :
    ∑' w : ℕ, (w : ℝ) * biasedOneSidedProbW C w =
      (C ^ 4 + 7 * C ^ 3 + 8 * C ^ 2 + 6 * C + 6) / (2 * C ^ 3 + C ^ 2 + C) :=
  (biasedOneSided_width_moments hC).2.1

/-- Variance of the trapping width of a biased GSAW (`C > 0`) on `L*_∞`. -/
theorem biasedOneSided_variance_width {C : ℝ} (hC : 0 < C) :
    ∑' w : ℕ, ((w : ℝ) -
        (C ^ 4 + 7 * C ^ 3 + 8 * C ^ 2 + 6 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)) ^ 2 *
        biasedOneSidedProbW C w =
      (C + 1) * (3 * C ^ 7 + 9 * C ^ 6 + 33 * C ^ 5 + 59 * C ^ 4 + 62 * C ^ 3 +
        84 * C ^ 2 + 34 * C + 36) / (C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2) :=
  (biasedOneSided_width_moments hC).2.2

/-- Expected trapping length of a biased GSAW (`C > 0`) on `\underline{L}*_∞`. -/
theorem biasedUnder_expected_length {C : ℝ} (hC : 0 < C) :
    ∑' ℓ : ℕ, (ℓ : ℝ) * biasedUnderProbL C ℓ =
      (4 * C ^ 4 + 14 * C ^ 3 + 12 * C ^ 2 + 14 * C + 8) / (2 * C ^ 3 + C ^ 2 + C) :=
  (biasedUnder_length_moments hC).2.1

/-- Variance of the trapping length of a biased GSAW (`C > 0`) on `\underline{L}*_∞`. -/
theorem biasedUnder_variance_length {C : ℝ} (hC : 0 < C) :
    ∑' ℓ : ℕ, ((ℓ : ℝ) -
        (4 * C ^ 4 + 14 * C ^ 3 + 12 * C ^ 2 + 14 * C + 8) / (2 * C ^ 3 + C ^ 2 + C)) ^ 2 *
        biasedUnderProbL C ℓ =
      2 * (8 * C ^ 8 + 24 * C ^ 7 + 72 * C ^ 6 + 119 * C ^ 5 + 159 * C ^ 4 + 169 * C ^ 3 +
        127 * C ^ 2 + 74 * C + 32) / (C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2) :=
  (biasedUnder_length_moments hC).2.2

/-- Expected trapping width of a biased GSAW (`C > 0`) on `\underline{L}*_∞`. -/
theorem biasedUnder_expected_width {C : ℝ} (hC : 0 < C) :
    ∑' w : ℕ, (w : ℝ) * biasedUnderProbW C w =
      (2 * C ^ 4 + 6 * C ^ 3 + 7 * C ^ 2 + 7 * C + 6) / (2 * C ^ 3 + C ^ 2 + C) :=
  (biasedUnder_width_moments hC).2.1

/-- Variance of the trapping width of a biased GSAW (`C > 0`) on `\underline{L}*_∞`. -/
theorem biasedUnder_variance_width {C : ℝ} (hC : 0 < C) :
    ∑' w : ℕ, ((w : ℝ) -
        (2 * C ^ 4 + 6 * C ^ 3 + 7 * C ^ 2 + 7 * C + 6) / (2 * C ^ 3 + C ^ 2 + C)) ^ 2 *
        biasedUnderProbW C w =
      2 * (2 * C ^ 8 + 6 * C ^ 7 + 21 * C ^ 6 + 45 * C ^ 5 + 60 * C ^ 4 + 74 * C ^ 3 +
        59 * C ^ 2 + 35 * C + 18) / (C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2) :=
  (biasedUnder_width_moments hC).2.2

/-- Expected trapping length of a biased GSAW (`C > 0`) on `L_∞`. -/
theorem biasedDouble_expected_length {C : ℝ} (hC : 0 < C) :
    ∑' ℓ : ℕ, (ℓ : ℝ) * biasedDoubleProbL C ℓ =
      2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
        (3 * C * (C + 1) * (2 * C ^ 2 + C + 1)) :=
  (biasedDouble_length_moments hC).2.1

/-- Variance of the trapping length of a biased GSAW (`C > 0`) on `L_∞`. -/
theorem biasedDouble_variance_length {C : ℝ} (hC : 0 < C) :
    ∑' ℓ : ℕ, ((ℓ : ℝ) -
        2 * (6 * C ^ 5 + 41 * C ^ 4 + 56 * C ^ 3 + 51 * C ^ 2 + 38 * C + 12) /
          (3 * C * (C + 1) * (2 * C ^ 2 + C + 1))) ^ 2 * biasedDoubleProbL C ℓ =
      2 * (72 * C ^ 10 + 360 * C ^ 9 + 1312 * C ^ 8 + 2975 * C ^ 7 + 4693 * C ^ 6 +
        5864 * C ^ 5 + 5822 * C ^ 4 + 4551 * C ^ 3 + 2773 * C ^ 2 + 1242 * C + 288) /
        (9 * C ^ 2 * (C + 1) ^ 2 * (2 * C ^ 2 + C + 1) ^ 2) :=
  (biasedDouble_length_moments hC).2.2

/-- Expected trapping width of a biased GSAW (`C > 0`) on `L_∞`. -/
theorem biasedDouble_expected_width {C : ℝ} (hC : 0 < C) :
    ∑' w : ℕ, (w : ℝ) * biasedDoubleProbW C w =
      (6 * C ^ 4 + 32 * C ^ 3 + 28 * C ^ 2 + 28 * C + 18) / (6 * C ^ 3 + 3 * C ^ 2 + 3 * C) :=
  (biasedDouble_width_moments hC).2.1

/-- Variance of the trapping width of a biased GSAW (`C > 0`) on `L_∞`. -/
theorem biasedDouble_variance_width {C : ℝ} (hC : 0 < C) :
    ∑' w : ℕ, ((w : ℝ) -
        (6 * C ^ 4 + 32 * C ^ 3 + 28 * C ^ 2 + 28 * C + 18) /
          (6 * C ^ 3 + 3 * C ^ 2 + 3 * C)) ^ 2 * biasedDoubleProbW C w =
      2 * (18 * C ^ 8 + 54 * C ^ 7 + 229 * C ^ 6 + 445 * C ^ 5 + 590 * C ^ 4 + 686 * C ^ 3 +
        541 * C ^ 2 + 315 * C + 162) / (9 * C ^ 2 * (2 * C ^ 2 + C + 1) ^ 2) :=
  (biasedDouble_width_moments hC).2.2

end Papers.arxiv_2207_00539
