module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, Sam Green, "Equitable
   Continuous Organizations with Self-Assessed Valuations", arXiv:2203.10644,
   https://arxiv.org/abs/2203.10644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10644.LinearBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Source Discrepancies

Provides a concrete, machine-checked counterexample to the unrestricted burn reward inequality
stated in Appendix A.2, Lemma A.1(1) (Equation (17)) of Howard Heaton and Sam Green,
*Equitable Continuous Organizations with Self-Assessed Valuations* (`arXiv:2203.10644v1`).

## Main declarations

- `Papers.arxiv_2203_10644.lemma_A1_burn_bound_counterexample`: exhibits valid parameters
  `s = 1 ≥ 0`, `a = 0 ≥ 0`, `τ = 9 / 10 ∈ (0, 1)`, `k = 10 > 0`, and `x = -1 ∈ [-s, 0)` on the
  linear bonding curve `p(ζ) = 10 * ζ` for which the exact burn reward `|m|` is strictly less
  than `(θ / (1 + τ * k * s)) * max 0 (s * |x| - x ^ 2 / max 2 (1 + τ * k * s))`.

## Source correspondence

- Appendix A.2, Lemma A.1(1) (`lemma: allocative-curve-formulas`, Equation (17)) →
  `lemma_A1_burn_bound_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10644

open Set

/-- Counterexample to the unrestricted burn bound in Appendix A.2, Lemma A.1(1) (Equation (17))
of `arXiv:2203.10644v1`: for `s = 1`, `a = 0`, `τ = 9 / 10`, `k = 10`, and `x = -1 ∈ [-s, 0)` on
the linear bonding curve `p(ζ) = 10 * ζ`, all hypotheses of Lemma A.1(1) hold, yet the actual
burn reward `|m|` is strictly less than the claimed lower bound `9 / 100`. -/
theorem lemma_A1_burn_bound_counterexample :
    ∃ (k a τ s x : ℝ) (hk : 0 < k) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1),
      0 ≤ s ∧ x ∈ Ico (-s) 0 ∧
      let q := allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1
      let θ := (1 - τ + τ * a) * k
      |tradeAmount q s x| <
        (θ / (1 + τ * k * s)) * max 0 (s * |x| - x ^ 2 / max 2 (1 + τ * k * s)) := by
  refine ⟨10, 0, 9 / 10, 1, -1, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp only
  let q := allocativeCurve (linearBondingCurve 10 (by norm_num)) 0 (9 / 10)
    le_rfl (by norm_num) (by norm_num)
  have habs : |tradeAmount q 1 (-1)| = -tradeAmount q 1 (-1) :=
    abs_tradeAmount_burn q (by norm_num) (by norm_num)
  have hlog_formula := linear_allocative_tradeAmount_eq_log
    (k := 10) (a := 0) (τ := 9 / 10) (s := 1) (x := -1)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have harg : (1 : ℝ) + 9 / 10 * 10 * -1 / (1 + 9 / 10 * 10 * 1) = (10 : ℝ)⁻¹ := by norm_num
  have hlog_inv : Real.log ((10 : ℝ)⁻¹) = -Real.log 10 := Real.log_inv 10
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 < 10 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog10 : 2 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have hm_val : |tradeAmount q 1 (-1)| = (1 / 9) * (1 - Real.log 10 / 9) := by
    rw [habs]
    dsimp [q] at hlog_formula ⊢
    rw [hlog_formula, harg, hlog_inv]
    ring
  have hrhs : ((1 - (9 / 10 : ℝ) + 9 / 10 * 0) * 10 / (1 + 9 / 10 * 10 * 1)) *
      max 0 (1 * |(-1 : ℝ)| - (-1 : ℝ) ^ 2 / max 2 (1 + 9 / 10 * 10 * 1)) = 9 / 100 := by
    norm_num [abs_neg]
  rw [hm_val, hrhs]
  linarith

end Papers.arxiv_2203_10644

end
